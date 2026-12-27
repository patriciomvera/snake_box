import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s21908 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 117658683703382) (lf 90117) (lf 90117)) (node (lf 131403384971431) (lf 9298113889528636407886) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704738771093) (lf 1062964968028889170) (lf 134704738771093) (lf 134704738771093)) (node (lf 16980599027) (lf 972886384317087812) (lf 16980599027) (lf 16980599027))) (node (node (lf 1417355) (lf 1135026961187029008) (lf 1417355) (lf 1417355)) (node (lf 66524816023593) (lf 1004411578487455764) (lf 66524816023593) (lf 66524816023593)) (node (lf 778327) (lf 8117414143935113560072) (lf 778327) (lf 778327)) (lf 17249050865)) (node (node (lf 14698127515) (lf 954848889352650780) (lf 14698127515) (lf 14698127515)) (node (lf 1153027620231151776) (lf 1062972118746890278) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7181262891) (lf 8117513229723985657876) (lf 7181262891) (lf 7181262891)) (lf 3440975)) (node (node (lf 10773348923200854310916) (lf 136350985551916) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 131405532717255) (lf 1004411581708681284) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880243) (lf 7674692302657953431590) (lf 16577880243) (lf 16577880243)) (lf 13087014928))) (node (node (node (lf 1597587) (lf 85764591550480) (lf 1597587) (lf 1597587)) (node (lf 7583834159) (lf 1080983764853325914) (lf 7583834159) (lf 7583834159)) (node (lf 135804250415303) (lf 1099008064269221996) (lf 135804250415303) (lf 135804250415303)) (node (lf 68726792364093) (lf 8707800060372300988486) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1204243) (lf 11543085080) (lf 1204243) (lf 1204243)) (node (lf 138001394393267) (lf 1098959680724262932) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892581) (lf 990910674404868104) (lf 1892581) (lf 1892581)) (lf 3375385)) (node (node (lf 121506840682645) (lf 12482723880) (lf 121506840682645) (lf 121506840682645)) (node (lf 5839118407) (lf 1062954526829281322) (lf 5839118407) (lf 5839118407)) (node (lf 13429788193594314407980) (lf 891806189405683748) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3375457)) (node (node (lf 22542605918217) (lf 138550143057966) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583965201) (lf 1062957277017636932) (lf 7583965201) (lf 7583965201)) (node (lf 136905641320661) (lf 7674755355251759988778) (lf 136905641320661) (lf 136905641320661)) (lf 107213926793256))) (node (node (node (lf 4765048839) (lf 864785690750451728) (lf 4765048839) (lf 4765048839)) (node (lf 11289920813158002606098) (lf 882780300131205128) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51133398278219) (lf 118756382900232) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513899808129212) (lf 1098997070293794896) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 46731190542357) (lf 1135026961187029016) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115557187757) (lf 122608834625572) (lf 106115557187757) (lf 106115557187757)) (node (lf 7315693637) (lf 7231871355800711905300) (lf 7315693637) (lf 7315693637)) (lf 3326245)) (node (node (lf 1269911) (lf 1116998268757737512) (lf 1269911) (lf 1269911)) (node (lf 180325276221448) (lf 1062954527366152242) (lf 180325276221448) (lf 180325276221448)) (node (lf 7584211023) (lf 945859281344233508) (lf 7584211023) (lf 7584211023)) (lf 3342701)) (node (node (lf 96218878664843) (lf 117660629778496) (lf 96218878664843) (lf 96218878664843)) (node (lf 133605361377491) (lf 1098987168514957382) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986798647) (lf 8707709980683172020280) (lf 7986798647) (lf 7986798647)) (lf 864786790463569966))) (node (node (node (lf 9195012228) (lf 16643981328) (lf 9195012228) (lf 9195012228)) (node (lf 135802102669479) (lf 1099000913752653832) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057749) (lf 6936804508817045258248) (lf 68725987057749) (lf 68725987057749)) (lf 2023663)) (node (node (lf 12282159239) (lf 95667980976156) (lf 12282159239) (lf 12282159239)) (node (lf 532543) (lf 134153237332004) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 7674692292762348781588) (lf 16040911047) (lf 16040911047)) (lf 3277117)) (node (node (lf 6509830169) (lf 138546787385384) (lf 6509830169) (lf 6509830169)) (node (lf 1810635) (lf 1099000916973879352) (lf 1810635) (lf 1810635)) (node (lf 16175177937) (lf 1062960569982205988) (lf 16175177937) (lf 16175177937)) (lf 3359103)) (node (node (lf 4094009381) (lf 138553095848026) (lf 4094009381) (lf 4094009381)) (node (lf 64327672045589) (lf 1004418179583852624) (lf 64327672045589) (lf 64327672045589)) (node (lf 1693423836756623416) (lf 7305793462074738245692) (lf 1693423836756623416) (lf 1693423836756623416)) (lf 927848738104918074)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135026965952036954) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1071961176664260774) (lf 9298140911126400680014) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002018649834406084) (lf 1099000918718709842) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846315739) (lf 8707800059272789360708) (lf 16846315739) (lf 16846315739))) (node (node (lf 94568470102148) (lf 864776894657298456) (lf 94568470102148) (lf 94568470102148)) (node (lf 12886417590) (lf 1004417076045676564) (lf 12886417590) (lf 12886417590)) (node (lf 1827023) (lf 972885280778911752) (lf 1827023) (lf 1827023)) (lf 17248952513)) (node (node (lf 1286173) (lf 1080949679992864796) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 860290894329774122) (lf 614467) (lf 614467)) (node (lf 15906726059) (lf 1098997066267262996) (lf 15906726059) (lf 15906726059)) (lf 3227987)) (node (node (lf 88859811120685952419553314) (lf 9150512896649229615148) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8191291231262545068174) (lf 936856487451033668) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224480056519836713138) (lf 8707800042780114944038) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 113262784528408))) (node (node (node (lf 4630585349) (lf 95660598951952) (lf 4630585349) (lf 4630585349)) (node (lf 7583670313) (lf 107764958093380) (lf 7583670313) (lf 7583670313)) (node (lf 135804116066455) (lf 6936642379230459625480) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067245757) (lf 1062968272603676742) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10134659219) (lf 819750793317302296) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150619963546) (lf 105014769303588) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876131) (lf 765693303332306964) (lf 1876131) (lf 1876131)) (lf 3490077)) (node (node (lf 121508719730837) (lf 14362001448) (lf 121508719730837) (lf 121508719730837)) (node (lf 127008023109831) (lf 860288695843356722) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177963) (lf 1062942977795899428) (lf 16175177963) (lf 16175177963)) (lf 3490145)) (node (node (lf 3825541157) (lf 8043735274921919152174) (lf 3825541157) (lf 3825541157)) (node (lf 16107839694) (lf 1098986069003329604) (lf 16107839694) (lf 16107839694)) (node (lf 136905641205973) (lf 9002947950159027896362) (lf 136905641205973) (lf 136905641205973)) (lf 107214597963816))) (node (node (node (lf 13355786375) (lf 864786790262095888) (lf 13355786375) (lf 13355786375)) (node (lf 837769598262853778) (lf 1004413776705437704) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956933029675210) (lf 6936723444023752441864) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007735) (lf 990910679370924114) (lf 1007735) (lf 1007735))) (node (node (lf 117108525670533) (lf 10469310492) (lf 117108525670533) (lf 117108525670533)) (node (lf 139100906021021) (lf 122609505796132) (lf 139100906021021) (lf 139100906021021)) (node (lf 6778560549) (lf 7231952420594004721684) (lf 6778560549) (lf 6778560549)) (lf 3424553)) (node (node (lf 1237135) (lf 113256140750888) (lf 1237135) (lf 1237135)) (node (lf 12175328519691862294538) (lf 882810542673657912) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194319) (lf 891820483057057828) (lf 16175194319) (lf 16175194319)) (lf 3228021)) (node (node (lf 6862972516324592599178) (lf 136352327729216) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8929188018558074372242) (lf 945866978798223434) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130775) (lf 972885284000137272) (lf 16712130775) (lf 16712130775)) (lf 13826023502))) (node (node (node (lf 1122438) (lf 954868679756480528) (lf 1122438) (lf 1122438)) (node (lf 9076653869361651925158) (lf 747678908379611156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12839492374438441861204) (lf 7674674271766769500168) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 1958079)) (node (node (lf 31337759301653) (lf 116558702215196) (lf 31337759301653) (lf 31337759301653)) (node (lf 1581247) (lf 860288695038050342) (lf 1581247) (lf 1581247)) (node (lf 15503777959) (lf 7748515297854340235284) (lf 15503777959) (lf 15503777959)) (lf 3547567)) (node (node (lf 12886220956) (lf 783720899605282860) (lf 12886220956) (lf 12886220956)) (node (lf 1712325) (lf 909832140706365500) (lf 1712325) (lf 1712325)) (node (lf 7986913395) (lf 1062963868517138468) (lf 7986913395) (lf 7986913395)) (lf 10939072528)) (node (node (lf 12684992683) (lf 136355548954736) (lf 12684992683) (lf 12684992683)) (node (lf 134704738771155) (lf 990906273606893648) (lf 134704738771155) (lf 134704738771155)) (node (lf 16712130745) (lf 7674737350748855124028) (lf 16712130745) (lf 16712130745)) (lf 954876383787122766)))) (node (node (node (node (lf 1335429) (lf 138551552344160) (lf 1335429) (lf 1335429)) (node (lf 3154485289) (lf 981901273442500692) (lf 3154485289) (lf 3154485289)) (node (lf 9003002017000365523092) (lf 129756868477023) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846119099) (lf 9002956971651933814852) (lf 16846119099) (lf 16846119099))) (node (node (lf 11745222795) (lf 94560953106456) (lf 11745222795) (lf 11745222795)) (node (lf 1531963) (lf 118757188689940) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450596896) (lf 9002902895471056437256) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3252619)) (node (node (lf 10478164982626875818004) (lf 864785690750451752) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1663171) (lf 909832139498405930) (lf 1663171) (lf 1663171)) (node (lf 16846250155) (lf 828753594659684388) (lf 16846250155) (lf 16846250155)) (lf 3359063)) (node (node (lf 127005338427527) (lf 1135001672419639340) (lf 127005338427527) (lf 127005338427527)) (node (lf 1712209) (lf 945863680263340100) (lf 1712209) (lf 1712209)) (node (lf 68727597867109) (lf 7231970447087142141994) (lf 68727597867109) (lf 68727597867109)) (lf 13087014936))) (node (node (node (lf 1122437) (lf 113254932480016) (lf 1122437) (lf 1122437)) (node (lf 4362412049) (lf 105012487553032) (lf 4362412049) (lf 4362412049)) (node (lf 9076798002144061472918) (lf 9002677715489687502856) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304224719037) (lf 9002947967751213940810) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12013723795) (lf 786456) (lf 12013723795) (lf 12013723795)) (node (lf 35738222026781) (lf 105015708942372) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892515) (lf 936830091722522644) (lf 1892515) (lf 1892515)) (lf 3440927)) (node (node (lf 221207) (lf 16643981352) (lf 221207) (lf 221207)) (node (lf 1035941177349128326) (lf 1004410480989077554) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507057823917) (lf 909828284765110308) (lf 132507057823917) (lf 132507057823917)) (lf 3228003)) (node (node (lf 10920724715757726105608) (lf 116560447045686) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 102157552558725185994768402) (lf 945864779774967878) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135043461982863572) (lf 9002893911361545863218) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 119859854393384))) (node (node (node (lf 13355901063) (lf 1116988373152940048) (lf 13355901063) (lf 13355901063)) (node (lf 8929061901273685835922) (lf 1004418174752014344) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956382669815962) (lf 972868788104249352) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105591)) (node (node (lf 116558232961156) (lf 981870486713860124) (lf 116558232961156) (lf 116558232961156)) (node (lf 139100905906333) (lf 14496292900) (lf 139100905906333) (lf 139100905906333)) (node (lf 16443613413) (lf 7748461254658811691028) (lf 16443613413) (lf 16443613413)) (lf 3244337)) (node (node (lf 1826959) (lf 1135023662652096552) (lf 1826959) (lf 1826959)) (node (lf 13893197963) (lf 1004413779926663224) (lf 13893197963) (lf 13893197963)) (node (lf 16040911055) (lf 990899676335603748) (lf 16040911055) (lf 16040911055)) (lf 3252619)) (node (node (lf 8633913991695749628042) (lf 13825212494) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995625029) (lf 990902975072010314) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781975) (lf 9002902921859335503928) (lf 16577781975) (lf 16577781975)) (lf 1335392))) (node (node (node (lf 5033517067) (lf 981897974504865808) (lf 5033517067) (lf 5033517067)) (node (lf 1515577) (lf 1004400583371014164) (lf 1515577) (lf 1515577)) (node (lf 139103053766813) (lf 8707691939896383438856) (lf 139103053766813) (lf 139103053766813)) (lf 8658067553)) (node (node (lf 10330428900450345598996) (lf 136349911810076) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1581121) (lf 936839988334166054) (lf 1581121) (lf 1581121)) (node (lf 136355549855972) (lf 972886381095862292) (lf 136355549855972) (lf 136355549855972)) (lf 3293509)) (node (node (lf 417827) (lf 102266124582956) (lf 417827) (lf 417827)) (node (lf 1941701) (lf 118760075132988) (lf 1941701) (lf 1941701)) (node (lf 7986896947) (lf 120960775323684) (lf 7986896947) (lf 7986896947)) (lf 286736)) (node (node (lf 1433647) (lf 1080966172667281466) (lf 1433647) (lf 1433647)) (node (lf 134704470319301) (lf 1098992666073096272) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641107641) (lf 972891881338437692) (lf 136905641107641) (lf 136905641107641)) (lf 113262784675918)))) (node (node (node (node (lf 1335431) (lf 100059182202896) (lf 1335431) (lf 1335431)) (node (lf 4362461225) (lf 981902372954128470) (lf 4362461225) (lf 4362461225)) (node (lf 12618104422856248573974) (lf 134155385634932) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 70926889558109) (lf 9003002007648207601732) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 13892968591) (lf 105557411561496) (lf 13892968591) (lf 13892968591)) (node (lf 94905178124558541550665754) (lf 1062954525352886292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876647) (lf 8707800026287440527368) (lf 876647) (lf 876647)) (lf 3178773)) (node (node (lf 10537361557) (lf 954858784151683112) (lf 10537361557) (lf 10537361557)) (node (lf 15369674949) (lf 118760074985514) (lf 15369674949) (lf 15369674949)) (node (lf 68727060930667) (lf 1062940778772611108) (lf 68727060930667) (lf 68727060930667)) (lf 3244381)) (node (node (lf 1035927981061849222) (lf 116559910174766) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 53331750412305) (lf 122610043617348) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724918087124272316500) (lf 8707709972986590625834) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 13087506460))) (node (node (node (lf 1613957) (lf 136347495235600) (lf 1613957) (lf 1613957)) (node (lf 11216124835161132335144) (lf 1004393985495842824) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 14564376788) (lf 846751500763168776) (lf 14564376788) (lf 14564376788)) (node (lf 139104664395965) (lf 8707809073069113884752) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14161436819) (lf 105559559241752) (lf 14161436819) (lf 14161436819)) (node (lf 68723839311917) (lf 107758515421220) (lf 68723839311917) (lf 68723839311917)) (node (lf 1597603) (lf 1062930883167944724) (lf 1597603) (lf 1597603)) (lf 3195173)) (node (node (lf 1319063) (lf 864793387331960872) (lf 1319063) (lf 1319063)) (node (lf 4765294601) (lf 1004418177570586674) (lf 4765294601) (lf 4765294601)) (node (lf 16980484325) (lf 882808885621522468) (lf 16980484325) (lf 16980484325)) (lf 3178861)) (node (node (lf 90068884532267570048622626) (lf 116560715481146) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 120410953392339) (lf 990900776048754758) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 1098997068280528946) (lf 2023543) (lf 2023543)) (lf 138551552344104))) (node (node (node (lf 22541666230281) (lf 14227767312) (lf 22541666230281) (lf 22541666230281)) (node (lf 65424633258023) (lf 1004423672310235144) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555816989) (lf 7674611221371986198536) (lf 53332555816989) (lf 53332555816989)) (lf 2056439)) (node (node (lf 5838675991) (lf 94568469331996) (lf 5838675991) (lf 5838675991)) (node (lf 9298023808194401632412) (lf 122610311200804) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1958119) (lf 9002839851673342902292) (lf 1958119) (lf 1958119)) (lf 3326259)) (node (node (lf 2214830097) (lf 119853210615848) (lf 2214830097) (lf 2214830097)) (node (lf 14027415749) (lf 122610043519032) (lf 14027415749) (lf 14027415749)) (node (lf 7584194641) (lf 118760543928356) (lf 7584194641) (lf 7584194641)) (lf 3219847)) (node (node (lf 7315234859) (lf 138552693194836) (lf 7315234859) (lf 7315234859)) (node (lf 46734814781461) (lf 1098989372571549770) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 9002956965054864048184) (lf 2039929) (lf 2039929)) (lf 16913031292))) (node (node (node (lf 1663115) (lf 116554675683344) (lf 1663115) (lf 1663115)) (node (lf 31339772715033) (lf 882786897200971796) (lf 31339772715033) (lf 31339772715033)) (node (lf 1135028616763703452) (lf 7453331357280361742344) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8657969249)) (node (node (lf 6107144219) (lf 9298023790048298139676) (lf 6107144219) (lf 6107144219)) (node (lf 141300197728441) (lf 118758396649510) (lf 141300197728441) (lf 141300197728441)) (node (lf 16644964580) (lf 8117504222524730900500) (lf 16644964580) (lf 16644964580)) (lf 3227975)) (node (node (lf 10773096719422698307588) (lf 117659287601196) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 100949364644900102929432590) (lf 1062954528037240892) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846332147) (lf 7674674288259443916838) (lf 16846332147) (lf 16846332147)) (lf 107214597963792)) (node (node (lf 7449468967) (lf 1116998268757999680) (lf 7449468967) (lf 7449468967)) (node (lf 134705007239381) (lf 122610043732050) (lf 134705007239381) (lf 134705007239381)) (node (lf 9445854497302812229816) (lf 8707809062073997606972) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 116559172075604))))) (node (node (node (node (node (lf 155653) (lf 117660831187030) (lf 155653) (lf 155653)) (node (lf 131403384971407) (lf 963883576398102606) (lf 131403384971407) (lf 131403384971407)) (node (lf 134705007206597) (lf 1062972121699680338) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980599019) (lf 9002902928456405270596) (lf 16980599019) (lf 16980599019))) (node (node (lf 1286277) (lf 131948912312336) (lf 1286277) (lf 1286277)) (node (lf 66524816023577) (lf 909832138022010900) (lf 66524816023577) (lf 66524816023577)) (node (lf 778319) (lf 8707709954294892953608) (lf 778319) (lf 778319)) (lf 17249050817)) (node (node (lf 12550627475) (lf 9298113862040845713436) (lf 12550627475) (lf 12550627475)) (node (lf 1153027620231119008) (lf 1099000915765919782) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040960235) (lf 9002956945263654748180) (lf 16040960235) (lf 16040960235)) (lf 3293521)) (node (node (lf 1368103) (lf 138550008840236) (lf 1368103) (lf 1368103)) (node (lf 113813078204559) (lf 909834889686761540) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315731) (lf 8707709970787567370278) (lf 16846315731) (lf 16846315731)) (lf 13086556184))) (node (node (node (lf 7158066364012550996100) (lf 10469212176) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583686673) (lf 1117012562409160794) (lf 7583686673) (lf 7583686673)) (node (lf 119311441649815) (lf 1099008059235991647) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792889672658288700) (lf 9002947965552190685254) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3422724115) (lf 927836086473162776) (lf 3422724115) (lf 3422724115)) (node (lf 138001394393259) (lf 1099000914557960212) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925349) (lf 1062968268442927112) (lf 1925349) (lf 1925349)) (lf 3424537)) (node (node (lf 12684894365) (lf 12885426216) (lf 12684894365) (lf 12684894365)) (node (lf 6912925767) (lf 1062942977796333610) (lf 6912925767) (lf 6912925767)) (node (lf 13429788191944845590572) (lf 936842186350477348) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3408225)) (node (node (lf 3825541159) (lf 7822284274044454305838) (lf 3825541159) (lf 3825541159)) (node (lf 62128917192721) (lf 1062957271447494724) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104664576213) (lf 972891880130478122) (lf 139104664576213) (lf 139104664576213)) (lf 107214061027368))) (node (node (node (lf 9597689991) (lf 1080958476085461008) (lf 9597689991) (lf 9597689991)) (node (lf 11289920815357025861650) (lf 1004410478170505224) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 104576584825608357357961242) (lf 990866690986508296) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9335178535360133824700) (lf 8707854109065387671632) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10182981044251920580612) (lf 131948912312344) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115557187741) (lf 111063492804644) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315693605) (lf 7305658332095684329492) (lf 7315693605) (lf 7315693605)) (lf 3162407)) (node (node (lf 1269903) (lf 1135012667535654952) (lf 1269903) (lf 1269903)) (node (lf 58829979607051) (lf 1062972119552196658) (lf 58829979607051) (lf 58829979607051)) (node (lf 7449731119) (lf 118759872757796) (lf 7449731119) (lf 7449731119)) (lf 3285391)) (node (node (lf 129204361732267) (lf 119859653066816) (lf 129204361732267) (lf 129204361732267)) (node (lf 133605092909203) (lf 1099000917913403462) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986667575) (lf 7453367412465659838520) (lf 7986667575) (lf 7986667575)) (lf 13087719478))) (node (node (node (lf 9195012228) (lf 16912449552) (lf 9195012228) (lf 9195012228)) (node (lf 100617327796375) (lf 105013292859412) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555767837) (lf 7231952413996934955016) (lf 53332555767837) (lf 53332555767837)) (lf 2023647)) (node (node (lf 14429642887) (lf 100066027552796) (lf 14429642887) (lf 14429642887)) (node (lf 516155) (lf 134148203995172) (lf 516155) (lf 516155)) (node (lf 16040911015) (lf 972880883537641492) (lf 16040911015) (lf 16040911015)) (lf 3350935)) (node (node (lf 6509830161) (lf 95669054717996) (lf 6509830161) (lf 6509830161)) (node (lf 1941707) (lf 882810542942093372) (lf 1941707) (lf 1941707)) (node (lf 17248952529) (lf 945870276460675108) (lf 17248952529) (lf 17248952529)) (lf 3383707)) (node (node (lf 7315234853) (lf 16107044960) (lf 7315234853) (lf 7315234853)) (node (lf 64327135043605) (lf 118761216008272) (lf 64327135043605) (lf 64327135043605)) (node (lf 1693423836756607032) (lf 7674728343549600366652) (lf 1693423836756607032) (lf 1693423836756607032)) (lf 954870335869190202)))) (node (node (node (node (lf 1106053) (lf 131952334995552) (lf 1106053) (lf 1106053)) (node (lf 1071961176664260750) (lf 1080977167783559246) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8117540287063797563540) (lf 120960776134748) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846315707) (lf 9002947964452679057476) (lf 16846315707) (lf 16846315707))) (node (node (lf 1171471) (lf 981870486713761816) (lf 1171471) (lf 1171471)) (node (lf 136352328261814) (lf 945860935041040404) (lf 136352328261814) (lf 136352328261814)) (node (lf 12986944728738600452128) (lf 8117450172732132589576) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3162371)) (node (node (lf 51129237069845) (lf 1134992876326617116) (lf 51129237069845) (lf 51129237069845)) (node (lf 680003) (lf 882810541734133802) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 9003001981259928535060) (lf 16040943819) (lf 16040943819)) (lf 3277139)) (node (node (lf 88859811084653856798556166) (lf 8043735273822407524396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092566125297806) (lf 936856481008582724) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007157) (lf 9002812842170206535722) (lf 2007157) (lf 2007157)) (lf 117658683621400))) (node (node (node (lf 2483200005) (lf 327696) (lf 2483200005) (lf 2483200005)) (node (lf 4362444817) (lf 14497079391) (lf 4362444817) (lf 4362444817)) (node (lf 9076798002144061571270) (lf 7674512142180183867400) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067180221) (lf 1098997069622706246) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10403094675) (lf 12214255640) (lf 10403094675) (lf 10403094675)) (node (lf 9224227823600260169882) (lf 122606955348004) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 828743699055018004) (lf 1925351) (lf 1925351)) (lf 3522845)) (node (node (lf 14832607389) (lf 14630469672) (lf 14832607389) (lf 14832607389)) (node (lf 118211393151111) (lf 1004403883919212594) (lf 118211393151111) (lf 118211393151111)) (node (lf 132507057873069) (lf 1098971775351734308) (lf 132507057873069) (lf 132507057873069)) (lf 3514795)) (node (node (lf 2751766537) (lf 981880382721572910) (lf 2751766537) (lf 2751766537)) (node (lf 1728595) (lf 1099000917779185732) (lf 1728595) (lf 1728595)) (node (lf 139104664461525) (lf 1062968270724628522) (lf 139104664461525) (lf 139104664461525)) (lf 107214866432040))) (node (node (node (lf 11208351879) (lf 927837185984806928) (lf 11208351879) (lf 11208351879)) (node (lf 1089973376620322978) (lf 936823495659749384) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8191345281055680184474) (lf 7231871349203642138632) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974911) (lf 1098997070428012626) (lf 974911) (lf 974911))) (node (node (lf 85771907383428) (lf 864776894657396764) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115557073053) (lf 115461539381284) (lf 106115557073053) (lf 106115557073053)) (node (lf 1941733) (lf 7305739396888977145876) (lf 1941733) (lf 1941733)) (lf 3162411)) (node (node (lf 1564823) (lf 1080977167783411752) (lf 1564823) (lf 1564823)) (node (lf 99740291233317385788735498) (lf 1004410481391730744) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194287) (lf 936856480001851428) (lf 16175194287) (lf 16175194287)) (lf 3277173)) (node (node (lf 8633913991695816810658) (lf 138551351017536) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8929206032956583854226) (lf 118760813355082) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130743) (lf 9002893914660080746552) (lf 16712130743) (lf 16712130743)) (lf 14228676692))) (node (node (node (lf 1122436) (lf 105559559241744) (lf 1122436) (lf 1122436)) (node (lf 9076653869361651925142) (lf 1004393986301149204) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12839492372788973043740) (lf 7748461248061741924360) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 1827007)) (node (node (lf 18143619751945) (lf 117658213859356) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564859) (lf 882796792805621798) (lf 1564859) (lf 1564859)) (node (lf 16712081639) (lf 972885281584218132) (lf 16712081639) (lf 16712081639)) (lf 3178821)) (node (node (lf 303139) (lf 8855220876281263800364) (lf 303139) (lf 303139)) (node (lf 1810641) (lf 1004417078730031164) (lf 1810641) (lf 1810641)) (node (lf 8255348851) (lf 1098992666072973348) (lf 8255348851) (lf 8255348851)) (lf 13086556176)) (node (node (lf 15906218155) (lf 138554572243056) (lf 15906218155) (lf 15906218155)) (node (lf 119311307530389) (lf 1004423677142073424) (lf 119311307530389) (lf 119311307530389)) (node (lf 17249018101) (lf 972886383780216892) (lf 17249018101) (lf 17249018101)) (lf 963883583041880142)))) (node (node (node (node (lf 1597573) (lf 2684551184) (lf 1597573) (lf 1597573)) (node (lf 4362461229) (lf 9298140914424935563348) (lf 4362461229) (lf 4362461229)) (node (lf 9003002018649834291348) (lf 129757339123820) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9298289549712696230074) (lf 990910678431400004) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13892706443) (lf 95660598951960) (lf 13892706443) (lf 13892706443)) (node (lf 33539064487979) (lf 122610043224084) (lf 33539064487979) (lf 33539064487979)) (node (lf 843877) (lf 972888579313844232) (lf 843877) (lf 843877)) (lf 3285391)) (node (node (lf 85837127663781805736280084) (lf 1080958476085461032) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1728707) (lf 936842187357421610) (lf 1728707) (lf 1728707)) (node (lf 15772246187) (lf 936839987327189028) (lf 15772246187) (lf 15772246187)) (lf 3424599)) (node (node (lf 819750800901554310) (lf 100067235512366) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6510223439) (lf 1004418178778546244) (lf 6510223439) (lf 6510223439)) (node (lf 68727597867093) (lf 7305757423382114566186) (lf 68727597867093) (lf 68727597867093)) (lf 131954482479128))) (node (node (node (lf 10000343173) (lf 116553870016528) (lf 10000343173) (lf 10000343173)) (node (lf 7583834153) (lf 74773166325768) (lf 7583834153) (lf 7583834153)) (node (lf 9076798001593970114710) (lf 747672307484622856) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224653501) (lf 990910678834053194) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14161207443) (lf 16643981336) (lf 14161207443) (lf 14161207443)) (node (lf 68723839311931) (lf 122607894986788) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990891) (lf 945837291111481364) (lf 1990891) (lf 1990891)) (lf 3490079)) (node (node (lf 188431) (lf 16912449576) (lf 188431) (lf 188431)) (node (lf 1035945575395639430) (lf 891810589130145842) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980517101) (lf 936849882931986468) (lf 16980517101) (lf 16980517101)) (lf 3260771)) (node (node (lf 1400875) (lf 136351656640566) (lf 1400875) (lf 1400875)) (node (lf 102158438002440724053245970) (lf 1004418178912763974) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1117027414004498644) (lf 9002902918560800620594) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 13087014952))) (node (node (node (lf 13356032135) (lf 12482723856) (lf 13356032135) (lf 13356032135)) (node (lf 1499191) (lf 118756383383560) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 8117315064743311228936) (lf 1810525) (lf 1810525)) (lf 2105583)) (node (node (lf 954848892909928580) (lf 85768349745180) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 864795044787617948) (lf 14967046180) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16443547845) (lf 972878684514353172) (lf 16443547845) (lf 16443547845)) (lf 3162419)) (node (node (lf 8191210140627507527822) (lf 981902372551442472) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15772377291) (lf 1004417078461595704) (lf 15772377291) (lf 15772377291)) (node (lf 16040911023) (lf 1062957271447273508) (lf 16040911023) (lf 16040911023)) (lf 3424633)) (node (node (lf 1417261) (lf 136353267253326) (lf 1417261) (lf 1417261)) (node (lf 64327672045651) (lf 1004423676739420234) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781943) (lf 972888582535069752) (lf 16577781943) (lf 16577781943)) (lf 1597536))) (node (node (node (lf 1171595) (lf 113256140750864) (lf 1171595) (lf 1171595)) (node (lf 35737953558569) (lf 1004403881905946644) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353237) (lf 9002839845076273135624) (lf 16980353237) (lf 16980353237)) (lf 8658067521)) (node (node (lf 10330428900450345598984) (lf 138548935098396) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4362575929) (lf 1004417077253636134) (lf 4362575929) (lf 4362575929)) (node (lf 16108011748) (lf 9002902902068126203924) (lf 16108011748) (lf 16108011748)) (lf 3342661)) (node (node (lf 1368227) (lf 105564659515436) (lf 1368227) (lf 1368227)) (node (lf 1941725) (lf 118759873044540) (lf 1941725) (lf 1941725)) (node (lf 8255332403) (lf 129756868476964) (lf 8255332403) (lf 8255332403)) (lf 1335312)) (node (node (lf 3154468903) (lf 927847082797678656) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 1099000918584492112) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018073) (lf 8117504244514963456060) (lf 17249018073) (lf 17249018073)) (lf 1080977173353726030)))) (node (node (node (node (lf 1597575) (lf 105557411430416) (lf 1597575) (lf 1597575)) (node (lf 3154452497) (lf 9298140915524447191126) (lf 3154452497) (lf 3154452497)) (node (lf 119311441748167) (lf 1062970465587028060) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329366109) (lf 9003074065242245660740) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 927837190347636870) (lf 6442778648) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 94905178124558541550600218) (lf 1062930883168428052) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942183) (lf 9002947931467330224136) (lf 942183) (lf 942183)) (lf 3277077)) (node (node (lf 121506572230805) (lf 95663954444328) (lf 121506572230805) (lf 121506572230805)) (node (lf 14295801989) (lf 118758665084970) (lf 14295801989) (lf 14295801989)) (node (lf 13429788193594314408036) (lf 828755793682972708) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3277149)) (node (node (lf 8486322024707295297670) (lf 11677728814) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62127843434513) (lf 990899682979577924) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936101522781798484) (lf 7674728333653995716650) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 981891931620196380))) (node (node (node (lf 13221666949) (lf 138546786926608) (lf 13221666949) (lf 13221666949)) (node (lf 11216124825265393434640) (lf 1004400582565707784) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 16644776150) (lf 882780298319003656) (lf 16644776150) (lf 16644776150)) (node (lf 9445872513900345131228) (lf 9002956978249003581520) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7748434236364146507923) (lf 1135020364117164056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723839311901) (lf 122608700391460) (lf 68723839311901) (lf 68723839311901)) (node (lf 8929278100447367282850) (lf 1098959680723779604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227941)) (node (node (lf 1319055) (lf 954868679756480552) (lf 1319055) (lf 1319055)) (node (lf 5436399625) (lf 118760075051058) (lf 5436399625) (lf 5436399625)) (node (lf 16980484269) (lf 891816085010481188) (lf 16980484269) (lf 16980484269)) (lf 3244397)) (node (node (lf 90068884478223274941366282) (lf 136351925076026) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 118211795902611) (lf 1004423676470984774) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147495) (lf 9003001997752602951730) (lf 8121147495) (lf 8121147495)) (lf 11678277678))) (node (node (node (lf 1677860873) (lf 14630469648) (lf 1677860873) (lf 1677860873)) (node (lf 101717107957927) (lf 1062924286098661384) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605909) (lf 972870987127537672) (lf 68725718605909) (lf 68725718605909)) (lf 2056431)) (node (node (lf 5838921751) (lf 8043555121041219354652) (lf 5838921751) (lf 5838921751)) (node (lf 1135011022429847708) (lf 129755190755364) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 2023655) (lf 7231970434992514236436) (lf 2023655) (lf 2023655)) (lf 3359035)) (node (node (lf 6509830173) (lf 1135026961187029032) (lf 6509830173) (lf 6509830173)) (node (lf 14832771275) (lf 1062954527768805432) (lf 14832771275) (lf 14832771275)) (node (lf 16175194349) (lf 1062958370958917668) (lf 16175194349) (lf 16175194349)) (lf 3391869)) (node (node (lf 33538124898341) (lf 14362083414) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327135158293) (lf 1098989367538212938) (lf 64327135158293) (lf 64327135158293)) (node (lf 1693423836756623476) (lf 990910677626093624) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 927848737836482614))) (node (node (node (lf 11476787339) (lf 1135023662652096528) (lf 11476787339) (lf 11476787339)) (node (lf 66524279136297) (lf 1004410478975811604) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826911) (lf 7674692286165279014920) (lf 1826911) (lf 1826911)) (lf 8657969217)) (node (node (lf 6107389979) (lf 8043708243428550230044) (lf 6107389979) (lf 6107389979)) (node (lf 869299194305118368) (lf 122610043371558) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1925227) (lf 8707800032884510294036) (lf 1925227) (lf 1925227)) (lf 3457353)) (node (node (lf 10773348923201055662114) (lf 119858310889516) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 114912858300615) (lf 1062952873400983612) (lf 114912858300615) (lf 114912858300615)) (node (lf 16443662547) (lf 972878685722312742) (lf 16443662547) (lf 16443662547)) (lf 113262784528400)) (node (node (lf 25841409253391) (lf 1135012667535917120) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510599237781) (lf 990907379560972370) (lf 121510599237781) (lf 121510599237781)) (node (lf 8389615707) (lf 1062968271932588092) (lf 8389615707) (lf 8389615707)) (lf 116561319559252))))) (node (node (node (node (node (lf 286725) (lf 119857706958938) (lf 286725) (lf 286725)) (node (lf 131403384938639) (lf 9298122896727891165262) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330671253) (lf 1098993770618060882) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980599003) (lf 972888583340376132) (lf 16980599003) (lf 16980599003))) (node (node (lf 1417349) (lf 138546787385360) (lf 1417349) (lf 1417349)) (node (lf 66524279021593) (lf 1004413777510744084) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827035) (lf 9002857859474782650376) (lf 1827035) (lf 1827035)) (lf 17249018097)) (node (node (lf 14698373275) (lf 981870487116922908) (lf 14698373275) (lf 14698373275)) (node (lf 565315) (lf 860285396771553322) (lf 565315) (lf 565315)) (node (lf 16846266603) (lf 990910675210174484) (lf 16846266603) (lf 16846266603)) (lf 3162451)) (node (node (lf 30239724216359) (lf 8855301941074556616748) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405532684431) (lf 909834883244310596) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315699) (lf 972885282792177702) (lf 16846315699) (lf 16846315699)) (lf 1597464))) (node (node (node (lf 1409359877) (lf 85768349646864) (lf 1409359877) (lf 1409359877)) (node (lf 4362444841) (lf 1135026961187078234) (lf 4362444841) (lf 4362444841)) (node (lf 135804116164807) (lf 1099008066416705644) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672121417788) (lf 972892981521170502) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5570207763) (lf 94564442800152) (lf 5570207763) (lf 5570207763)) (node (lf 138001260109995) (lf 91265840758820) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 1098997065461956616) (lf 1990885) (lf 1990885)) (lf 3375389)) (node (node (lf 12684861589) (lf 13825065000) (lf 12684861589) (lf 12684861589)) (node (lf 5839052807) (lf 1098983323848310826) (lf 5839052807) (lf 5839052807)) (node (lf 13429788193594314358828) (lf 945849385739436068) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3440993)) (node (node (lf 2751782921) (lf 864786792409727022) (lf 2751782921) (lf 2751782921)) (node (lf 12396716473473078771728) (lf 1062972120760156228) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 139104933028069) (lf 8117504234619358806058) (lf 139104933028069) (lf 139104933028069)) (lf 1335336))) (node (node (node (lf 10134560903) (lf 1116987273641295888) (lf 10134560903) (lf 10134560903)) (node (lf 102816619585683) (lf 891787499385962504) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733439179) (lf 1062924286098178056) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872510601273245884) (lf 9003002014245277368400) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10182981046450943836164) (lf 136347495694360) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 139101174472891) (lf 122609103093796) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852564549) (lf 8707628896098669903892) (lf 7852564549) (lf 7852564549)) (lf 3211559)) (node (node (lf 1564827) (lf 954876376337989672) (lf 1564827) (lf 1564827)) (node (lf 12175328519692063694914) (lf 1098983324385181746) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194347) (lf 990895278289027108) (lf 16175194347) (lf 16175194347)) (lf 3482023)) (node (node (lf 102815948431499) (lf 12885688384) (lf 102815948431499) (lf 102815948431499)) (node (lf 8929206034056162730178) (lf 936859779543466058) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130803) (lf 7674728341350577111096) (lf 16712130803) (lf 16712130803)) (lf 13087752250))) (node (node (node (lf 9195012228) (lf 102261024309264) (lf 9195012228) (lf 9195012228)) (node (lf 135801968418983) (lf 81370236092436) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057693) (lf 7305739390291907379208) (lf 68725987057693) (lf 68725987057693)) (lf 2023615)) (node (node (lf 14429905047) (lf 102265050841116) (lf 14429905047) (lf 14429905047)) (node (lf 516151) (lf 134155384815652) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 8117414150532183326740) (lf 16577781959) (lf 16577781959)) (lf 3440961)) (node (node (lf 6510092321) (lf 6862972516317008347180) (lf 6510092321) (lf 6510092321)) (node (lf 14832771269) (lf 882808887433527356) (lf 14832771269) (lf 14832771269)) (node (lf 1153054011731837136) (lf 118761215098916) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3506559)) (node (node (lf 7315365933) (lf 16643981408) (lf 7315365933) (lf 7315365933)) (node (lf 121510599237843) (lf 118761215221840) (lf 121510599237843) (lf 121510599237843)) (node (lf 16712130805) (lf 972885284268572732) (lf 16712130805) (lf 16712130805)) (lf 107214866743354)))) (node (node (node (node (lf 1138821) (lf 131954482479200) (lf 1138821) (lf 1138821)) (node (lf 1071961176664227982) (lf 1135020364117311566) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9003002018649834406036) (lf 120960775348316) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846250203) (lf 972892981386952772) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301739535) (lf 85768349646872) (lf 5301739535) (lf 5301739535)) (node (lf 16644513974) (lf 1004418175557320724) (lf 16644513974) (lf 16644513974)) (node (lf 12987084341976450695200) (lf 9002893888271801679880) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3187075)) (node (node (lf 33537319477269) (lf 783720896249823272) (lf 33537319477269) (lf 33537319477269)) (node (lf 1614019) (lf 882798991828877354) (lf 1614019) (lf 1614019)) (node (lf 16040943787) (lf 9003074038853966594068) (lf 16040943787) (lf 16040943787)) (lf 3293523)) (node (node (lf 88859811120682653817520134) (lf 981879283209945132) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092566125265038) (lf 1004417079266902084) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727597867123) (lf 972878685990748202) (lf 68727597867123) (lf 68727597867123)) (lf 117660831105048))) (node (node (node (lf 4630683653) (lf 100059182333968) (lf 4630683653) (lf 4630683653)) (node (lf 7583834157) (lf 666607518017028104) (lf 7583834157) (lf 7583834157)) (node (lf 8191327264458147414166) (lf 972858892499451912) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304224719085) (lf 972891882277961802) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12013707411) (lf 12885426200) (lf 12013707411) (lf 12013707411)) (node (lf 1548349) (lf 105015306240036) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 846758097832935444) (lf 1990887) (lf 1990887)) (lf 3359007)) (node (node (lf 8117414157133615939732) (lf 786472) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1035945575865442498) (lf 882810542271004722) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16980484331) (lf 1098976173398310948) (lf 16980484331) (lf 16980484331)) (lf 3539297)) (node (node (lf 31338833158153) (lf 102266795671606) (lf 31338833158153) (lf 31338833158153)) (node (lf 50033618231379) (lf 909835982755938374) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298276040563618513108) (lf 9002839868166017318962) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 113262784528424))) (node (node (node (lf 13355835527) (lf 954858784151683088) (lf 13355835527) (lf 13355835527)) (node (lf 1089971177395601554) (lf 1004417075240370184) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956933029675162) (lf 7305658325498614562824) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138689183988937637950) (lf 9003002015344788996178) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 954848892909928580) (lf 954848888546983964) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 139101174472877) (lf 122609640030244) (lf 139101174472877) (lf 139101174472877)) (node (lf 2007269) (lf 7453313349478921994260) (lf 2007269) (lf 2007269)) (lf 3244331)) (node (node (lf 1826967) (lf 963886874261880872) (lf 1826967) (lf 1826967)) (node (lf 14698537163) (lf 1004411580903374904) (lf 14698537163) (lf 14698537163)) (node (lf 16040943823) (lf 945863679390810148) (lf 16040943823) (lf 16040943823)) (lf 3309941)) (node (node (lf 8633859947400709554314) (lf 117661569302606) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8929206034056095482002) (lf 118760812568650) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 7674737348549831868472) (lf 16577880279) (lf 16577880279)) (lf 14362894422))) (node (node (node (lf 1138699) (lf 1080969471201902608) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651826838) (lf 860280997248581652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853205) (lf 972878683709046792) (lf 14832853205) (lf 14832853205)) (lf 9445859000902036996286)) (node (node (lf 31338296188949) (lf 119857237147676) (lf 31338296188949) (lf 31338296188949)) (node (lf 1564855) (lf 1004410480183771174) (lf 1564855) (lf 1564855)) (node (lf 16712081637) (lf 8117450179329202356244) (lf 16712081637) (lf 16712081637)) (lf 3227973)) (node (node (lf 319523) (lf 9297942734051098345516) (lf 319523) (lf 319523)) (node (lf 1941713) (lf 945860937725395004) (lf 1941713) (lf 1941713)) (node (lf 7852679251) (lf 990907372917112868) (lf 7852679251) (lf 7852679251)) (lf 94568939094032)) (node (node (lf 15906349229) (lf 138555109113976) (lf 15906349229) (lf 15906349229)) (node (lf 134705007206611) (lf 1062963868517261392) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712114393) (lf 8707755018878469062716) (lf 16712114393) (lf 16712114393)) (lf 981897981551394894)))) (node (node (node (node (lf 1138823) (lf 94560952975376) (lf 1138823) (lf 1138823)) (node (lf 3154485265) (lf 1080980466318442580) (lf 3154485265) (lf 3154485265)) (node (lf 1761367) (lf 134154915668084) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 1062968272469459012) (lf 2072701) (lf 2072701))) (node (node (lf 11745222791) (lf 327704) (lf 11745222791) (lf 11745222791)) (node (lf 32439015923739) (lf 990896931314827284) (lf 32439015923739) (lf 32439015923739)) (node (lf 876645) (lf 972891877848776712) (lf 876645) (lf 876645)) (lf 3318163)) (node (node (lf 10478164998020239958042) (lf 11677319208) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1613893) (lf 945860936517435434) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234301610) (lf 118758396182564) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391835)) (node (node (lf 1035927981531652258) (lf 102266258800686) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7583965263) (lf 118760410701892) (lf 7583965263) (lf 7583965263)) (node (lf 112434676557187077582389332) (lf 7674692304856976687146) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 138551552344088))) (node (node (node (lf 13221568645) (lf 6442778640) (lf 13221568645) (lf 13221568645)) (node (lf 7583637521) (lf 122604673597448) (lf 7583637521) (lf 7583637521)) (node (lf 136903762043093) (lf 765686706262540296) (lf 136903762043093) (lf 136903762043093)) (node (lf 139104664527069) (lf 1098997069891141706) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12013756563) (lf 16912449560) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860077) (lf 105015977410596) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925315) (lf 118757188206612) (lf 1925315) (lf 1925315)) (lf 3522847)) (node (node (lf 86441664369572614215221262) (lf 864791188308672552) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489704943750) (lf 1004411580500721714) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091565) (lf 118759604289572) (lf 139104396091565) (lf 139104396091565)) (lf 3309923)) (node (node (lf 32438747504683) (lf 138550679928886) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438020455122562727954) (lf 118760544133190) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135041812513980628) (lf 9002920932959310135346) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 131952334995496))) (node (node (node (lf 7305658333200028598407) (lf 12885426192) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339772796967) (lf 122610043125768) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555817045) (lf 6789167505832317108232) (lf 53332555817045) (lf 53332555817045)) (lf 2105567)) (node (node (lf 116558702747780) (lf 1134992876326158364) (lf 116558702747780) (lf 116558702747780)) (node (lf 1135012671898730668) (lf 120959097602084) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1892455) (lf 8117396136133673811988) (lf 1892455) (lf 1892455)) (lf 3195187)) (node (node (lf 1318945) (lf 117654187327528) (lf 1318945) (lf 1318945)) (node (lf 129207314800843) (lf 1004418177973239864) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040714415) (lf 1098986069003108388) (lf 16040714415) (lf 16040714415)) (lf 3449251)) (node (node (lf 3020251173) (lf 119860995244116) (lf 3020251173) (lf 3020251173)) (node (lf 51132995624981) (lf 1062960569982378058) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577650871) (lf 972891881070002232) (lf 16577650871) (lf 16577650871)) (lf 16107462768))) (node (node (node (lf 1269899) (lf 1080977167783411728) (lf 1269899) (lf 1269899)) (node (lf 35737953558553) (lf 860290892853379092) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832803997) (lf 7231970428395444469768) (lf 14832803997) (lf 14832803997)) (lf 8658034785)) (node (node (lf 10330428900450345582600) (lf 8043645193033766928412) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 96718788228421268288241696) (lf 945847187588923430) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16644882660) (lf 9002920916466635718676) (lf 16644882660) (lf 16644882660)) (lf 3162439)) (node (node (lf 1400995) (lf 113261241024556) (lf 1400995) (lf 1400995)) (node (lf 1062970472298791108) (lf 990896933999181884) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 7718199347) (lf 1062970465587003428) (lf 7718199347) (lf 7718199347)) (lf 548880)) (node (node (lf 7449468971) (lf 981890278326222912) (lf 7449468971) (lf 7449468971)) (node (lf 134704470319253) (lf 118761350226002) (lf 134704470319253) (lf 134704470319253)) (node (lf 17249018041) (lf 8707800054874742849596) (lf 17249018041) (lf 17249018041)) (lf 963886881576763476)))) (node (node (node (node (lf 1204363) (lf 6442647568) (lf 1204363) (lf 1204363)) (node (lf 7583686697) (lf 1080981565830070358) (lf 7583686697) (lf 7583686697)) (node (lf 135804250415315) (lf 1062972122370768988) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329366077) (lf 972888583474593862) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5435957257) (lf 131948911853592) (lf 5435957257) (lf 5435957257)) (node (lf 103916399648939) (lf 1062972117538930708) (lf 103916399648939) (lf 103916399648939)) (node (lf 942187) (lf 972892977360420872) (lf 942187) (lf 942187)) (lf 3293461)) (node (node (lf 12684861595) (lf 1116988373152940072) (lf 12684861595) (lf 12684861595)) (node (lf 1026937276495052932) (lf 990896932791222314) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 110016824881924623630630956) (lf 846770192460890148) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3293533)) (node (node (lf 2751782949) (lf 131953073193006) (lf 2751782949) (lf 2751782949)) (node (lf 7584096337) (lf 990899676537126980) (lf 7584096337) (lf 7584096337)) (node (lf 13724936103172250566740) (lf 972885283060613162) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 107212853477404))) (node (node (node (lf 1105927) (lf 783720896249823248) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 860288693024784392) (lf 1466419) (lf 1466419)) (node (lf 16644776148) (lf 891787497707962376) (lf 16644776148) (lf 16644776148)) (node (lf 9445872513900345131196) (lf 990910679236706384) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1220629) (lf 1135024762163740696) (lf 1220629) (lf 1220629)) (node (lf 11658900736126696767532) (lf 108864469516324) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1876069) (lf 6789149498030877360148) (lf 1876069) (lf 1876069)) (lf 3260709)) (node (node (lf 1564833) (lf 105559559241768) (lf 1564833) (lf 1564833)) (node (lf 5436383241) (lf 118759201955890) (lf 5436383241) (lf 5436383241)) (node (lf 9298240007368016167084) (lf 909830483788398628) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3260781)) (node (node (lf 90068884532266470469812234) (lf 138550948364346) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 133605361361107) (lf 1062958370959122502) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147479) (lf 9003074055346641010738) (lf 8121147479) (lf 8121147479)) (lf 13087653934))) (node (node (node (lf 2751602697) (lf 786448) (lf 2751602697) (lf 2751602697)) (node (lf 135802102669491) (lf 1062972116733624328) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398294557) (lf 8707628889501600137224) (lf 51133398294557) (lf 51133398294557)) (lf 2056415)) (node (node (lf 12282159251) (lf 774704904257503260) (lf 12282159251) (lf 12282159251)) (node (lf 1135012671898615964) (lf 129749620613156) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1892551) (lf 7305757411287486660628) (lf 1892551) (lf 1892551)) (lf 3506491)) (node (node (lf 2214797329) (lf 131948912312360) (lf 2214797329) (lf 2214797329)) (node (lf 1712331) (lf 1062972119954849848) (lf 1712331) (lf 1712331)) (node (lf 16175194321) (lf 936859778536783908) (lf 16175194321) (lf 16175194321)) (lf 3416479)) (node (node (lf 59926403964965) (lf 14630518874) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327672045637) (lf 1099000918181838922) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710259515448) (lf 1062968271664152632) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 954870335600754742))) (node (node (node (lf 13624500363) (lf 117654187327504) (lf 13624500363) (lf 13624500363)) (node (lf 66524279136281) (lf 891817739512496148) (lf 66524279136281) (lf 66524279136281)) (node (lf 794719) (lf 7748479262460251439112) (lf 794719) (lf 794719)) (lf 8657838145)) (node (node (lf 10537361555) (lf 927827291588378652) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231151800) (lf 1004423674323501094) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315742795) (lf 9002947938064399990804) (lf 7315742795) (lf 7315742795)) (lf 3162443)) (node (node (lf 88255274378863047984037892) (lf 11543511084) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 131405666967751) (lf 1098983325056270396) (lf 131405666967751) (lf 131405666967751)) (node (lf 16443662515) (lf 7231970444888118886438) (lf 16443662515) (lf 16443662515)) (lf 117660831105040)) (node (node (lf 61026049810471) (lf 8043735292514105196622) (lf 61026049810471) (lf 61026049810471)) (node (lf 134704738771141) (lf 990907373118521426) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389615675) (lf 8707854098070271393852) (lf 8389615675) (lf 8389615675)) (lf 1080980471888609364))))) (node (node (node (node (node (lf 155659) (lf 119859854442586) (lf 155659) (lf 155659)) (node (lf 855780147877691534) (lf 981897974907617358) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470204565) (lf 1098993765584724050) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980598971) (lf 972891881875308612) (lf 16980598971) (lf 16980598971))) (node (node (lf 1417373) (lf 10469212184) (lf 1417373) (lf 1417373)) (node (lf 136902151184567) (lf 936830092729516052) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827031) (lf 7674728314962298044424) (lf 1827031) (lf 1827031)) (lf 17249018049)) (node (node (lf 8043618171440365453450) (lf 9298140883638609985564) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 581699) (lf 860288695306485802) (lf 581699) (lf 581699)) (node (lf 15906726091) (lf 1062968269248233492) (lf 15906726091) (lf 15906726091)) (lf 3195219)) (node (node (lf 56628540203047) (lf 8043708252224643252268) (lf 56628540203047) (lf 56628540203047)) (node (lf 8781650092566125297862) (lf 1004413780731969604) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16309182643) (lf 972891879862042662) (lf 16309182643) (lf 16309182643)) (lf 107214866432024))) (node (node (node (lf 2483101701) (lf 94560953106448) (lf 2483101701) (lf 2483101701)) (node (lf 3020234769) (lf 1135039055815114848) (lf 3020234769) (lf 3020234769)) (node (lf 118211661586583) (lf 6789068426640514777096) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067245805) (lf 990910678565617734) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5570453523) (lf 1116987273641295896) (lf 5570453523) (lf 5570453523)) (node (lf 9224227824150620029082) (lf 122606686879780) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876163) (lf 9003001974662858768392) (lf 1876163) (lf 1876163)) (lf 3391773)) (node (node (lf 14832345237) (lf 14227767336) (lf 14832345237) (lf 14832345237)) (node (lf 98531217821735768159698950) (lf 1099000916034355242) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104396091627) (lf 118758664650788) (lf 139104396091627) (lf 139104396091627)) (lf 3473761)) (node (node (lf 31338833174537) (lf 9150449847353957941294) (lf 31338833174537) (lf 31338833174537)) (node (lf 16174948559) (lf 1098986074036666436) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028053) (lf 8707800044979138199594) (lf 139104933028053) (lf 139104933028053)) (lf 1597480))) (node (node (node (lf 11208302727) (lf 11677319184) (lf 11208302727) (lf 11208302727)) (node (lf 133603213598867) (lf 1004411577682149384) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733439131) (lf 6789149491433807593480) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056887) (lf 9003074071839315427408) (lf 1056887) (lf 1056887))) (node (node (lf 117108525670547) (lf 138546787385368) (lf 117108525670547) (lf 117108525670547)) (node (lf 139100906021037) (lf 114355585286180) (lf 139100906021037) (lf 139100906021037)) (node (lf 7852564517) (lf 9002812830075578630164) (lf 7852564517) (lf 7852564517)) (lf 3309863)) (node (node (lf 1826971) (lf 981897974504865832) (lf 1826971) (lf 1826971)) (node (lf 12175256455500754599946) (lf 1099000916571226162) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194343) (lf 1062952873400696868) (lf 16175194343) (lf 16175194343)) (lf 3178869)) (node (node (lf 129205167055019) (lf 131954281152576) (lf 129205167055019) (lf 129205167055019)) (node (lf 8043744303020015894674) (lf 1004417079669555274) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130791) (lf 7748515317645549535288) (lf 16712130791) (lf 16712130791)) (lf 13087801408))) (node (node (node (lf 9195012228) (lf 927847081589604368) (lf 9195012228) (lf 9195012228)) (node (lf 7010591510958326464662) (lf 122605478903828) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718556701) (lf 7453313342881852227592) (lf 68725718556701) (lf 68725718556701)) (lf 1958111)) (node (node (lf 13745439023113) (lf 105563585773596) (lf 13745439023113) (lf 13745439023113)) (node (lf 516143) (lf 1004400584578973734) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 8707709960891962720276) (lf 16577781927) (lf 16577781927)) (lf 3506497)) (node (node (lf 12953329821) (lf 7084333445201925619756) (lf 12953329821) (lf 12953329821)) (node (lf 15906513093) (lf 1004410481660166204) (lf 15906513093) (lf 15906513093)) (node (lf 1990771) (lf 990906273405468708) (lf 1990771) (lf 1990771)) (lf 13086425104)) (node (node (lf 59927477723173) (lf 16912449632) (lf 59927477723173) (lf 59927477723173)) (node (lf 119311307530437) (lf 122610043715664) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130777) (lf 8707746011679214305340) (lf 16712130777) (lf 16712130777)) (lf 1080971125435793466)))) (node (node (node (node (lf 1204357) (lf 138549404860512) (lf 1204357) (lf 1204357)) (node (lf 8781505959233624260750) (lf 963886874932985940) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9002984002601856041108) (lf 129756869156972) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846250171) (lf 8117513256112264724548) (lf 16846250171) (lf 16846250171))) (node (node (lf 5301985295) (lf 1134992876326060056) (lf 5301985295) (lf 5301985295)) (node (lf 16644571321) (lf 118760074805268) (lf 16644571321) (lf 16644571321)) (node (lf 106390194929471084095471648) (lf 972886380290555912) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3219847)) (node (node (lf 51131384569877) (lf 11543085096) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630403) (lf 1004410480452206634) (lf 1630403) (lf 1630403)) (node (lf 16846250187) (lf 765703198936973348) (lf 16846250187) (lf 16846250187)) (lf 3342675)) (node (node (lf 100617059360903) (lf 9298140892434703007788) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092016033906830) (lf 945863686705791044) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329415253) (lf 8707691958588081111082) (lf 68727329415253) (lf 68727329415253)) (lf 119859854393368))) (node (node (node (lf 4630814725) (lf 105557411561488) (lf 4630814725) (lf 4630814725)) (node (lf 7583670289) (lf 1004384089891045384) (lf 7583670289) (lf 7583670289)) (node (lf 9076798002144061571222) (lf 8117233999950018412552) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224719069) (lf 8707800062571324244042) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14161191059) (lf 14227767320) (lf 14161191059) (lf 14161191059)) (node (lf 35738222026797) (lf 122607492284452) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892547) (lf 882786895388770324) (lf 1892547) (lf 1892547)) (lf 3408159)) (node (node (lf 778273) (lf 16107044904) (lf 778273) (lf 778273)) (node (lf 963883583311200390) (lf 882803389875388466) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175177957) (lf 882806686598234148) (lf 16175177957) (lf 16175177957)) (lf 3162467)) (node (node (lf 3825541129) (lf 105565330604086) (lf 3825541129) (lf 3825541129)) (node (lf 102158438020456222141603906) (lf 936857580520210502) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135043461982863588) (lf 9002857882564526833714) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 117660831105064))) (node (node (node (lf 11208417415) (lf 95663954444304) (lf 11208417415) (lf 11208417415)) (node (lf 1089973376418857106) (lf 945830694914506760) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956933029609626) (lf 7674593206973476683784) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 1098999269853921372) (lf 2105595) (lf 2105595))) (node (node (lf 116558702747794) (lf 963856087935942684) (lf 116558702747794) (lf 116558702747794)) (node (lf 139101174472861) (lf 14497079332) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876165) (lf 7674674278363839266836) (lf 1876165) (lf 1876165)) (lf 3211569)) (node (node (lf 1564815) (lf 116554675683368) (lf 1564815) (lf 1564815)) (node (lf 15772278987) (lf 909832140437930040) (lf 15772278987) (lf 15772278987)) (node (lf 16040943791) (lf 118760409694244) (lf 16040943791) (lf 16040943791)) (lf 3342709)) (node (node (lf 8633913990596238000266) (lf 119860592590926) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1744981) (lf 122610043666506) (lf 1744981) (lf 1744981)) (node (lf 16577880247) (lf 972886383511781432) (lf 16577880247) (lf 16577880247)) (lf 14631329882))) (node (node (node (lf 2885902347) (lf 1116998268757737488) (lf 2885902347) (lf 2885902347)) (node (lf 9076653868811560468630) (lf 860285395295158292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353243) (lf 8117396129536604045320) (lf 16980353243) (lf 16980353243)) (lf 8658067577)) (node (node (lf 31337759285257) (lf 10469769244) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564847) (lf 1004411579695415334) (lf 1564847) (lf 1564847)) (node (lf 136355549855972) (lf 9002893894868871446548) (lf 136355549855972) (lf 136355549855972)) (lf 3260741)) (node (node (lf 352291) (lf 100067101294636) (lf 352291) (lf 352291)) (node (lf 1810629) (lf 1004418178241675324) (lf 1810629) (lf 1810629)) (node (lf 7852679219) (lf 1062964968028782628) (lf 7852679219) (lf 7852679219)) (lf 107214061027344)) (node (node (lf 129754989961386) (lf 8043735281518988918842) (lf 129754989961386) (lf 129754989961386)) (node (lf 121510330785941) (lf 1062972121565462608) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114361) (lf 7674755365147364638780) (lf 16712114361) (lf 16712114361)) (lf 113260637192270)))) (node (node (node (node (lf 1204359) (lf 196624) (lf 1204359) (lf 1204359)) (node (lf 7583686701) (lf 1135023662652194900) (lf 7583686701) (lf 7583686701)) (node (lf 12618104422856248672278) (lf 134154915053663) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926889558125) (lf 1098997069488488516) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 13892706439) (lf 100059182333976) (lf 13892706439) (lf 13892706439)) (node (lf 67623924949035) (lf 990873288258060308) (lf 67623924949035) (lf 67623924949035)) (node (lf 942181) (lf 8117504215927661133832) (lf 942181) (lf 942181)) (lf 3457297)) (node (node (lf 10478164998020239958036) (lf 864786790262095912) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 11953940565910645915652) (lf 1004418177033715754) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941613) (lf 990883183660941348) (lf 1941613) (lf 1941613)) (lf 3178845)) (node (node (lf 1035923583015338118) (lf 105564793733166) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465169) (lf 118760409915460) (lf 5436465169) (lf 5436465169)) (node (lf 13724936103172250681444) (lf 8117414162626811232298) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 107212853018652))) (node (node (node (lf 1220741) (lf 131948911853584) (lf 1220741) (lf 1220741)) (node (lf 7583834129) (lf 747672311309844488) (lf 7583834129) (lf 7583834129)) (node (lf 136354006221012) (lf 828737101985251336) (lf 136354006221012) (lf 136354006221012)) (node (lf 139104664527037) (lf 972892982192259152) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14161240211) (lf 864791188308672536) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860061) (lf 107764957872164) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990851) (lf 990873288056274964) (lf 1990851) (lf 1990851)) (lf 3178789)) (node (node (lf 1319067) (lf 954863182198259752) (lf 1319067) (lf 1319067)) (node (lf 5436399685) (lf 945860937054306354) (lf 5436399685) (lf 5436399685)) (node (lf 16175177901) (lf 1062950674377408548) (lf 16175177901) (lf 16175177901)) (lf 3342691)) (node (node (lf 58827831894059) (lf 105565599039546) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438020456222074355730) (lf 122610043633734) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135043461982748884) (lf 9002947954557074407474) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 131954482479144))) (node (node (node (lf 1122313) (lf 13825064976) (lf 1122313) (lf 1122313)) (node (lf 30239992635415) (lf 990866691188293640) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057755) (lf 6936741458422261956616) (lf 68725987057755) (lf 68725987057755)) (lf 2105535)) (node (node (lf 3691192343) (lf 6420241642551826022428) (lf 3691192343) (lf 3691192343)) (node (lf 1135012671898730652) (lf 120952655151140) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6912794663) (lf 8707691946493453205524) (lf 6912794663) (lf 6912794663)) (lf 3227955)) (node (node (lf 2214830105) (lf 1135024762163740712) (lf 2214830105) (lf 2214830105)) (node (lf 8634058124478159274122) (lf 118760075100216) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 936857579513495588) (lf 1974385) (lf 1974385)) (lf 3187075)) (node (node (lf 4094009387) (lf 14227865684) (lf 4094009387) (lf 4094009387)) (node (lf 64327135158341) (lf 1062972121162809418) (lf 64327135158341) (lf 64327135158341)) (node (lf 9150697582724241866934) (lf 972892980581646392) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 16107724912))) (node (node (node (lf 1400971) (lf 981901273039798288) (lf 1400971) (lf 1400971)) (node (lf 66524816023607) (lf 882810540257738772) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053717661) (lf 7305757404690416893960) (lf 139103053717661) (lf 139103053717661)) (lf 8658034753)) (node (node (lf 3959660571) (lf 864776896805077020) (lf 3959660571) (lf 3959660571)) (node (lf 106115557171361) (lf 1004418176765280294) (lf 106115557171361) (lf 106115557171361)) (node (lf 16644964582) (lf 972891878654083092) (lf 16644964582) (lf 16644964582)) (lf 3211591)) (node (node (lf 1466531) (lf 116559775957036) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 990895278490615868) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 9002812839971183280166) (lf 16577896691) (lf 16577896691)) (lf 1597456)) (node (node (lf 3154436111) (lf 9298140903429819285568) (lf 3154436111) (lf 3154436111)) (node (lf 121510599237829) (lf 118761349439570) (lf 121510599237829) (lf 121510599237829)) (node (lf 16711884985) (lf 9002947960054632546364) (lf 16711884985) (lf 16711884985)) (lf 981901280086278228)))) (node (node (node (node (lf 1597579) (lf 131948911722512) (lf 1597579) (lf 1597579)) (node (lf 4362461201) (lf 1135024762163822678) (lf 4362461201) (lf 4362461201)) (node (lf 119311441748119) (lf 1098999268176199772) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329235005) (lf 972891882009526342) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10035389081661512728584) (lf 783720896249823256) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 103916399648923) (lf 1098983322371915796) (lf 103916399648923) (lf 103916399648923)) (node (lf 106994141370981130044981282) (lf 8117513223126915891208) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326229)) (node (node (lf 10805813397) (lf 12214255656) (lf 10805813397) (lf 10805813397)) (node (lf 1630279) (lf 1004423674591936554) (lf 1630279) (lf 1630279)) (node (lf 13429734148749317144620) (lf 882798990016725028) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3318163)) (node (node (lf 31338833174565) (lf 136351119769646) (lf 31338833174565) (lf 31338833174565)) (node (lf 6510223377) (lf 1004423676336767044) (lf 6510223377) (lf 6510223377)) (node (lf 139104933028083) (lf 7674737340853250474026) (lf 139104933028083) (lf 139104933028083)) (lf 94568939094056))) (node (node (node (lf 4764803079) (lf 11543085072) (lf 4764803079) (lf 4764803079)) (node (lf 11289668611578869858322) (lf 1004403881100640264) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1794139) (lf 936823494652755976) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345000124) (lf 1062968273274765392) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15944596496403) (lf 119853210615832) (lf 15944596496403) (lf 15944596496403)) (node (lf 11658900734477227884572) (lf 108858027065380) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7852630117) (lf 6936723450620822208532) (lf 7852630117) (lf 7852630117)) (lf 3309861)) (node (node (lf 1826977) (lf 1080969471201902632) (lf 1826977) (lf 1826977)) (node (lf 180325276237832) (lf 990896933328093234) (lf 180325276237832) (lf 180325276237832)) (node (lf 7584211047) (lf 936852081955274788) (lf 7584211047) (lf 7584211047)) (lf 3309933)) (node (node (lf 102816082665643) (lf 116561118134336) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410819158163) (lf 1062972120894373958) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147447) (lf 972880885953560632) (lf 8121147447) (lf 8121147447)) (lf 878301994572759086))) (node (node (node (lf 2751668233) (lf 16107044880) (lf 2751668233) (lf 2751668233)) (node (lf 101717107859607) (lf 1098953083654496264) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605853) (lf 9002812823478508863496) (lf 68725718605853) (lf 68725718605853)) (lf 2056383)) (node (node (lf 14429642899) (lf 9297933718055750565916) (lf 14429642899) (lf 14429642899)) (node (lf 1564735) (lf 129757338239012) (lf 1564735) (lf 1564735)) (node (lf 1892519) (lf 7453331363877431509012) (lf 1892519) (lf 1892519)) (lf 3522875)) (node (node (lf 4362346521) (lf 136347495694376) (lf 4362346521) (lf 4362346521)) (node (lf 1663173) (lf 1098983324787834936) (lf 1663173) (lf 1663173)) (node (lf 17248952557) (lf 118760812396580) (lf 17248952557) (lf 17248952557)) (lf 3539325)) (node (node (lf 59927477723179) (lf 136354072559706) (lf 59927477723179) (lf 59927477723179)) (node (lf 51132995510293) (lf 945870277333106768) (lf 51132995510293) (lf 51132995510293)) (node (lf 1693419988264583224) (lf 1098997068683182136) (lf 1693419988264583224) (lf 1693419988264583224)) (lf 107214598307894))) (node (node (node (lf 1286283) (lf 119853210615824) (lf 1286283) (lf 1286283)) (node (lf 35737953443865) (lf 891794096455729172) (lf 35737953443865) (lf 35737953443865)) (node (lf 778331) (lf 972880882732335112) (lf 778331) (lf 778331)) (lf 17249050873)) (node (node (lf 12550643867) (lf 8043735265026314502172) (lf 12550643867) (lf 12550643867)) (node (lf 9445602264933595545760) (lf 1062940778773078054) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315742763) (lf 972892978165727252) (lf 7315742763) (lf 7315742763)) (lf 3244363)) (node (node (lf 10773348921001831055364) (lf 131952938975276) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912858267791) (lf 891820484734795844) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880275) (lf 7305757421183091310630) (lf 16577880275) (lf 16577880275)) (lf 10939531280)) (node (node (lf 96218744414351) (lf 954876377143345230) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311307415701) (lf 1062964973599031378) (lf 119311307415701) (lf 119311307415701)) (node (lf 8255135803) (lf 9003074060844199149628) (lf 8255135803) (lf 8255135803)) (lf 1135023667417153620))))))
set_option maxRecDepth 524288 in
private def p21908 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x105a20cc48108310de62418378868f0c241a3434986120d221a2c30906890ed618583b49dc711f4246448b88fa122a18ec30d06393b760b98edc996f0bac65b4ecd86263b8a75ec4cf1d793b060b18ec09d6b14047664191812a0642745c5871d693a1e1828e8a9cc305dc74340d585de035272bc4cf1cc111c62388e5684130bbc104438f89120e3a0e4c175039107360ba81cc839705d40e54449890a11221abc31106ad0e262448388870f12241c3438d89120e32134c2ed04d109b6176826c84df0bb413743c586260f12155c2eb055506660b98198832b05cc0ca419b82e6066a0e7c175039d09260bb8248849b05dc12643cd86260f321e3c313078d064e0b9819286670c3c1994433890e10ca218c487086110be243842e84cf0bb4133426b85da09aa161c2eb058509460bb8250849705dc125424f82ee093a0e8c17503a10cc61878330865b0c3c196432f861e0cba1e5c313079510ae243842a885b121c21642fd85d20bf217fc2e905fd11462428450889b1214226444b890a112a227c485089d0cd618783349db70c4c76d4ecf82ea3b3a25cc4b91dcd3b0e0b38ec29d03121c7404e8f85da3a3a292c1730a493bfe26685ae9dfb028c1208ebb01893bee07b81149df303c477bc7250d471d54351420b83260664271820a9deb02bc06946af8d5e04d2779c4ad0b5d1b263aa86c89de31664378874c9c1f1a743a642058cda08140a9433580a613a419a4d51812a02440114d4d895e006c0cb486d844e08a44364cff99fe0f6c1eb8cea99ff33fc1f18e0c87930c4c1e44cb387b6383a355c4cb09e9110e37486aa81f703ec2ff83ad088532be6598d4d195e0f546a8449188fa124218ec03506393bbe26f84f49ddb151c2a284ba9c9b1c943a9c7550ea524d67268935113209dc44b4935850609f449a4e4d850a09ec14088b69c33342c70c83d91c993bae32886590c750f262c383c89dd31a0429a863c879302e41e44ee7895e006c0cc42a785d60a9a772c04700c13b8e05783ca9dc3004c00d80609dbf005c0304edd808e066276dc485090e0f1276cc4e709c619b2120c171048135b618980af079132de30382a6996735b465983d1196d35b61ef83d91ad93a763408e9c9daf0c4c1e44ed58066019a769c30f09ba0cc2768c17309be0652154c2eb05513b3e289807d039d0836177820c85f70ba40b382fa936708242a7c5530a9e12ea459c8b31d9e26bc14189b29d9f09d413e89c8916722cc455827711593b360b7807103793b2e26083168de31c7c378469d8e3e1a72385c4c702d61c2c38287430eae1af43a3817f050a1662653c3f90b611a7e371869e993f327c65383d719153b2625584ad0c253b1e25184a50c2516de27485b6841f132c26f86008323197c32d8191041d3b1634186409d870b3c34183008ce719cc17a4ec188fa19e41d1848e8e7712fc013873a9cdb12fc7364ebf800a1ada75ec4cb1aa53aee36986989d73180433f866c9c3717a42fa866c837701c40dd46d38eae1b4a6aacd55098e130c70d4d559aa612fc6aa4eb79d6e38242628e469d6f12fc2608e0a9d6b02e41e64eb38e461a9e3ae86a68c03180c30084ba832f05cc0cb45b782e616da181c2e90d0e0a1c1814eb1834235a2757c2e906050e2e244809907151ca639587289d5b0b3431e40ab806e02ac0114ea385d6183c74ec5450cd93a4624282eb0c2219b26efc5a70c7d376e24f8ea30a4536fe2a585648d2312f42678d351b9205ac0178691030234d42658e908e7705ac34ac1e703011a4635f86950de21a4474e8dbe8d231afc34a86f10d761a4439d84cf1b920c1469a802f099a377c2658ddd097a18740f383170a46376c27e8dd29d3b133c6e484cd060a34d40178ddf097a3a2c18b8cd3079e00dc0928e9d01a53aae01b812501953aa6303866c9d4f05f4752c5211d1b3a5c35d46a18e221d8c3504ddb87c60f741eb8cd31bb6375c05784a7094a0f3c1eb8e8c9d471ce43ab872e9d43186c1f0859a9d3f13f428f4e9d860a3a2c18b8cd307ae02bc6eb4e9b8112046408f81529d331bb474bc7510e753a5609180889d2718742cd4e9183c63772349c6930e96166a747c5d501ca09aa746cdd7088a0f2a37ec6fd0eae1baa006c015001a018a745c4c5005a0f8c18b4e898abe156c3364e878b0a18441274e8587b602940624e83898e0602740c5d501ca10ba73fc15b026a123435687630e411a6e06286bd0e861a6a73ec5e50bd619b273dc3a71cf315242b240d58a960832067c0d5001e033a035c077011101a6035800b00d139de2778e758bce17cc336452589be097c02781988a43149424a85209ce702ac0654e7189fa148a055c0ab0152054a1c5c555071539be177820a8c8b12242aa838e8c87190c32786449ccb12241c546cb9cca1b2a37ac7570df91a3634686f4800b1d5c3654001800a000427f81ba9cdb18742914e6b8112007406546f78d261c2a347c68f0ded39a637f87510e111b1636287590da9399e37e8e658eae1ce2731c7590d89081e17782069cc30ffc72f46c38eae1b0a72fc30d06391b363a886cc9cbb02bc1f580d28d2f1d1434b4e5b81be038c0114e5981c20374011430185d20c0272bc6050202113272ac4cb0ac916de029819885870b0c0b383008b6316dc25285b082fb05ac0be4e53806e034a728c16505e9) (ReplayFast.packedGroup 6 0x91601d82449ef317c41454f659eca05fa7bbc4cf1cbd3dd617682e90bee0a2a7b9c4cd0b65394e0938e529ee315ec31a85b49edf239c47282b311e5072603b81c89adb106c6b64f6d88363dae26e83329ed302bc068424589a609127b3c1811ecb16647b0c7350d792ba61768ae905d226bc48f82ef1ec13d8e01d8e5e9ec308644c94ae985da0ba41448ae89ebf134c18e4f5d8c6e0b52574c2e904ea2ba27adc57b1d9909d613a827304f222b213ac89504ea248a1e1c4ad06620f0a2c2c17502e608221e1c3c3086516062c285808c4b17f431241c1804635440e04f59805605e27abc14108a13d5608286110899188e33886229ea703dc2fe82989ea3174c1374f4f8ce2115c2474f4d9e421c9a7a5c4650229105e06c85bd082d3d266a381ab190525462328950931f02cc01140ab80ee05d405548df88be117450b48db91b6263c22c88de91b7115c23288da9e8f0394219488f88ae223a059c0b70166054a7a2c03500cd3d0e1dc842a9e8319d4782c1611e093cfe327860b0c1e395425d49c9839a15344e44f3d8aaa02641c64f3b80ee14240e64f3980ee073279ac0ff196d13e62be85b289ef13dc25084f8831f02540c7820c9e2f155478b4f2b80b603ca354c511039d17ee2fd862488eb1aa408940fd88ea03f4063812d010e0b52793c46102c2188a792c0ad04911cde07284308c473b8c39b86229e470f342084f1f86260c442254f1781320832787c38b1d9e23c2773c01701951c4e1a68ee68d5b1ab407947018e261c02773c64f0ca63a7622786dd82863992221c44302291aa635486dc8d5b1a8c3564e95806e02220e0c1c11cdd27b60a1844e93d313a4029833285530b0415448f181323a72430c8f110c127961758f3493bf00cc6ef802293a71cdc77149c98a2639924cfc6051e1d260629a856491e323c41cf89e4848b101c72f41c5838a0912498c0c102211c5638a87228dcf1aa437348f190c224c44e488f104562602478c0871262272443088f1046e087c4f4899f13a626ec4f68f2313c926ee34085351b7d24c64308e9512623ccc4f480871dcd24c643088f11e4a24c478b898092633a544f4868913ca274c498899f1b7e0aa429a89bb13be27b2498c21b12610aa615481bf060204dc09d8f1e8e231c443908490848b0914011429b81ee0adc14d4ef781fa031c09640f589223bdc07a49d390c2274c74a8f271e6627241158f2a9e6f17343364f358c160a9c2c0c5810cd93cce0b38f318d120c02797c04900c53cb628881d09e57021c4c049df82b23ca429fc2b70a7d274e4f288f110c2056479389d30d2e1c9c79489ed0d0214cc4ef848a9e531194338848e93a70e9c4e9808d1262017404f4f2793d23c96430823512610aa60df864f0ca60aa40a1875e93bf3a5422984590c8218144ef4f238cfa056474a82bb08ca08dc24789e90456087c4c0853f133e14dc4dd81bf03dd3c8634b809e9e3f1d7c32d82a8853717f414d4f1d8a12072a78dc4d31cbd3c6637d87268e271c4c20c4f1382c6016c782c4911dee03ca773c22f13011ca6373872909213b2e30884508b8314c425d453f81ee11940ad8f04848f1b4c39782410b8214fc39941038c16040c12382aa8ebf06fc73746af8d4e1aba221c4430ebd3a567738ecb1d2a24c41658981044e218274acf1313ca27b433888f102b611942478e951302218478bc22712613c5602381969e2727941cf88609e23137c0cb4f0f869a113a786ce8d0a453c2e0828611089d3c2606081129e0f14e42d5863a9e0b3acc08a4f038a6639ea773c9311dce2182780c4cd09e93bee302844e9dcf08c411389c9059a2602765c931139208c44304ea18a9639ba74ec5551cdd3a6e26784dd09e93a5639186a7055a0b0477d89ba9d271bdc3774e839bbe1ba239bc7370e4539fe1fd80ce9ca3059c7574ddf808601140a944f1899613c24d9c1350c9921b60448061802a01823b2c6710ec7119477147618a96082236fc6df0e591d7605c8587049d1d6e005801701a5081617782048eb300dc74d475788fa39fa105c17304151d5617789b2891b19d42464751897e3a823a5c4c71d2519ce112886c81f711fc07d46038c063a72107c173041d0b8617086728e8b0c1476541bb8a0206ea3a1c6890ac91cae0158e828e3f00c474a46e980620192371c67f1bbd08fe0b8823e82f305ac0bc41b982de06e20dec16f03790d2e184834a891f11f4247418d82da06320c4c16d0311062e0b6818a82ff05ac0bf417b82d605ea0c0c16b0301090e0b8824287670b8472842f585c20bd218bc305062d0c2e18583b2864f0c1c19343af86160eba1dbc30b076d0ec618583b08d631ba435846df8dd21b7a09ac72b02691aa639586a88d831b8c36046d98dc61b6238ec71f0e391c0e38f87028e1b1c7c38646fb8e8a1bea389c7550e251cde3ae875a8e2b1d7438a47338ec61cca345c7630d151c463b187108db71d8c36d47358e861d2a38dc7430e351b863a186e08e331d4438c46ff8ea21bfa368c7510da11b3e3ac86ce8e5f1d5c39740098eae0022382c7570e0919363b2864c8e671d84326449f8e66127a398c731093d1cbe397849e8d6b1cdc24f46b38e6a127a09ac6b302691ac635a81348d5b1ac409a468b8d5a04d2004c68b00111a560b584bf0d290a66171829885370b8c14d44178902)) (q (ReplayFast.packedGroup 6 0xba435f86bd0d3a1cd406282d90b35147617782e9137e2664109897685c3132401788a8857b07a40e442b18482090c12a8295022a1b9c170423f83ba07f626481fb805e20620dec2eb05d204ac31c82d680df00f40378b63005e13247e986bf0de207ec5bc874503f62de401784c914ea3f4c35d8e9707b20f8c5b68b7d0af606f45848f9703923f045b481d309463dec73841bd94ea07ec5bc802f09923f4c35b800515d205b40ee81bd16d207cc0dd4135826a19320fdc02f09923f4c35b8fb916120014574816d03aa07cc0dd836316d106f61ef836116e9061e17582e912e225cc15888d880df00f40da863500de29da086c1d303b60724585406f836a2cb457482eb05de01bc4718b0a80df028c0158f971f723f045c18ba109f6128c259830909863f4c35b86c10da6043430a806e821b2ba40b682ef0b6a2e9c2b7861d0d6a09040c389a080df00ac51484c303ce3f4c35b86bd0d76001436986e11d2e01bc58588971f8101be0518ae905be0a4c27f81b9037a090c15e82bf047e14740fe81fb00de15c42b9867b021a095c4d948a983a620667de81808c6b18d417582e9137226fc15782b112ee021c474463585da0ba440c8a6f07c62d1459d86351ef22ca231aca6f07c62d141ec8b3b07be2cfc264802f15d2067c0bf86bb1d2e22a40ed890d0c2a18d45a0893589fe148a486c5ed0b6122a65a28b370af62c1453181c91f822d040e984fb094622a42da481995d20bac17682e9121a24d41ec83e307be26a412a89ad135e2064157808712dd26a653184c9005e27bc4d881e703021aec74b89a885670acc4b94a639f722c9458a8b1d09a23dc24d8cc2116b62ffc6078b210af617c44d88fc0935313f44d449ef93de3e5c7e08bd917962d3c25184b30be216ca4f7cb1d06c22c424d8c4a30b6526a6291861513522c945838b190be216c24d4c5230c2a147c2ab8fc10956128c25985b516be30542fb84ee926b13240178a6d03923ee47e081d3153213ec25184b303021aec74b8e6d0a463dec54f490d95d20bac17788e3852607cc4ca48b780623cba0fcc6d90d6907de57482df03ee07e44d9403d836a2adc01e8ab105da0ba414448a98c2a148a238cf890e9900f617582e9007a22a445b847115960f64531812505ad11c645b88a905d60ba423882d702562b5245bc8b7155922a655688a9116f2ad4574825505da0ba417989ae91532ab44548acb15d2095417582ed05de0ba42388ad502560b4c0f4899303e62aa2238c3df14c62b3c01b847091530f5c1e88ae10c722b5244bc4fb0a45206617582ed05d226b44d782b111c511c60928e5c807b2ab45748255007a13042628adb08e22b82335c441076911c67dc8aa905d60ba42388293156a18de31b81ed05a911c617582ed135900f65568ae904aa0bb44d88aad007a298c138865705da1994174847115c219ac56583eb1f5919ae2b78ae904aa0bb417480a704821b4c3a389350b3111c62008ace807b2ab457482550cd600c401e8471103100f63358ae9034600b401e8049157a135c0c68f890d8d206617682ef05d222dc454821f103119ae57481a305da28c407788968937062424d8240836b24347cd81b488e303bc0318a30836b3e1455b82eb05da0bbc17482491e4a092c00e8a63096615f40e88ae115523f0c0da82d705aa04ac0f68fc515aa186c56d41b595c22b2c55b8a6307b2197c175866b0cae0bbc17486151f8a0b4c095847115aa104431d8363158611044f789a9036a262a7e2c1d303da2b6c27f8fc90e7e148a7e1c2eb09660bbc0e88aa915962adc53183d915d22ad40f982eb05de0ba44cc8995132e104415982b1134211dc4704f9b921a3e6c2628ab69f37243417582ed1efe2b82486c23d121a13242638f9a921b3f0c4868fc51f953f5618b86f30d823f527ebc4ff0a3d3f560178fd39fa205fa7e2cf851fa60f641f18fc518093f4e7e88fbf805e3efa7e8c19d15d13f3e18b8e990a3d3f360d0817e9f970bac176824b1f0a2a2c7e28a9f07ae12cc7e08a6d005e2ba40ce81d51f8d3f263788e869f8f3ef40be4fa189963e827e2c2eb05da3dfa486cfc314ee00ac574819d121a074c0be86bb1d2e3f1458581e91f723f045b18ba109f6148c3108b9b15d206741b58fb70ab22e227e2cae9033a00ac7c28b8f121a074c0be86bd0e6a1afc34e86b70e0a0014052816d03e606ec5c18fc507b615b4742859b076a117c1b08b9a9f8b08f47cd490d95d2067417781c9161607540f9890c9f870bac1768f249f830bac1778f989f7f05fc7decf890d7d3eee0f98b0a9f730bac17785091f313ede0bd8fb59d1a147a7d9c0471da92ba657482ed05de3b427d8c57b1dad3ebe26683fd1cbd3eb62fc88b29f5718847c84fa988023e9e2f6843c9f4b17b42774fa38bb216627d0c56109dd2446486821f12213e7e39a859884eb09d448f4f9d8af602bc1fa8ed69f370bac1768ba71efe2cb27ccc07703a13e5e17582ef1f2b144c03e81d09f271adc0bf41358906023c09a419b89d2014c0cd4f91898606047468e709f1f01241994f8d80e214041a44f8b883610e27c4c6f1062d0b66084861505b13e1e1b7812c9f0b0bac17680b90b0e094272bc03b1cad072617582ef03913c7617582ef1e393e0e09282d29f03271c10f899c9eff15f41254f7d856226f27bdc6150b69) (q (ReplayFast.packedGroup 6 0x258c111883e9d7f04947354ebb9d76088c11088409d77259c11b883c816702cc1e6488f911e1242754c3cf08f112362df848c9d170cf469f4e8580923b4a49fc22b044e24fa6a2c36b1a8939c672684909c1f25cc11b883e9b2b01241984b078aaa2c1a6b6c0a30e21323e0188ee4930b08c44c24bff9ad2079469f458589863eda0dec575037907062c281c081eb058407a4bd98cb63cfa07dc45501f5165625f859485b319bc16c4ba782b63d2a5cac6711e4d1e7e1cf8f128edb1e7c3b64b8f805605fa335c3d50cd50ac617582b096eb130473848df88b2237a5b4c4731e0d2d7e3448eae96b70adc7a94b4f87d635b24cfc15b1e5106ee237899e82df05bc0dd472b82d61caa1d9c67d07652d260f58f3a87eb0fd47ad4b4183c207546ca479f843608543cf476d8ed208443b64b3f85aa0b7407f82aa83f713241ef81fa8c2f0f6c30b4b298066034239bc5d50e6d2c9e26685ed1ddd2c8626c84db0cd92c7603b80731cdd2c46080844c90e321c41cf8397140d21c643f839310e1282e330865b0b123bb2441c051065d21d643a833d0676380243acc8f066e32221e1c01701be0f0a439c87510e60e5c1d08a0a90e721d4439839511052c26285835690eb0e7c1ce839310e92c1e2708330960b01340a949f3872e27ca570c83f12ea0e644be478d8b02093a3c5c78b0f1a12ea56ac7190e112b2e2a684ba9587196c7324abd80ee073a38ac6530cb618ea17fc16705fd03ee07d871509152ab60b183991e9d185e015861695532f743688b268e2315bc12044178cea058438884168cd702943354a9f824a01dc0f48e94920315ec1e6469b80561a6c0bf443f887e240254cc3fd0cf52a561b68ac8951705ac3958ebf03752a0e1ea8bf89333121c2448998893305fc35e8735093117c62f8890292bb049474a494b92ba0e4c4a54a7d9ec205fa53bc02b018529d62438489148e0cd451c49fd93fa11845044a6f808e3d12094c129019d29b65eb84411805298e1f685728b2b186c2ca49ef815a032a4d9c3fb0cf526c628481ce935b095457649a987de14724cccaa7066a2b021e3c487090a0f9c1e34993890e122457d8335176d169e24384850b4d240e243843a91ff0f4433d8b98917f142429e48a98afa225e056824e8c2f15b430b8e84911f39342f0488d8ade166a445c487093312642cc46fd8dfa1d1240cc4fd08820d121e3c3c71db6003c2528e5e8f830fc42b946e7890e122424a46938d261bba372c3f30a391b5e24289031426116450b46d1890a122403ec07d0a260d5a366c57d049d1b1612386f28d6b0054044467b890e10e2326c7350b2918e62438485093518de243848509120cb419784ab002a0d5a31ac02f1f8d185e707859a85a70b4c30b88bf08ca230230bc45908be231a2eec49b0821169e05783cc8a3b121c242851c8ae715ec76d451d815e0f1a24dc3131d1512662ec843a892b012419744938dca12363a985e0887f240c22b88fe85bf13f42608fce85b311f42308593091a39342ee42d39116223c44642b18d023aa214bc0a30ade030c75d8242831701040c542958c0a112212cc10108a1095e12d8198848f1a7c06141f78baa3d1a0dec0a70486124c0c041b9833a05f20c4c6bf0de2043601784c9062d01be086806f007a132401783cf1fa905e60f18180821b01bc1e7803d036a2ba417582ed05d22cb453b802b0146043412a825704b22d240bc82bd161606240dc8ba103ba060435f869d018a04240de8ba705ae169c14541bd805606d459680a3057a2c2c0ee81810d7e1a7406280c302ae1aec36886bd0e6a1adc36984ff055a28a4574816d05be0bbc174856f0486166c3a88295052e185c158811503ee1f04352819d048e08e20dcc0a315d207b40dc8ba70ade067416c41b985d60ba47ae418985d60ba426384c3174e18dc5d04179965a2ba453b810d04aa2d24051802b16c605e47e98495092e130c5d08fb91616076c1498f590486061436b86cd037105e65b18b2d14ee028c01583cf05da0ba435f86bd0d3a1cd4062810f173605e45d3828b098e15bc7d1417987f22e52086cae9033a028c0158499174e06245b181bd021a05e20dec0a3079e1adc35f86d30d3a09040628575021e2e3c1f68b9a831300ac0518ae90a3a0622037c03d036a2ba403781bd165a29dc15e802b01462c2c5ca82d3087e07cc0c44499898e15bc0bf824109271b4c35b443f95d2067c7ba8b48831310fc35b817f092e124c12086c5031110fe36186d309350b4e01e8499172a06d45968ae905da0ba412a8b49087e0b4c7bc8ba685a72ba415e8b0b02da0f845cd812b05a6074c39586b7000a06ec1b08b8285a70bac17482d28a3b0af47dd4499887e0bbc4cc443f857a0b8658581f315d10b6601584c705b205fa0dec06f007a06d4170843f14de0f7c1f18b3f037a2d1221fc2e1087e0f7c1ee83d1153e2a2c2b88a8e887f0b8428e843f07b20f8c24c8c1f17f6302c2b8c4cd0af617b42d9449987c614740de8c151eea2ba417682ef16be09540f98992887f2ba454a81bd153e067454783d7151613240178ae902fe15c435b849909aa135c37a8a7d08360cb41998377002e0f1c21f8445150601c41a54571899200bc1828ae902da15bc0bf86b70e5e14041b08a828a3b0af453683df07c62c740de8b2485c30b8428e42d985d6) (ReplayFast.packedGroup 6 0x13473242b392e20acc4c14f478a0a14f223bc4770c8519ce07287371d022c1c33949fb8cb6193c2b249f589da13ac300494389ba13ca49cc4d91f49138618784e09197232c4a182b7127123de47b89fb08be27d230bc4c70c2d0fbe09383ee9aab145c6aa43c38b9a0f0a79ac5d51ef12c1e2748f4685930b2479a44e389c62c1a7fcc55b1ff1138627084ba9dbf003c76f4dab9b563a0238cc7190dd94006016802f1961231614088c49fff138c0ca4eb19b123ac464c4d2b87ba0c5a4a5c94b072a0e744a44d259a56347c1eb8d249bb3332466c83d719a1372e27181969b8f371c1f183d91bb1371e6e583db1b8d0fbe01b83ef1de93ff62b6859a9ff70f5c16f4ff989b2132c2794fef83ee10ea6bccd791ff23fbc61f4ff9834e06b46894d799af234cc0d08c689fdf067c62741cd8402073265accb501de34d22cbc56d0b2d161e2c38fee9aab13046aa4ff798aa077461b4d018cc2138478289f699db34041eb8cec9feb0d341c443bb887a0eec21d40b98172103a7f9c0af0b111b7e4cf86df05353d363ae81f69e1301040c64ec588ce3c223b1c66f0ec523d609c83009053115c47a416582ca12420b0c2cd0a763b12088c16109160444414448f9e9a123a7f8c0ad1dc53fbe05c83ca9fdb31cc19c8dca9f03218442a8283102d08867c082209c47382c711833919353fae16b81ee85eb15ec1f485b284ef16fc13b82f4864f010419342218442211a195c32b00a93e067c082370446265a110c85f044221527b8c67500b60e7c3cf81331ee13fa632d86531d5927ce4f9886a9fcf310419d8d589fcb07bc1808077026e3f627f1c0af08110afe31082be9fc33abc09c826c9fab32547ea8dd49fbf0e7c1cb89d09fbb3f7463648578726215a7eec33b1b9d278e42f839f13c5274e32d866113a53c4e27e85848b8711942e1433f9e260cfa33bc02f005633aa17ac67705e93f6632d81e9054e3f627edc3bb085d22260b2815b02c22222713ce1319420ce47134fd98a1a074243ac875192a381c19c8e1e9fab03bc67b49f789c20cb247cc8f908b227da2f1cef90bc53f4e0658410822f056c08b407580ea01cc0a94831906a0e4c4184d19809a0cc2324c6491889073628681cc9a1f069468c81d91a1d212e1c9884a9b5703946d5826e96832d0469f81d71a4532a62368448974f32a40ec8cb88833119420c8ba682231c8c09886a702213f3e0ec8d1c9f97196c329863d06e618fa662c1e303aa3312707ce0f04523d6a7e4cc4f0356344a06dc4d909e5023e047839301b53f1e0b1839909213f160d58c509f8709ac13480e1032d3f0609b83009f7b14cc31d4fbb877a0d342244ee3806e032a726c17302ee09a22efc50d1e71044e72685de81e3055c77187250e461a8c353811301e133c65ad82b701ee11d2565c551159521260ae8848985b33ac678833918593eb62d085f89e0b10bc21580e306613be6189830f085536ae0bb83130b0e12ea323c54b09e518961cb808d01b5178e72d84308bbf178c32385de8927189424948519b56089c10888509b57247410a88389a4f10c47d6842a972b01ec0e649d388a20504219462583c618924b3c9671a4d0de60b080d71051036e06d83788c4b369c0ea8d688b87274c31243798642170c1bc49118876244421e496783aa078c6d549178ce23c1234dc0a50d3524461dc81f68c93075462e42d982c20b642c986491729212602d80f29083007400b809a90533be424542139222084c414822504222122414c841043220f2109c911104e20a4109882e9223244411382310436259a488c9110456085448b4fb781ca09ba759cedb1d66152c44f4eb39db6152c350489f913e089c1088846913f20ac10a89148e03205410d889e8d4320fc487821b12c510667598ee286f31c041bc40f381b2106435080f29f5b037c1e5441981b20c842de84189f4700bc18b4f9b8cfa3c127c4c679073a3c127c2c43d077210ea193c4d7064d3dee0f9816e9ef30394136412987f604a27bac02f02fd38860b382da8e73388464c400189fe147c39c8741000a1b04000817c9c43382419c8e209ee3058c7a684908317135c0c54dcd9b8a31a419c8dcc853f366c6cf833918b102d605a829e8bf71b3c35c817c888703e422185fa9c53328c70a83391c513d862fb84f69ebb00ac0be4f5b9eb6383a089c1310225045e232899f1d66045a76dce0f1db63d6e4bf822710bd3b6e1148235107d383e497890f045e20aa4b5c3e303f9244e10b88439db6244c421821b12d526161168e0f122626144214f59866202541034b079e8e014c583447988a211e27a9c43d08760f942194d1b83b2346a794c04f033124fe0d781a3186520de03a8f288ce71d741374217927e08bc10b8229105108b641b8673045a08bc4174f4f88de18ea7a5cc411aca0cf46a74f4780a6065a12fc04f04bd3d1662081a51a29349e6b981d91a4d3c1e0488f069e7f076461a44939ad2076469142f589260bd278ccc3f1e32352a49fc93f10bd108e028842306650a7e14f824e927f08544ce4837927e19cc41b4b6996d210f279dc67502c2124235ac00b0d693ca608e80889d7f00dc75f4f279d321d1212fc25f03313c966208d4f0672356278cc3391aad3c4e78c8490911f19d44474f0780ee081a1d9c16507651ca609280ce876719f439483b29db7)))) (q (q (ReplayFast.packedGroup 6 0x2e5c19e8a528b13120423e858913b51dfe0a08149158611422c4ca45025e0e441c485890cc2196c1c08f57085d16261c88a450b1205242104589872204bc1c48a45085e19641c18421869a39921c1c143070611421c4c42d08560524330838c84b30d3c25d412f88fe11f409789dc847b0e1c1c48661029210ca097cbad14520d44240847d025e08f418982590842287c4078b7288432eb45148391084211bc4f64421847a21e41e78f8a84b3120423e83911cca0e1c0a1841b0376287a11ec12f175a28a41a8847d072208f44e9830f04b239945868143101e1814228425994520e445d6812f178211f412c83a108de221212cca29175a15240978391178211f42378a26847b0e445e0848108fa11bc50f412f890211f44ed8a2919e20e441a88bad08fa274c187812f0fa22c32097c35110f22eb41c88a29180e114c6788b2f13a60c3c210865b04b204bc1d08588825f152432d812f08fa202c4f88909159608f446145898cb604bc23e877f104a2194565881d047b1624060823c99e30e441a88a29175a11f41898a1d08360f041c385491596305e3bf83a110152876240847d13b521f61c3854910fa0e8450e4c07890211f45e089ed0836276a4f6c3870712196c4f64bc18892112c32d86dc975b120c23e89d0965f0414765487988fe11f44ee848308fa27441c8835114522cbc23e88791cca0e1c0a1830f08362c342258a1588da1fe243cca29165e196c43c83b9195121e62a4847d142a0e8443c4b7387822b2a597c48108fa283c240847d072228a42418a0306a20ef47328387012e3daa1dec48108fa20042418a0308fe2864401865b15960ef4654423d847a33c2586c3871cca106c19481430c1211424e9c9d3070d1826304860d09752b562a48e6495a3131c1e9861f1ff9293e3408fbc948b11fc23e89dc945311f4514847f13b928b6241847f08fa281a514c48308fa0d344e8498f89b6173425d470d8d02159201ac0351e5d1c0e1ee8c0c8db300e472f45018e1a1d321a5c48308fe01c4280834a86a3133c1a84447975240cc1ed4427865a3654529841b149d107e0928ff086a30d4455043db88fe11f473443a588fe12042b683ae86a3132c1a88ba315720f6c5bf833b172e290420f86b70d7e1aec37a87031d2e2ea45c281e3074a0e84290861b0db10e96241847d0ab20e9220fc4cb17462ae451484a9094e129423d803103c61cac53c8447173a109c5c883eb015e3bd476b811f0232107c03a89de884f11fc240856d07a6109c56a83ae888f049c73f442788fe11f430d83d308d10f6e26583511746109c5c8856d088e29e41ed90350e121c1437f874717521d4436c8b84888f0d442138b9109962e8c55c84bd116e2904013844700a62bac0d08f930ada11fc24086f50e0a2ea41d78b8507a61b661b08b9c888f009c2b684bd006e111c35b873b16ca0494771856d08fe120405080ad076e2cbc38787090db21bfc0c082431752074c0ee8291170a3b3c58644478952129c23f84810dea1c145d483b7170a028403c8022884f132c1a88ba315722e5c25284bd094211fc23e8b4f083629e47c7833313d200ac520801715d63b5c0d083cf07ca05fc5ce86bf0c361c7423443518952129c25284bd094211ec19e8337180e28b45298bb514562b447428049005e2f045fb842706a20c5c74383cf07ba2a447668c0d006602bc22380230126054c0908ef486a3012425484a70dd61bcc37a86c117521a545e68b730706263c5488033015e0d44011498f945612a4253847b0e56074c01880790e3e263a516c4a5094211fc23e8bad146629140178bc1149e2d3c20d8a2d06660f8c74380170dde3b5c38d83e51cd2295a5e0c47f09022f025d6c47f090222dc55f802f175a2ec45e0c3d70ada2f043a24bad805e11fc23e8c170e8a1bac37786f50e362ea45d68361177239a630d8468982f0f741f18bb907de29fa603c4cb097a128423f8481177a2b7452d8c111f1e00bc20d8c0107ae15b418b8bc19d260eba5d4c48308fe13f41a24aa1a0622a847348ba9005a0cf419b8a5f182e2f0426e8f8f0836301c1ec90350dee1bbc18b84c915c539a68188aa1182e133c01c83711846120c23f8e5f06be0f3c1f38bdb180e13f41a28e69206b11fc24080a5076140ce37a8716a06340c481a903314bd40d601983371e5e2f02819c33d20632ea472b8c16a05f15d4120502d8d060bf21a4c4fd069106e626481b88b830bb42e5866c8a5714ac2e0502780a6409a815c4ed09d612ea814c82b00b62252813c4e90661409602f805d102d408e2e884308d530a8c3544d198a96035468c8208a04312ac25184f4a03f0664130866c9ecf131c7b3447581ee11d414d501d841239bc04a8198a0370c84504457f8b0615fc33650198b9a19b42c184329a3302440e745fb9da6137468c805301a908e62fd8238a02f137c0cc50158af215dc3364fbb8c123eea809c0c7019235425acc6851b7d2d5e5ac8b5702a540462e385c509753cae0ae8f2aa01f19fc31d4427884e01441994f7780723dda283c50706ad139619689f709ca19b27f6cb2109dd37467f68dd0a01b27a4106855513ed402e008801900c924062098901081540262568f72a00f12b427749b9937e25dc15789b8a00b12b468c5003894212ac29e4fa580ca010c024838c8c4b15043124f798666) (q (ReplayFast.packedGroup 6 0x8fe15f8b3b047e303c57482eb05de16845a48b1907ea238c5b843f585d60ba40f68f82857f0c540da423f85d60bb411f8c15057e3dfc59d42bf959e0afc00286b70b0a2c64260802f03ba060215fcacf0b0a2c642608315005e077403781810d7a1b841fa8109024a049c5b88c0b05260afa1fac58516320774260802f03021aec74b831500de08fc60a893503ba18542c48b71052618840de8eb518162fd45e5844507e916162c2802f159d161615e8b7105de0bac7ca8bcb09fa2ba40e48acf03a63eac605819d0b0a15641b58be28b430c54037458985d60ba416b423f847e0f3c1f18a8f07ba302c1eb8bf50b0f02bc729423f847e2c640e481d303fa2b3a11fc23f159d154e2438f368aa312b425284f4825f059c09742c985920a9c30585b48a9b0b9406b86b08a3f2ba40d28a3089c31a2417e44d1859a40b2227d00309e1109e25084ad0b690bfe34382fe884b371c6ec4421895612cc1278fc28783161c0fb43bd814e40ba1c4cdc91bae0f646694347868e38021c2c5cb04d50b861c4838505c20bbc48a438995d2067455b438595d20e2455b819d057a2d8c0e983851742130c0bd86bb1d2e0bbc1758f95170613f42c285230ab218845c4836b17350e260e4838517422c2c17081d907110e161778385077a3c7458582e103ae258a1dec3bd03d60b821dec385077a07ac58543bd85d60bbc0da8b2d052626521c2cb6303da0e145b1438985de258a1c2c2eb05d23e0c03743838bda3c021a9c5ed086d0cd656c8353066a2e7c244836910e62faa1c0c4870912052a1aac3710ac90d4e19a8b9f06e20cd45cf8369069b199c32a8564866b0cd41a98a58866b1324017833509120d341ae83a90ac22f4c2ab8c1d09fa147c3a086c10372323c57e4353890e122419c814b17750d362448beb066e0cf45dd8e8514b10cd619a81d5163d0cd63338151090e12241a68b49041a0dc41b68335173e2fac19b8bba86a3131c53e8ffc869b078c60e43479c560f5c71243298ada0ed218ecb070132409a12cc46502b6188a11ec1391d5d06ee2d485a10975053e17785530cd9052e26e832c802300445d6412f85963cc2008c3bd07220044522814b025e1c4c317846d0b69052e522812f0af60044329864f07220d341c383831cc90046097839104b2004425285790af615dc0a5823d148a1dfc1c1842f1cca152449c414b88fe11f41a689dc802306ec097801102960fe423e89d682970ef41c8825902960c7400881bb08f611f450a814e863b0c4c188830f13a5053e565831d0b12182425d83551cca053c1a3866c8297004412c81bb025e11fc23d847d0722201c508880507da0fe41c48329077a2b2c25d814b0cb219942e48fed0a5239e20a5c42f0292052c732850f0cd900465228259037604bc23e8391069a2f044f683130af60ee419487f906a23a743068609002213441ba4351825e153426684e084b309640dd847d0902283c400880308fe2864097839106a63eec1a68bc107e20dd42688acb0dba0d421a9c47f08fa120450c834d08fe11f42408a19072213744f642ff850e0bfa1a8c60909760d542274259890211f40dd8a0f08fe11b450c4105820a184415341bb943a0f3c12c8149029e06ec1a8812f08fe11ec23e887f14460e845108549202a17b42e4812f085e0f2c0078f1b0a920e447d287d086a306ec12c83cf025e13340a7847b025e11fc23e887f074228842a490150bb23c0c2d643478cb210941c141bb86a209640a181bb029e11ec0979015079e0d1c1a88391069a0e1c194830f04b2053c23d812f202a025c1e785c90cda183400885ed0dd21f421a8c259029204bc3308385086217b4330825902920e142198f85086109665228391084209645228351083604bc1c8835307022f042378ca686a709642f6812e86a30e447fa401189a6397c00884ba868f13342d64259825e120c23f848107220d4412c86610a9a15541a985670afa15ec1c4842f070205045e68bf7167a029c1db87090dfe0d2c1a38b1b00da3f6479c43538cc23be409783c1099a2b2a12cc351025e11ec1c88e65071a0d4c19483c1099a0c4412c43c188fe11f4402435187220d442104353a02a15ec2bb814b085d0d461de812f07220d4c2bd86611df215342a8835109750ef6266812e86a719841c4842f07021dfa1a8c54908fa305a18ec4ad09620ca42c4412f948a04bc1a88483090211f41de8a030fde1fc4213880f0b9a202c18e846d0772174430483c109760d4c224480b976a0cec52945cd825e11f424183bd084e203c2408a03148a0d447a186d887830f042e6442788fa120c1de8481140604bc26e8427101617362e68f04901711f424183bd0fe21fbc2408a03148a04bc1a88aa10662182425d800b084e202c1a98ca8901711f424189ff1cbe2fdc1eb8b96884f0cc40058a45025e0d441d583b91cbe109c19e8b968b132b2c1c3838d06aa052481184ba877b162452283bd07820ee4189812f06a20e44405880f1cbe0d340088acb070d203e5cb83371769202e1de8589148a0ee41a886d9077a0ca42c48425148a0c4c097835108f628ac5cb833d14a6036c27984f50d0a19b4805860881b7152406d43bd948a04bc1a6880b077a13747c787d0877b29141a6880b06a20e4426e83bc9017120423e839110f90ef6199800b009a397c1de8e648fa3) (ReplayFast.packedGroup 6 0x153613f87a68a83172c136453b8dd63a1a09ac2e702690b1e30382c71dd112e632c863e896f38c430e8dee896b1ef43e181850f4d11ce1428860826b150c09a446f81821efa236c5cb0bf110662648f74876f172c134439b890211fc1db4379899218d21a3c7ef0fa10bfe01384c31f6a05f20b0c30d02c2322417f81ab1a9d0bfe186830f02c2380425384af10ea13cc27a83a7109a097a172c67108310b8e34382fc84bf1ebc19087ac82c3058409587a682c30584186830f1e4a21d425384af06220c4c12f8eef09e617bc2ab85611c52078c17183391c3a0d1c16f42e386220c4c64e8c931ff6329212fc30d061e3c9412f81ab0f4d097e636830d061e3c94102c1a90f4d073e0f18f1282c300a40178c4082573d140ce8fc4822b13240be41118cb2193c2fc410189ae3c2207dccff1c2e34241ec8e4a81e70c3c18887f481831f1c3bb80c101e603ec3eb82350f4d03ee12987990d1212d409782c309723462079c0c10f8e0404079878481ef09840cc40f38eee209c18783130f321f243e181f70f9a1e9c079886102560bfa079c05902ba0a1407940c18f8e04043bb80c101f60aa43c281110f8612dc010824f104e0c3c18981f7101603dc02c87a681ef05643e487c50f9a1e9c4308483011a0b8c07b80d9050a1ab2088c78501f60aa43bb88270fb21f1406b82e502b203dc15b87c9090602342a6868b0e5a1a9476287cb08da1f4c55687ce81f7042400f801301110306084801f002602243e38683059a1344180813b0182035425c82870d4d03063e38683059a0c0409c84d104e20aa4080877702b2114c41384b7094e12d4257830f062611bc23981cf08fa1fcc08a808d01821e3c3c988af0f0e03ec2ff86790a823b041718160818303043fb87fd0fc61f7407c867905c61d5a060c0c10221073e0ac87f10fca1e443fd8483011a0b8c07b81cf0d5e24c20e7c30f0626035c06c87df03ee200a0b0c78b0e4210cc2dc8732822b0c3c18987e10fe21fb43c487e901f603043f5837903ee1f6a080c7770f8e0454043810102ce12dc00d801f096a12bc76181610a961a241618eaf039e184c68c825f1cde06640a181510409058604384a7096a3b0c29e8827061a0c4440641158f8e209c25b801f096a004c04482a90f320e6c39187ab02c2184c29d879b066a04542a586890d4e21a42e081e909721d8229dc161104a20243ff87b9061a0c4c770879500b2327a0b0c4b70036129c25786830a76058426882cd0602196c321813b041a066414385b2901b0ea41ba4809901220423d5c021061a12bc00983130f560e0c7e947b18f6211643d947e7894e12bc27947ab80420c34009831310891c8e43781e910f11a9e25384af09e904560ac86a7022a1eac11a87e68d4f1a9c391899f0f6608d4406439b861a0c441c883750a6e1fcc406839b0fe11fce1cc83a30fe521e618883131e3e11240a1865b1cdd21be18883131e3e112409b864f0601202622c8808840b0984102429586220c4c14a48698d12152c15482ef096e006c25a84af1e62138409b813b027e3c7c06a8613203d219609d8ea0900f14fc4cf479d8d060b147e08cb68f371e6c22f8465100d1e6e3ce84570f3521362e48ef8908b032c20548278aaa0c3c1888099071d209625b84a70b69207618783110a920e3a407ce491c260f5c72747f58a920e1a080c1011e3d1f76187831301ae03643ee4645813219123eec7dd03ee1fd2405c2870b9609ac09c8302900b16dc78b48018d123cc43328eae8ff31a2414747ef85763dba3e8cf7d1edd0f2e2bf83ca8eff159426e86aa8e27381c72083e319ed1c2667e83d91c751b8628882a303a1140e28185050cd91b76491882b043e24522d0c5a106011b2e2ea8daa8c4725cc41f8231121d08ce11989c70c46217a119c23310aa08d44914233846608dc415454f8a9e12ec2848e6e8d6321bc41c82251089199635482f90cd918be7eb86cb02dd16962e48fda8b3f167c2d284ba85f70b2c17d434f869e3992311c231125d18462e485d18baa0a32217c5c9085d17362e6821b043221a22e6c9a3046221322d4ceb30419072e28481ca87eb12cc1fa45a1827608322c4cd7b03e63632121c56f0485161e03b81ee839726c40e5807b0419161628481eb15791116222882700be2052222c05d00b62242221c5d51f6d0fd60e18754857f0dec81342bd89da404211fc1991da2012c737411581ee0adc08a418788be110a069cf4d1d1d00062228c0f159e034c5b882bd163208fc1708ae906d22f8c0ee84c3033a07cc2ac8000827b101c06740d3847e0b8409e8145055a034c5478f87030e043c15f41878b0a0ab432f82eb0cae0ba447288e707ea0abc320853b030d161611f82e106de034c54782ad05d604f40a282e9181604b40878f6e81a72b3c11f82e1057e08fc17080d3080e134c32f814508a6161c2c2862106e2303a2c3c23f05c20ab432f865706e219022c2c4530b6a27644f3857b08aa11344f040d385d608fc170803b055a197c32b82e9182a16145fa80af07e6034c2c38c0b0c7e187c4de89cb055e021c4c14587847e0b842c28bf507e6161a2c2cc1505d60bb4574865f0cae0bbc174858507ea302a2c2c4c7055a114c30f8ad10c7e272c4da89a10e9e26f40c286c1055e05ea222c23f06e20b821fac23f06de0b8215fc36f1815))) (q (ReplayFast.packedGroup 6 0x3d8c549436791fe04b61688573025a0d9c5c983df019e2a321b3c2d10ae6134c1b38f6315190d9e168857315322a0a168c6550cba114c1b382d10c750d9e09683670f221b5a1b3c485003e0d9c22a845b12150d9e242801f120e118448242d1825a121416782d1072a0d9c1e3845d003e118c2998a2088bb12141c98904878f115422d845d121614cc484436786ce1174242848911f6118c5034395859e0b442428489078e11742318395140d0f1e16782d1025a0e541b3c485091223f422a88fa85a31e4c168851d06ce0f841e3436795462fcc1ef83668f270f4c1e88bf306cf0d9c5d542d198122f841ee836717250b3e096848513ae275422c88e8825b12143c9812d08c2116c4ee412d85a204b43ca879913ce0b3c4e24799845621723cbc32113b51e563c9848508aa216c168822b08aa04b424289e1059e270a3c9c79105a204b43c989bf059e27623c9c22b10b11e464eb848508ae27521e3c3c715251e3e2628ef11f450f1e55183d307ba2a341e38a7a85a31e44096878f05a225f23c7c78f0f26116c3c889e68f271e543c8c78f025a1214230845513c20b444bd478f890a27543c789d9025a0b444bb478f88ae275a1d6c5f7051d04b63c7812d075a118422a848513c10eb63c7812d075a115c4ec43ad890a2752096c78f025a0eb43ca845b13ad04b63c8878f08a604fc0a3812d0a3a021c5b78be10f2a0d741b68a6d0c4226440f38acc8f231e3c3c887950f26275a3cac48513b91e4e244845b141a0e5c44243ad890e121450f8a25075a285a3c8c4890f22115422b8a01073221ea3c8c48509121e441cc89fc8f2321dc23088808f1f114c09f8147025a1474043865d0caa1224320836d06c614cc1b88873090a2dac5e38b8d17c22b2422083d103c2262a3c5cbcf08822fe23c4c4130b4e10223c3c77313cd09de2b6856f172618e4598415f82be09da297c681130114a6294852f09751e1610f823112351e0e0f4812300d51e0626283dd0c361a4c3a2477391de117c4ee41618ee61e9410d81608c0b18147a7477d8b9217e23bdc9351cce3e322dac4cd0b691de60288b048eef025c011476f960e1db61c590268ed7328c70a833d1c7d1da66c38c51067a36123b3cd4f188200a46b982df1abd034e7aa8361165d034606990271e6902be01d80af07e603423b1c4df02e613342f58e7d202a153e28884ba8027004c2a7459f8026167a15ec01305790fd600983f48377004c0dd4609802618223abc013131d1d5600990128e5b004c4fa472380264042370c013205514ae009852a838b004c0e246af8026282a0e0c013038102ae00980aa8d5b004c5ec46a78026277a352c0131dd91a8e0098754841f004c107467d80263ae2300c0130c0119c60098e588c7f004c72d40238026008a25dc013097518d62ac82de8c1f004c73e8511037517fe30d852084bf056c12f42e582b60b921a3c2f1068d06e601781b8822b00bc08a45a5886a16920b2c67d02c9147e7e8851e8b871a246df45b380ee18fa008c011150d15360088b8a8a87004452544b180222fa2257c01115e112a60088b12894f0044563448f80222fb2246c0111789122e0088bde88df00445f8431380222eba188c01117c90c3e00981f102c23542186c27909190a560b1848e84bf19c42e1423d83a6383a0abc1570ec508de260851a840b08dc10287d5047a08740b0423d846e08143b487b50446058211bc76d02c108160ba8204830b077c0f38d2282c31eec0b981750ec212a425884f281e73f3c6a340c184d2099c328823c80cf137c76e4065883627a2006ced5001a0114021875880c7004c305860f2055008629b8564803f117423384631449006e6248d7f067235f2009c01b0182004c3bb82230f79006e00982370eed004e033806301e6007c00d84af0332008435380130ef201940b0825f01821dbc2fb8185188d097e009801b00ca0a541c880210ece035c7cd8780803f03cc033801f043608c4237401f8026006c032825f00c6004c00d8065052a05840798067095e066401086a7094e007c186830f062228f46238c63147e319c0c285ed09e615742b08dd11cea31c42628227046218bc06087c718aa1b84270429582c20084353830d061e17dc63185b318c903ce03180670f6e1ea43b5829507220e5c07987ac852b00843c180d71e56057435187250f66008448b8f9b09161ee43e384531d860a543d88796811f150c047425f82c217dc353406380c618d43c140678d4e097c009801b00ce17dc0b0406380be018a12fc7e70a9a1a9c187831303ee17fc2a08d4d104e097a31ac05d0ecd17fe0a4881d061e0c4c0fb825f9dc2008418785ff0f061dac12f86348bff008418782310efa1d9c2ff877a8cf30ce451f463f83d21aa22ffc05f0bfd18d602d8c648bff0c8463245b3866e31a22a6c6a70f8e1a1c0608d4d047a150225acff718e1081629b81ee804300843c2412f87f210e2010c4a7095e16cc010812f04fe1f1c27982710d4e007c00986851d5e059c044412f8ed61e8c10a87a08043081401087c704fe018e02d876a8043006c009806302c21a9c2f984af094e13cc10280ef0b6635341388021061a0c3c757812f0272032c2a084b519820ce46614205894e12bc27985b31a9a006c009806304e21a9c342854d0f8e3abc09c8541096a081461945b38182) (q (ReplayFast.packedGroup 6 0x5c4016814d02f2198c31c826b00ce04b41e780c5168e2c0c12a80a3062e132457240a38146121c24286eb0da609042b38edf079903160a681790cc618e4135806702e604b41e78487090a131474386ef0e6a031405083cd095a159c25285990bb213d2062c12d079e3a1c37787350de61a7c262802d0cce0544243847b090a12241a980c501d203b4085810f087617642cc859d041a15ac2b486190c360b940c389ab026a281a020ce870dd61b4c051804082e305340bc86630c7209ac033812d079e29cc5518a7114d6131412a81711f46299a0b8c56f090e121437586ef0da61cd43888599014217642a883cc80e300fc096845306aa1044023840700e20ce4517407182f219e431c807101460ce451d407182e201c409683cf0d321bac0618e8701de29820b8c12d079e28ec5a380ef06a501c6369812d079e01c4020c56f008235b2038c33914c101062628e8706a61bbc13e8f9e807f05340bc8663025a114c1aa84110c7209ac0238307079e12142448b4b14f62eac5988171014615bc2ee8041148600fc077829701860a4434c869d00121d340368751174a141c5c380710b0a2c3a020c0a302f22d2c023806715da135c02082550e221b5473181a30319177653d802b1575101e203802d005228ba203ca7b004a290a1b3c1dd12690d560b983498bda240a023c38115820e045c0812d079e13247df817902e60e045a6812d08a605342438663090a067c0d68aef148e2c9c033804704d63b542ee417380d205ca168c3690ac905ce0bc814d027e1954757866302e609b409683670bf20d2420382d1025622521a4c34906aa2b4a1b3c151029a04fc0a388b316ad0d5609683cf03122e621a6c14702a2053409f8b5682e7137c0c1817307020d9c0bc812d0caa198c2798eef0aae17e41aa81bb0a5213ec1a686d71dca1e243c9479583c606ac17f479382f22d3453a8bbf133206b40f182fe8f130da437242d182a2053409f814705a11b9652a833917311b5e0bc812d08a6199c0a8814d090e198c242800b001e0c6c0cc8197120209ac73781c711510d3626f836709e605cc77783550a520d321b3c4cd0f110d560bc812d0caa198c7d6417982f2060c2d3899302f20d547d985a70dae05e437285a70f2617641b34789825a114c25287888f2705e437285a7025a114c77785510f13133c3c443558b4e05e409684530f2605e426f812d063213cc333865506d20d523c9c6e508251e46530861b14b91e2e26f84f28dcb137c26685ef09e917c61ab8b8682f305e42f88ad282f305e42d3812d079e2bec5cc84c9033a3efa0bcc179025a0ff43e08afb17f21b941af8bce8dcb0e045db8441033a1b9236bca5506761b5a372c487090a12244a3832112a51b5e1b48be68d8b11045e345f18be205e21e3c45711a10d9e229812d0f12159c1e78c1917321e3c5694349869228d40ce8a38869306940d58aa682f305e41e3812d079e12241d4887300d20d9c5f98b8d15922bcc0d084c51f7d05e61e38349063e05e42b085a700d221d2349ca5506762f9a1e3c37102f10d261c085a7176d05e624384890d2605e40a58bc282f31a4c0bc812d078e1b141c08a8107fe2eda003c349000e0ca2362c4870912052c5c043c78d26121c24483c70c36052c5df43c7878e131c09683cf1f461bbc39a83150d26114c35986c50b4e1022362c487091218e40a58b348d67131c4464693878e05e41ac86c50d66169c183812d08a61e242b3869309ae2c04576802f0f011a4e263816b025a0f3c3498fa3174a166c3a3872f09fa13fc5c386d1161d1a4e26386928d6705e41e38359060e05ac09683cf08a62c0c6128bab09ae35547d186eb0b4e1e242b386b28b4f121c2d346c5890e169c0bc83c706b20c1c0b5812d079e114c3c485671826355430d8b031756135c7d186eb0d671cbc27e84ff15510d660968359153a0ffc6094359825a195432e84530c76121c242848906b20ffc1f38aa30c361acc80d8a1a8d672a34220863786be2a121acc6550cba114c31d8c19090a122430d8a930dca0d6480d835f0f150d6624384850912286c50f8a050f160e4c1ac8be68ae70c8450643c782f204b41e78ae5154e2b7c53384bf078e05b42068573158a1b14184872f0e8e16542ec848708762b4a2b9cae515be186c1e384bf0da22aac2b98637158115ce206816d060e135c0ec8dda82f305e45728aa715be12fc0b6840d072a15cc562863715820c1c26b86b30de23a1c1af8aba8ae72b941ca816d15be1b142b943958ada15bc1ca8acc8d8b121c24484d509ae0cb456045738612103457284bf0e5e1d1c3a8440d89fa13fc56286d1155505e60bc84c3098e30920bcc179184a10340f1812d079e07f45d583e71831103605e812d08a6121c2064179817a04b4229848702f20eac206c5a7081905e6015857315ee2c0431c8ae70ade1d443a786c102f115ce05e812d08a6121c2b984130b4f17dc21d4573833a04b4015817f0d7a1aec39a8e970ae6186c60183e7182515ce09683cf0b3612742b7857303c6148a2b9c487090a2d0c24d8c028a3b1b0408a445d83ce05ec35e86bb0e6a3a5c2cd849d1cd90f1e2b3856d0b4e2b321cac639155d0d9e244887314990d4e743802d0d890b465ab8a5501de2a4a0c4c18908310b3e2f784f6825b0b3c1688487025a0f541b3835309a6) (ReplayFast.packedGroup 6 0x3d1a1a1c2e91016091c0bf854e868332d462043358b5a0cd42bb85790aba158c0964335a00e16b2194c4c302f500260048778864b0024741432380121d8a006c00900190c86004860e86370024281430b80120f2a182c0090cc90b9600488008563002473a414f8012053a14bc00920310a46004878c80eb002403a4277801215fa12ac0092029094600484e4848f00242e0418d80122c820c3c009056105fe004858081570024055417980121a9a0b9c00913c905c60048dde82d700243ac41658012180a0a9c0091db105460048e1a829b002433e4147801239f209fc0091d1104d60048ea2825f002473b412d801219b2085c00902a502ce004857f0165040639185f881db002408c8e7281470e2c4e4404780121de419840418ab21e5201fc0090a1a183a004c04101460024023803f066a121c2448e85066e05445db404180120104051804709123a1419b8a80808300240518047090e12142448337092a2edc2d38349169a2f0c26283e31d0e01043778b350e6a126c5d9856d1115028e08080a3090e002401f833501da2a241a4802d17e613141f1810b07ca2f842b681710875042e33d80a2820305cc051c0ed17cd01b62a885ae801300fc19a836f173200fc19a848708720fec53d83e5172602941e7843b0bb2011c3738b810216028c5d58277090a12242d3810115760c8c190832502d6131c01589cf0b321d1c397800909f601b41a185f08203011c3738b81025a122424389cd0726011c02b8655027e0d0437d872702ca3abc4e040e9895a129427940c589ae1cba051c0c5090e028c21c8b98818b00fc19a80c5008f04bc0238a55007e0cd42438101008e29840bc803f066a121c52180e913520fec5288135086e15b42ec878e81d3011c521817914c2131c0a3803f066a121c5178439087605341f285d914a215b42cc874f0d8206a420c404782f2051c01f8335090e009c0d6812f01d205fc1e783f707ca10ec2ec8381008e131c7b282770ada0ce45d9417f8cf603a2097c03f066a121c09780e882f32b4c51a803f066a05e41fb867a82f32aec1c08339158105ce01f89b3066905461fd8438829b00fc19a83e307b229845318a50828f03a42d3814681db00fc1b5833481d303a41c080ed0d262eda0a3c151029a04fc0a38a3f16ae121c21c803f066a0d341fb8b4b07020ce45a641718bb211c42cc413594c229441eb8a4281d30e04074412d890e12243cb89d082170c141838b8082030fdc21c40ed807e0d9419a40e98dca2eda062c4031ebd028e01f833507f2100c5cc406780163b9a023ca6117560ce45e1403f807e0dc40338173025a00fc1ff8179008e028c0628a5c8147028c0b9812d007e0ffc02380e901da042c0808636821700fc033835f149104060bc80ef06be2d42074c04700ce05cc096803f07fe0ff40bc8791018a186c5b080ef1545031654e80ef16b9011e0b9812d007e0ff432a865d08a618ec05183e7090a12241b4835f018a011c30d8a6d10e22fba062c03f090a0d7c1b480a3091222ec46388c107261b12051c173025a00fc1ff817900ce0f9c1fe838108a6197432a848709122ecc5468b5514a203bc05180c50c7622ec19088bc814705cc096803f07ce0ff4604861b06e2300a033c173025a00fc1f38101159a040403380a301da03a2080c12d02e600fc18d8ee507ce0ffc1fe838102f20f3c0808b4d17862a045d98aef0056019c0cf8350820304b401f831b1dca04d4062810100ce042c0514101805605e4331814d04da05cc096803f07ce0ff41e78b5518122bdc60184c7033e186c0bf845d0d6e1afc35e86bb16de1b0c34e87351d2e04042cd859d0d660d9c2b3827d16722c5c53b829d0142094209ac12d02e600fc1fe80c506b1042e0768173025a00fc1fe86550cba114c28b863b02160d7c5ee410b814a04b41e784890ada185c3a887470e0a0ca418584590ae503b60b9812d007e0ff432a865d08a6145c31d83ff0702121c24284890882282450d832117862a042b6866b0a021d42074c03f06be2b12051c0a3018b0dc401f40a380ce05cc096803f07fe0ff41e78c25153a15b456f84c71ffa1d1c382835f0cd62f5a033c03f00ce011c30d837115bd019e0b9812d007e0ffc0bc83cf06e20d7c023856d0c362a745ae8bd7014a00ac335870f0e16091a023c03f06be0da40b9812d07fa12142448bf317ba1104438403f82e605e409683cf090e00fc20083eb008e2e4c5d5856d014600cc21d85d91576131c2cc87470da6019c4f780c50c3e04945b340c5807e05cc051803302f2011c09683eb172610045d58abb0ada121c21d85d9079e131c2cc87470da6019c4f781090e923a5c3a6871d08d611045c386d1161e0d9c1b18ba480cf2d2c0a6866304d62cc403389ad0779028e0238a4302e604b401f840117560fac5c9856d02f22d2c1e784871576009c26381ad093101c63b9846508ae23b2023c03f014600cc7728071007e03141ca84c502e6121c21d85d9008e04b41e78aa70b32135c0b68395098a0c1c3a3872f081a2b7c19b8a94818b05cc096840115c9028e0388047067228d2038c12d079e13247df81a9007e05cc096840102f22d841f58b550ada0f3c243843b0bb21e3c559403f808e05e4096845306aa104431c803f00e205c401680a316c22cac2b78781066e2d741b68b528147))))) (q (q (q (ReplayFast.packedGroup 6 0x1194414453d863614f22e9c5d31b1e075469b45d383c6346a2e0c031106e0c922d7c2771dad0b7634082dc8b53002419945a7835e068c628459d801620dc1a8459b8cb20a8413745998c92078c79f4581902e089c44a457f8026074c4ae81d88ad7078409645298cb20a8413545058026074c29486830c560bbc1048e6f00961412294d0031d664072283c04b033108a628382270452207a283c813045e2272282c15303311076130812c882b0f7c1a4439386920f8c70c43318a0a0afe30584ba841f09dc208401b8036328a0f2c3e307c2384a0f0c5d30b9e12ea0ecccc5174d075e287812c831737740f18d34827f10f421d841d06d6104207bc1cb041103ce28484ba8187166c0618c77066e31d2061c33b067a3782055ce8f0875029604480151cf60cc203dc07b013501ae27380f6803703bc683401383b2006c03580a51e2e004c0f280ab018630e2055c1d9003601ac052801303ca0da469c8f170672141c69d401383b2029478b806b0026006c0558c45018715fc06a83a88157076400d801300d60da40528d531e2e0ce42838d5a814b074c035801301e60da400d81d905de07fc05581e1014a351c69c802d191e30e419c856b1a76019415f90271a8234f41bb83d90e8a1bac37a88191a89029600981d303b20bbc07981ff015607840358369003607946a9802d191e311419c856b1ab6019415f89e9204e35bc6b083d9074e029420a8f611a6e03bc061869906d61c146ba8441076101ae0ec81d700d604fc78b88730afe035209fcc8f00d7075c09f806b031607620ebc01300362ffa09fc13f00d7004c00d81d903ae079461c8d3f067a0cec69c806b1a75075e6228d69067a0cec6a98d5b00d70d7c035413f8026076400d81d703ca30e469f833d067634e409f8d3a83af137c6228d69067a0cec6a98ebd1ab635cc01c8e5f09de10d44f4401383b2074c009858106da07640098f1706e2006c0eb854b0abe17ec2d08f1904030cfc112822713e60e4c43341d78026006c0ec81d31e2e0dc42d480951da621cc78c401386da323c1b8801b041e004c61c8e8b1a71004e2af81d90a960bbc26f82050a52095413b83730a662c7426583710036074c0eb82011e66004c04181430276012c0ff802302e6349407e89b8840307642a58b1d03a63a54100420f89be132c1b8801b03b20bbc0e98eb3041e13bc1588f4a8ad7006c6b981e51a8503ce00d859901e5004e2a582051d42004c2c280ff02e5080600d8caf08222164113892683c3006c65c81e5195902ae03b80ab1d29034e03b85131d9e034c1ab418b9e2e21ca035c38b0bf5006e0f181e103aa006c6cc81d903a608046c1819d0316379c267836900d237d40358c828317360c78b818b19060ce419e8ded1bea141e2fd83a883170bbc0f88e851bda062c19b86c71bea1bc41b5800d021a37f41ef8ce684030bbc0ff8c8f19063d241008de7099e0da40358df48403137c03b83391bda37ec03284231bf205ac67383d9031104fe1af876c815701dc0b5811f009e02aa00dc1e103b20bbc10281d30a0e1424100854b0b0a132c2af8561027e035478b8371028604ec0b984bb064a137400d819d067e166a09fc5610abe132c03b85850a961424177820509be1ab425d813f02e6173c07f808900160662100c5070a1207640e98201099615ac29e459b9bd231ec19c8de28b0316a42bfc0950dd10806283850903b20bbc10281d30402132c26f853d09de15be391814c8ad73fe411686830b41153e316825481470d8c051450783c207541b88d9103b223c41b68b41067a0cdc62b8e851b2507660ec81e50a9e15bc28381d303ae34a479c84ab0946177c56d857e83b315bc283854f03a6351c0ec8d1d1e7212ac25185df156a15fa2a7c2170ade15845a48371168216042b581d70a9d15ae2b783711692160410b8561168215ac19e8c388ad715bc5a483710b02085c2b08b41116e15aa2ccc1d703ca34a22c0cd3903ae347a2b7c1e303aa078428381d30ade36645bc85df1e7212ac251857f8a22054427a4577874e0cb2035c33d1bf6379c72b80391cbe339c0358faf079e0f9c0848dff1bf2131c34d456f8ae62d241b6856f168115ce0e982128adf07540f181e11b32074c489856f1e66315c29983730356027441d8d97106a1194410456f8062074c10b8f3310d915ae19b8d3a8a9f0cdc69088b7067a30d2283c1d30426138410b45038c0218ea280c62b03191126304844889cb19443308564821f043c31088f28797359c6ae8d631a4635ac22083ca89af188430f8e46893f086c11889968933213c10c886a892b1d0c1474489898e2e3a243c14301a912161b48dd488f70d7c66644719cae0f9c668446b9d1a17fa22ec4c3098e34320e7c559039d115e2ac85fe8833172478241bb83760402206c7570865101e42b885c849b05fc12644038a1e0d5a1fcc6210a410fde6b48d670c4234fa1e5c4bf0c361dea1dec89f0d410e5e175806302590e562b6866a86131d74785849a800f12fc27e8309088215b4398849f0dfe1bdc003438185d21a240c6433f90620e5c1cf894882c731fc19c8dea80bb19d40b1805d067d0d663ab85e286ab132c4a14353853a1d721a8c04f0096042a1a6c11902150d261a4834d1a060f74674434d87a20f4c677434999da342a12cc5fd056e0962107c4cb041e) (q (ReplayFast.packedGroup 6 0x1cb40a8425f856e097a133c229186e0694688423d8d021902116cd811a7e068463d422b8a963ffa114c19d035606a46234227994206ac6b842258c92314c0ce8c42842f31b40d58d34841717b40008146833f2ba410581a7033e28c210ac57d0d49084619d8d4884172ba451e81a1156108060d6819f18a1078e0c1819502a72ba40a941d9910607620efc443160e07da0eccb071ea20cb20eac951119907361e480fa838f118c23088d48317218414282811159057e102859f0c79039e0738c44829f115448340e781ce317209fc13f186a077c61c413f83ba079c62b40f9894212b42d640eb9fce3592073c1db190502ee62d833d1b3902d66cd8d4b03ba3822055c2ed097607840bf8fc2814b144409640a3918a22e2045c929123e2454496808f12490186340863c803709ac04586510cc23952009c1d30026006c0308217045a113c05180a5050e3fe428240a5814601840e980130036113c11682170d0e3abc09d8ff91cdd028e03081d30026006c227822d0d0e085c17784cb02c2142445f87230c55026e0bf86e08117078413540618036157c0b0801303a6022c05280a301360182051c4db09be028a030c1d3002602941778061014a006c2af84cb002602ac3558eef09b6028e051814e8157074c00d855b014a0dc4177808b0026158431b865d0bf6073410081d4814b074c009857305d201840e980130036022c2b98363169205841b880a509ba026a052c01b0ab615840ea8387067e089c108884b109d026e174855b0abe132c35585f70bce3abc0a683971c41022e00d855b0026074c045889f0136132c3558eef0702028e2d9876081370ba40528b5f060619942ce901680c300c4030822a8117074c009801b0ab6084c58e82ef04560dc42b088750bf6026405188f081130524292820c80370224045801b0bee259c00982ef0b6605442a5823c8037022c177808903a6004c04d86871d5e029411480ab12ba08ac00d86170bce16cc759812c8157004c044808b01361a1c75780a5045204ec177801500ee3c1c14f820b083e202a00dc0130112022c04d86871d5e029411482ef03a62574115801a814b04ec343816109da13ac2a58ea101aa0d0c3c1800b202d026e04582ef0112074c0098985044a152c0348b1d12ba006c3168616811702240e980130426022c2f485f70a02259a045c08903a6244c034821305d213ac276868902c2004c1568eaf02ce39ec04585e70c3216642e981af067e057c249805b01de053441a8821022e20ea045c1d3014a177c4b3408989ee02ac05a809b03a63acc09f820900260bdc174859d09be095c035808911e23b4c73781430116149458e857f00d21664138895d02c2170c1c880bb0876008c21980831f0a28b42c080e701d6017c07c805b107103e649686751e761c9439087530bc2192c34588c901f224aa09fc013015602d40e98eb301362c741748089060a174421d40b583a6004c759809b163a25740558069016a39bc30b813b16be08a205ac0890156026c05a84df03a6004c7598b1d12ba16cc11e82e90d12170c0968369070604fa05ac1d31d66083409d8b5f0479026e05582e90026074c0c582f71d7e026c2ce8f108137022403481d31d66244c05586890aca408479c85990caa057c02d818b0aa2214400981d901d60bdc138839105d210ec41a888f0b7216fc096882d0886039405a82a10eba0a4403a810b03ee005c1bf809a8317022403481d320423ce42cc88510026174c21d81af02be185c02d827d083e3a3c416415f9126085440940ab851e004c044806903a63acc1098b1d12ba089430b9021157a0a74055822500260ab40e988b303c6016c02f86b1105e057c4164089847a071c04481d31d662c74009818b05ee0ba4133859d00d60b944b3426783a63acc009818b01120be42b28369038e0ba417b85c11e2e17ec30741c783a6408479c89668113074c009821305de3acc58e822b130a022481081d30026084c1778eb3163a08ac4c2818b01aa3c5c3b08d19029217ec0e3860e84571c7c2e04225844a08ac1138898844b206c11288128317074c75980a509ee01a40c586891d5e04ec0b3820d09be17fa0c5c06909ee074c75980a5163a004c0c5808989be3bbc04484cf02460474214418ba04213dc0e98eb3014a004c06a87611a32052414e82671166062a052c1d31226084c3448eaf0aca059c0348369014a1374307466585de05442d982088cc70bbc106820905620244354465d85de18b410441c782c2133c14581c7053a078413741e3986e078c6384633821a30da2ffc1d31d662c74044420f84aa083a214c2ef0026183c2ff85fb13d2158c04c88f1021616cc214812c8113074c0448039014b074c30785ff0ac6029228ac16716bd13c628a84ba814b39ec052800b1da5113e2278633130a0ba4278844e8cab06ac68746498356069468b449383a615742ef84928a030ba403b85008c5718ac7fc812c8a7b132c29e45018bbe0c12278c50109e118e67778f50853f1ba430b41d59e32075414f44198af6106230cc1c90c3107362d98077039a0ac231bc2ef11e21554316c5b30561006e1a081e30036377230cc5b30bbe0ac230bc5990ba603bc0ec460f9e4a078c714460b8cc2194c2fc460385d604b415fc135057d17fe7a581e30ed502ee1dd80ba8be3353c19b8d588bbb) (ReplayFast.packedGroup 6 0x84a03ec0c109c209cc27684eb0d0a05842ab80b10bce004c10a855d072e0534096860904ce243c36e87611e2e03541fa85fb00fa0524370829708720f3c043829d039108562708b5904521b720d7c4eb0d0a05842f680b1007e156c12a852a81c7038c19141a3842a06bc0d18c4f066e313213dc4fd0f29083e19b8c90834f13fc0d341cb886a083c79140c181820bfc4598f35087602c42b0855b0abe1dfc43a40c184f60bfc27086890582072c0604237846e1d1213dc2ff007e072e21d8f3504f505ce270853702e61d84109417383962d242438172865720bc1d98834839337040e48c608647025c19541c9839234bc2d58dc283931304014831705be1bcc28e8d30814b07240528abc85ff099c44a892d10563dc443042d3818e04640048022846f3a6411b42d1805200bc61b427588ca0f1a10fc21f1025069e2618fb50301063e13b83c4828f133c77740fd8a96063a058c03f034e13ac07e81a7028e02c210bc1b3039b24b449988c90dbe24820a3c4ed02c213ac34281470a8a06ec36c41478d0a0b42058c1cd0b4e069c0b08685007e02c4088860b0bf2091c15e83f50d0a172417f40b1834e13b4058855d0a92103c4fb88748163069c2f2800109da05842758685042e017c1cb87610376051c1db8541016210820a3c03f039a169c13a8b5f02720bec27081a70bca0584000868509da13ac02f81bb09f6051c30482170ec205342ab82d305ff39ec04542d3879e00fc0e980df085e3aac1f682d30312322417f8e14842b068c0d78c4a839b069c275803f039a03f610a855d01fa0c8a10ac4ed02c213ac3428b5909ca15947688fc3042a17e2191c68502c204442fc8247057a16e40ca40fd8aba060c57484ed02c213ac34285e50646095402f8397029a08fc37082011d4204ec0a48b5f070a1b3407e8fea839b069c342803f18da07341b48c6d1af606946ea8e79067d07366ee816109d61a140e98dc9083215740e685f906a60af20e6c00109da1a140b0855704aa073437044199b920cf46ea440f82c213ac34285651cf2106435243538a8a13b434285570672373c0e685f90b9215da0e6c0010bca0c840eb8d8d0b1211d46e941a7807e1544242818b09a213843448b5f05823bfc09d80c11dde137c25e84cf01d609ec0e681a71c523c941a981e91d410d4e17d855703a6065c03386770b9a05f20d3d02713d22c1c0d383531d1d07362e18b0710e903062a8803f0316134477f85c50b4e136c27a84cf04f63cd406088970eba07342078926890b1a4463684f509ba373c1c9833b0909058e0b18de48b9b1aec74b85cc843f226410f88928b9b0d741b58e9f0a4238cc30d8e348b8b062c7f0827a8b83250410f891c8b7f06a40d78c3e8b73070c11f42798e6e09e22d6c4cf1ec511ae261846b02f90d3e199814b009a0d3a2d5c4fd05fd09ce13982748b4b3de40a54107802e041a2cec5110c250c860ba821685cb19642e282e4842f0c8402f415b8a7e056a075c21701d606bc10b4599871a0d0604b8f108453099c114893e85a70d041698d7084db063425d41e183c209b211fc4df047d10b62658eee820f0054083835084d30784134442b899e1e2a1d1cfc31da109fe2868511028d09e6794843084e709e44568273115509e613f8279135d080678880170841017e2f585e5029a09542da403f80260804009890f0026228402f803f050609e4088860b0d0e091c4b7420187aa0e8a0d3ce810b6e10ac21684e71e5100fe01f844501d706a4620403f834e1a140b0819f099a179427580eb0af21cb425d85b5063600fc4b340eb89d61794266819f028e1a942a580eb0afa08a47e18ffe81d7133435280db0aba15ec68080ea834f069c2cc8200834f31040d38d150b3313343c54581912a3dc4415435386a623c22bfcc6f0c3631c2285c4cf128511861418687048e2284487827912dd0f564508473121d0e8e2228c6c829f007c230814e86930f8c6b541238c52063208ec123023a042a13ec4a11de509ee430827b10c2247c13e8894853f0a7c1a483e107a908d611a889886130c24208427b850a09ea141c973114209fc48742358766226a0ebc50b03ad088e415892f074624b20c5c18b112a248c1418860817302b405c421d843a24bc41582231229087610e821b046a267210ec85f043a211a13dc27b115515ae176856a8ae7201479e44ab91e23b3c32244a38956128c27941c187a2392a0c7c18f0381054e7648152839b0f3c0e64505850e3f82280c0271f990e5e342839689e3004c31a405d873e01721b3c4c306cd0fd625183f48927004c75d430582c21a8a11dc0130475056e0ad87648373004c0dc40df81be16920a9c18302a50b26174830481ff03fc1644239802608e223ac4c10c5d0ade2ea8672838b0adc23a417782ee0712231ce131c2e0f8467542e582c20b92227c5cd089e24ea22acdf71bc60f8c670444f9066087c48c4429835632521e1c26b1c9a19c2051c0a30785105631c84f487ab0f5420a8e10879331a40d58d3281371a140bb855b0135028e051827f050a27e21e1c93d12be0a0c44d43bb88760eec0fb43939b9231b419c8dce80bf017c636408f929a251449b808f12310e0649683b312450dfe12483c304950d1e2d586a485cb1a9427842a1840a1cb42f78ee8853f38641c98cb306910a761a388ca8503))) (q (ReplayFast.packedGroup 6 0xdc4000856110ea13742af855b0996058404e80f304ee2d2421080950472154c19885371d9d02762b08f4b0002004c43a84dd0abe156c0b08557040e0474095876901de02ec0f9809d047620f4367852b0d72095408a8c890702385a04ec013013a322408a86b7000a0d8c1e3411d89960a72077cf4b0026381c08a86b7000a2d246d181f302de0d8c716407789be08a2035c4d307fa1b62029c4f71dde016a01ac06918be014c6db83cd00d600d469680531b6e317c1af8db506e236f427e804080d7014c6db8db306760dfa029c05300d500ce0198e5c80a70d7469680531aee0da46d881b90d763a5c35b86f5033a004c1bc8db516ea0dac6dd83df0c42119c22d8cc71b5e3e340928d8b03d22362035c36d1b79014e22c8171168a117c6d98053204e01dc292806b160e16dc18e84e31cde047458e85b303d20b240a8840f05ba13da03bc45f1b66014c26f833302e2004c6d68e8f033601dc0f480ef12ba331a077c0ef1141117e19c833b1b620da46db417182e211666478c5e82e311646de83711b620cf40b844599b5e004c69684c308b236c41b48a6f06de36dc62f8dbb0ab2009c0d586211d4d11661bf845f1a5a00bc2618013035605f435d84f71d2e155c74f84591b69117e6d78d2d00d2317c0d58db90bee36b417182f3124511661ae835f079a36da1bfc06918bd05c61b68db680cf019c021800b01da047c0b842bb91920aec49141f78eba07dc1bf442d9dbe092207bc3bd1db610b428486891d660a1c0b084cb011215ac77780f70b361682216ceb3050e10b4104444388022ca2089c1131e7501864fd8060852f349c14b443f80d2016a1eac719062d080e35482030259036633a88a10bb2036441f88a107aa1e7a136c681099a189c293855b0a9e09b2210cf170bf50ee6375831684eb0164142891683ab0b841bc803c838b07140ea421984ea234c4b089550772086213ac27508ca11644ab83b912b509d646788d5077209d220ec6810c8618f41b589fa883301a401f441787a2043219ac5ed0669103e78b85550839076658381d887eb0dac32140c182fe030409643ed88821dea0d2c1a51f910f3619e8db087830f0474743c98bda13da047c08f129d0f1e62d816f19250d5669181f31a2508b646d83548433117c232895883ff08640ff4185830a08b2059c0b310820f32082ce9104ba04120c2c1851d610ede2ee88f8849b14fc0ab4249849209321d9cea10a0e082212fc96d11ae259412f8968874311f4240848314050a962df83c8838b0a940e28960873b086c4d341938a6e064a04fc15d013d086624f86dc83ff20ac42a8219108d01ee0ff807a81db0514076417382e63c621c0c4c70a01080e286820281e705d407943438d0e0d0a003c3d3000d0cd6266833481db04dc07642118be235920afc67f02bd053e21f814f04210d564c8898d08be2372064c98311b211944be40c78192031c011435388ca275a197c8eb11de105c443420384062e52195c4ad0b9e3f0a194c3d71ff90c8e6398c6307ae31aa090c5b70c8a0482187c371032508e6813838b0471064e034819286130fac7f7430581260e32175c9e307420e7442e424985d6092217fcde306f234fa0cdc20703350bc6184843685db23c41d441d9888607620c9c36d032613da11bc40905ca0f32103c8f1046d0256806809501320cba081c3050206081a11bc237204e12847ac42d3823e0b4a038c07110c506960d2819d187d0b967f18412854b071c0ea4207861e081a14ec237160d0a5e1e280fa84cf2a2c702410b82161d6a11cc9e91d02066a11bc8f1204e0c148028206815b082418282070cc2196c18780ad1fe508d61878e6e832717dc1aa887482432c1c0c98fff00960e3a049c0930eed046e32884b88217048408d810a842b19c4137415382a6065a0e0c1c1101d07b67308b10838307041ee81ec8383070470b41d583aa253a108c90b08b624120f6c3d31c19071623388d2835f19d473886750bb5048e09183828013002408580470126008a0d1cf270a41067e2908e8d065105ce0b98211187505ce19b833d187901d603a8e9482cf02b4148413f87ba186c11b40e79d66159206ec6a50ac90306152859c8163171c172407d827e039a02dc0c10d0a13ac02d82ed076e15042e585051e6a050409c814901ba16a406a807d0a92157405881a30db902c6133833f1b9901f63428161072e0a4202dc05b05d20bbc0cf86dc80b7030403e80b100b6156c29b803f0cc6084a02dc0b104e601f415681670a921574133833f046a31a402d832a82cf0304058827300fa0ab434285650722099c1c040b180fa03043428eaf0276059c06a81730162156c0098229035e0ef429a81c8835f058403182c108c102c606086851d5e059c0aa807d035e13b427585d902c202c42f38229105607142ae8397029a07264998921125a056c46441c585e205842ab85651cf21a947598fe9067e159c1608eb7112a016c6438c9b1932313c61f8013005e08e47b38933124223243c081f307c607120b9c0c10d0a3abc09d80d500fa05cc0f683bc82e703043428eaf027603540b3807d09da13ac0b080b10bce05cc2ae8397029a0b6c13388951056016c62381e918aa07cc48a417381821a1473c8267067e40a4634407d81821a140b084e100fa156c0e487610a1205cc37041c98a6e) (q (ReplayFast.packedGroup 6 0x120c23f83630716261c2c283731e1507ce0f98c2306da11ba100cba91cce046a0f9cae308de080435b86f5175207ca100c201004e130c101c013035605f2100c06914bd07ce1ae8bda83db09cc1c2818a83cb130c786817c8003000419241e3800209b20edc0010669030600080c081670004059410b8002042a0b3c00102cd063e000818e81db000407640d38002034a004c0010011075e00085ae820f000408340b5800202d20eac00104fd073e00081d68137000404d41cb80020a020dec0010add011e00080468373000418d41b580020c2a0d6c001056106460008290831b000413b4185800209520bfc00104a105e6000818c82eb00040bf4165800205920a8c00102a104b6000812c829f2d640ff40ff8d960a2202fc05f121a00fa02fc4cd0db207a40a7805f0b6217b42f580ff019e16d42bc857b0afa0cac0f1827304520e2449340ff800213340f4805f0b6209fc7cc80ff0b69053e17185b080bf16c40ba8001099a109c323805e803f053c46f801f14261194508410387be040a011c001004505c632c82be82df0314777409180021a242a580d50b42024410140c7886a0f0203ec54b0606031c432406f8a923cf42cc404180de339c03e8cdb195a0da4670816f02e2337c27e8c8f008230a20b8c07d06be336a0b7ccbf195a067403e8cdb06d233840378ce7195a0d7c0e78cde80fb01f40348c2880fb01f4656416b80b608820a9c1dd1fad01f619e8ce100fa0dac672407d800205ac00981ab19c60cf467081531d6608141bc83dd079e00f419c84cd066a337426e807c82d700040378ce7067a338400981ab19c6045435d8e970aae046c66f835b19ca0de41ee8521079e00f430a833482a7074c19e81ab19c2338c00081150d763a5c0378ce706ba0de466f83cf16ea18541b5833519ca040e1ee803c80df0dc4037836d19c101be66d833d066e30a445b8cdc804306fc081400185d20bbc3348657042608840108369000201ba0a6c4df0745051620d8fb081ff15f407f412f859a0a3a094c46303ca0f7c72740c58bee025203ac3070189009603a8cb1004a30fa091c0030301019e00080668237130474f407b809601ea079c11f00020d32076c1cb0825017e266805e81c7080476840d38c62048a066c4dd069d031e0ba8342817713742d240b5899a0c82054c59f201d022e15d893280eb009c0158c2a80e734cc1bc8dc4809f3c5c2748f3c807b3424027803d19f9013e65d835d19ea01cc6778069186200a403a8d0d009e0ce467984dd06d6342c009808b035a13dc2fb8cd8811713f4260817d06f21adc35d86f51d2e2dd414f845b08360d141bb832c80fb18040974075807a0db467e403d80e600f4677407386d2133c67e807319e6013c4a1407380d20cec618404f997601a461881ab0026013c22e802702fa1aec74b8d0d0aae01cc74f8cf480e701cc1af8cee80e701a461881ab0026013c22e802702fa1aec74b8d0d0aae0cf474f8cfd06ba33d2027c37119de00f42b08cfc807b0cf40348c3080470ac40a8803e803b3f7c2034015829209ac283400d806e39ac006840107f60fac0b08001006e0464092811f1dee01fc0bc82d3018e0d4400a84771f96046c29685330a720c1400e887308761b8c33f814d0c0e059c2fb80bb042a35e404540158002047c08c816100fe031c1a8803705a60fec0928ef702f20ffc00a805b0bee013a00ec63f0819005600080f3001a0ffc1fd83750002047c08c816100fe031c1a8803705a6049477b817907d6005400e8eb30609007621a83cf02c2034c439801d03da113432c821502de00f405a818503120fda00ecb0908060ac200ac00d07fe0fec1ba8001023e04640b0807f018e0d4401b82d3024a3bdc0bc83eb0876038c31f80d310e605ac3aa8843016a01f419c8170801b003401b801d019601fc006c00102c23a540638119023e0d4401b82d312ba0d7400a800d07fe008c02d804f86123ccc145402382c23a5406380010232047c1a8835d002a003421d80e307510056000800d08020ffc1fd83eb02c200dc2fb85f30bce013c1d480730046005435a82d31d660e3a011c161006e0334054807500450336000803702d6007403ac07f019501ce0b0800102760524039809700e9013e000836d02c213ac2ae84ed00b6180c2818449014a013c09d814900e6012c03ac0c700e9013e0008e6f02a60054027816a814314cc20e403d9306218c11789ea806b050c076400180020644094819107de2ba40f982e1007a06e435f86f1099200bc10380130322049c0da81db0cbe195c0a280a1019a00d45be81bd05262c947dc8f97184218f42288ea90e8903361eb837881432ba40f982e1007a06e435b86d300022db40f981b5166e076c6028191024e197c32b8145006e0fec06680a104860a4c58a8fb91f2e18f423c419183b608e460f81f30026081c170803703aa0f3c1eb8190847307cc1708207007a076c57481b90d7e1bc4009803703aa105c1e783dd1ed23012103c0690a3d07ce72b800083b73ea4000419b880210f20c8cf6917f503ce265900301e613ba0b8cde91b3e076c6ab416f92ea20fc4b7897f0c4a25e208ec11d1396260c15789bc823b185415982b5057226da079c5f30bce14f206cc86112fa03644bc40ef876e23da05dc07f0b0a0644063409d8d0e0a1c236409580d2) (ReplayFast.packedGroup 6 0xdac1b48009072201a401880b1003e172c2f48ed100b5007e342816109da13ac281812d072e17e42f186091e5a07bc16b809d05ee3b4405984090382007c112808e816300c4342816109da13ac28180b1072e17e408c81ef07660a1c16b411982c200c427584ed0d0a04b430483970a0606cc0e186e10b06102400f8227039902c62768161057a070c058410780621a141b5816109da13ac281855d0102021404383690bee06b42f380630c1201a402d80ab00fa066411f810703d20b8c0b4407d89d61a140b08671070a01f40608fea8157065407180aa81db1a140b0854b1cde0e5c0524009823217dc08c800906d20e9c81380ec82330e9c8138369116e016a004c3a706d60da43428161001103b62f78e8500b5002627584ed0aba3b4c0a581510bd23c143048017036a002407640478d0a04640b0803909a6397c1b4835f0d4a0fc405d842f09d6011a08cc1850af6152468040cd80261d9c1bc8e051c2a09ec6444047828204e40a480cd008d02ce0b0818d09761824288876101650446081837881f3382c701833b191903ce0b082d502e22cfa066c3a715a900662628d2a8017006400584cf09ba142c74d8e5f0d0a182c088877d037605fc1d380cc81971704118839c816f3a641b340a786fa0cb204dc1610d49019e00989768007000c39940658c6218a40964033887a00ca024c01300910146396824680933b0c04386228067118c09481031a0900c6342816109d602542ad83710bee179c1cb81b90b0a026c21f80151cde0532008c4cd030a12ea001c031099a000c26e801100ca01ac2f6854d09de3e84033836b009100460198311002200c4266800309ba014427980310bd600cc18885570aba058402281850dc2143c00982011799014600180330622137401884cd09de155c009820104d901262b181610006137401884cd090611fc23e835d1cf611245034033800600c426e83828007000c55f8003062601440018bb5006217b4266803305ea2ec2019c003176a0c4c1b48b7f006217b426684170dd61c14024803314fe2ccc20084f880cf0dac018857b07d2106c0a28221078a005c05b8efb01f20cca032c31106d22e5a028c36b1771002601b80170196014400b80370232047c004401186da3042001c00300222e5c053835d00ce000c03286f90dfe30445d48bcc80cb000c19c822f00c9029e001831080cf000c1b68310805b009c0d0817c800700c4033802d000600c41b68b2718022bd411786f90dfe2ea41ae8bc880cf0fa42b8402d8062000c24583e900590046001803109a61b641b483f10915000e001801106d20c42008c00300723ebc0184003800600c45cb806714f210040084067814e000c5cb90350e0e1a3c117806715d5029e1e78011800600b45cb400380060f44008831106d63032008c00307a20f6419c80a700223b7c07940a78a860dac52b401180220dac54b402d9f4e00c2001c0030dd61a343828339045e40d4053400388fe120401683b1075e000c24b831681e7110c018402d8e0e1a3c19c822f005a029e032822f006217b4593819b14d1019e5938030805b1c1c347822f067200c4032802d164e28da016c7070d1e08bc018802d164e12ba016c02d0e0e1a3c1178c8f06da1d1457f406594a6323c57c404987b240d2022c4cd0ac6082c021c17909e900ce2ba80a7073500c60188369042900c610a81eb03e608e40188033079e010c5d18b9d07c229e455c80450d6e1cec3948b64808b1bd41ae8ba91709010e01983cf006208e410a81eb03e60f741eb82130e06306c5fe8ad700861adc37a833917522ee41108bd080871cec3948b76806708e401980310052010c10a81eb06ba011460d823b17a101160f984c5062e1bbc38d86eb0dea07ac23f847d04a211a45ea861f06962dec54f8b22808708e40198031005208540f581f30086012419c8705008a0e941ae82551d0e090c60086f300ca1b0457f8add03421222024c033006200a40f984c5077101160f581f3177209445de404383d607cc54b8251153500ce11c821503d607cc5d18043173900c611c821503d607cc0188ba3173a00cc021c44706ba2e12019c031148208e45ce81f307c20f4c5cb8a7900662e42018c23903e600c41ee83d704261c0c52b8bfd00673b540198045008603ca018c239042a07ac0188c1b15ae00bc11d8272806307ac0f98049005a094452d81eb03e600b41288c8f15fe00c47978bbd045e1a3429d404980ce07ac0f98add14ca28cc1ed8ed51f661c5c0248aa50d1a08bc55f406783d607cc01782511536296c0338ed484e70d745e84251898a0942136c35d179909560f984c5062e1bbc38d821504760f6c5fe8bd117720884606425187aa0f6a121c1eb03e630445488bcd005a0f8c11dc6fd175108e61b5821583e6085411c823b0916090c2a683e307de0042121c36f042908ee1eb823a8473085411c823b86de153211cc21503e607ac24784bf094e00bc18b86eb0dea2ea41b0848c842b07cc0f5848f096208e411d854d07b61c6c3778214847712c411c81eb091e07cc1af8447091908e60f983dd07c215341888e57002108be2418481064d088620d837b074107ae0f981eb06da0d8c1b98371095212342a684b106960f7437a86eb042b0434253421387ba0f8c54b42078f0a24f410d89a483d7004c1b68b4903d6)))) (q (q (ReplayFast.packedGroup 6 0x152c1d940b18d0201842b285a3068d02ae496885d043608c44cd85c31389029e26384c31c8d02966c48da71ef638ba022c55d0089027e32c852902ce09aa018c05b09be008c0e9803118e202940f48c61186e027c631802f0aae31cc30e8ea50d2900c6298803100a5029662a802318c613040e9805b09be155c7eb873f0de2027c04e8632813f0e0c005409d98c631cc19183dd07c631bc1f78006813309f478040938ca63f9201ac03513de0a9a02bc3bb05c901361f28b4f095a108c7b6804d0215013e2fb8146808f02542ad80668017002c0348c6c8017015c63686910016372419e8093009e3752005cc6d06d2375419d80211b9e21cc74d8ed3008e002a049c6910672250c6e74091813a388a047d025205102360f3874b0e9e1b0439d872b185d017601581e71f5500e60ee81a680433ddc1af803906d2133c06d80211cca02ec74d816100b901ee6fa861b1be5017606f80928043036c1c340158bee0162007c069001e1a242b18059031631b46ea8015067a372200ac00f0ac60164344818b1baa01a474d8fdc801f003c02c802100d2016c26f808d0286052404c807b002a1964155805d00a50236007802100d200fc02c854b0ebe02345af818b0d22014a046c0530272017601f80eb0d2201fc0f684d10391008600780590a9605840348e9b099e051c81084f5041a3c5c114826909b604ec0a48b5f086222cc4308929112a2494424882a801f152c0ba805d011a00fc124800f002e405c03e8021049502362a5842c80bb01a402c854b02c2408402e820d00b6052426781e080bb00fc04a80590a963bbc0a3826304ca1334096805d037e14a40f7405d82ce06443ae80fb017203ac4934059812a00045ac404f8002014a003c04f000e0dac667404f800e333c1b68cd300b2335466b8cab199200bc0038ccf06ba333427e8013009e309c6478cbd033a0de408881e5079e18540ed4059800e0da4667400780b2332423d80591992133c36c80591992001c2388cd2800f01646648007007a01ac669400780ba33541e780591992133c2b6837119ae13f425f861b000e13cc2ab851b09ea1cf42ec864c800f016466484d509be001c0b68cbc80bb01641b78cc880b3016419e8c2680b30cdc45b8cca800f0dbc1af8cd5000e3332027c013199206ac1bc8cd3067a0ce46678ccb09ba0e0c26e83cf084a106c053808e805b130c01640238026008c0278009121d013e027855709ed013e009890f002601744bf80131142008c0048861002620fc1de80230012016401186890722039c02786aa80b3008c34480091d660164162879d030e13842d0817509ce099430885d680b3004c4c180230cde01640098689058625f4064827502660a5202ec0230012004c759805d11b201247ad86890a2a01fc799828d01ee0ab412985650722218441f8971077a260c450805902ba19bc2fe80d912fa1244308811304ea0b6407a87250e4202442c681310d921b6c0c181b1053200ac77e405d9db601740118013088a20fc00986890212086c0558ae112fa0024009809f026602344c482851e81027e004809f0d2e1c9c79d886080bb008c0048013114e20540528159114a19d402e88a3011a0e647e38727088a3c8202ec4ab063e0172055c013074e39ec78785170a66097a052c0130e01013e009804f15c1018e2148d648047004c311400980461a1c0528eaf027602ac031806900120e3458382288013018c05580a5004601a41148b0706ba0022011c0a50156018c05883a7004502c6478868705fa15cc2d982468047018c05588f10d0e029417e8069094602c401182a3157902c603188f10d0e02940f482fc814b018c14380a51e2e15cc1ae812081573acc03185550a921984034868701d2029417e82290582372c0a68017049d029603482870bee3b4409540638d0e02cc17e80b11ca2029403182c109da0584275806904523b442e580ab0aba0074152406382c201a475980230e5a018c16d40a58162029400085c2816702c40528687050e02cc11580010ac902460488760816717dc034812a816302c47b08069075221cc0d29027085621d2058c069075202ca052c0b1014a01a418780b390e60a92058c537014a01a400980c515c20a92052c5610751027607c833d041d023e7b6841b002e075c2f984368107390c30e8e4480ff09c4043851500260a0a03ec4cf087d019e39681ac8097081c24c8834803f131c2b68ad108821d1c3a787050d82048c1da40118026115a006ceff099a1a040f180dc80130e3c3228340800300441b5836900121a140b0855d003e019c006876101aa050c09d800100b6008c2f4806301490036018868502c213b4275850300d2008c32c80630c1203b4052813b0096141c181807d007e0054063849b08720034208407d89da13ac34285f704ae03cc08e816280cf00c4342836b02c213b427580110aba007c1b4800900fa17dc0a885e90c12023c041807f0bc602740c781c100cd0276204818d046d023e0b081510c12140c35a86e9032e004c1168225121d01f6008855d06d213b4275868502c210640d685e700c602ac21f401f8bda17bc20c401186d200c43428161010e021404084eb09da157400f85ef002202d42f280450c1a01f4342813501c610fa03ec685026a0594275807d0765007e083855d01020214043835d074e) (q (ReplayFast.packedGroup 6 0x35a4034802303d20d8469183150046074c2ab80831ab900e603480bd01b2008c0e9855703d200941b7836100a200e46b48d5d1a46020e23a81f106aa2c1c0b9403980a2008c0e980d90aae25ac0418c9900723162041c0510992008c0e980d90aae009c35d8e970102391c00d876a80f724cc01fc03f00f5020674f80bb1b4101f62c9819e80eb3f5410f406d81b21592033c31500ad019600d8d6a80c70dac713405780a2013c0168e5700ca018c02b8df10c3e38f2032c06300ae09146fb8371007d015e02b8063880a16b202bc371048a01563218932807f135c041402d80a2013c01682451cae39042d683cf080a0fcc71e8e370ada00fc1b88e3f0b2a1d3c3608e411c7e12fc6b2801302f500fe2ec814680770314067402d80a2013c0168e57099e01a401f82ad007602f409281e9027a02b40ff88c909a224b408b8932805b01a4018806f015e395c02a85d900ae142c49780131aca361c70f8e41192a38fc71b80a7005a15b435b86bd00ea1cd428c859680af17d4267803100de15940b0841f0d5d01562a8803b099e0154037809b092901560188023051e0b0416682cb043a085c056404f80a201a415281a5009e018a029c8b7160e05aa028c069011e321a023c2e3008b01a414385f704e2023c004892d123e20ac44a80d7073e32547c48001125d010e2de81ae806300c42f78043099a13d413e80231dde3c5c27a84d909ba4084037858701ba07bc042806d0c9e1a0c0e88143012e0a2c0bb82a680870b3c02185ef099a13d4804827d0062081403780b0808700c42f78033075100c62f784cd051e0be406a8098803701ac00d85ed099a0e0c81084f71dde09f426c84db030e2af47cc80511375006e00d80690bda133402985b101a601bc02a401b80d217b426683fd09ee014c2f680650065002e005806b00620f24005400d8086137c023800d0e1a010c26f800d008e011401189bb1e2a2c1c02b8eef099e21d42a890211da23c440708017058e05847f4824f075a006a02bc043001a137c0238045004626ec0b084ed00ae07fa022c161008a3c042a28080808f058402386aa80870034021852f0045010e033855b0a8e0e0c38a836f087e019c32d86810bee2da40214067801a0254044808d0a8e3c040308067011a02242a8807d0135023604a800d0e1902260b0872d09d613b404a800d0d0201a438685490a8a011408080a902be0dbc43a802313ee0b3407f408182c21cb410540499d1a0602022c59f1e010036022836900920032028c369001b014403480d3001a016a028c36900a20284034805b00cf04bc01140498046011426f8383058e01441b485610aba0584340836b074e0d7404280810142293c77581e9059a08fc33883ad0786034404f82f0808b01440b0855d011215841b480451dde01a4266802303a60584340855706d60e9c1ae80850102181477590270bc608dc0c781c101990116011806700a201240228629006501262b083f50aba07a410482c700a2019c14682b7059a0da40b0808900921584340836b074e181477582370296033c05c844e80cf0da421f8369001e15842ab861500d22c1c01f8f25072638a40e981a9033d01462b0855d02c21a04396805100ce01640e58069041618ec768836500b5022625684b3094a06f42a84071904220d4232883a80df0dc40c9802280db0e341ae838e80af18043418eac80ab07bc011403581261d0a019c28d006a01540194035851a036481080230b0e07bc12e800d002a00d40e885630aba041406040558996157c20a88f5051d00ce01181ef002a40847cc80330cb2097415381371e6207fa019c1610046161c01a80850ce2021c1b5855d03de00548108f990ac6041402a8369001a154477f81d304e203041378c8f10c200cc04780e30f0e01c47b880c680ab00d41b4800d0aa23bfc00a8037074e0dac062828d13de033c77181d900ad00d601181ef002a40847cc89fb00aa031401b803480ab005402a8271160e01a40368089003901b605581a50b02218202ac4e5001a154477f827100da0f3c02a80ab00d20a3c430868906023ccc0478155027230ac64d8c95187e326463d888f021e3d4c2b4808c80ab0154037801c80ab008c00a80550ff20a3c049856480ab008c0f7801520423e64042828f0d120c04034828d027204ec02a817681131fe473c406d9eee01a421e8874802b03242b18561072201b400a854b001a008c0f781b3037e036c1808f330b4204dc7778089051a0734130812d1d8e0dac1b480df00670f3c01940df90c2137c03485630ac20e4473d835d010a17ec22580fd122209e41d583bf044e0cbc1a989d88113008c0648561002a158c2a580db00d23ccc1b4806d0112074c2ab835d006e39ec1b585fb01be03341e78ef50381038e62181fd191503363b380cd035607f464440df88763974308843281b314dc011406d801a133400a806c801b008c1508551001a157481086810a6a07bc05084cd008a3bbc30380d91f31037606e81ee801b14d40b0800d00c1037681080431dde181c78b8f988193036c2a586890b8603242d040db802a0a3a06cc5a1051d035631480428193132c0b740658bda0e0c13e84db09b20192063c8b1110e119445a407b80f637da062c087004502ee261815280eb05b403a4027804e080a05cc3cf052d02d610c81c48167) (ReplayFast.packedGroup 6 0x31aa01ac00906be318a00bc00906de318a004c017001231c200bcc37002e00440f381fd062a00d200bc039186e00f46378a9f18aa005c0058c72807b00e428b803d001630dc1688c73021a1bcc360869500222a7c25a81fc807b00f418a800b064500f61f78039862a004c0038c3718c6002c4b58c72806b002c04e402f8a920072005c031001500b606c85c2803f0f4c00f40098012036427b4025801213da001c21d000600240ff803309c1000e017802d0006008c01281ff059a24ca017c003004607fc16588c8805b000c01181ff05822482012c0030012218444a824d1259000e1568009004607fc16582cd05822184012821b10a6218c41187710eea205c239885d0cde11940ab87250e420964078830d0db6000c2c68591017e0a6c5ad85bb048206dc0fc4025804607fc16082cd059623844ca89a102b6266a001c5fd05ce1b6c00181f505350026012821d005a0114016802f0366002401182a909a20bec0128223039900be016800900460aa426882fb004a23c44a5892112662324403892c805b08cc012c00101b20094004814e804b03643428e79067e001200dce171b3a353c1338cea803307740248366802f00bc30d83dd00490046008801706d231d200bc019005a011c008801306da005c0f7897f05da124a00bc3150032081400b8c85003600c426685eb03aa058c26e859f0376017a00bc01100320db464180131872005c63085f718fd005e264802f0352045435f86bb0de23a5c00b402d8002004200ccc39002213dc2ab80d919061544009836918ea00bc1b5835d190231e427e82df027e0f3c7b98c84802f005c24e83170b1e148a00bc0110f020dac6404011987231ec00b8c75005e00d4641802d18c200c46428039190200643768e97002100e600b8c7518f600d4641802d18c200c4642836118f2004c017896b008200dc09384f107ae31fc72e8c7c806b01bc630802d805a321400d8c7e805b06a400b8c7503120f741eb83e3018631fc6408c7d009a010200bc3711906004c63d855909860d7c63c8e9f0e821b040168c85006231840d48017171e0102016c72b0082005e72b8c7e801b10ec21e80d9001a0dd42e18079002e106c00d81df083e104200bc689087617540e780d9122239e41ab400d8d1210ec2ea83a70aba40842a8800d025a008c21d80e50baa10f416080170c2609bc8138910802f3fc40fb875d1da6104400b86cc8053036473c402781b20baa012c0b70e8900160348025000a036401182a5034a005426f819504b600d40ff4025804e009400280d900c20dbc03d402580d20094002803100d613840164027800a009c018801b09c2003c0ff402780a2008c0e9802706f20f3c012871300d200a44b587091f160242014c0d90046014401281d3004e0de43898005001a115401485f710c2155c67d807d007900a627080870115009e06c8d69000a009c018801b09c2003c0298210804f0144012802303a6155c0138d6b0052187480081a28053001469f402780a200941a48cb0804b00a403380d9004e006c75b802300d20144012800503a600e43a0873d0d821cd408a8d671a7e35ac1fd861d065205cc7c58d628073001401181d301b2155c08d8521007e0d8425b402981b2008c01380690036019c028802503a6390c6b48e4707f60de439c83d71f1638e2013c0d91c7e019c028802706c200dc01181d30aae38b408d87410d8204547a58f2f0421009e71e8025804a015c012805100d2013c002802709c200a4035802d801e01d2014c025009e00b2013c025009e114c00280d9006200a2012c453000a036401181d30aae00940138039006200fc08183792002068c6b44039804a114c00280d90052001401184e1004e009418a845301b2162c00d84cd13f6003c11e804b010e222403881c5081615ec05a809b0416010c0654027804a0c54229800501b2008c0e98161006e009c2708039003613344fd81ef0b0e0dd4007823d0a26012c0298f95010e0d640e38f9d05fe01cc7aa82f301dd00e6012802d88a6001406c8029807e0152013c02508a6001406c802303a6155c0188069007e009c1bc8d69187e00a40d1402788a6036400280310c86031401283cf03890096229800501b2008c0e98557004a00bc013803f00d206ac64c8c9b07ba068a013c03100d20a92012c55701b235a401181d3000a34fc1fc873f0de201a41528c3f006200a400c8d6a800b00b4012800501b2009c721803900d2326201cc02303a603640d583791c7e0f7400d8e46804f0094016802f004607a400281d30aae01a4013803918b206ac2358da3003636a201cc02f0aae13fc3ca813f1936006c64a4027992e009c6d2402d804a008c0f4800501b235a46b38d2309fe01a406c8d69062a155c61f8029027e01947a54025804a0364011806903d2155c71f8d65192a368c013c4ff0f2900960278051004607a400281d301b2006c7bb835f07ce009401383cb1ad1009e01181d301b2155c0538f5d0d6e1aec3828e97010238bc7238e43072a38e2012c0d9004601a40168025009e00140e9855719f232c467d846b00790016041802303d200e403484c9010a009c35b86bb000a3a5c1b084c9062a036401181d30aae020439c876f0149021601c802f004607a403481d301b2155c64c81a718b1020e1b78050807300e4658802d01b2))) (q (ReplayFast.packedGroup 3 0x1a140368007000200bc00240078012016c26f80030046002c05981e909c222cc003400b8006001c004800b0ac601fc007818b05fa0dac006400b800a00b4051839f1f01001e0478006801300241b48319000a13d40108077067d0026001843d001d001e0038c6900120da46314007986e00246318027002e002c639857f18e200640088a9f06be001c633802b00263e4200cc01718de0024631802718e2315461b84b509860064003835f18ce002c63980af0afe0fb46354019801630dc015802718e2130c62a801718e615fc00c4011801631cc0048c63004e31c401a8c67002e31bc0088c3700ba079c003801f015e) (q (ReplayFast.packedGroup 2 0x7ec00d400b801600ea000c0050016000421e400b800a00040038033000a001c005802306d200041b58087051e0034146400b800e00c400283690aba000c00a836b08260b9401b8a9f04690026002800100110016003800b0bee0014147868900520072005c003005a001c02c828e801300cc003c0070002) (ReplayFast.packedGroup 1 0x94034800b000200141b48007006200241ae83a70026000c01181f10bf607a46168f2500c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21908 : (runProg 6 (evenMask 217) (s21908,get4 s21908 0) p21908).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h44 h70 h72 h76 h82 h84 h88 h90 h100 h102 h112 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21908 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4678 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1168,Z5822,Z1168,Z1168⟩,⟨Z2178,Z6667,Z2178,Z2178⟩,⟨(R u127 Z3151 127),(R Z7736 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),(R Z4897 u72 72),(R u102 (R u70 Z283 70) 102),(R u102 (R u70 Z283 70) 102)⟩,⟨Z1412,Z6136,Z1412,Z1412⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6835,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z648 79),(R Z5174 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1656 u88 88),Z6288,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2719 49),Z7159,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3683⟩,⟨⟨(R Z889 u26 26),(R (R Z5338 u26 26) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2015,Z6536,Z2015,Z2015⟩,⟨(R u113 Z2953 113),Z7346,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4036 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4751 u72 72) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1191 24),(R Z5863 u112 112),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2223,Z6710,Z2223,Z2223⟩,⟨Z3197,Z7780,Z3197,Z3197⟩⟩,⟨⟨Z406,(R (R (R Z4938 u26 26) u76 76) u90 90),Z406,Z406⟩,⟨Z1480,Z6167,Z1480,Z1480⟩,⟨(R u113 Z2525 113),(R Z6874 u44 44),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3432⟩,⟨⟨Z710,(R (R (R Z5223 u26 26) u84 84) u90 90),Z710,Z710⟩,⟨(R u36 Z1770 36),Z6342,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2777 u38 38),(R Z7193 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3758⟩,⟨⟨Z973,(R (R Z5430 u26 26) u90 90),Z973,Z973⟩,⟨(R u36 Z2049 36),Z6562,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2994,Z7461,Z2994,Z2994⟩,(R Z4192 u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4788 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1259 u26 26),Z5991,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2300,(R (R Z6759 u44 44) u82 82),Z2300,Z2300⟩,⟨Z3227,(R Z7826 u44 44),Z3227,Z3227⟩⟩,⟨⟨Z472,(R Z5050 u76 76),Z472,Z472⟩,⟨Z1528,(R Z6200 u82 82),Z1528,Z1528⟩,⟨(R u49 Z2547 49),Z7058,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3496⟩,⟨⟨(R u79 Z747 79),(R Z5266 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z6442,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R u63 Z2814 63),(R Z7242 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3817⟩,⟨⟨Z1052,(R (R Z5536 u26 26) u90 90),Z1052,Z1052⟩,⟨Z2121,Z6599,Z2121,Z2121⟩,⟨(R u63 Z3036 63),Z7641,(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4327⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z4824 u26 26) u72 72) u90 90),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1376,Z6028,Z1376,Z1376⟩,⟨Z2360,Z6818,Z2360,Z2360⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z555 79),(R (R Z5088 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6230 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2632 113),Z7121,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3602⟩,⟨⟨(R u15 Z765 15),(R (R Z5309 u84 84) u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 (R u70 Z1959 70) 102),Z6492,(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨(R u116 Z2897 116),(R Z7270 u82 82),(R u116 Z2897 116),(R u116 Z2897 116)⟩,Z3880⟩,⟨⟨(R u24 Z1087 24),(R (R Z5580 u26 26) u90 90),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2155,Z6632,Z2155,Z2155⟩,⟨(R (R Z3096 u44 44) u52 52),Z7688,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩,Z4484⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4708,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1177 u88 88),Z5831,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2183,Z6672,Z2183,Z2183⟩,⟨(R u127 Z3162 127),Z7752,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R u70 Z294 70) u72 72),(R Z4910 u76 76),(R (R u70 Z294 70) u72 72),(R (R u70 Z294 70) u72 72)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6144,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6843 u44 44),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3299 127)⟩,⟨⟨Z671,(R Z5187 u112 112),Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6306,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2733 113),(R Z7166 u44 44),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3701⟩,⟨⟨Z939,Z5395,Z939,Z939⟩,⟨Z2025,Z6542,Z2025,Z2025⟩,⟨Z2961,Z7381,Z2961,Z2961⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4769 u72 72) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1195 24),Z5915,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2235,Z6737,Z2235,Z2235⟩,⟨Z3210,(R Z7789 u44 44),Z3210,Z3210⟩⟩,⟨⟨(R u65 Z434 65),(R Z4953 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1497,(R Z6174 u82 82),Z1497,Z1497⟩,⟨(R u113 Z2529 113),(R Z7038 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3456⟩,⟨⟨Z716,(R (R (R Z5229 u26 26) u84 84) u90 90),Z716,Z716⟩,⟨Z1808,Z6402,Z1808,Z1808⟩,⟨(R u102 Z2782 102),(R Z7200 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3762⟩,⟨⟨(R u24 Z981 24),Z5489,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u112 112),Z6567,(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112)⟩,⟨Z3005,Z7473,Z3005,Z3005⟩,(R Z4204 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4802 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1282 u90 90),Z6000,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2342,Z6768,Z2342,Z2342⟩,⟨(R u63 Z3237 63),(R Z7833 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z503,(R (R (R Z5059 u26 26) u84 84) u90 90),Z503,Z503⟩,⟨Z1536,(R Z6208 u82 82),Z1536,Z1536⟩,⟨(R u49 Z2551 49),Z7108,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3510⟩,⟨⟨(R u79 Z751 79),(R (R Z5288 u84 84) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1896 u38 38),Z6454,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2840 127),(R Z7248 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3845⟩,⟨⟨Z1070,(R (R Z5540 u26 26) u90 90),Z1070,Z1070⟩,⟨Z2133,Z6607,Z2133,Z2133⟩,⟨(R u127 Z3050 127),(R Z7647 u44 44),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4392 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R Z4852 u72 72),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1389,Z6107,Z1389,Z1389⟩,⟨(R Z2369 u38 38),Z6822,(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u127 Z3261 127)⟩,⟨⟨Z568,(R (R Z5108 u26 26) u90 90),Z568,Z568⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6246,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2636 113),Z7131,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3620⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R Z5323 u112 112),(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨(R u102 (R u70 Z1963 70) 102),Z6502,(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,⟨(R u49 Z2914 49),(R Z7276 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩,(R (R Z3982 u72 72) u84 84)⟩,⟨⟨(R u70 Z1110 70),(R (R Z5584 u26 26) u90 90),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2165,Z6639,Z2165,Z2165⟩,⟨(R u116 Z3106 116),Z7698,(R u116 Z3106 116),(R u116 Z3106 116)⟩,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4720 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1183 24),(R Z5843 u112 112),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2187,(R Z6683 u44 44),Z2187,Z2187⟩,⟨(R u127 Z3166 127),Z7758,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4921 u76 76) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1447,(R Z6151 u44 44),Z1447,Z1447⟩,⟨(R Z2479 u44 44),Z6855,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3322⟩,⟨⟨(R Z693 u6 6),(R Z5197 u84 84),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6318,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2744 113),(R Z7176 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3716⟩,⟨⟨Z962,(R Z5414 u112 112),Z962,Z962⟩,⟨Z2030,Z6547,Z2030,Z2030⟩,⟨Z2976,Z7434,Z2976,Z2976⟩,(R (R Z4108 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z4776 u72 72) u84 84),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u24 Z1199 24),(R Z5962 u82 82),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2240,Z6747,Z2240,Z2240⟩,⟨Z3216,Z7802,Z3216,Z3216⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1503,(R Z6186 u82 82),Z1503,Z1503⟩,⟨(R u113 Z2533 113),(R Z7046 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3463⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5233 u26 26) u84 84) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1814 u100 100),Z6412,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2792,(R Z7230 u82 82),Z2792,Z2792⟩,Z3769⟩,⟨⟨(R Z994 u52 52),(R (R Z5514 u26 26) u90 90),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z2105,Z6579,Z2105,Z2105⟩,⟨(R Z3014 u90 90),Z7596,(R Z3014 u90 90),(R Z3014 u90 90)⟩,(R Z4236 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4811 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1287,Z6008,Z1287,Z1287⟩,⟨Z2347,(R Z6774 u44 44),Z2347,Z2347⟩,(R u127 Z3249 127)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5068 u84 84),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1546,(R (R Z6215 u44 44) u82 82),Z1546,Z1546⟩,⟨(R u113 Z2572 113),Z7112,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3547⟩,⟨⟨(R u79 Z755 79),(R Z5297 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1901 102),Z6464,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2849 127),(R Z7253 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3854⟩,⟨⟨Z1075,(R (R (R Z5562 u26 26) u90 90) u112 112),Z1075,Z1075⟩,⟨Z2141,Z6615,Z2141,Z2141⟩,⟨(R u127 Z3061 127),Z7659,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R (R Z4406 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4878 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1394,Z6120,Z1394,Z1394⟩,⟨Z2384,Z6827,Z2384,Z2384⟩,(R u63 Z3267 63)⟩,⟨⟨(R Z588 u44 44),(R (R Z5113 u26 26) u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1606,Z6267,Z1606,Z1606⟩,⟨(R u116 (R Z2695 u84 84) 116),(R Z7140 u44 44),(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩,Z3639⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5328 u26 26) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 (R u70 Z1969 70) 102),(R Z6514 u44 44),(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨(R u49 Z2927 49),(R (R Z7283 u44 44) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R (R (R Z3993 u26 26) u72 72) u90 90)⟩,⟨⟨Z1129,(R Z5702 u112 112),Z1129,Z1129⟩,⟨Z2170,Z6651,Z2170,Z2170⟩,⟨Z3113,(R Z7713 u44 44),Z3113,Z3113⟩,(R Z4636 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4738 u72 72) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1187 24),(R Z5853 u112 112),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R Z2214 u44 44),(R Z6688 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3189,Z7765,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4926 u76 76) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1470,Z6162,Z1470,Z1470⟩,⟨(R u49 Z2514 49),Z6867,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3412⟩,⟨⟨(R u70 Z702 70),(R Z5215 u84 84),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u102 Z1755 102),(R Z6330 u44 44),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2755,(R Z7186 u82 82),Z2755,Z2755⟩,Z3745⟩,⟨⟨(R Z967 u84 84),(R (R Z5424 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2039,(R Z6552 u44 44),Z2039,Z2039⟩,⟨(R Z2989 u26 26),Z7442,(R Z2989 u26 26),(R Z2989 u26 26)⟩,(R (R Z4136 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z4782 u72 72) u84 84),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u24 Z1204 24),Z5968,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z6753 u82 82),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3222,Z7821,Z3222,Z3222⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5008 u76 76) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1515,(R Z6195 u82 82),Z1515,Z1515⟩,⟨(R u113 Z2539 113),(R Z7051 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3489⟩,⟨⟨(R u79 Z743 79),(R Z5247 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1822 36),Z6428,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u102 Z2796 102),(R Z7238 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3810⟩,⟨⟨Z1045,(R (R Z5525 u26 26) u90 90),Z1045,Z1045⟩,⟨Z2110,Z6587,Z2110,Z2110⟩,⟨Z3018,(R Z7626 u44 44),Z3018,Z3018⟩,(R Z4252 u84 84)⟩⟩,⟨⟨⟨Z158,(R (R (R Z4819 u26 26) u72 72) u90 90),Z158,Z158⟩,⟨Z1356,Z6016,Z1356,Z1356⟩,⟨Z2352,Z6786,Z2352,Z2352⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z519 15),(R (R Z5074 u26 26) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1550,(R Z6220 u82 82),Z1550,Z1550⟩,⟨(R u116 (R u113 Z2621 113) 116),Z7117,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3561⟩,⟨⟨(R u15 Z760 15),(R (R Z5303 u84 84) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1951 102),(R Z6476 u44 44),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u24 Z2875 24),(R (R Z7260 u44 44) u82 82),(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3868⟩,⟨⟨(R u24 Z1080 24),(R (R Z5571 u26 26) u90 90),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2145,Z6626,Z2145,Z2145⟩,⟨Z3071,Z7677,Z3071,Z3071⟩,(R (R Z4420 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4885 u72 72) u112 112),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1402,Z6131,Z1402,Z1402⟩,⟨(R Z2397 u112 112),Z6831,(R Z2397 u112 112),(R Z2397 u112 112)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z622 15),Z5147,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1645,(R Z6275 u44 44),Z1645,Z1645⟩,⟨(R u116 (R (R Z2699 u84 84) u100 100) 116),Z7154,(R u116 (R (R Z2699 u84 84) u100 100) 116),(R u116 (R (R Z2699 u84 84) u100 100) 116)⟩,Z3645⟩,⟨⟨(R Z885 u26 26),(R (R Z5334 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2002,Z6526,Z2002,Z2002⟩,⟨(R u113 Z2943 113),Z7336,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4000 u72 72)⟩,⟨⟨(R u24 Z1136 24),(R Z5748 u112 112),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2174,(R Z6656 u44 44),Z2174,Z2174⟩,⟨Z3120,Z7721,Z3120,Z3120⟩,(R Z4658 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4680 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1171,(R Z5824 u112 112),Z1171,Z1171⟩,⟨Z2179,Z6668,Z2179,Z2179⟩,⟨(R u127 Z3152 127),Z7740,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),(R (R Z4898 u72 72) u112 112),(R u102 (R u70 Z291 70) 102),(R u102 (R u70 Z291 70) 102)⟩,⟨Z1413,Z6138,Z1413,Z1413⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6837,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z656 79),Z5177,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1657 u88 88),Z6292,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2727 113),Z7162,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3694⟩,⟨⟨Z917,(R (R Z5339 u26 26) u90 90),Z917,Z917⟩,⟨Z2016,Z6538,Z2016,Z2016⟩,⟨(R u113 Z2955 113),Z7351,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4056 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4754 u26 26) u72 72) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1192 24),(R Z5864 u112 112),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2224,Z6711,Z2224,Z2224⟩,⟨Z3200,Z7781,Z3200,Z3200⟩⟩,⟨⟨(R u1 Z414 1),(R Z4944 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1482,Z6168,Z1482,Z1482⟩,⟨(R u113 Z2526 113),(R Z6876 u44 44),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3434⟩,⟨⟨(R u70 Z711 70),(R (R (R Z5224 u26 26) u84 84) u90 90),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u36 Z1773 36),Z6343,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2778 u38 38),(R Z7195 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3759⟩,⟨⟨(R u24 Z975 24),Z5457,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2050,Z6563,Z2050,Z2050⟩,⟨Z2997,(R Z7469 u44 44),Z2997,Z2997⟩,(R Z4196 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4796 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1260 u26 26),Z5992,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2318,(R Z6760 u82 82),Z2318,Z2318⟩,⟨Z3228,Z7828,Z3228,Z3228⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z5051 u76 76) u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1529,(R Z6202 u82 82),Z1529,Z1529⟩,⟨(R u49 Z2548 49),Z7059,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3498⟩,⟨⟨(R u79 Z748 79),(R Z5267 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1891,Z6444,Z1891,Z1891⟩,⟨(R u63 Z2826 63),(R (R Z7243 u44 44) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3823⟩,⟨⟨Z1053,(R (R Z5537 u26 26) u90 90),Z1053,Z1053⟩,⟨Z2125,Z6600,Z2125,Z2125⟩,⟨(R u63 Z3037 63),Z7644,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4372 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z4825 u26 26) u72 72) u90 90),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1381,(R Z6102 u82 82),Z1381,Z1381⟩,⟨Z2361,Z6819,Z2361,Z2361⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z556 79),(R (R Z5102 u26 26) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6231 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2633 113),(R Z7123 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3613⟩,⟨⟨(R u15 Z767 15),(R (R Z5313 u26 26) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 (R u70 Z1960 70) 102),Z6494,(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨(R u116 Z2902 116),(R Z7272 u82 82),(R u116 Z2902 116),(R u116 Z2902 116)⟩,Z3881⟩,⟨⟨(R u24 Z1089 24),(R (R (R Z5581 u26 26) u90 90) u112 112),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2156,(R Z6634 u44 44),Z2156,Z2156⟩,⟨(R (R Z3097 u44 44) u52 52),Z7690,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩,Z4488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4710 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1179 u88 88),(R Z5832 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2184,(R Z6674 u44 44),Z2184,Z2184⟩,⟨(R u127 Z3163 127),Z7753,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z300,(R Z4916 u76 76),Z300,Z300⟩,⟨(R (R Z1443 u76 76) u90 90),Z6146,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2476 u44 44),Z6844,(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3317⟩,⟨⟨Z678,(R Z5189 u112 112),Z678,Z678⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6310,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2738 113),Z7169,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3703⟩,⟨⟨Z940,Z5398,Z940,Z940⟩,⟨Z2027,Z6543,Z2027,Z2027⟩,⟨Z2965,Z7422,Z2965,Z2965⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z4770 u26 26) u72 72) u84 84) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1196 24),(R Z5935 u44 44),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2236,Z6741,Z2236,Z2236⟩,⟨Z3212,(R Z7790 u44 44),Z3212,Z3212⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1499,(R Z6176 u82 82),Z1499,Z1499⟩,⟨(R u113 Z2530 113),(R Z7041 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3458⟩,⟨⟨(R u70 Z717 70),(R (R (R Z5230 u26 26) u84 84) u90 90),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1809,Z6404,Z1809,Z1809⟩,⟨Z2783,(R Z7201 u82 82),Z2783,Z2783⟩,Z3763⟩,⟨⟨(R u24 Z982 24),(R Z5499 u112 112),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2083,Z6568,Z2083,Z2083⟩,⟨Z3008,(R Z7481 u44 44),Z3008,Z3008⟩,(R Z4208 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4805 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1283 u90 90),Z6003,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2343,Z6769,Z2343,Z2343⟩,⟨(R u63 Z3243 63),(R Z7836 u44 44),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5062 u84 84),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1540,(R Z6210 u82 82),Z1540,Z1540⟩,⟨(R u116 (R u113 Z2568 113) 116),Z7109,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3517⟩,⟨⟨(R u79 Z752 79),(R Z5289 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1897,Z6456,Z1897,Z1897⟩,⟨(R u127 Z2841 127),(R Z7250 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3847⟩,⟨⟨Z1071,(R (R Z5541 u26 26) u90 90),Z1071,Z1071⟩,⟨Z2134,(R Z6610 u44 44),Z2134,Z2134⟩,⟨(R u127 Z3051 127),Z7651,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4396 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),(R (R Z4855 u72 72) u112 112),(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1390,Z6108,Z1390,Z1390⟩,⟨(R Z2373 u38 38),Z6823,(R Z2373 u38 38),(R Z2373 u38 38)⟩,(R u127 Z3262 127)⟩,⟨⟨Z576,(R (R Z5109 u26 26) u90 90),Z576,Z576⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6255,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 Z2678 116),(R Z7132 u44 44),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3632⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5324,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 (R u70 Z1965 70) 102),Z6508,(R u102 (R u70 Z1965 70) 102),(R u102 (R u70 Z1965 70) 102)⟩,⟨(R u49 Z2917 49),(R Z7277 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩,(R (R Z3984 u72 72) u84 84)⟩,⟨⟨(R u70 Z1112 70),(R (R Z5585 u26 26) u90 90),(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨Z2166,Z6640,Z2166,Z2166⟩,⟨(R u116 Z3108 116),(R Z7700 u44 44),(R u116 Z3108 116),(R u116 Z3108 116)⟩,Z4628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4734 u72 72) u76 76) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1184 24),Z5846,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2188,(R Z6684 u44 44),Z2188,Z2188⟩,⟨Z3175,(R Z7759 u44 44),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4922 u76 76) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1452,(R Z6152 u44 44),Z1452,Z1452⟩,⟨(R u49 Z2509 49),(R Z6858 u44 44),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3324⟩,⟨⟨Z694,(R Z5205 u84 84),Z694,Z694⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6323,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2745 113),(R Z7181 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3719⟩,⟨⟨(R Z964 u84 84),(R (R Z5418 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u36 Z2035 36),Z6548,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2977,Z7435,Z2977,Z2977⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4777 u72 72) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1200 24),(R Z5963 u82 82),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2241,(R Z6748 u82 82),Z2241,Z2241⟩,⟨Z3218,(R Z7808 u44 44),Z3218,Z3218⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1504,(R Z6188 u82 82),Z1504,Z1504⟩,⟨(R u113 Z2534 113),(R Z7047 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3465⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5234 u26 26) u84 84) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1815 u100 100),Z6415,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u102 Z2793 102),(R Z7231 u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3771⟩,⟨⟨Z1023,(R (R Z5519 u26 26) u90 90),Z1023,Z1023⟩,⟨Z2107,Z6580,Z2107,Z2107⟩,⟨(R Z3015 u90 90),Z7604,(R Z3015 u90 90),(R Z3015 u90 90)⟩,(R (R Z4240 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4814 u26 26) u72 72) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1341,(R Z6011 u44 44),Z1341,Z1341⟩,⟨Z2348,Z6775,Z2348,Z2348⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z510 u90 90),(R (R Z5069 u84 84) u112 112),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1547 u90 90),(R (R Z6216 u44 44) u82 82),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2575 113),(R Z7113 u44 44),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3553⟩,⟨⟨(R u79 Z757 79),(R Z5298 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1905 102),Z6468,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2850 127),(R Z7255 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3860⟩,⟨⟨Z1076,(R (R Z5564 u26 26) u90 90),Z1076,Z1076⟩,⟨Z2142,Z6616,Z2142,Z2142⟩,⟨(R u127 Z3062 127),(R Z7662 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R (R Z4408 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4879 u72 72) u112 112),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1399,Z6124,Z1399,Z1399⟩,⟨(R u102 Z2391 102),Z6828,(R u102 Z2391 102),(R u102 Z2391 102)⟩,(R u63 Z3268 63)⟩,⟨⟨(R Z590 u44 44),(R (R Z5114 u26 26) u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u24 Z1617 24),Z6268,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u116 (R (R Z2696 u84 84) u100 100) 116),Z7144,(R u116 (R (R Z2696 u84 84) u100 100) 116),(R u116 (R (R Z2696 u84 84) u100 100) 116)⟩,Z3641⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5329 u26 26) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 (R u70 Z1970 70) 102),(R Z6515 u44 44),(R u102 (R u70 Z1970 70) 102),(R u102 (R u70 Z1970 70) 102)⟩,⟨(R u49 Z2930 49),(R (R Z7285 u44 44) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R (R (R Z3994 u26 26) u72 72) u90 90)⟩,⟨⟨(R u24 Z1130 24),(R Z5728 u112 112),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2171,Z6652,Z2171,Z2171⟩,⟨(R u116 Z3114 116),Z7714,(R u116 Z3114 116),(R u116 Z3114 116)⟩,Z4640⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4740 u72 72) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1188 24),Z5856,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2217,Z6695,Z2217,Z2217⟩,⟨Z3194,Z7768,Z3194,Z3194⟩⟩,⟨⟨(R Z349 u72 72),(R (R (R Z4933 u76 76) u84 84) u112 112),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1471,Z6163,Z1471,Z1471⟩,⟨(R u49 Z2515 49),Z6868,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3417⟩,⟨⟨Z704,(R (R Z5218 u84 84) u112 112),Z704,Z704⟩,⟨(R u102 Z1756 102),(R Z6331 u44 44),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2774 u38 38),(R Z7190 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3746⟩,⟨⟨Z969,(R (R (R Z5427 u26 26) u90 90) u112 112),Z969,Z969⟩,⟨Z2040,Z6554,Z2040,Z2040⟩,⟨(R Z2990 u26 26),Z7446,(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4783 u72 72) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1205 24),Z5980,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z6754 u82 82),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3224,Z7822,Z3224,Z3224⟩⟩,⟨⟨Z455,(R Z5035 u76 76),Z455,Z455⟩,⟨Z1516,(R Z6196 u82 82),Z1516,Z1516⟩,⟨(R u113 Z2540 113),(R Z7052 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3491⟩,⟨⟨(R u79 Z744 79),(R Z5261 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1825 36),(R Z6430 u44 44),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u102 Z2799 102),(R Z7239 u82 82),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3813⟩,⟨⟨Z1046,(R (R Z5530 u26 26) u90 90),Z1046,Z1046⟩,⟨Z2113,Z6588,Z2113,Z2113⟩,⟨(R u63 Z3023 63),Z7629,(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R (R Z4314 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R (R Z4821 u26 26) u72 72) u90 90),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1369,Z6023,Z1369,Z1369⟩,⟨Z2354,(R Z6788 u44 44),Z2354,Z2354⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z531 15),Z5083,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1551 u90 90),(R Z6226 u82 82),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z7118,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3589⟩,⟨⟨(R u15 Z762 15),(R Z5306 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1952 102),Z6486,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u116 Z2886 116),(R Z7263 u82 82),(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z3874⟩,⟨⟨Z1081,(R (R (R Z5573 u26 26) u90 90) u112 112),Z1081,Z1081⟩,⟨Z2146,Z6627,Z2146,Z2146⟩,⟨(R (R Z3092 u44 44) u52 52),(R Z7678 u44 44),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩,Z4440⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4888 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1403,Z6132,Z1403,Z1403⟩,⟨Z2401,Z6832,Z2401,Z2401⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z634 15),Z5167,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1653 u88 88),(R Z6276 u44 44),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2700,Z7156,Z2700,Z2700⟩,Z3656⟩,⟨⟨(R Z886 u26 26),(R (R Z5335 u26 26) u90 90),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2004,Z6527,Z2004,Z2004⟩,⟨(R u113 Z2946 113),(R Z7338 u44 44),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4020 u72 72)⟩,⟨⟨Z1141,(R Z5749 u112 112),Z1141,Z1141⟩,⟨Z2175,Z6658,Z2175,Z2175⟩,⟨(R u63 Z3127 63),(R Z7725 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4660 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4694 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1174,Z5827,Z1174,Z1174⟩,⟨Z2180,Z6670,Z2180,Z2180⟩,⟨(R u127 Z3153 127),(R Z7743 u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),(R (R Z4900 u72 72) u112 112),(R u102 (R u70 Z292 70) 102),(R u102 (R u70 Z292 70) 102)⟩,⟨Z1414,Z6140,Z1414,Z1414⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6838,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z660 79),(R Z5183 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6298,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2731 113),(R Z7163 u44 44),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3697⟩,⟨⟨Z922,Z5370,Z922,Z922⟩,⟨Z2022,Z6539,Z2022,Z2022⟩,⟨(R u113 Z2956 113),(R Z7357 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R (R Z4068 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4764 u72 72) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1193 24),(R Z5865 u112 112),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2229,Z6712,Z2229,Z2229⟩,⟨Z3201,(R Z7782 u44 44),Z3201,Z3201⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4948 u76 76) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1491,(R Z6171 u82 82),Z1491,Z1491⟩,⟨(R u113 Z2527 113),(R Z6877 u44 44),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3451⟩,⟨⟨(R u70 Z714 70),(R (R (R Z5227 u26 26) u84 84) u90 90),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u36 Z1774 36),Z6346,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R Z2779 u38 38),(R Z7196 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3760⟩,⟨⟨(R u24 Z976 24),(R Z5460 u112 112),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z2054 u38 38),Z6564,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3002,Z7470,Z3002,Z3002⟩,(R (R (R Z4198 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4797 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1273,Z5995,Z1273,Z1273⟩,⟨Z2326,(R Z6762 u82 82),Z2326,Z2326⟩,⟨Z3229,Z7829,Z3229,Z3229⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z5052 u76 76) u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1530,(R Z6204 u82 82),Z1530,Z1530⟩,⟨(R u49 Z2549 49),Z7080,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3500⟩,⟨⟨(R u79 Z749 79),(R Z5285 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1892 u38 38),Z6446,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2834 127),(R Z7244 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3830⟩,⟨⟨Z1057,(R (R (R Z5538 u26 26) u90 90) u112 112),Z1057,Z1057⟩,⟨Z2130,Z6603,Z2130,Z2130⟩,⟨(R u127 Z3045 127),Z7645,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4376 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R Z4845 u72 72) u112 112),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1382,(R Z6103 u82 82),Z1382,Z1382⟩,⟨Z2364,Z6820,Z2364,Z2364⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z557 79),(R (R Z5103 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6232 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),Z7124,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3616⟩,⟨⟨(R u15 Z768 15),Z5315,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1961 102),Z6495,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z2909 u88 88),(R (R Z7273 u44 44) u82 82),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3885⟩,⟨⟨(R u24 Z1091 24),(R (R (R Z5582 u26 26) u90 90) u112 112),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2163,(R Z6635 u44 44),Z2163,Z2163⟩,⟨(R u116 Z3099 116),(R Z7692 u44 44),(R u116 Z3099 116),(R u116 Z3099 116)⟩,(R Z4500 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4712 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1180 u88 88),(R Z5834 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2185,(R Z6675 u44 44),Z2185,Z2185⟩,⟨(R u127 Z3164 127),(R Z7754 u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4917 u76 76) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6148,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2477 u44 44),Z6847,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3318⟩,⟨⟨Z683,(R Z5193 u84 84),Z683,Z683⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6311,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2739 113),Z7172,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3704⟩,⟨⟨Z941,(R Z5408 u112 112),Z941,Z941⟩,⟨Z2028,Z6544,Z2028,Z2028⟩,⟨Z2966,(R Z7429 u44 44),Z2966,Z2966⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4771 u72 72) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1197 24),Z5959,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2237,(R Z6743 u44 44),Z2237,Z2237⟩,⟨Z3214,(R Z7798 u44 44),Z3214,Z3214⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4968 u26 26) u76 76) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1500,(R Z6182 u82 82),Z1500,Z1500⟩,⟨(R u113 Z2531 113),(R Z7042 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3460⟩,⟨⟨Z720,(R (R (R (R Z5231 u26 26) u84 84) u90 90) u112 112),Z720,Z720⟩,⟨(R Z1812 u100 100),Z6410,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u102 Z2787 102),(R Z7226 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3764⟩,⟨⟨Z984,(R (R Z5509 u26 26) u90 90),Z984,Z984⟩,⟨Z2084,Z6571,Z2084,Z2084⟩,⟨Z3012,Z7577,Z3012,Z3012⟩,(R Z4224 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4806 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1285 u90 90),Z6004,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2344,Z6770,Z2344,Z2344⟩,⟨(R u63 Z3247 63),Z7839,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z507 u76 76),(R Z5066 u84 84),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1541,(R Z6212 u82 82),Z1541,Z1541⟩,⟨(R u116 (R u113 Z2569 113) 116),Z7110,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3521⟩,⟨⟨(R u79 Z753 79),(R Z5292 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1899 102),Z6460,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2846 127),(R Z7251 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3848⟩,⟨⟨Z1072,(R (R Z5560 u26 26) u90 90),Z1072,Z1072⟩,⟨Z2135,(R Z6611 u44 44),Z2135,Z2135⟩,⟨(R u127 Z3056 127),Z7653,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4400 u26 26) u90 90)⟩⟩,⟨⟨⟨Z194,(R Z4856 u72 72),Z194,Z194⟩,⟨Z1392,Z6110,Z1392,Z1392⟩,⟨(R u102 Z2379 102),(R Z6824 u44 44),(R u102 Z2379 102),(R u102 Z2379 102)⟩,(R u127 Z3263 127)⟩,⟨⟨Z577,(R (R Z5110 u26 26) u90 90),Z577,Z577⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6256,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 Z2684 116),Z7133,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3635⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5326,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 (R u70 Z1966 70) 102),Z6510,(R u102 (R u70 Z1966 70) 102),(R u102 (R u70 Z1966 70) 102)⟩,⟨(R u49 Z2920 49),(R Z7279 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z3986 u72 72)⟩,⟨⟨(R u70 Z1122 70),(R (R Z5586 u26 26) u90 90),(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨Z2168,Z6647,Z2168,Z2168⟩,⟨(R u116 Z3111 116),Z7703,(R u116 Z3111 116),(R u116 Z3111 116)⟩,Z4632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4735 u72 72) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1185 24),(R Z5847 u112 112),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2189,(R Z6686 u44 44),Z2189,Z2189⟩,⟨Z3177,(R Z7761 u44 44),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R (R Z4923 u26 26) u76 76) u84 84) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1464,Z6154,Z1464,Z1464⟩,⟨(R u49 Z2510 49),(R Z6864 u44 44),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3326⟩,⟨⟨(R Z695 u6 6),(R (R (R Z5208 u26 26) u84 84) u90 90),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1712,Z6326,Z1712,Z1712⟩,⟨Z2750,(R (R Z7183 u44 44) u82 82),Z2750,Z2750⟩,Z3735⟩,⟨⟨(R Z965 u84 84),(R (R Z5419 u26 26) u90 90),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u36 Z2036 36),(R Z6550 u44 44),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2986,Z7437,Z2986,Z2986⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4780 u72 72) u84 84) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1201 24),(R Z5964 u82 82),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2271,(R Z6749 u82 82),Z2271,Z2271⟩,⟨Z3220,(R Z7811 u44 44),Z3220,Z3220⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4978 u26 26) u76 76) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1509,(R Z6190 u82 82),Z1509,Z1509⟩,⟨(R u113 Z2535 113),(R (R Z7048 u44 44) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3467⟩,⟨⟨(R u15 Z741 15),(R Z5236 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1817,Z6416,Z1817,Z1817⟩,⟨Z2794,(R (R Z7233 u44 44) u82 82),Z2794,Z2794⟩,Z3773⟩,⟨⟨Z1025,(R (R Z5520 u26 26) u90 90),Z1025,Z1025⟩,⟨Z2108,(R Z6583 u44 44),Z2108,Z2108⟩,⟨(R Z3016 u90 90),Z7611,(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R Z4242 u84 84)⟩⟩,⟨⟨⟨Z139,(R (R (R Z4815 u26 26) u72 72) u90 90),Z139,Z139⟩,⟨Z1343,(R Z6012 u44 44),Z1343,Z1343⟩,⟨Z2349,Z6781,Z2349,Z2349⟩,(R u127 Z3251 127)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5072 u84 84),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1548 u90 90),(R Z6218 u82 82),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨Z2594,Z7114,Z2594,Z2594⟩,Z3555⟩,⟨⟨Z758,(R (R Z5299 u84 84) u112 112),Z758,Z758⟩,⟨Z1911,Z6472,Z1911,Z1911⟩,⟨(R u127 Z2852 127),(R Z7256 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3861⟩,⟨⟨(R u24 Z1077 24),(R (R Z5567 u26 26) u90 90),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2143,Z6623,Z2143,Z2143⟩,⟨(R u127 Z3063 127),(R Z7668 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4410 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4880 u72 72),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1400,Z6126,Z1400,Z1400⟩,⟨(R u102 Z2392 102),Z6829,(R u102 Z2392 102),(R u102 Z2392 102)⟩,(R u63 Z3270 63)⟩,⟨⟨(R Z591 u44 44),Z5143,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1629,Z6271,Z1629,Z1629⟩,⟨(R u116 (R (R Z2697 u84 84) u100 100) 116),Z7151,(R u116 (R (R Z2697 u84 84) u100 100) 116),(R u116 (R (R Z2697 u84 84) u100 100) 116)⟩,Z3642⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5332 u26 26) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1971 102),Z6518,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u49 Z2932 49),(R Z7288 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R (R Z3995 u26 26) u72 72) u90 90)⟩,⟨⟨(R u24 Z1133 24),(R Z5743 u112 112),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2172,(R Z6654 u44 44),Z2172,Z2172⟩,⟨(R u116 Z3115 116),Z7716,(R u116 Z3115 116),(R u116 Z3115 116)⟩,Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4747 u72 72) u76 76) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1189 24),(R Z5857 u112 112),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2218,Z6696,Z2218,Z2218⟩,⟨Z3195,(R Z7771 u44 44),Z3195,Z3195⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4934 u76 76) u84 84),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1478,Z6164,Z1478,Z1478⟩,⟨(R u49 Z2518 49),(R Z6869 u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3418⟩,⟨⟨(R u70 Z705 70),(R Z5220 u84 84),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R Z1762 u100 100),Z6334,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2775,(R Z7191 u82 82),Z2775,Z2775⟩,Z3747⟩,⟨⟨(R u24 Z971 24),(R (R Z5428 u26 26) u90 90),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u36 Z2047 36),Z6555,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2991 u26 26),(R Z7448 u44 44),(R Z2991 u26 26),(R Z2991 u26 26)⟩,(R Z4176 u112 112)⟩⟩,⟨⟨⟨Z88,(R Z4784 u72 72),Z88,Z88⟩,⟨Z1235,Z5982,Z1235,Z1235⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z6755 u82 82),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3225,(R Z7823 u44 44),Z3225,Z3225⟩⟩,⟨⟨Z459,(R Z5046 u76 76),Z459,Z459⟩,⟨(R Z1522 u26 26),(R Z6198 u82 82),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨Z2541,Z7056,Z2541,Z2541⟩,Z3493⟩,⟨⟨(R u79 Z745 79),(R (R Z5264 u84 84) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1831 36),(R Z6431 u44 44),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2801,(R Z7240 u82 82),Z2801,Z2801⟩,Z3814⟩,⟨⟨Z1048,(R (R Z5531 u26 26) u90 90),Z1048,Z1048⟩,⟨Z2115,Z6595,Z2115,Z2115⟩,⟨(R u63 Z3024 63),Z7632,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4316 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R (R (R Z4822 u26 26) u72 72) u90 90) u112 112),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1371,Z6024,Z1371,Z1371⟩,⟨Z2355,Z6791,Z2355,Z2355⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z550 79),(R Z5084 u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1552 u90 90),(R Z6227 u82 82),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z7119,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3595⟩,⟨⟨(R u15 Z763 15),(R (R Z5307 u84 84) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 (R u70 Z1954 70) 102),Z6488,(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,⟨(R u116 Z2891 116),(R Z7265 u82 82),(R u116 Z2891 116),(R u116 Z2891 116)⟩,Z3875⟩,⟨⟨Z1083,(R (R (R Z5577 u26 26) u90 90) u112 112),Z1083,Z1083⟩,⟨Z2153,Z6628,Z2153,Z2153⟩,⟨(R Z3094 u44 44),(R Z7680 u44 44),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4444⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4890 u72 72) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1404,Z6134,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6833,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z645 79),(R Z5168 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1654 u88 88),Z6280,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2706 49),Z7157,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3661⟩,⟨⟨Z887,(R (R (R Z5336 u26 26) u90 90) u112 112),Z887,Z887⟩,⟨Z2009,Z6530,Z2009,Z2009⟩,⟨(R u113 Z2947 113),Z7343,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4028 u72 72)⟩,⟨⟨Z1142,Z5818,Z1142,Z1142⟩,⟨Z2176,Z6659,Z2176,Z2176⟩,⟨(R u63 Z3128 63),Z7728,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4664⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4696 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1176 u88 88),(R Z5828 u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2182,Z6671,Z2182,Z2182⟩,⟨(R u127 Z3154 127),(R Z7749 u44 44),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),(R (R (R Z4907 u26 26) u76 76) u90 90),(R u102 (R u70 Z293 70) 102),(R u102 (R u70 Z293 70) 102)⟩,⟨Z1427,Z6143,Z1427,Z1427⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6841,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3297 127)⟩,⟨⟨Z669,Z5186,Z669,Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6302,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2732 113),(R Z7165 u44 44),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3699⟩,⟨⟨Z935,Z5392,Z935,Z935⟩,⟨Z2024,Z6540,Z2024,Z2024⟩,⟨(R u113 Z2958 113),(R Z7378 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4768 u72 72) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1194 24),(R Z5870 u112 112),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2230,Z6736,Z2230,Z2230⟩,⟨Z3208,(R Z7787 u44 44),Z3208,Z3208⟩⟩,⟨⟨(R u1 Z426 1),(R Z4950 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1496,(R Z6172 u82 82),Z1496,Z1496⟩,⟨(R u113 Z2528 113),Z6880,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3452⟩,⟨⟨(R u70 Z715 70),(R (R (R Z5228 u26 26) u84 84) u90 90),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1791,Z6348,Z1791,Z1791⟩,⟨Z2781,(R (R Z7197 u44 44) u82 82),Z2781,Z2781⟩,Z3761⟩,⟨⟨Z978,Z5462,Z978,Z978⟩,⟨(R u102 Z2059 102),Z6566,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3003,Z7472,Z3003,Z3003⟩,(R (R (R Z4200 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4799 u26 26) u72 72) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1280,Z5996,Z1280,Z1280⟩,⟨Z2328,Z6767,Z2328,Z2328⟩,⟨(R u63 Z3233 63),Z7832,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z492,(R (R Z5053 u76 76) u112 112),Z492,Z492⟩,⟨Z1535,(R Z6207 u82 82),Z1535,Z1535⟩,⟨(R u49 Z2550 49),Z7106,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3505⟩,⟨⟨(R u79 Z750 79),(R Z5287 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1893 u38 38),Z6448,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2837 127),(R Z7246 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3842⟩,⟨⟨Z1064,(R (R Z5539 u26 26) u90 90),Z1064,Z1064⟩,⟨Z2131,Z6604,Z2131,Z2131⟩,⟨(R u127 Z3049 127),Z7646,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4380 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4851 u72 72),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1388,(R Z6104 u82 82),Z1388,Z1388⟩,⟨Z2367,Z6821,Z2367,Z2367⟩,(R u127 Z3260 127)⟩,⟨⟨Z567,(R (R Z5104 u26 26) u90 90),Z567,Z567⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6244,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),Z7126,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3618⟩,⟨⟨(R u79 Z787 79),Z5316,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1962 102),Z6496,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2912,(R Z7274 u82 82),Z2912,Z2912⟩,(R (R Z3976 u72 72) u76 76)⟩,⟨⟨Z1094,(R (R (R Z5583 u26 26) u90 90) u112 112),Z1094,Z1094⟩,⟨Z2164,(R Z6636 u44 44),Z2164,Z2164⟩,⟨(R u116 Z3105 116),Z7695,(R u116 Z3105 116),(R u116 Z3105 116)⟩,Z4504⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4718 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1181,(R Z5839 u112 112),Z1181,Z1181⟩,⟨Z2186,(R Z6682 u44 44),Z2186,Z2186⟩,⟨(R u127 Z3165 127),Z7755,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4920 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6150 u44 44),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2478,(R Z6851 u44 44),Z2478,Z2478⟩,Z3320⟩,⟨⟨Z690,(R (R (R Z5194 u26 26) u84 84) u90 90),Z690,Z690⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6312,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2743 113),(R Z7173 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3706⟩,⟨⟨Z960,Z5411,Z960,Z960⟩,⟨Z2029,Z6546,Z2029,Z2029⟩,⟨Z2971,Z7432,Z2971,Z2971⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4773 u72 72) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1198 24),Z5960,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2238,Z6744,Z2238,Z2238⟩,⟨Z3215,Z7801,Z3215,Z3215⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4972 u26 26) u76 76) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1502,(R Z6184 u82 82),Z1502,Z1502⟩,⟨(R u113 Z2532 113),(R Z7043 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3462⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5232 u26 26) u84 84) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1813 u100 100),Z6411,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u102 Z2791 102),(R Z7228 u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3765⟩,⟨⟨(R u24 Z987 24),(R (R Z5510 u26 26) u90 90),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2104,Z6575,Z2104,Z2104⟩,⟨(R Z3013 u90 90),Z7587,(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R Z4232 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4809 u72 72) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1286 u90 90),Z6007,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2345,Z6772,Z2345,Z2345⟩,⟨(R u127 Z3248 127),(R Z7845 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5067 u84 84),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1542,(R (R Z6214 u44 44) u82 82),Z1542,Z1542⟩,⟨(R u116 (R u113 Z2570 113) 116),Z7111,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3546⟩,⟨⟨(R u79 Z754 79),(R (R Z5294 u84 84) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1900 102),Z6462,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2847 127),(R (R Z7252 u44 44) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3849⟩,⟨⟨Z1074,(R (R Z5561 u26 26) u90 90),Z1074,Z1074⟩,⟨Z2136,(R Z6612 u44 44),Z2136,Z2136⟩,⟨(R u127 Z3057 127),(R Z7655 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4404 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4857 u72 72),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1393,Z6118,Z1393,Z1393⟩,⟨(R u102 Z2382 102),Z6825,(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u63 Z3265 63)⟩,⟨⟨Z579,(R (R (R Z5111 u26 26) u90 90) u112 112),Z579,Z579⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6260,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z7136,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,Z3637⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5327 u26 26) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 (R u70 Z1968 70) 102),Z6512,(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨(R u49 Z2921 49),(R Z7281 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z3992 u72 72)⟩,⟨⟨(R (R Z1124 u82 82) u88 88),Z5688,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2169,Z6648,Z2169,Z2169⟩,⟨(R u116 Z3112 116),Z7705,(R u116 Z3112 116),(R u116 Z3112 116)⟩,(R Z4634 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z4737 u26 26) u72 72) u76 76) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1186 24),(R Z5849 u112 112),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R Z2212 u44 44),(R Z6687 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3188,(R Z7762 u44 44),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4924 u76 76) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1465,Z6155,Z1465,Z1465⟩,⟨(R u49 Z2511 49),Z6865,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3395⟩,⟨⟨(R Z697 u6 6),(R Z5211 u84 84),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R Z1737 u38 38),Z6328,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2753,(R Z7184 u82 82),Z2753,Z2753⟩,Z3742⟩,⟨⟨(R Z966 u84 84),(R (R Z5420 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u36 Z2037 36),(R Z6551 u44 44),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z2987 u26 26),Z7440,(R Z2987 u26 26),(R Z2987 u26 26)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z4781 u72 72) u84 84),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u24 Z1202 24),Z5967,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z6752 u82 82),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3221,(R Z7818 u44 44),Z3221,Z3221⟩⟩,⟨⟨(R u65 Z450 65),(R Z4980 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1510,(R Z6194 u82 82),Z1510,Z1510⟩,⟨(R u113 Z2537 113),(R Z7049 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3488⟩,⟨⟨(R u79 Z742 79),(R Z5240 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1819 36),Z6426,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u102 Z2795 102),(R Z7236 u82 82),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3774⟩,⟨⟨Z1038,(R (R Z5521 u26 26) u90 90),Z1038,Z1038⟩,⟨Z2109,(R Z6584 u44 44),Z2109,Z2109⟩,⟨(R Z3017 u90 90),Z7617,(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R Z4244 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4818 u26 26) u72 72) u90 90),Z141,Z141⟩,⟨Z1355,Z6015,Z1355,Z1355⟩,⟨Z2351,Z6782,Z2351,Z2351⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z518 15),Z5073,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1549 u90 90),(R Z6219 u82 82),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2610 49),Z7116,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3557⟩,⟨⟨(R u15 Z759 15),(R Z5302 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1923,(R Z6474 u44 44),Z1923,Z1923⟩,⟨Z2859,(R Z7258 u82 82),Z2859,Z2859⟩,Z3866⟩,⟨⟨(R u24 Z1078 24),(R (R (R Z5568 u26 26) u90 90) u112 112),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2144,Z6624,Z2144,Z2144⟩,⟨Z3068,(R Z7673 u44 44),Z3068,Z3068⟩,(R (R Z4412 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4884 u72 72),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1401,Z6130,Z1401,Z1401⟩,⟨Z2393,Z6830,Z2393,Z2393⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z621 15),(R Z5144 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1644,Z6272,Z1644,Z1644⟩,⟨(R u116 (R (R Z2698 u84 84) u100 100) 116),(R Z7153 u44 44),(R u116 (R (R Z2698 u84 84) u100 100) 116),(R u116 (R (R Z2698 u84 84) u100 100) 116)⟩,Z3644⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5333 u26 26) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,Z6519,Z1977,Z1977⟩,⟨(R u113 Z2940 113),Z7331,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R (R (R Z3996 u26 26) u72 72) u90 90)⟩,⟨⟨(R u24 Z1135 24),Z5746,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2173,(R Z6655 u44 44),Z2173,Z2173⟩,⟨(R u116 Z3117 116),Z7717,(R u116 Z3117 116),(R u116 Z3117 116)⟩,Z4656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4748 u72 72) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1190 24),(R Z5859 u112 112),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2219,Z6698,Z2219,Z2219⟩,⟨Z3196,(R Z7777 u44 44),Z3196,Z3196⟩⟩,⟨⟨(R Z375 u6 6),(R Z4937 u76 76),(R Z375 u6 6),(R Z375 u6 6)⟩,⟨Z1479,Z6166,Z1479,Z1479⟩,⟨(R u49 Z2524 49),Z6870,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3420⟩,⟨⟨(R u70 Z708 70),(R (R (R Z5222 u26 26) u84 84) u90 90),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1765,Z6336,Z1765,Z1765⟩,⟨(R Z2776 u38 38),(R Z7192 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3756⟩,⟨⟨Z972,(R (R Z5429 u26 26) u90 90),Z972,Z972⟩,⟨(R u36 Z2048 36),Z6556,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2992,Z7454,Z2992,Z2992⟩,(R Z4190 u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4785 u26 26) u72 72) u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1256 u26 26),Z5984,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2295,(R Z6757 u82 82),Z2295,Z2295⟩,⟨Z3226,(R Z7825 u44 44),Z3226,Z3226⟩⟩,⟨⟨Z460,(R (R Z5047 u76 76) u112 112),Z460,Z460⟩,⟨(R Z1525 u26 26),(R Z6199 u82 82),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2546 49),Z7057,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3495⟩,⟨⟨(R u79 Z746 79),(R Z5265 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z6434,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R u63 Z2811 63),(R Z7241 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3816⟩,⟨⟨Z1051,(R (R Z5535 u26 26) u90 90),Z1051,Z1051⟩,⟨Z2116,Z6596,Z2116,Z2116⟩,⟨(R u63 Z3025 63),(R Z7638 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4320⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R (R Z4823 u26 26) u72 72) u90 90),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1375,Z6027,Z1375,Z1375⟩,⟨Z2358,Z6817,Z2358,Z2358⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z551 79),Z5087,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1553,(R Z6228 u82 82),Z1553,Z1553⟩,⟨(R u116 (R u113 Z2624 113) 116),Z7120,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3596⟩,⟨⟨(R u15 Z764 15),(R (R Z5308 u84 84) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 (R u70 Z1957 70) 102),Z6490,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R u116 Z2896 116),(R (R Z7267 u44 44) u82 82),(R u116 Z2896 116),(R u116 Z2896 116)⟩,Z3879⟩,⟨⟨Z1085,(R (R Z5579 u26 26) u90 90),Z1085,Z1085⟩,⟨Z2154,Z6631,Z2154,Z2154⟩,⟨(R (R Z3095 u44 44) u52 52),(R Z7681 u44 44),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩,(R Z4456 u112 112)⟩⟩,⟨⟨⟨(R u102 (R u70 Z282 70) 102),(R (R Z4894 u72 72) u112 112),(R u102 (R u70 Z282 70) 102),(R u102 (R u70 Z282 70) 102)⟩,⟨Z1411,Z6135,Z1411,Z1411⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6834 u44 44),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z647 79),Z5173,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1655,Z6287,Z1655,Z1655⟩,⟨(R u49 Z2707 49),(R Z7158 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3665⟩,⟨⟨(R Z888 u26 26),(R (R Z5337 u26 26) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2010,Z6535,Z2010,Z2010⟩,⟨(R u113 Z2952 113),Z7344,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R Z4034 u72 72) u112 112)⟩,⟨⟨Z1167,(R Z5819 u112 112),Z1167,Z1167⟩,⟨Z2177,Z6666,Z2177,Z2177⟩,⟨(R u63 Z3140 63),Z7732,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4672⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21908 ok21908)
