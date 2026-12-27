import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s32989 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136350381572120) (lf 6936777505910978658346) (lf 90117)) (node (lf 57728186064937) (lf 1135039055815114776) (lf 57728186064937) (lf 57728186064937)) (node (lf 1728595) (lf 14966030348) (lf 1728595) (lf 1728595)) (node (lf 136905775325369) (lf 1098997065461956616) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 9887580933094851559428) (lf 1080959579020197934) (lf 9002839868166017318962) (lf 9887580933094851559428)) (node (lf 3288719377) (lf 783718700582027304) (lf 3288719377) (lf 3288719377)) (node (lf 136354006221012) (lf 122606687420454) (lf 136354006221012) (lf 136354006221012)) (node (lf 2105473) (lf 1098981670956531724) (lf 2105473) (lf 2105473))) (node (node (lf 5838921751) (lf 1135043458626453624) (lf 6174621764) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 9298113870836938735660) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852564517) (lf 108858027065412) (lf 7852564517) (lf 7852564517)) (node (lf 3424567) (lf 9002839851673342902292) (lf 3424567) (lf 3424567))) (node (node (lf 1564823) (lf 85768349646872) (lf 1564823) (lf 1564823)) (node (lf 8389107741) (lf 1117010363385905238) (lf 8389107741) (lf 8389107741)) (node (lf 1657386792662138928) (lf 6567707497755597504520) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 3457393) (lf 945853783786012708) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1335443) (lf 1134996726765027356) (lf 846774590507466800) (lf 1335443)) (node (lf 102816082665643) (lf 7895981168451274506268) (lf 102816082665643) (lf 102816082665643)) (node (lf 8043744303020015894674) (lf 81370236354580) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980599019) (lf 103358119837708) (lf 16980599019) (lf 16980599019))) (node (node (lf 11745222791) (lf 927843788759089210) (lf 1098976173398655026) (lf 11745222791)) (node (lf 102816619585683) (lf 954855486422417448) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725718605909) (lf 12818350128) (lf 68725718605909) (lf 68725718605909)) (node (lf 3187075) (lf 747678904554389524) (lf 3187075) (lf 3187075))) (node (node (lf 3959660571) (lf 6715371526736136437776) (lf 108858631225414) (lf 3959660571)) (node (lf 3825541145) (lf 9150404811357684154414) (lf 3825541145) (lf 3825541145)) (node (lf 8121032745) (lf 134148203995204) (lf 8121032745) (lf 8121032745)) (node (lf 3227973) (lf 972886381095862292) (lf 3227973) (lf 3227973))) (node (node (lf 10805813393) (lf 783720896249823256) (lf 10805813393) (lf 10805813393)) (node (lf 3825606689) (lf 1004396184519131144) (lf 3825606689) (lf 3825606689)) (node (lf 16846315699) (lf 74773770305544) (lf 16846315699) (lf 16846315699)) (node (lf 3391869) (lf 118759872757796) (lf 3391869) (lf 3391869)))) (node (node (node (lf 2617319431) (lf 1116985077504344104) (lf 118759872757808) (lf 2617319431)) (node (lf 33538124898341) (lf 8855274910680699322396) (lf 33538124898341) (lf 33538124898341)) (node (lf 134704738771155) (lf 6375735332) (lf 134704738771155) (lf 134704738771155)) (node (lf 14020102025498824769596) (lf 93463052107788) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 5570256915) (lf 113262784675918) (lf 9002902921859335503928) (lf 5570256915)) (node (lf 3422855189) (lf 9298275998224501112872) (lf 3422855189) (lf 3422855189)) (node (lf 1827031) (lf 122607492431922) (lf 1827031) (lf 1827031)) (node (lf 3326229) (lf 9002758786880050085908) (lf 3326229) (lf 3326229))) (node (node (lf 51131384569877) (lf 6715398548333900709904) (lf 134148204068956) (lf 51131384569877)) (node (lf 103916399648939) (lf 954863183003811894) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980467885) (lf 14966030410) (lf 16980467885) (lf 16980467885)) (node (lf 3162451) (lf 828753594659684388) (lf 3162451) (lf 3162451))) (node (node (lf 88859811120682653817520134) (lf 1116988373152940056) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 47834057990151) (lf 105012488110088) (lf 47834057990151) (lf 47834057990151)) (node (lf 139104664461525) (lf 118756382998536) (lf 139104664461525) (lf 139104664461525)) (node (lf 878297594512916496) (lf 115454895603748) (lf 878297594512916496) (lf 878297594512916496)))) (node (node (node (lf 92918464454791) (lf 94568939520044) (lf 1098987168514752560) (lf 92918464454791)) (node (lf 96218744414351) (lf 9150666010240467468316) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804250415303) (lf 14497079332) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093889000144529899614) (lf 846774590507466764) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 5704491029) (lf 1117010368419266646) (lf 972886383780216892) (lf 5704491029)) (node (lf 30239992635415) (lf 9150404810258172526636) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925351) (lf 1004418177973239864) (lf 1925351) (lf 1925351)) (node (lf 3309861) (lf 1098959680723877908) (lf 3309861) (lf 3309861))) (node (node (lf 221207) (lf 8855401004873196158992) (lf 221207) (lf 221207)) (node (lf 499771) (lf 981897974907617358) (lf 499771) (lf 499771)) (node (lf 7449960527) (lf 134148203995228) (lf 7449960527) (lf 7449960527)) (node (lf 3318163) (lf 93465468026916) (lf 3318163) (lf 3318163))) (node (node (lf 31338833174565) (lf 116554675683352) (lf 31338833174565) (lf 31338833174565)) (node (lf 12175328513094792527882) (lf 105015708942348) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577880247) (lf 846751502910849032) (lf 16577880247) (lf 16577880247)) (node (lf 1134996725959720976) (lf 801731997700866086) (lf 1134996725959720976) (lf 1134996725959720976))))) (node (node (node (node (lf 77978150488493595035746308) (lf 774708756574732316) (lf 972880885014036522) (lf 77978150488493595035746308)) (node (lf 89464347826477860678565896) (lf 6862945485923151052828) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 102158438020456222141603906) (lf 134148203995148) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 141303956054201) (lf 81366276538380) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 9887652997286160605188) (lf 1135014320159031342) (lf 846774593460338738) (lf 9887652997286160605188)) (node (lf 26941055115281) (lf 7822239234749645635624) (lf 26941055115281) (lf 26941055115281)) (node (lf 51133398278219) (lf 860288695306485802) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056893) (lf 6979878924) (lf 1056893) (lf 1056893))) (node (node (lf 14429642887) (lf 963849490866044944) (lf 1098993765584617540) (lf 14429642887)) (node (lf 466999) (lf 9298122878036193493036) (lf 466999) (lf 466999)) (node (lf 7047274567) (lf 14965882948) (lf 7047274567) (lf 7047274567)) (node (lf 3506491) (lf 7748479269057321205780) (lf 3506491) (lf 3506491))) (node (node (lf 8191210140627507527822) (lf 774711497837576216) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 139100905906333) (lf 1117012562409160794) (lf 139100905906333) (lf 139100905906333)) (node (lf 1974511) (lf 7305577260705321746440) (lf 1974511) (lf 1974511)) (node (lf 3277173) (lf 1098976173398310948) (lf 3277173) (lf 3277173)))) (node (node (node (lf 872488965) (lf 783718705078321192) (lf 97863514603568) (lf 872488965)) (node (lf 129205167038635) (lf 9150359765465805717532) (lf 129205167038635) (lf 129205167038635)) (node (lf 1744981) (lf 122605479215124) (lf 1744981) (lf 1744981)) (node (lf 16846315707) (lf 115454224138252) (lf 16846315707) (lf 16846315707))) (node (node (lf 1187857) (lf 102265520914490) (lf 972880885953560632) (lf 1187857)) (node (lf 837769598262853778) (lf 963862685677174824) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332555767837) (lf 6375948336) (lf 53332555767837) (lf 53332555767837)) (node (lf 3260675) (lf 846758097832935444) (lf 3260675) (lf 3260675))) (node (node (lf 10537361547) (lf 8855193839290336739344) (lf 1098993765584617546) (lf 10537361547)) (node (lf 12416630952) (lf 954858784957300782) (lf 12416630952) (lf 12416630952)) (node (lf 8255266891) (lf 1004418178912763974) (lf 8255266891) (lf 8255266891)) (node (lf 3162439) (lf 1098959680724090900) (lf 3162439) (lf 3162439))) (node (node (lf 352291) (lf 963864884028997656) (lf 352291) (lf 352291)) (node (lf 1441222253529727008) (lf 1004406080123928584) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 8389566579) (lf 747672311913824264) (lf 8389566579) (lf 8389566579)) (node (lf 3539325) (lf 108856349327396) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11208302727) (lf 878297596391964716) (lf 108856349327408) (lf 11208302727)) (node (lf 26941055082509) (lf 8043735265026314502172) (lf 26941055082509) (lf 26941055082509)) (node (lf 134154915848402) (lf 122607894986788) (lf 134154915848402) (lf 134154915848402)) (node (lf 17249050869) (lf 93464662720524) (lf 17249050869) (lf 17249050869))) (node (node (lf 12013707411) (lf 963886881576763476) (lf 9002956965054864048184) (lf 12013707411)) (node (lf 4094107669) (lf 7822203208151649861676) (lf 4094107669) (lf 4094107669)) (node (lf 12987084341976450695200) (lf 122610043469874) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3473689) (lf 765693305077186580) (lf 3473689) (lf 3473689))) (node (node (lf 85837127663781805736280076) (lf 783705506442493968) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001394393259) (lf 1116992771199860790) (lf 138001394393259) (lf 138001394393259)) (node (lf 16175112365) (lf 122610043732050) (lf 16175112365) (lf 16175112365)) (node (lf 3391829) (lf 118758396182564) (lf 3391829) (lf 3391829))) (node (node (lf 100616656707719) (lf 1080963973643681816) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035945575865442498) (lf 81370235961356) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1117027414004498644) (lf 972875385174114312) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 927848735286345744) (lf 134154915053604) (lf 927848735286345744) (lf 927848735286345744)))) (node (node (node (lf 756683911430455428) (lf 1116987276527599660) (lf 115454895603760) (lf 756683911430455428)) (node (lf 855780147877691534) (lf 6715389554328785485864) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 118211661586583) (lf 12818645028) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105567) (lf 101159633616908) (lf 2105567) (lf 2105567))) (node (node (lf 85771907383428) (lf 1080983770423492698) (lf 945859282820808764) (lf 85771907383428)) (node (lf 11437512781245968695318) (lf 837764095133827116) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1990891) (lf 122607895380024) (lf 1990891) (lf 1990891)) (node (lf 3424553) (lf 7305712375291212873748) (lf 3424553) (lf 3424553))) (node (node (lf 778255) (lf 9298140877041540218896) (lf 778255) (lf 778255)) (node (lf 4094124061) (lf 8043744303011894837332) (lf 4094124061) (lf 4094124061)) (node (lf 16175194319) (lf 134155384815720) (lf 16175194319) (lf 16175194319)) (node (lf 3473761) (lf 4563796004) (lf 3473761) (lf 3473761))) (node (node (lf 26940786663433) (lf 981902372551442456) (lf 26940786663433) (lf 26940786663433)) (node (lf 61028197556295) (lf 103360468844556) (lf 61028197556295) (lf 61028197556295)) (node (lf 2039929) (lf 945830694041976840) (lf 2039929) (lf 2039929)) (node (lf 94568939094040) (lf 91266444984358) (lf 94568939094040) (lf 94568939094040))))) (node (node (node (node (lf 1335429) (lf 878301993364799516) (lf 93463454973994) (lf 1335429)) (node (lf 11342758024) (lf 8855193845887406506012) (lf 11342758024) (lf 11342758024)) (node (lf 120410953392339) (lf 860278798225293332) (lf 120410953392339) (lf 120410953392339)) (node (lf 1121531563521802424) (lf 81368424022028) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5301723143) (lf 954870335600754742) (lf 1098976173398458418) (lf 5301723143)) (node (lf 62125695672337) (lf 9150404808059149271080) (lf 62125695672337) (lf 62125695672337)) (node (lf 138003407855771) (lf 118760074985514) (lf 138003407855771) (lf 138003407855771)) (node (lf 8657969249) (lf 14496120844) (lf 8657969249) (lf 8657969249))) (node (node (lf 31338296188937) (lf 6198808649475800924176) (lf 6980075588) (lf 31338296188937)) (node (lf 3825655833) (lf 9298140892434703007788) (lf 3825655833) (lf 3825655833)) (node (lf 16040911015) (lf 14967046212) (lf 16040911015) (lf 16040911015)) (node (lf 3408193) (lf 9002857866071852417044) (lf 3408193) (lf 3408193))) (node (node (lf 270365) (lf 927833887449874456) (lf 270365) (lf 270365)) (node (lf 1135011022429847708) (lf 1117024657037197408) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7718199347) (lf 747672307484622856) (lf 7718199347) (lf 7718199347)) (node (lf 3424633) (lf 118759604289572) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483134469) (lf 837761900606865448) (lf 891813885987192880) (lf 2483134469)) (node (lf 8633913991695816810658) (lf 8855220867485170778140) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 64327135158341) (lf 81370236551188) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298289549712696230074) (lf 765703198936973324) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10035244966473436872712) (lf 1116994973108994106) (lf 891813885987291192) (lf 10035244966473436872712)) (node (lf 8929061901273685835922) (lf 8855419032465845207080) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12839366271999406669852) (lf 6376095792) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3178765) (lf 118757188206612) (lf 3178765) (lf 3178765))) (node (node (lf 14698111123) (lf 6715389541134645952528) (lf 118761349513298) (lf 14698111123)) (node (lf 136351858475176) (lf 8855419035764380090414) (lf 136351858475176) (lf 136351858475176)) (node (lf 2056427) (lf 108864469794886) (lf 2056427) (lf 2056427)) (node (lf 3244363) (lf 118757188665364) (lf 3244363) (lf 3244363))) (node (node (lf 1466531) (lf 1116987273641295896) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 891817738707189768) (lf 581699) (lf 581699)) (node (lf 8389566549) (lf 765686710423339016) (lf 8389566549) (lf 8389566549)) (node (lf 3506559) (lf 6979878948) (lf 3506559) (lf 3506559)))) (node (node (node (lf 11208417415) (lf 878304193461829676) (lf 6174572592) (lf 11208417415)) (node (lf 12617883818) (lf 963856088607408156) (lf 12617883818) (lf 12617883818)) (node (lf 134154915848340) (lf 6375899172) (lf 134154915848340) (lf 134154915848340)) (node (lf 1056887) (lf 101158828245004) (lf 1056887) (lf 1056887))) (node (node (lf 12013756563) (lf 116561319559252) (lf 1098979471933538360) (lf 12013756563)) (node (lf 7852204053) (lf 9150368781461153497132) (lf 7852204053) (lf 7852204053)) (node (lf 876647) (lf 1004406083345154104) (lf 876647) (lf 876647)) (node (lf 3490077) (lf 828743699055116308) (lf 3490077) (lf 3490077))) (node (node (lf 87971467575444) (lf 8855256889685120040976) (lf 87971467575444) (lf 87971467575444)) (node (lf 138001260109979) (lf 963872581281824826) (lf 138001260109979) (lf 138001260109979)) (node (lf 2072805) (lf 1098993765584724050) (lf 2072805) (lf 2072805)) (node (lf 3473751) (lf 801734195516096548) (lf 3473751) (lf 3473751))) (node (node (lf 127005875364007) (lf 1080966172666970136) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466157489704943750) (lf 14965571596) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121147479) (lf 828737102790721544) (lf 8121147479) (lf 8121147479)) (node (lf 981874338628845584) (lf 6936741474914936373286) (lf 981874338628845584) (lf 981874338628845584)))) (node (node (node (lf 1138699) (lf 878301994572759086) (lf 14496366640) (lf 1138699)) (node (lf 8781505959233624260750) (lf 8043555127638289121320) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8191327264458147414166) (lf 860285396503117862) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056415) (lf 101162049536012) (lf 2056415) (lf 2056415))) (node (node (lf 954848892909928580) (lf 131952334995552) (lf 103361073086524) (lf 954848892909928580)) (node (lf 135802102669491) (lf 927836087681400876) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990819) (lf 122608163520572) (lf 1990819) (lf 1990819)) (node (lf 3326251) (lf 6936804515414115024916) (lf 3326251) (lf 3326251))) (node (node (lf 1319055) (lf 9298239956233342550032) (lf 1319055) (lf 1319055)) (node (lf 499757) (lf 9298140914424935563348) (lf 499757) (lf 499757)) (node (lf 16040911055) (lf 846751500762972168) (lf 16040911055) (lf 16040911055)) (node (lf 3162467) (lf 6174408740) (lf 3162467) (lf 3162467))) (node (node (lf 57727112241161) (lf 1135024762163740696) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893165199) (lf 108858027065356) (lf 13893165199) (lf 13893165199)) (node (lf 66528306077753) (lf 891787497976676360) (lf 66528306077753) (lf 66528306077753)) (node (lf 107214597963800) (lf 828755793683021866) (lf 107214597963800) (lf 107214597963800))))) (node (node (node (node (lf 1335431) (lf 89620667432988) (lf 891806191687614506) (lf 1335431)) (node (lf 32438747504683) (lf 6715389547731715719196) (lf 32438747504683) (lf 32438747504683)) (node (lf 133604958691475) (lf 1004403881905946644) (lf 133604958691475) (lf 133604958691475)) (node (lf 8389615707) (lf 93461307228172) (lf 8389615707) (lf 8389615707))) (node (node (lf 11745239183) (lf 1080971125167358006) (lf 9002956961756329164850) (lf 11745239183)) (node (lf 7583703057) (lf 8855274917277769089064) (lf 7583703057) (lf 7583703057)) (node (lf 137453853434010) (lf 1099000916034355242) (lf 137453853434010) (lf 137453853434010)) (node (lf 17249050865) (lf 14496366604) (lf 17249050865) (lf 17249050865))) (node (node (lf 10330428896601853558792) (lf 8855139796094808195088) (lf 9002956972751445442630) (lf 10330428896601853558792)) (node (lf 466969) (lf 9150666019036560490540) (lf 466969) (lf 466969)) (node (lf 1108016365720617126) (lf 12818645060) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522881) (lf 118757188468756) (lf 3522881) (lf 3522881))) (node (node (lf 6509830169) (lf 92365419511832) (lf 6509830169) (lf 6509830169)) (node (lf 1564855) (lf 122604673400840) (lf 1564855) (lf 1564855)) (node (lf 16443662515) (lf 846751500763168776) (lf 16443662515) (lf 16443662515)) (node (lf 3539321) (lf 103358656905252) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630814725) (lf 92369916264488) (lf 101161244229680) (lf 4630814725)) (node (lf 1417261) (lf 8855256896282189807644) (lf 1417261) (lf 1417261)) (node (lf 51132995510293) (lf 1099000914557960212) (lf 51132995510293) (lf 51132995510293)) (node (lf 14020102025499227619420) (lf 93461709930508) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 87970662170760) (lf 954876383787122766) (lf 101162049634360) (lf 87970662170760)) (node (lf 7852204083) (lf 1116985074618466344) (lf 7852204083) (lf 7852204083)) (node (lf 778331) (lf 134153237332016) (lf 778331) (lf 778331)) (node (lf 3440913) (lf 747678905225494548) (lf 3440913) (lf 3440913))) (node (node (lf 1286173) (lf 774698307187736592) (lf 1098993765584797778) (lf 1286173)) (node (lf 67623924949035) (lf 9150666020136072118318) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980517099) (lf 122609640030282) (lf 16980517099) (lf 16980517099)) (node (lf 3359055) (lf 1098959680724238356) (lf 3359055) (lf 3359055))) (node (node (lf 88255274378863047984037892) (lf 963865983540641816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 1004418174752014344) (lf 1728707) (lf 1728707)) (node (lf 139104664576213) (lf 74771354484744) (lf 139104664576213) (lf 139104664576213)) (node (lf 756694357259911184) (lf 1098987168514752548) (lf 756694357259911184) (lf 756694357259911184)))) (node (node (node (lf 1677795333) (lf 963864889196724268) (lf 945864778902454320) (lf 1677795333)) (node (lf 61026049810471) (lf 9298140883638609985564) (lf 61026049810471) (lf 61026049810471)) (node (lf 12618104422856248573974) (lf 12818399268) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1007727) (lf 14495907852) (lf 1007727) (lf 1007727))) (node (node (lf 1677893651) (lf 981902379597906006) (lf 118759872823356) (lf 1677893651)) (node (lf 7852040213) (lf 7822239236948668891180) (lf 7852040213) (lf 7852040213)) (node (lf 1925349) (lf 891817741928415288) (lf 1925349) (lf 1925349)) (node (lf 3522847) (lf 945837291111579668) (lf 3522847) (lf 3522847))) (node (node (lf 103364831715476) (lf 8855391997673941401616) (lf 103364831715476) (lf 103364831715476)) (node (lf 9224227824150620029082) (lf 9298276008120105762874) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135039063198040236) (lf 134154915668084) (lf 1135039063198040236) (lf 1135039063198040236)) (node (lf 3490139) (lf 891806189405683748) (lf 3490139) (lf 3490139))) (node (node (lf 8486322021408760414342) (lf 113256140750872) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7046995977) (lf 93464864047116) (lf 7046995977) (lf 7046995977)) (node (lf 16712130791) (lf 846751501300236296) (lf 16712130791) (lf 16712130791)) (node (lf 1080953530431176720) (lf 91264028901414) (lf 1080953530431176720) (lf 1080953530431176720)))) (node (node (node (lf 11476787339) (lf 981880387217866798) (lf 134148204068912) (lf 11476787339)) (node (lf 62125695688749) (lf 9297933724652820332584) (lf 62125695688749) (lf 62125695688749)) (node (lf 136903762043093) (lf 105014501130278) (lf 136903762043093) (lf 136903762043093)) (node (lf 2023615) (lf 945859281344233484) (lf 2023615) (lf 2023615))) (node (node (lf 1677910023) (lf 138551552344160) (lf 118760543928388) (lf 1677910023)) (node (lf 135801968418983) (lf 8043735273822407524396) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852597349) (lf 118760075132988) (lf 7852597349) (lf 7852597349)) (node (lf 3178801) (lf 7748461254658811691028) (lf 3178801) (lf 3178801))) (node (node (lf 1269903) (lf 819740897712504856) (lf 1269903) (lf 1269903)) (node (lf 8389107757) (lf 9150666041026793046100) (lf 8389107757) (lf 8389107757)) (node (lf 1974385) (lf 74772964802568) (lf 1974385) (lf 1974385)) (node (lf 3506539) (lf 846774590507466788) (lf 3506539) (lf 3506539))) (node (node (lf 31338833158153) (lf 131948912312344) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695889) (lf 115455096930316) (lf 1695889) (lf 1695889)) (node (lf 13872528070710259417144) (lf 74773770616840) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 117658683621400) (lf 93463454810154) (lf 117658683621400) (lf 117658683621400)))))) (node (node (node (node (node (lf 90119) (lf 136352529055768) (lf 801734196724121642) (lf 90119)) (node (lf 57727649128457) (lf 1135043453861691416) (lf 57727649128457) (lf 57727649128457)) (node (lf 50033618231379) (lf 6980100108) (lf 50033618231379) (lf 50033618231379)) (node (lf 141303956283609) (lf 74773770764296) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 9887652990688889487364) (lf 1080971124630487086) (lf 846774591044419634) (lf 9887652990688889487364)) (node (lf 7583703087) (lf 8855220874082240544808) (lf 7583703087) (lf 7583703087)) (node (lf 16644776150) (lf 1098983323579875366) (lf 16644776150) (lf 16644776150)) (node (lf 8658067577) (lf 108856349327372) (lf 8658067577) (lf 8658067577))) (node (node (lf 12282159251) (lf 756683904919994384) (lf 118761349333060) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 963864884700430380) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6778560549) (lf 122608834625604) (lf 6778560549) (lf 6778560549)) (node (lf 3522871) (lf 846758098370002964) (lf 3522871) (lf 3522871))) (node (node (lf 1826967) (lf 1080949679992307736) (lf 1826967) (lf 1826967)) (node (lf 103916399599773) (lf 1135024762163822678) (lf 103916399599773) (lf 103916399599773)) (node (lf 1657395039200722992) (lf 6789068426640514777096) (lf 1657395039200722992) (lf 1657395039200722992)) (node (lf 3482023) (lf 118759201587236) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 1135014318951071772) (lf 97861098684464) (lf 1597587)) (node (lf 96218878664843) (lf 8043555121041219354652) (lf 96218878664843) (lf 96218878664843)) (node (lf 8929188018558074372242) (lf 122605479165972) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980599003) (lf 4563697676) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892706439) (lf 954870335869190202) (lf 1098976173398753330) (lf 13892706439)) (node (lf 133603213631667) (lf 8855392010868080934952) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398294557) (lf 6375899184) (lf 51133398294557) (lf 51133398294557)) (node (lf 3195139) (lf 81367081975828) (lf 3195139) (lf 3195139))) (node (node (lf 6107144219) (lf 6862945479326081286160) (lf 1098987168514932806) (lf 6107144219)) (node (lf 8120639529) (lf 837765194645454894) (lf 8120639529) (lf 8120639529)) (node (lf 108807751488355205487820840) (lf 134155384815684) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3260741) (lf 891794097059708948) (lf 3260741) (lf 3260741))) (node (node (lf 10805805200) (lf 819749693805658136) (lf 10805805200) (lf 10805805200)) (node (lf 8657510449) (lf 105012487651336) (lf 8657510449) (lf 8657510449)) (node (lf 16309182643) (lf 1098953083654012936) (lf 16309182643) (lf 16309182643)) (node (lf 3416479) (lf 103360267517988) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4765048839) (lf 1116999921246863400) (lf 103360267518000) (lf 4765048839)) (node (lf 24741897609229) (lf 9150422815860589019164) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307530389) (lf 14965669924) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980599029) (lf 891806189405683724) (lf 16980599029) (lf 16980599029))) (node (node (lf 5570453523) (lf 1080977173353726030) (lf 118759604437048) (lf 5570453523)) (node (lf 7852154917) (lf 6715398563727063498796) (lf 7852154917) (lf 7852154917)) (node (lf 1827023) (lf 891817741525762098) (lf 1827023) (lf 1827023)) (node (lf 3375385) (lf 765693303735009300) (lf 3375385) (lf 3375385))) (node (node (lf 51131384569869) (lf 6862972500923845558288) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399648923) (lf 981884780768084022) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925293) (lf 14966128714) (lf 1925293) (lf 1925293)) (node (lf 3227987) (lf 846767993437601828) (lf 3227987) (lf 3227987))) (node (node (lf 100617059377319) (lf 1135002771930857496) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217821735768159698950) (lf 122604674154504) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9298276040563618513108) (lf 74772965097480) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 819744752043212816) (lf 1098993765584617508) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 92918464454789) (lf 107213927219244) (lf 14496120880) (lf 92918464454789)) (node (lf 131403384971431) (lf 9298239962830412316700) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311441649815) (lf 14967046180) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105595) (lf 97861098684428) (lf 2105595) (lf 2105595))) (node (node (lf 83418980732527781374738436) (lf 1135024766928781398) (lf 891816086486958140) (lf 83418980732527781374738436)) (node (lf 65424633258023) (lf 9297978762848117375020) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990887) (lf 118760075100216) (lf 1990887) (lf 1990887)) (node (lf 3326245) (lf 6789203541226405904404) (lf 3326245) (lf 3326245))) (node (node (lf 778267) (lf 981863890047156240) (lf 778267) (lf 778267)) (node (lf 4094124077) (lf 1080977167783559246) (lf 4094124077) (lf 4094124077)) (node (lf 7449731119) (lf 134155384815708) (lf 7449731119) (lf 7449731119)) (node (lf 3375457) (lf 97859890708516) (lf 3375457) (lf 3375457))) (node (node (lf 22542605918217) (lf 1080980466318344216) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175328519691862294538) (lf 101161445556236) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577781975) (lf 846751503716155400) (lf 16577781975) (lf 16577781975)) (node (lf 1135014318145765392) (lf 6936804525309719674918) (lf 1135014318145765392) (lf 1135014318145765392))))) (node (node (node (node (lf 1106053) (lf 878296495806578716) (lf 846770194608521258) (lf 1106053)) (node (lf 101716168335497) (lf 7822176177757792567324) (lf 101716168335497) (lf 101716168335497)) (node (lf 102157552558725185994768402) (lf 134155384815628) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153058410315284696) (lf 81367081844748) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3154255887) (lf 837769597188259894) (lf 9002857882564526833714) (lf 3154255887)) (node (lf 62125695672361) (lf 7896026211044618059816) (lf 62125695672361) (lf 62125695672361)) (node (lf 67626206978131) (lf 1004403883382341674) (lf 67626206978131) (lf 67626206978131)) (node (lf 8658034801) (lf 134148203773964) (lf 8658034801) (lf 8658034801))) (node (node (lf 14429905047) (lf 79171279847440) (lf 14496268356) (lf 14429905047)) (node (lf 3825655833) (lf 981879283209945132) (lf 3825655833) (lf 3825655833)) (node (lf 7047274535) (lf 115455096930372) (lf 7047274535) (lf 7047274535)) (node (lf 3522875) (lf 972880883537641492) (lf 3522875) (lf 3522875))) (node (node (lf 1318945) (lf 783718697226534936) (lf 1318945) (lf 1318945)) (node (lf 103916332482716) (lf 1135026961187078234) (lf 103916332482716) (lf 103916332482716)) (node (lf 2105585) (lf 666607517815701512) (lf 2105585) (lf 2105585)) (node (lf 3309941) (lf 846777889042399268) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1409359877) (lf 878297596123529256) (lf 1098976173398310960) (lf 1409359877)) (node (lf 102816082649227) (lf 9297933718055750565916) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995625029) (lf 1004418175557320724) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846250203) (lf 14495809548) (lf 16846250203) (lf 16846250203))) (node (node (lf 26939175854093) (lf 107214866743354) (lf 846777891189915704) (lf 26939175854093)) (node (lf 1089973376620322978) (lf 8855401018067335692328) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725987057693) (lf 122609640030256) (lf 68725987057693) (lf 68725987057693)) (node (lf 3285391) (lf 81368424153108) (lf 3285391) (lf 3285391))) (node (node (lf 12550643867) (lf 9150341744470226436112) (lf 14496268362) (lf 12550643867)) (node (lf 136351858475176) (lf 8855392014166615818286) (lf 136351858475176) (lf 136351858475176)) (node (lf 7181262891) (lf 122610043633734) (lf 7181262891) (lf 7181262891)) (node (lf 3424585) (lf 972892978165727252) (lf 3424585) (lf 3424585))) (node (node (lf 417827) (lf 981879282806915096) (lf 417827) (lf 417827)) (node (lf 1441222253529661472) (lf 105012487815176) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 68727597867093) (lf 765686706665242632) (lf 68727597867093) (lf 68727597867093)) (node (lf 3359103) (lf 115454224400420) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13355786375) (lf 819749701120606252) (lf 4966613040) (lf 13355786375)) (node (lf 33538393350157) (lf 954848889352650780) (lf 33538393350157) (lf 33538393350157)) (node (lf 118761551708308) (lf 105015977410596) (lf 118761551708308) (lf 118761551708308)) (node (lf 17249050813) (lf 93465468026892) (lf 17249050813) (lf 17249050813))) (node (node (lf 14161191059) (lf 981901273039798307) (lf 118759604584504) (lf 14161191059)) (node (lf 7852236857) (lf 7895990184446622285868) (lf 7852236857) (lf 7852236857)) (node (lf 1585337444088922144) (lf 105015306682418) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3490073) (lf 765693305479839764) (lf 3490073) (lf 3490073))) (node (node (lf 103914386186389) (lf 8855220860888101011472) (lf 103914386186389) (lf 103914386186389)) (node (lf 138001394393243) (lf 1135007169977778230) (lf 138001394393243) (lf 138001394393243)) (node (lf 2072817) (lf 115455097012306) (lf 2072817) (lf 2072817)) (node (lf 3359063) (lf 91266444738596) (lf 3359063) (lf 3359063))) (node (node (lf 127005875314855) (lf 1116992771199516696) (lf 127005875314855) (lf 127005875314855)) (node (lf 963883583311200390) (lf 122605478772748) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1135041812513980628) (lf 801715507442368520) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 954870333050617872) (lf 6980075556) (lf 954870333050617872) (lf 954870333050617872)))) (node (node (node (lf 92368171745412) (lf 1116999921515298860) (lf 115455700910128) (lf 92368171745412)) (node (lf 1071961176664260774) (lf 6862963506918730334248) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804116164759) (lf 14966128676) (lf 135804116164759) (lf 135804116164759)) (node (lf 2105535) (lf 891813885987192844) (lf 2105535) (lf 2105535))) (node (node (lf 954848892909928580) (lf 1117012567442522202) (lf 118759873019964) (lf 954848892909928580)) (node (lf 11437512781245968597014) (lf 8855274919476792344620) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1925315) (lf 1099000916973879352) (lf 1925315) (lf 1925315)) (node (lf 3162411) (lf 972875385979420692) (lf 3162411) (lf 3162411))) (node (node (lf 10551960966120767406094) (lf 1080943082923098128) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 8389107771) (lf 963886874932985940) (lf 8389107771) (lf 8389107771)) (node (lf 16175194287) (lf 666607512983797768) (lf 16175194287) (lf 16175194287)) (node (lf 3490145) (lf 108856349163556) (lf 3490145) (lf 3490145))) (node (node (lf 57727649128487) (lf 117654187327512) (lf 57727649128487) (lf 57727649128487)) (node (lf 12322920488879339945998) (lf 12818350092) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 66528440393785) (lf 118756383162376) (lf 66528440393785) (lf 66528440393785)) (node (lf 107213926793240) (lf 91266445033510) (lf 107213926793240) (lf 107213926793240))))) (node (node (node (node (lf 1597573) (lf 837759151358033948) (lf 118758664863786) (lf 1597573)) (node (lf 101166412513416) (lf 9150341751067296202780) (lf 101166412513416) (lf 101166412513416)) (node (lf 133605092925651) (lf 1004396185324437524) (lf 133605092925651) (lf 133605092925651)) (node (lf 1153058410315055288) (lf 118757188075532) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 5301985295) (lf 981884785264377910) (lf 972886383109128242) (lf 5301985295)) (node (lf 3288670225) (lf 9297978760649094119464) (lf 3288670225) (lf 3288670225)) (node (lf 137453853434066) (lf 122610043404330) (lf 137453853434066) (lf 137453853434066)) (node (lf 1056881) (lf 118761349333004) (lf 1056881) (lf 1056881))) (node (node (lf 84626873552489231146975240) (lf 6346382602065745772560) (lf 134148203970628) (lf 84626873552489231146975240)) (node (lf 8120639543) (lf 1080958476085887020) (lf 8120639543) (lf 8120639543)) (node (lf 16577781959) (lf 12818546756) (lf 16577781959) (lf 16577781959)) (node (lf 3440961) (lf 891794094777991188) (lf 3440961) (lf 3440961))) (node (node (lf 6509830173) (lf 954855485616750616) (lf 6509830173) (lf 6509830173)) (node (lf 1135011022429847708) (lf 1135039055815114848) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16577896691) (lf 74770012209160) (lf 16577896691) (lf 16577896691)) (node (lf 3449251) (lf 101161244229668) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 927848736896958504) (lf 101160036270128) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 9150368772665060474908) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 46734814781461) (lf 122605479362580) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072701) (lf 91262686642188) (lf 2072701) (lf 2072701))) (node (node (lf 10035244966473436856328) (lf 1116999922454822970) (lf 945857082321043512) (lf 10035244966473436856328)) (node (lf 4094107699) (lf 9150566937645734903848) (lf 4094107699) (lf 4094107699)) (node (lf 12839492372788973043740) (lf 14966030384) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3244301) (lf 81370034765844) (lf 3244301) (lf 3244301))) (node (node (lf 12550627467) (lf 6862963493724590800912) (lf 1098997070428012626) (lf 12550627467)) (node (lf 16644513960) (lf 1080959575597514798) (lf 16644513960) (lf 16644513960)) (node (lf 1925291) (lf 122608834904134) (lf 1925291) (lf 1925291)) (node (lf 3260747) (lf 118757188763668) (lf 3260747) (lf 3260747))) (node (node (lf 3020234789) (lf 1135001672419213336) (lf 3020234789) (lf 3020234789)) (node (lf 614467) (lf 1004411577682149384) (lf 614467) (lf 614467)) (node (lf 112434676557187077582389332) (lf 801715503818473480) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3539327) (lf 134148203773988) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13355901063) (lf 927836092177694764) (lf 6979878960) (lf 13355901063)) (node (lf 1433647) (lf 981870487116922908) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 14965833764) (lf 1761367) (lf 1761367)) (node (lf 1056879) (lf 103358119936012) (lf 1056879) (lf 1056879))) (node (node (lf 14161240211) (lf 1080980471888609364) (lf 1098979471933636664) (lf 14161240211)) (node (lf 4093943829) (lf 9297942734051098345516) (lf 4093943829) (lf 4093943829)) (node (lf 942187) (lf 105015709040696) (lf 942187) (lf 942187)) (node (lf 3522845) (lf 846758097833033748) (lf 3522845) (lf 3522845))) (node (node (lf 846764701413228692) (lf 8855274904083629555728) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 138001260044443) (lf 1080966172667281466) (lf 138001260044443) (lf 138001260044443)) (node (lf 16980418733) (lf 14496292956) (lf 16980418733) (lf 16980418733)) (node (lf 3539287) (lf 828755793682972708) (lf 3539287) (lf 3539287))) (node (node (lf 6715398561535624495238) (lf 1116994970222805016) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047012421) (lf 105014500835340) (lf 7047012421) (lf 7047012421)) (node (lf 8121147447) (lf 7305739390291907379208) (lf 8121147447) (lf 8121147447)) (node (lf 981891930814890000) (lf 765703201084489766) (lf 981891930814890000) (lf 981891930814890000)))) (node (node (node (lf 2885787659) (lf 837765199141748782) (lf 134154915053616) (lf 2885787659)) (node (lf 26941189365801) (lf 774711501327269928) (lf 26941189365801) (lf 26941189365801)) (node (lf 9076798002144061571222) (lf 860288695038050342) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056383) (lf 103358656905228) (lf 2056383) (lf 2056383))) (node (node (lf 116558702747780) (lf 131954482479200) (lf 1098981670956793916) (lf 116558702747780)) (node (lf 101717107859607) (lf 8855364991469339918380) (lf 101717107859607) (lf 101717107859607)) (node (lf 1597603) (lf 103360468959292) (lf 1597603) (lf 1597603)) (node (lf 3359023) (lf 828743699860488212) (lf 3359023) (lf 3359023))) (node (node (lf 1564833) (lf 9298275985030361579536) (lf 1564833) (lf 1564833)) (node (lf 499741) (lf 1080980466318442580) (lf 499741) (lf 499741)) (node (lf 16040911023) (lf 74771354189832) (lf 16040911023) (lf 16040911023)) (node (lf 3342691) (lf 6979715108) (lf 3342691) (lf 3342691))) (node (node (lf 31339370061861) (lf 119853210615832) (lf 31339370061861) (lf 31339370061861)) (node (lf 16040714383) (lf 122608834625548) (lf 16040714383) (lf 16040714383)) (node (lf 13872528070710259515496) (lf 972886380290555912) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 107214866432024) (lf 846770192460939306) (lf 107214866432024) (lf 107214866432024))))) (node (node (node (node (lf 1597575) (lf 107212853477404) (lf 93464662982698) (lf 1597575)) (node (lf 25841543503883) (lf 6862963500321660567580) (lf 25841543503883) (lf 25841543503883)) (node (lf 133605361377491) (lf 846758100181942292) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615675) (lf 3221520396) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892722831) (lf 1116999922186387510) (lf 118759202029618) (lf 13892722831)) (node (lf 91882494582086001678942224) (lf 9150422822457658785832) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332555817045) (lf 105015708942384) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249018097) (lf 134154915053580) (lf 17249018097) (lf 17249018097))) (node (node (lf 10330428900450345598984) (lf 9150287701274697891856) (lf 118760544108614) (lf 10330428900450345598984)) (node (lf 991289) (lf 9298239971626505338924) (lf 991289) (lf 991289)) (node (lf 8121098345) (lf 6980100164) (lf 8121098345) (lf 8121098345)) (node (lf 3547567) (lf 81370035027988) (lf 3547567) (lf 3547567))) (node (node (lf 270353) (lf 1080956277062172696) (lf 270353) (lf 270353)) (node (lf 1564847) (lf 1004384089891045384) (lf 1564847) (lf 1564847)) (node (lf 16577880275) (lf 74771354386440) (lf 16577880275) (lf 16577880275)) (node (lf 3187075) (lf 891816085010481188) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 107213658783784) (lf 101162049536048) (lf 10000343173)) (node (lf 26941055131685) (lf 9150404801462079504412) (lf 26941055131685) (lf 26941055131685)) (node (lf 64327672045589) (lf 105014500835364) (lf 64327672045589) (lf 64327672045589)) (node (lf 14020102025499227619388) (lf 801734195516096524) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1204243) (lf 963883583041880142) (lf 1098979471933341752) (lf 1204243)) (node (lf 4094058533) (lf 1134999473396383784) (lf 4094058533) (lf 4094058533)) (node (lf 778327) (lf 134155384815664) (lf 778327) (lf 778327)) (node (lf 3457297) (lf 6936723450620822208532) (lf 3457297) (lf 3457297))) (node (node (lf 51129505521677) (lf 8855211853688846254096) (lf 14496366684) (lf 51129505521677)) (node (lf 11585104750433446281258) (lf 9298239972726016966702) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1974507) (lf 14496292938) (lf 1974507) (lf 1974507)) (node (lf 3440975) (lf 1098959680724336660) (lf 3440975) (lf 3440975))) (node (node (lf 1368103) (lf 981880382318559256) (lf 1368103) (lf 1368103)) (node (lf 11953940565910645915652) (lf 122610043125768) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104933028069) (lf 891787497708060680) (lf 139104933028069) (lf 139104933028069)) (node (lf 878294295977984016) (lf 14496120868) (lf 878294295977984016) (lf 878294295977984016)))) (node (node (node (lf 1677860873) (lf 963877534184423468) (lf 118760543928368) (lf 1677860873)) (node (lf 11142328842871013457934) (lf 1080949679992864796) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 119311441748167) (lf 6375948324) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007711) (lf 6174408716) (lf 1007711) (lf 1007711))) (node (node (lf 1946361877) (lf 117658683703382) (lf 103360267583548) (lf 1946361877)) (node (lf 11363716799950966112276) (lf 7896026213243641315372) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1990885) (lf 1004411580903374904) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 118757188304916) (lf 3178789) (lf 3178789))) (node (node (lf 270359) (lf 9150539902853831098384) (lf 270359) (lf 270359)) (node (lf 9224227824150619963546) (lf 8043735292514105196622) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1957999) (lf 134154915053663) (lf 1957999) (lf 1957999)) (node (lf 3178845) (lf 93463454760996) (lf 3178845) (lf 3178845))) (node (node (lf 8486322024707295297670) (lf 1080977167783411736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 180326886850568) (lf 12818186252) (lf 180326886850568) (lf 180326886850568)) (node (lf 16712130775) (lf 7305757404690416893960) (lf 16712130775) (lf 16712130775)) (node (lf 1080971122617221136) (lf 118758396264486) (lf 1080971122617221136) (lf 1080971122617221136)))) (node (node (node (lf 11476885643) (lf 981891932828155950) (lf 6936804531906789441586) (lf 11476885643)) (node (lf 3288719401) (lf 6715398561528040243240) (lf 3288719401) (lf 3288719401)) (node (lf 136354006221012) (lf 122606687174694) (lf 136354006221012) (lf 136354006221012)) (node (lf 1958111) (lf 118759872757772) (lf 1958111) (lf 1958111))) (node (node (lf 3691192343) (lf 1117024662070427760) (lf 108857825738820) (lf 3691192343)) (node (lf 135801968320663) (lf 954857685445673004) (lf 135801968320663) (lf 135801968320663)) (node (lf 7047258181) (lf 103360469106748) (lf 7047258181) (lf 7047258181)) (node (lf 3391797) (lf 972878684514353172) (lf 3391797) (lf 3391797))) (node (node (lf 1564827) (lf 837755296490422296) (lf 1564827) (lf 1564827)) (node (lf 8389107741) (lf 9298239993616737894484) (lf 8389107741) (lf 8389107741)) (node (lf 62129856913457) (lf 74773770108936) (lf 62129856913457) (lf 62129856913457)) (node (lf 3285391) (lf 97861098684452) (lf 3285391) (lf 3285391))) (node (node (lf 57728185999397) (lf 136347495694360) (lf 57728185999397) (lf 57728185999397)) (node (lf 16174932113) (lf 14497079308) (lf 16174932113) (lf 16174932113)) (node (lf 13872528070710125199416) (lf 945830694713180168) (lf 13872528070710125199416) (lf 13872528070710125199416)) (node (lf 117660831105048) (lf 118758664699946) (lf 117660831105048) (lf 117660831105048)))))) (node (node (node (node (node (lf 155655) (lf 138549404860440) (lf 801734199140040746) (lf 155655)) (node (lf 57728185999369) (lf 6346436651858344083484) (lf 57728185999369) (lf 57728185999369)) (node (lf 63228026216531) (lf 14966128652) (lf 63228026216531) (lf 63228026216531)) (node (lf 141303956283577) (lf 1098953083654471688) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9887652997286160605194) (lf 1116999921649516590) (lf 972880885550907442) (lf 9887652997286160605194)) (node (lf 62125695688721) (lf 9150368779262130241576) (lf 62125695688721) (lf 62125695688721)) (node (lf 16644776148) (lf 1099000915765919782) (lf 16644776148) (lf 16644776148)) (node (lf 8658067569) (lf 14496071692) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429642899) (lf 774698303697911824) (lf 115454895603780) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 8855401020266358947884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2007269) (lf 12818399300) (lf 2007269) (lf 2007269)) (node (lf 3359035) (lf 7305757411287486660628) (lf 3359035) (lf 3359035))) (node (node (lf 1564815) (lf 1116978477548142616) (lf 1564815) (lf 1564815)) (node (lf 139100906021037) (lf 9150666042126304673878) (lf 139100906021037) (lf 139100906021037)) (node (lf 13577380161132323209264) (lf 6936642379230459625480) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3506545) (lf 97862709297188) (lf 3506545) (lf 3506545)))) (node (node (node (lf 7158066364012550996100) (lf 774711505823563816) (lf 891810587452260400) (lf 7158066364012550996100)) (node (lf 129204361732267) (lf 774704904257503260) (lf 129204361732267) (lf 129204361732267)) (node (lf 8929206032956583854226) (lf 1004411578487455764) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980598971) (lf 108856349065228) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892968591) (lf 963872585778118714) (lf 846777889579302968) (lf 13892968591)) (node (lf 133602945163411) (lf 9150539916047970631720) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725718605853) (lf 108864469516336) (lf 68725718605853) (lf 68725718605853)) (node (lf 3219847) (lf 801722100888141844) (lf 3219847) (lf 3219847))) (node (node (lf 6107389979) (lf 7822176171160722800656) (lf 1098987168515031110) (lf 6107389979)) (node (lf 8120639513) (lf 8855274920576303972398) (lf 8120639513) (lf 8120639513)) (node (lf 1925227) (lf 108858027098182) (lf 1925227) (lf 1925227)) (node (lf 3293509) (lf 9002902902068126203924) (lf 3293509) (lf 3293509))) (node (node (lf 303139) (lf 927836086473162776) (lf 303139) (lf 303139)) (node (lf 1441184869865881632) (lf 1004400582565707784) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 9224480056519836713138) (lf 747672308155727880) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3441021) (lf 103361072824356) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9597689991) (lf 1134999476013858856) (lf 103361072824368) (lf 9597689991)) (node (lf 33538124898317) (lf 9297996768450533867548) (lf 33538124898317) (lf 33538124898317)) (node (lf 134704470319253) (lf 122607492284452) (lf 134704470319253) (lf 134704470319253)) (node (lf 139105067245757) (lf 93463454760972) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10134659219) (lf 1117005970372755534) (lf 972892980581646392) (lf 10134659219)) (node (lf 7852154901) (lf 6862972516317008347180) (lf 7852154901) (lf 7852154901)) (node (lf 1585337444088922204) (lf 122607492481074) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3408153) (lf 6789167512429386874900) (lf 3408153) (lf 3408153))) (node (node (lf 85835946946058649289785356) (lf 7822203192758487072784) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138001394393267) (lf 9298140897932261146678) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980517093) (lf 134148203995210) (lf 16980517093) (lf 16980517093)) (node (lf 3277139) (lf 91264028819492) (lf 3277139) (lf 3277139))) (node (node (lf 96218610196615) (lf 954863182198259736) (lf 96218610196615) (lf 96218610196615)) (node (lf 127008023109831) (lf 1098953083654496264) (lf 127008023109831) (lf 127008023109831)) (node (lf 1135043461982863588) (lf 74773770403848) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 878301992559493136) (lf 14496268324) (lf 878301992559493136) (lf 878301992559493136)))) (node (node (node (lf 756683911430455428) (lf 1080958479508570156) (lf 6979928112) (lf 756683911430455428)) (node (lf 131403384971407) (lf 9298275991627431346204) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804250415255) (lf 6376095780) (lf 135804250415255) (lf 135804250415255)) (node (lf 2105591) (lf 1098976173398310924) (lf 2105591) (lf 2105591))) (node (node (lf 117108525670547) (lf 119857706958938) (lf 891816087292264508) (lf 117108525670547)) (node (lf 11437233557518980268054) (lf 7822257251347178405932) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1892547) (lf 122610043519032) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 6936777493816350752788) (lf 3162407) (lf 3162407))) (node (node (lf 188431) (lf 8855419019271705673744) (lf 188431) (lf 188431)) (node (lf 4094124061) (lf 1117005965339394126) (lf 4094124061) (lf 4094124061)) (node (lf 16175194347) (lf 134153237332072) (lf 16175194347) (lf 16175194347)) (node (lf 3408225) (lf 101158828245028) (lf 3408225) (lf 3408225))) (node (node (lf 57727112241189) (lf 1117009263874179096) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291233317385788735498) (lf 122607894986764) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781943) (lf 9002857859474782650376) (lf 16577781943) (lf 16577781943)) (node (lf 107212852920344) (lf 828753597881057318) (lf 107212852920344) (lf 107212852920344))))) (node (node (node (node (lf 1138821) (lf 783715955829489692) (lf 9002857878166480322602) (lf 1138821)) (node (lf 101166412513416) (lf 8043537106642709839900) (lf 101166412513416) (lf 101166412513416)) (node (lf 102158438002440724053245970) (lf 81370236092436) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153058410315284664) (lf 828743699054886924) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5301739535) (lf 878304194132918326) (lf 97861501485106) (lf 5301739535)) (node (lf 3288702993) (lf 819747497601056808) (lf 3288702993) (lf 3288702993)) (node (lf 67626206978123) (lf 105014769516586) (lf 67626206978123) (lf 67626206978123)) (node (lf 8658034785) (lf 118760543928332) (lf 8658034785) (lf 8658034785))) (node (node (lf 963870385950048390) (lf 1080943082922508304) (lf 14496366660) (lf 963870385950048390)) (node (lf 8120639543) (lf 8855419034664868462636) (lf 8120639543) (lf 8120639543)) (node (lf 6912794663) (lf 122609640030276) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 846758099980615700) (lf 3350935) (lf 3350935))) (node (node (lf 2214830105) (lf 819747494782369816) (lf 2214830105) (lf 2214830105)) (node (lf 138551150198956) (lf 9298239996915272777818) (lf 138551150198956) (lf 138551150198956)) (node (lf 1990771) (lf 666607518621007880) (lf 1990771) (lf 1990771)) (node (lf 3252619) (lf 101159633616932) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 819747502097350696) (lf 846777889042399280) (lf 2483101701)) (node (lf 129205167055019) (lf 7600842270470639566876) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672045651) (lf 118760074805268) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846250171) (lf 6174310412) (lf 16846250171) (lf 16846250171))) (node (node (lf 26939175837705) (lf 1080966176089964602) (lf 846777891995222072) (lf 26939175837705)) (node (lf 1089971177395601554) (lf 9150548923247225389096) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 68725718556701) (lf 14497079344) (lf 68725718556701) (lf 68725718556701)) (node (lf 3318163) (lf 891794094777729044) (lf 3318163) (lf 3318163))) (node (node (lf 14698127515) (lf 9297915697060171284496) (lf 134148203970634) (lf 14698127515)) (node (lf 16644513974) (lf 9298113871936450363438) (lf 16644513974) (lf 16644513974)) (node (lf 13355992209000575352874) (lf 108858027245638) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3457353) (lf 945837291782946836) (lf 3457353) (lf 3457353))) (node (node (lf 1368227) (lf 94564442800152) (lf 1368227) (lf 1368227)) (node (lf 1441222253261226016) (lf 74773166587912) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 8389599349) (lf 765686708007419912) (lf 8389599349) (lf 8389599349)) (node (lf 3383707) (lf 14496071716) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208351879) (lf 878301994438541356) (lf 115454224400432) (lf 11208351879)) (node (lf 33538124849165) (lf 8855392004271011168284) (lf 33538124849165) (lf 33538124849165)) (node (lf 1098997070630109332) (lf 122608163455012) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16980549821) (lf 1098971775351734284) (lf 16980549821) (lf 16980549821))) (node (node (lf 12013723795) (lf 981901280086278228) (lf 118759604682808) (lf 12013723795)) (node (lf 3825508373) (lf 783720899605282860) (lf 3825508373) (lf 3825508373)) (node (lf 843877) (lf 122607492726834) (lf 843877) (lf 843877)) (node (lf 3522841) (lf 765693307493105684) (lf 3522841) (lf 3522841))) (node (node (lf 103914654638229) (lf 9150368766067990708240) (lf 103914654638229) (lf 103914654638229)) (node (lf 102816351084699) (lf 9150666024534118629430) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980517037) (lf 122609640112210) (lf 16980517037) (lf 16980517037)) (node (lf 3408215) (lf 1098969576328445988) (lf 3408215) (lf 3408215))) (node (node (lf 127004935774343) (lf 1135007169977434136) (lf 127004935774343) (lf 127004935774343)) (node (lf 1035941177349128326) (lf 12818087948) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1135043461982748884) (lf 9002812823478508863496) (lf 1135043461982748884) (lf 1135043461982748884)) (node (lf 963859940119330832) (lf 134148203970596) (lf 963859940119330832) (lf 963859940119330832)))) (node (node (node (lf 92368641532038) (lf 1135001675037114412) (lf 1098993765584617520) (lf 92368641532038)) (node (lf 1071961176664260750) (lf 7822194198753371848744) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116066455) (lf 134148203995172) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056439) (lf 118759604289548) (lf 2056439) (lf 2056439))) (node (node (lf 116558702747794) (lf 1135026963804553306) (lf 118759873118268) (lf 116558702747794)) (node (lf 101717107957927) (lf 9150422824656682041388) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925283) (lf 105015977476156) (lf 1925283) (lf 1925283)) (node (lf 3195179) (lf 801722104512135188) (lf 3195179) (lf 3195179))) (node (node (lf 1319067) (lf 1116971880478933008) (lf 1319067) (lf 1319067)) (node (lf 68723570860077) (lf 981901273442500692) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040943823) (lf 74769206706184) (lf 16040943823) (lf 16040943823)) (node (lf 3514795) (lf 115454224236580) (lf 3514795) (lf 3514795))) (node (node (lf 31338833174537) (lf 1080981565829988376) (lf 31338833174537) (lf 31338833174537)) (node (lf 12322920488879339913230) (lf 6375899148) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 66528440295481) (lf 74772965261320) (lf 66528440295481) (lf 66528440295481)) (node (lf 95668450738200) (lf 118758396723238) (lf 95668450738200) (lf 95668450738200))))) (node (node (node (node (lf 1138823) (lf 954870333855924252) (lf 93465468239914) (lf 1138823)) (node (lf 12349415560) (lf 9297915703657241051164) (lf 12349415560) (lf 12349415560)) (node (lf 118211795902611) (lf 122605479002132) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153058410180837560) (lf 1098959680723648524) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 9731956875) (lf 100066497658934) (lf 9002902918560800620594) (lf 9731956875)) (node (lf 7583703081) (lf 7822257249148155150376) (lf 7583703081) (lf 7583703081)) (node (lf 122060489244826) (lf 93464864456746) (lf 122060489244826) (lf 122060489244826)) (node (lf 1056865) (lf 1098993765584617484) (lf 1056865) (lf 1056865))) (node (node (lf 10330320810210796666888) (lf 6420169578360718196752) (lf 134148204068932) (lf 10330320810210796666888)) (node (lf 66524279136281) (lf 1116987273641721900) (lf 66524279136281) (lf 66524279136281)) (node (lf 16577781927) (lf 6376095812) (lf 16577781927) (lf 16577781927)) (node (lf 3473729) (lf 81368827068436) (lf 3473729) (lf 3473729))) (node (node (lf 2214797329) (lf 963862685005709336) (lf 2214797329) (lf 2214797329)) (node (lf 138551150084252) (lf 1135043453861691488) (lf 138551150084252) (lf 138551150084252)) (node (lf 16846332147) (lf 801715503818375176) (lf 16846332147) (lf 16846332147)) (node (lf 3473785) (lf 101162049536036) (lf 3473785) (lf 3473785)))) (node (node (node (lf 2483200005) (lf 954870334661230632) (lf 945857082320945200) (lf 2483200005)) (node (lf 8633913990596238000266) (lf 9297942725255005323292) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327135158293) (lf 105013293416468) (lf 64327135158293) (lf 64327135158293)) (node (lf 70926889558109) (lf 91264028819468) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 9731956873) (lf 1135009371618508858) (lf 118759604387896) (lf 9731956873)) (node (lf 3825623077) (lf 9298140890235679752232) (lf 3825623077) (lf 3825623077)) (node (lf 1826911) (lf 12818645040) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 81370840072212) (lf 3293453) (lf 3293453))) (node (node (lf 14698111115) (lf 7822194185559232315408) (lf 115455700992082) (lf 14698111115)) (node (lf 1531963) (lf 1116988373153349678) (lf 1531963) (lf 1531963)) (node (lf 16040943787) (lf 1098987168514957382) (lf 16040943787) (lf 16040943787)) (node (lf 3293515) (lf 1098997066267262996) (lf 3293515) (lf 3293515))) (node (node (lf 3020201989) (lf 819750793317302296) (lf 3020201989) (lf 3020201989)) (node (lf 680003) (lf 74773166637064) (lf 680003) (lf 680003)) (node (lf 139104933028083) (lf 828737101985349640) (lf 139104933028083) (lf 139104933028083)) (node (lf 107212047581200) (lf 118760543928356) (lf 107212047581200) (lf 107212047581200)))) (node (node (node (lf 13356032135) (lf 927848737165393964) (lf 134148203774000) (lf 13356032135)) (node (lf 26941189349415) (lf 8855419025868775440412) (lf 26941189349415) (lf 26941189349415)) (node (lf 12617996332616565440534) (lf 108864469516324) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1056863) (lf 4563795980) (lf 1056863) (lf 1056863))) (node (node (lf 14161436819) (lf 1117009268907638868) (lf 891816085010546748) (lf 14161436819)) (node (lf 7852236837) (lf 6863008545114027376684) (lf 7852236837) (lf 7852236837)) (node (lf 106994141370981130044981282) (lf 101161445654584) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 81368424251412) (lf 3359007) (lf 3359007))) (node (node (lf 103364831715482) (lf 927820694518611984) (lf 103364831715482) (lf 103364831715482)) (node (lf 7010609527555859234970) (lf 1135009369001033786) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876141) (lf 14967046236) (lf 1876141) (lf 1876141)) (node (lf 3359067) (lf 846770192460890148) (lf 3359067) (lf 3359067))) (node (node (lf 8486322024707362447522) (lf 1135009369000722456) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4765294601) (lf 122606686879756) (lf 4765294601) (lf 4765294601)) (node (lf 7986667575) (lf 972878683709046792) (lf 7986667575) (lf 7986667575)) (node (lf 89619862126608) (lf 828753594659766310) (lf 89619862126608) (lf 89619862126608)))) (node (node (node (lf 5033271307) (lf 954870335063883822) (lf 6980075568) (lf 5033271307)) (node (lf 3288719405) (lf 8855211866882985787432) (lf 3288719405) (lf 3288719405)) (node (lf 9076798002144061472918) (lf 860290894061338662) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023663) (lf 891816085010481164) (lf 2023663) (lf 2023663))) (node (node (lf 1237015) (lf 136352529055840) (lf 1098981670956892220) (lf 1237015)) (node (lf 135802102669479) (lf 9150512896649229615148) (lf 135802102669479) (lf 135802102669479)) (node (lf 8929278100447367282850) (lf 122608163569724) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408175) (lf 7305739396888977145876) (lf 3408175) (lf 3408175))) (node (node (lf 1826977) (lf 756690501989793816) (lf 1826977) (lf 1826977)) (node (lf 1024061) (lf 1117009263874277460) (lf 1024061) (lf 1024061)) (node (lf 16040714415) (lf 891787497707765768) (lf 16040714415) (lf 16040714415)) (node (lf 3178857) (lf 134148203610148) (lf 3178857) (lf 3178857))) (node (node (lf 26940786647049) (lf 1117012562409111576) (lf 26940786647049) (lf 26940786647049)) (node (lf 1071978770998018190) (lf 6375948300) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13872528070710259515448) (lf 891787499184635912) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 113262784528408) (lf 93463052156970) (lf 113262784528408) (lf 113262784528408))))) (node (node (node (node (lf 1204363) (lf 1080971123422527516) (lf 93465468289066) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 7600833263271384809500) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133605092909203) (lf 1004406080929234964) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255135803) (lf 97859890610188) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745222795) (lf 1135007172595253302) (lf 1098997068280528946) (lf 11745222795)) (node (lf 1466419) (lf 927833888658145320) (lf 1466419) (lf 1466419)) (node (lf 68725987057755) (lf 101161445556272) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304157634800) (lf 6980075532) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 10330428900450345582600) (lf 6346436645261274316816) (lf 118760544206918) (lf 10330428900450345582600)) (node (lf 3825541145) (lf 9298276000423524368428) (lf 3825541145) (lf 3825541145)) (node (lf 66528037642281) (lf 14966128708) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178821) (lf 81370840334356) (lf 3178821) (lf 3178821))) (node (node (lf 6509830161) (lf 1116985074618007576) (lf 6509830161) (lf 6509830161)) (node (lf 4094107697) (lf 122604673597448) (lf 4094107697) (lf 4094107697)) (node (lf 16577880243) (lf 891787497707962376) (lf 16577880243) (lf 16577880243)) (node (lf 3219847) (lf 103359059558436) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9933226117) (lf 1080956280485314600) (lf 1098979471933243440) (lf 9933226117)) (node (lf 33538393350187) (lf 9297978754052024352796) (lf 33538393350187) (lf 33538393350187)) (node (lf 64327135043605) (lf 105014769303588) (lf 64327135043605) (lf 64327135043605)) (node (lf 114852675792889672658288700) (lf 828755793682972684) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5570207763) (lf 981897981551394894) (lf 972886383511781432) (lf 5570207763)) (node (lf 4094058517) (lf 9150666016837537234984) (lf 4094058517) (lf 4094058517)) (node (lf 778319) (lf 1004403883919212594) (lf 778319) (lf 778319)) (node (lf 3490065) (lf 747678906567671828) (lf 3490065) (lf 3490065))) (node (node (lf 33537050976269) (lf 9150359758868735950864) (lf 134154915053660) (lf 33537050976269)) (node (lf 11585104750433446281242) (lf 9298276001523035996206) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 16175161517) (lf 14967046218) (lf 16175161517) (lf 16175161517)) (node (lf 3457359) (lf 765703198936973348) (lf 3457359) (lf 3457359))) (node (node (lf 30239724216359) (lf 95663954444312) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 74773166784520) (lf 1630279) (lf 1630279)) (node (lf 139104933028053) (lf 74771757137928) (lf 139104933028053) (lf 139104933028053)) (node (lf 774708755769425936) (lf 6979928100) (lf 774708755769425936) (lf 774708755769425936)))) (node (node (node (lf 2751602697) (lf 981879287706239020) (lf 108857825738800) (lf 2751602697)) (node (lf 11142328842871013425166) (lf 1116978477548699676) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 135804250415315) (lf 14965882916) (lf 135804250415315) (lf 135804250415315)) (node (lf 974959) (lf 6979715084) (lf 974959) (lf 974959))) (node (node (lf 46731190542357) (lf 117660831187030) (lf 103361072889916) (lf 46731190542357)) (node (lf 1499191) (lf 819749696624312364) (lf 1499191) (lf 1499191)) (node (lf 1876163) (lf 101161445703736) (lf 1876163) (lf 1876163)) (node (lf 3195173) (lf 81370034864148) (lf 3195173) (lf 3195173))) (node (node (lf 270351) (lf 9298113855443775946768) (lf 270351) (lf 270351)) (node (lf 9224227823600260169882) (lf 954876377143345230) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7584211023) (lf 134155385634932) (lf 7584211023) (lf 7584211023)) (node (lf 3244381) (lf 118758664650788) (lf 3244381) (lf 3244381))) (node (node (lf 1384489) (lf 1135020364117164056) (lf 1384489) (lf 1384489)) (node (lf 12175328519692063694914) (lf 14965669900) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16712130743) (lf 7748479262460251439112) (lf 16712130743) (lf 16712130743)) (node (lf 1116982327450206224) (lf 91266444820518) (lf 1116982327450206224) (lf 1116982327450206224)))) (node (node (node (lf 93468824289419) (lf 95668451147822) (lf 972878686527619122) (lf 93468824289419)) (node (lf 26941189333009) (lf 7822203205952626606120) (lf 26941189333009) (lf 26941189333009)) (node (lf 14564376788) (lf 122606687322150) (lf 14564376788) (lf 14564376788)) (node (lf 1958079) (lf 103360267517964) (lf 1958079) (lf 1958079))) (node (node (lf 5838675991) (lf 1135039060579942512) (lf 1098987168514752580) (lf 5838675991)) (node (lf 7010591510958326464662) (lf 8855392013067104190508) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7047258149) (lf 122608163815484) (lf 7047258149) (lf 7047258149)) (node (lf 3424565) (lf 828743701471100948) (lf 3424565) (lf 3424565))) (node (node (lf 1826971) (lf 954848888546885656) (lf 1826971) (lf 1826971)) (node (lf 4094009373) (lf 9298276022413756923988) (lf 4094009373) (lf 4094009373)) (node (lf 70926084153393) (lf 666607514057605128) (lf 70926084153393) (lf 70926084153393)) (node (lf 3375473) (lf 891810587452260388) (lf 3375473) (lf 3375473))) (node (node (lf 57727112224777) (lf 138546787385368) (lf 57727112224777) (lf 57727112224777)) (node (lf 1974417) (lf 14496292876) (lf 1974417) (lf 1974417)) (node (lf 136905775554777) (lf 9002956938666584981512) (lf 136905775554777) (lf 136905775554777)) (node (lf 13087014936) (lf 93465468076074) (lf 13087014936) (lf 13087014936)))))) (node (node (node (node (node (lf 155659) (lf 138551552344088) (lf 6936804527508742930474) (lf 155659)) (node (lf 89464347826477860678582280) (lf 6420223628153316507676) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 50033618214931) (lf 134153237331980) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905641107641) (lf 1098953083654569992) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 9887652997285959254020) (lf 1135002774548742190) (lf 846774592655032370) (lf 9887652997285959254020)) (node (lf 3288703017) (lf 9297942731852075089960) (lf 3288703017) (lf 3288703017)) (node (lf 1794139) (lf 105014769352746) (lf 1794139) (lf 1794139)) (node (lf 8658067553) (lf 6174572556) (lf 8658067553) (lf 8658067553))) (node (node (lf 12282159239) (lf 783705503086870544) (lf 115455700910148) (lf 12282159239)) (node (lf 1515577) (lf 9150548925446248644652) (lf 1515577) (lf 1515577)) (node (lf 1892455) (lf 6375948356) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 846758098772656148) (lf 3391803) (lf 3391803))) (node (node (lf 1826959) (lf 1134992876326060056) (lf 1826959) (lf 1826959)) (node (lf 139100906021021) (lf 1080983764853325914) (lf 139100906021021) (lf 139100906021021)) (node (lf 1657395039200673840) (lf 666607516205088776) (lf 1657395039200673840) (lf 1657395039200673840)) (node (lf 3539313) (lf 97863514603556) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1089541) (lf 878296496611885096) (lf 118759201587248) (lf 1089541)) (node (lf 102815948431499) (lf 8855211860285916020764) (lf 102815948431499) (lf 102815948431499)) (node (lf 8929206034056095482002) (lf 81370236403732) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315739) (lf 4966350860) (lf 16846315739) (lf 16846315739))) (node (node (lf 7600842263877932630150) (lf 981886984287633466) (lf 7305757431078695960632) (lf 7600842263877932630150)) (node (lf 133603213598867) (lf 9298113868637915480104) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725987057749) (lf 122608834625584) (lf 68725987057749) (lf 68725987057749)) (node (lf 3252619) (lf 828743699055018004) (lf 3252619) (lf 3252619))) (node (node (lf 10537361555) (lf 756683908678221840) (lf 115454895603786) (lf 10537361555)) (node (lf 136901614297257) (lf 9150512897748741242926) (lf 136901614297257) (lf 136901614297257)) (node (lf 7449960523) (lf 122608834658374) (lf 7449960523) (lf 7449960523)) (node (lf 3342661) (lf 118757188517908) (lf 3342661) (lf 3342661))) (node (node (lf 319523) (lf 954857684640038936) (lf 319523) (lf 319523)) (node (lf 1441222253529727024) (lf 1004403881100640264) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 2007157) (lf 6789149491433807593480) (lf 2007157) (lf 2007157)) (node (lf 3506557) (lf 1098981670956531748) (lf 3506557) (lf 3506557)))) (node (node (node (lf 10134560903) (lf 783720904101576748) (lf 1098981670956531760) (lf 10134560903)) (node (lf 33538393350181) (lf 927827291588378652) (lf 33538393350181) (lf 33538393350181)) (node (lf 134704738771093) (lf 105015708942372) (lf 134704738771093) (lf 134704738771093)) (node (lf 16980598973) (lf 118758664650764) (lf 16980598973) (lf 16980598973))) (node (node (lf 10403094675) (lf 1135020368882270286) (lf 945857082992246840) (lf 10403094675)) (node (lf 4094107685) (lf 7600842279266732589100) (lf 4094107685) (lf 4094107685)) (node (lf 12987084341976450695200) (lf 118760075051058) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3424537) (lf 6936741465019331723284) (lf 3424537) (lf 3424537))) (node (node (lf 85837127663781805736280084) (lf 7895990169053459496976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916399583387) (lf 1080963973644025910) (lf 103916399583387) (lf 103916399583387)) (node (lf 1974501) (lf 134155384815690) (lf 1974501) (lf 1974501)) (node (lf 3342675) (lf 91264431472676) (lf 3342675) (lf 3342675))) (node (node (lf 127005338443943) (lf 100062001020952) (lf 127005338443943) (lf 127005338443943)) (node (lf 118211393151111) (lf 1099000913752653832) (lf 118211393151111) (lf 118211393151111)) (node (lf 1135043461982863572) (lf 1098953083654111240) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 837759150552727568) (lf 14496366628) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 79174032212100) (lf 1080971124496269356) (lf 118761349333040) (lf 79174032212100)) (node (lf 131403384938639) (lf 6420241649148895789096) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804116164807) (lf 14966030372) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105583) (lf 846777889042399244) (lf 2105583) (lf 2105583))) (node (node (lf 117108525670533) (lf 119859854442586) (lf 103361072939068) (lf 117108525670533)) (node (lf 11437512781245968695334) (lf 8043618180232095678508) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1892515) (lf 105015709335608) (lf 1892515) (lf 1892515)) (node (lf 3211559) (lf 801722102096216084) (lf 3211559) (lf 3211559))) (node (node (lf 778263) (lf 9150566924451595370512) (lf 778263) (lf 778263)) (node (lf 8389107771) (lf 1135020364117311566) (lf 8389107771) (lf 8389107771)) (node (lf 16175194343) (lf 134148204068959) (lf 16175194343) (lf 16175194343)) (node (lf 3440993) (lf 103358119936036) (lf 3440993) (lf 3440993))) (node (node (lf 31339370061863) (lf 1135023662652096536) (lf 31339370061863) (lf 31339370061863)) (node (lf 1695823) (lf 105015977410572) (lf 1695823) (lf 1695823)) (node (lf 16577650871) (lf 74771757301768) (lf 16577650871) (lf 16577650871)) (node (lf 107213658325016) (lf 9002857875967457067046) (lf 107213658325016) (lf 107213658325016))))) (node (node (node (node (lf 1204357) (lf 819744752848519196) (lf 891806189405896746) (lf 1204357)) (node (lf 12349415590) (lf 756690505747988508) (lf 12349415590) (lf 12349415590)) (node (lf 102158438020455122562727954) (lf 122605478903828) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9445854497302812229816) (lf 846758097832804364) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5301723147) (lf 927848737836482614) (lf 118759201734706) (lf 5301723147)) (node (lf 7583703085) (lf 8855256902879259574312) (lf 7583703085) (lf 7583703085)) (node (lf 104576584825608357357961242) (lf 122606955561002) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056889) (lf 108858631045132) (lf 1056889) (lf 1056889))) (node (node (lf 31337759285257) (lf 1116971880478343184) (lf 134154915053636) (lf 31337759285257)) (node (lf 3825655849) (lf 9150566939844758159404) (lf 3825655849) (lf 3825655849)) (node (lf 16040911047) (lf 14496292932) (lf 16040911047) (lf 16040911047)) (node (lf 3375425) (lf 846758100785922068) (lf 3375425) (lf 3375425))) (node (node (lf 2214830097) (lf 837761893560287256) (lf 2214830097) (lf 2214830097)) (node (lf 138551150198940) (lf 9298276025712291807322) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852679251) (lf 9002677715489687502856) (lf 7852679251) (lf 7852679251)) (node (lf 3375481) (lf 891813885987192868) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1409392645) (lf 878301994170105896) (lf 101159633616944) (lf 1409392645)) (node (lf 6862972516324592599178) (lf 783712103512260636) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132995624981) (lf 122610043224084) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846119099) (lf 6979616780) (lf 16846119099) (lf 16846119099))) (node (node (lf 10035244966473436872716) (lf 1080971125435793466) (lf 9002857885863061717048) (lf 10035244966473436872716)) (node (lf 1089973376418857106) (lf 981877084186689576) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12839492374438441861204) (lf 14967046192) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3326211) (lf 945837291111481364) (lf 3326211) (lf 3326211))) (node (node (lf 12550627475) (lf 6420241635954756255760) (lf 118761349414994) (lf 12550627475)) (node (lf 136351858475176) (lf 8855401021365870575662) (lf 136351858475176) (lf 136351858475176)) (node (lf 1958123) (lf 122608834805830) (lf 1958123) (lf 1958123)) (node (lf 3162443) (lf 9002956945263654748180) (lf 3162443) (lf 3162443))) (node (node (lf 1400995) (lf 1080958476085461016) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 122604673859592) (lf 565315) (lf 565315)) (node (lf 8121131093) (lf 7305676339897124077576) (lf 8121131093) (lf 8121131093)) (node (lf 3441023) (lf 6174572580) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13355835527) (lf 837764099630121004) (lf 14496071728) (lf 13355835527)) (node (lf 12684992683) (lf 9298113862040845713436) (lf 12684992683) (lf 12684992683)) (node (lf 134154714497172) (lf 12818350116) (lf 134154714497172) (lf 134154714497172)) (node (lf 1153060609606975676) (lf 97859890708492) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14161207443) (lf 116554675683363) (lf 1098997068683182136) (lf 14161207443)) (node (lf 7852204069) (lf 8855220876281263800364) (lf 7852204069) (lf 7852204069)) (node (lf 876645) (lf 1099000916571226162) (lf 876645) (lf 876645)) (node (lf 3391773) (lf 801722100888240148) (lf 3391773) (lf 3391773))) (node (node (lf 846764701413228692) (lf 9297942718657935556624) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 138001260109995) (lf 9298276005921082507318) (lf 138001260109995) (lf 138001260109995)) (node (lf 1974445) (lf 122609640210514) (lf 1974445) (lf 1974445)) (node (lf 3424599) (lf 93461709930532) (lf 3424599) (lf 3424599))) (node (node (lf 100617059360903) (lf 981886979388424216) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575395639430) (lf 6375637004) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2023543) (lf 6936804508817045258248) (lf 2023543) (lf 2023543)) (node (lf 963877532305375248) (lf 134148204068900) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 92368641532036) (lf 1135014320024813612) (lf 14496268336) (lf 92368641532036)) (node (lf 1071961176664227982) (lf 7895981175048344272936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798002144061571270) (lf 134155384815652) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056431) (lf 101161244229644) (lf 2056431) (lf 2056431))) (node (node (lf 116558232961156) (lf 1135026965952036954) (lf 1098997068951617596) (lf 116558232961156)) (node (lf 101717107957911) (lf 9297996777246626889772) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990851) (lf 103360468910140) (lf 1990851) (lf 1990851)) (node (lf 3309867) (lf 9002812830075578630164) (lf 3309867) (lf 3309867))) (node (node (lf 1319063) (lf 9150666003643397701648) (lf 1319063) (lf 1319063)) (node (lf 68723570860061) (lf 8855419056655101018196) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040943791) (lf 74770012012552) (lf 16040943791) (lf 16040943791)) (node (lf 3539297) (lf 14495907876) (lf 3539297) (lf 3539297))) (node (node (lf 57728185999399) (lf 1117010363385823256) (lf 57728185999399) (lf 57728185999399)) (node (lf 16040714439) (lf 14965833740) (lf 16040714439) (lf 16040714439)) (node (lf 70926621122617) (lf 1098953083654275080) (lf 70926621122617) (lf 70926621122617)) (node (lf 107214061027352) (lf 1098969576328986662) (lf 107214061027352) (lf 107214061027352))))) (node (node (node (node (lf 1204359) (lf 981874339434151964) (lf 891806189674348586) (lf 1204359)) (node (lf 1400875) (lf 6420241642551826022428) (lf 1400875) (lf 1400875)) (node (lf 133605361361107) (lf 1004400583371014164) (lf 133605361361107) (lf 133605361361107)) (node (lf 2056315) (lf 91262015537164) (lf 2056315) (lf 2056315))) (node (node (lf 9731956871) (lf 107214598307894) (lf 1098976173398507570) (lf 9731956871)) (node (lf 62125695639569) (lf 837761896110571560) (lf 62125695639569) (lf 62125695639569)) (node (lf 1126021967331868826) (lf 122606955855914) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 17249050873) (lf 14496268300) (lf 17249050873) (lf 17249050873))) (node (node (lf 10330428900450345598996) (lf 702640713149677584) (lf 972892981521170502) (lf 10330428900450345598996)) (node (lf 466985) (lf 1135001672419639340) (lf 466985) (lf 466985)) (node (lf 15503777959) (lf 14966030404) (lf 15503777959) (lf 15503777959)) (node (lf 3506497) (lf 945837291111743508) (lf 3506497) (lf 3506497))) (node (node (lf 270361) (lf 981877083783626776) (lf 270361) (lf 270361)) (node (lf 1564859) (lf 9298276037806919712880) (lf 1564859) (lf 1564859)) (node (lf 16443662547) (lf 828737101985251336) (lf 16443662547) (lf 16443662547)) (node (lf 3506553) (lf 1098979471933243428) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4630683653) (lf 963877533915988008) (lf 118759604289584) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 819740900531290140) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045637) (lf 122605479460884) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329235005) (lf 91266444738572) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10805715081) (lf 1135014320964337722) (lf 101161244327992) (lf 10805715081)) (node (lf 3825623061) (lf 1080956277062631464) (lf 3825623061) (lf 3825623061)) (node (lf 794719) (lf 14966128688) (lf 794719) (lf 794719)) (node (lf 3326221) (lf 1098959680723779604) (lf 3326221) (lf 3326221))) (node (node (lf 14698373275) (lf 8043555114444149587984) (lf 1098993765584699474) (lf 14698373275)) (node (lf 32439015923739) (lf 1135002771931267118) (lf 32439015923739) (lf 32439015923739)) (node (lf 16846250155) (lf 115455096930378) (lf 16846250155) (lf 16846250155)) (node (lf 3342667) (lf 81370840530964) (lf 3342667) (lf 3342667))) (node (node (lf 6778363941) (lf 954858784151683096) (lf 6778363941) (lf 6778363941)) (node (lf 1630403) (lf 122604673908744) (lf 1630403) (lf 1630403)) (node (lf 136905641320661) (lf 846751500763267080) (lf 136905641320661) (lf 136905641320661)) (node (lf 734172510832263184) (lf 108858631045156) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 1122313) (lf 954870334929666092) (lf 108856617779248) (lf 1122313)) (node (lf 25841409253391) (lf 9150566931048665137180) (lf 25841409253391) (lf 25841409253391)) (node (lf 12618104422856248672278) (lf 122608834625572) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1007735) (lf 108856349163532) (lf 1007735) (lf 1007735))) (node (node (lf 1220629) (lf 1135023667417153620) (lf 945859281344299068) (lf 1220629)) (node (lf 7852236821) (lf 7600878308063751618604) (lf 7852236821) (lf 7852236821)) (node (lf 1892581) (lf 122607895085112) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 891794094777827348) (lf 3490079) (lf 3490079))) (node (node (lf 103364630364308) (lf 8043735258429244735504) (lf 103364630364308) (lf 103364630364308)) (node (lf 9224227824150620029098) (lf 9298239979323086733370) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2072749) (lf 14967046248) (lf 2072749) (lf 2072749)) (node (lf 3391835) (lf 93463052107812) (lf 3391835) (lf 3391835))) (node (node (lf 8486285992611741450374) (lf 954876376337989656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047012361) (lf 105014769303564) (lf 7047012361) (lf 7047012361)) (node (lf 16712130803) (lf 828737105206640648) (lf 16712130803) (lf 16712130803)) (node (lf 107212048171024) (lf 846767993437683750) (lf 107212048171024) (lf 107212048171024)))) (node (node (node (lf 5033517067) (lf 963877534318641198) (lf 134148203970608) (lf 5033517067)) (node (lf 26941189365777) (lf 9150359772062875484200) (lf 26941189365777) (lf 26941189365777)) (node (lf 9076798001593970114710) (lf 122606687125542) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023647) (lf 103359059558412) (lf 2023647) (lf 2023647))) (node (node (lf 1677910035) (lf 138549404860512) (lf 945864778902454340) (lf 1677910035)) (node (lf 100617327796375) (lf 9298086849239174463532) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876069) (lf 1004418178241675324) (lf 1876069) (lf 1876069)) (node (lf 3506479) (lf 828743700263141396) (lf 3506479) (lf 3506479))) (node (node (lf 1269911) (lf 774704900767711256) (lf 1269911) (lf 1269911)) (node (lf 4094009373) (lf 1135023662652194900) (lf 4094009373) (lf 4094009373)) (node (lf 8855513644349823500462) (lf 118756382703624) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3211625) (lf 828760191729549348) (lf 3211625) (lf 3211625))) (node (node (lf 57727649128485) (lf 1135026961187029016) (lf 57727649128485) (lf 57727649128485)) (node (lf 1974479) (lf 115461539381260) (lf 1974479) (lf 1974479)) (node (lf 13872496543863466164280) (lf 9002902895471056437256) (lf 13872496543863466164280) (lf 13872496543863466164280)) (node (lf 116561319460888) (lf 891806189405732906) (lf 116561319460888) (lf 116561319460888))))) (node (node (node (node (lf 1597579) (lf 1116999920441557020) (lf 828760191729549360) (lf 1597579)) (node (lf 90068884532266470469812234) (lf 7822194192156302082076) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929206034056162730178) (lf 105013293121556) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980599027) (lf 101158828146700) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892706443) (lf 1135014320695902262) (lf 97863514947634) (lf 13892706443)) (node (lf 3959873587) (lf 8855364989270316662824) (lf 3959873587) (lf 3959873587)) (node (lf 53332555816989) (lf 103360468844592) (lf 53332555816989) (lf 53332555816989)) (node (lf 3162371) (lf 134148203970572) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 6420223621556246741008) (lf 1098997069622706246) (lf 1269787)) (node (lf 8120639513) (lf 8855256906177794457646) (lf 8120639513) (lf 8120639513)) (node (lf 7584161833) (lf 134153237332036) (lf 7584161833) (lf 7584161833)) (node (lf 3195205) (lf 1098959680724041748) (lf 3195205) (lf 3195205))) (node (node (lf 794657) (lf 1134999473395925016) (lf 794657) (lf 794657)) (node (lf 8657543217) (lf 1004393985495842824) (lf 8657543217) (lf 8657543217)) (node (lf 16846315731) (lf 118756382900232) (lf 16846315731) (lf 16846315731)) (node (lf 3375485) (lf 945859281344233508) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1105927) (lf 1080971124227833896) (lf 103358656905264) (lf 1105927)) (node (lf 26941055131661) (lf 837755299040804892) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544308438262509764628) (lf 12818186276) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 14020102025499227422780) (lf 846770192460890124) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 5570224147) (lf 113260637192270) (lf 891813888269008952) (lf 5570224147)) (node (lf 7852236851) (lf 9298239969427482083368) (lf 7852236851) (lf 7852236851)) (node (lf 1827035) (lf 105015306387506) (lf 1827035) (lf 1827035)) (node (lf 3522833) (lf 747678908983590932) (lf 3522833) (lf 3522833))) (node (node (lf 51129237020685) (lf 9297933711458680799248) (lf 134154915053672) (lf 51129237020685)) (node (lf 11585104750433446215706) (lf 8855274924974350483510) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 2072811) (lf 6376095818) (lf 2072811) (lf 2072811)) (node (lf 3490127) (lf 91262686642212) (lf 3490127) (lf 3490127))) (node (node (lf 88859811084653856798556166) (lf 1080959575597105176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5839118407) (lf 122604674056200) (lf 5839118407) (lf 5839118407)) (node (lf 136905641205973) (lf 945830694041813000) (lf 136905641205973) (lf 136905641205973)) (node (lf 878296495001272336) (lf 118761349333028) (lf 878296495001272336) (lf 878296495001272336)))) (node (node (node (lf 2751668233) (lf 981891932693938220) (lf 108858631045168) (lf 2751668233)) (node (lf 11142328842320922066958) (lf 1134992876326617116) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 119311441748119) (lf 122609640030244) (lf 119311441748119) (lf 119311441748119)) (node (lf 909407) (lf 134148203610124) (lf 909407) (lf 909407))) (node (node (lf 5704458261) (lf 1080981571400237142) (lf 1098981670956597308) (lf 5704458261)) (node (lf 31339772796967) (lf 8855256905078282829868) (lf 31339772796967) (lf 31339772796967)) (node (lf 1876131) (lf 122607895134264) (lf 1876131) (lf 1876131)) (node (lf 3227941) (lf 81370840170516) (lf 3227941) (lf 3227941))) (node (node (lf 778273) (lf 963849491537641488) (lf 778273) (lf 778273)) (node (lf 1548349) (lf 963883576398102606) (lf 1548349) (lf 1548349)) (node (lf 7584210991) (lf 14966128732) (lf 7584210991) (lf 7584210991)) (node (lf 3277149) (lf 93464662720548) (lf 3277149) (lf 3277149))) (node (node (lf 26940786663461) (lf 981901273039798296) (lf 26940786663461) (lf 26940786663461)) (node (lf 12175256455500754599946) (lf 97862910623756) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577880279) (lf 972880882732335112) (lf 16577880279) (lf 16577880279)) (node (lf 1116999919636250640) (lf 6936777503711955402790) (lf 1116999919636250640) (lf 1116999919636250640)))) (node (node (node (lf 24740957921293) (lf 107214061436974) (lf 828760194950823986) (lf 24740957921293)) (node (lf 62125695688745) (lf 7895990182247599030312) (lf 62125695688745) (lf 62125695688745)) (node (lf 136354006221012) (lf 105014501376038) (lf 136354006221012) (lf 136354006221012)) (node (lf 9445859000902036996286) (lf 103361072824332) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5838659603) (lf 1135043456478969976) (lf 14496120900) (lf 5838659603)) (node (lf 9076653869361651925158) (lf 9150539918246993887276) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852564549) (lf 108864469516356) (lf 7852564549) (lf 7852564549)) (node (lf 3359031) (lf 828743702276407316) (lf 3359031) (lf 3359031))) (node (node (lf 1237135) (lf 981870486713761816) (lf 1237135) (lf 1237135)) (node (lf 8389107757) (lf 1080981565830070358) (lf 8389107757) (lf 8389107757)) (node (lf 1657395039200723048) (lf 666607514862911496) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3408241) (lf 97861501337636) (lf 3408241) (lf 3408241))) (node (node (lf 31339370061833) (lf 1117024657037197336) (lf 31339370061833) (lf 31339370061833)) (node (lf 16107815056) (lf 6376095756) (lf 16107815056) (lf 16107815056)) (node (lf 136905775554745) (lf 118756383457288) (lf 136905775554745) (lf 136905775554745)) (node (lf 131954482479128) (lf 1098971775351783466) (lf 131954482479128) (lf 131954482479128)))))))
set_option maxRecDepth 524288 in
private def p32989 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc121aec39706b90d5e1cb835686ab0e5c1aa41d9835a07620eac1ad03a9076e0d681da846b06bc11a42a983620aa2156c1b10559109e1dc842688430ee421041d3835a074a1e7c3b7079d11de260847688eb130423a4473898211ca17ec39905f90c061cc8300856306c415842ab83620aaa157c1b1055d08de0d7823687a30edc1e843cd876e0f321e4c3b707910f2e1db83ca884b0ee4212446f898211ba238c4c108e1125e25f8496892b12fc24a4499897e1262902c3b72449107e1dc841e89e713cc902518b8982462a8cec1b123391a9e1cc86a6a463045c917c7670d8f1e4c363426d83a60764288826ca45b138c2e246e98f261ba2380c7930e0148ae095814ea453145430652278a72151427a42678cfe099c0c4522580aa145c1e8522381420274012522189ca006c0eb521f896e1a542634e5b9dba410c09e8e5aa35f1a5425480dd1af246bc90c521da43a10d42188f18a43b3cac21e910288470ee4211521b873602648be521983220d940908146a20b10d48825217826a485604a81888e9b1a3425d920f08061d543ab87ad0f461d8c3a684c702b6115a909c19324231dbc0a386d38e361b4a903c19f240d483e092861d0806123a906c62506ad47ce8f98fab1d5610bc7d744cb896e132a905c5670aca13d289bc4b70d1a131c2f98d8b8ece1e463c987909af312dc0c984a9098d35ae89b8d790282050c6b54d799b1604f46bc51379b0a35c409f8de0a2273ce48898433226d108e2d18422a4134154770843320d9108e06a8422a3471a648d191f909e9481e25b8695098e46a41d5520589ca006c0ec4359872e0d62378c70d0de1480e065842480cb004c00d8064a40347e48fd51ff9f7e10ac7d651fd898211fa8fdc04903b1107e25f84c1083d47e628a85110cfd47de1dc80cb084547d63128358a3e747cc757842b1d6547ce21c84331f81468e34c91a2a3e30ee421151ef8a5e13d28f6c03b00d51d16181810700d51bce3a286f2a3d7022c12e51e983420e1c8f2435b872e0d6a8f3c3970c4a0d6a8f2c12b02a9478e34185ad0c7909be1cd826ea3c309ac8efc5730ade13d28eec1a900e6087a88ed11d221a0f5c87c511d87b20f5488e51db8cda198c30951d98d0a18f28ebc3970b2a16641ae51d5872e16542cc8356a3a706a403b821ea3a3171c2cb844a8e4b1d843924e058a0a19342e246c18e1a1b026fdcdfb1c0a10c46f651cf89c2138c31851638a2e458a8e6c0e1028d472e3c187810b054726343819f238f0de41d551c58d120ea28e1c4b70d2213228e0c6210d2e19fa8dfc3b7098613041e851bd80ee08728ddc0d5084d46e61db804f014a0f428dbc2ed22c546d60129169054a0c028d9c4c122d600940938188a3631eb437951af8eca46b63d186ce8c43188430f84f483af06b40eb5163835a458a8d5c627082e125a8d4c7170ed71db43b551a7833e0eb28d2c61d024a0cf2316c3970c5a468e2b2867ea34312fc1cb862f0cfd467e2de864ea33b168c06a82ac82b3164c27a85d90b91055e0ab816d02b101a686680692332375230ac6250cfd184630a86650c21466e3a587ad0d8546661ec90b4a32707f40dc4069a16a01a48c9519783ee08ec0dc519589ba135c1e651939f221414867919300760b6477d51939f22464c28290cf09be137401282d905863bec064907ca327012c85e919187a642d2397cf910586433a353c5e702160c02034d1910e5e39b47c88069049240da034ce6d0e421a9c35984f700e201a4041519180723e42397c72f0a0a433a397c3af09ee0eec21b90ca8d5b1cbc3cd871c80d31c9435686e11f2202a400a800d037207740348dd5015a40da8c7c015001a019a8c6c4ff006e10f41dd518b8bce042c2395189832605ac26386d50f5a1d8a8c3c72f0f361ac28c2c0fd0ba2046c2fc91838d961db43cb5181888e01ba8bfc17102de09bc33a8302a2fb15ac13740f381f6174c17585f90dfe1eb43c740ed8c46125a037c0f3001e03b2036c06f001601b28bdd17501d145e63168356a2ef13d42bb85950cfd45d606380c5031145ce1cd826ca2e3130c2ba83f4a2bb06c48ae47778cc216143d587458f5a1df2394c79b0e5d1a8635087288dd71e6c37546ab8d561d12352c6a50eed1e7639a86ee8dcf1e743734269873609a239ac6ad0e691bb6373879d0dd91b963cd86e4a2df032c22180f0a2db1da435dc7830d7545ae0828109004945a608381030049459e311812d092d459604582810161458e02a81d8a2c3032415645cd80c2018c01245c78b9a136c2e34a9186360c2418b8a90a2bf0c6c184831913952b9e1b8836115ce2ba424d8ae4a18b42d421590c4a2bb03242cc82aca2b705bc0bb8154a2b305c40bc8154a2af10dc21590c89be70f4c1ec8df2a2a70bb419641b9834a06e28a6c1ad09c60a8c0ed5081a102454c8a64e819cc238841618e80a2a7454c7d382b521154206840915585960acc1638f88a29f453c16582c71ee9454e15c82cf1ef145268a4888305021f6a8a8cf67058640828a6d14d2103420415f82d51eed42067cb82bb2101250e14182991285453e7b282d5207945367c5907b058642ba8a5c3190636200a8a4c28305321f028a3c04d00a206228a2c28305322532015c02b228a00a40168e08a28b00ac6be80311ad500ae015802f006a35b28a1c19f0751) (ReplayFast.packedGroup 6 0x4cd602d92baa667280c24e89f4a56f453495b5305a50e4c140125331848630fa997c129265b027c03e532b9ece394c1218ff2a5db0404976526386c608649315329829a45d2993d2ff21014c963838710a64714cc11952b3870e4aca926c19f24994c8609591f4a63f16642e45265a52604dc932835aa56b1b5c95a52bf82564afa98ec0a1039e09ba92fc19d24bd4c6e2088472a63314142e2531780820702977c57525dd4c560bf8304a627016c08d531181b606340a3530f8c3218fa986c2850b054c2e1618dc6a61300ec03353078e7a1da2982c12701ca0542981c29f23494c06253819925f54bfe06482a8a5fb042c23a52fba4664be68de863ca5ef109c22752f58b8a113a95cc7390e964ae41f652018d0e4802979d22304dd4bc61dc8494a5df029413752ed8baa0ba2949c1350931478601d80672397005c074473ba5261cea32cc2910d0e470c8f087690cb2472a369c6d30c79132625584c8a5d7088c8b952e981b64b9e07d8116a5cb070c13582690cea05fc18152e38822462a970c51700aa0f3a96fc221246b029491a52dd81064b6e35b8726a5b315d41ff52d78d4a1c7a96ac0570376084a954c39725514b4e01d919700494b468778f0b087a43620a4c37702914b3e28983cea59b032407752cb89b213a42e45265a4ca08ba150c22705414b263a787668eaf1d5c3b2414987560524963c6d10e2d4b1604680aea5871d2c3b184ca85430a8401252c1824e04a42e652bf8442479a94dc12125354af6093812900494a6e1b7929aa57703ec08d52b98cba116295bc2f705594ad63be8582a42f147c02e9216a56704ac8f352b1899648bc08e52af84323fca956c5df0cfd4aae2b183eaa55318a41ac859d8b3a19fa12dc56304b54a9e3489280a54b1a9436e529f82564a7a951c04b00cd4a861bd868907554a7e110926b253b19bc1ad529b8c360cfa94cc53304614a5e34483ab0c7e4a563bc87108e5b1cb43b452938e9e1162948c05b01614a3e311925aa487490c2c1528d8ed61312945c19d00b64a26265922f02354a1e0738150a3c31a448f091c2a4d31a4c934528583760842941c26904de15bc11a46b98d8e1ae292ec6e30e4d02ce02d925d01654a0693d924ca4ff0ea4920811aa4fb45a4181527b8e2e1dac265527981260fb293bc62f092d15262a484f4a4e349c41355275877e49ce2ea810108b149c60e1915ea4a30eac92880aea4df18a409782a706b949b604c926b844245ca934d25524cf49142c15265826e1262369c6d30f51498e092861d067d498602481d6a4bf02c492ec6bb0ed2132a92dc12d093149663268450a4af04dc31784988ca703740a345878cea11d22c0c5870ca6160292ac19124a71a4c1d552518d7a1c5a927c09922e5493634a83aaa497026491b52498ef61612923c55d077e0fb2922c7190f0d490e91d84caa4831b2c38b523f877e0f6a91ed23324771dac3c246bf8d7e02c291cc099044248de2b59172a46b15d48b9521781621afc2c2520f8d561c8a900d23323c318fc8dec7790ec946d60f88f72a3471bc436a519f8dae1d8a8cbc045008e06228c4c16b0ee11afe35f8786a2ff3da427f8f74a2cb1a1c25592328f6710c476a47b18ad609aa385c70b0edd1ebe06a87ad8b460aba3d5c00b002e03c23d1c6c702351e860d691a284cf0e6c133479b873246d23c9c4b7231109b60d6826c8e9b17443a6474587321d123c6c39b23c11e260d69200898f1a3426340f3862a03ca3c1c4bf242d1e0625c920e8edb14ac8de476182e645fa3acc697233d1c6e27e9196843f06a410f421d835208721f2c3b307c910360cd91648383069c0e041bf834e06fa1f0c3b307c10eee1d783ba87870ed420643b187620f0a204c3b50811102e1da840a87d712f41f546cf8e361b3a38cc71b0e311c2e38d870a8e071c6c38146cd8e361b3235fc71b0d7d05ae3b6816a8da31db4368473f8eda1cfa386c76d0eb11af63b686bc8d971db436540098e1a0022371c70d0dc51ade38686b68d6b1d8435a477b8f061e0239ec7830e791cb63c1872c8dfb1e4c37e474f8f261d3a395c7930e551de63d187a08eaf1e8c3ab47498f461d22383c7a30e0d1bee3d186fa8daf1eb436b46af8f5a1aba3aac7ad0ea91d2e3d6874a8e731eb439c47058f5a1c1237fc7ad0dfd1dce3bd87888ebf1dec3af475d8f1a1d72398c78d0e611ace3c686b289ab1e6c26a469f8f361a7a3a0c79b0e8119863d986608ee31ec433046d98f5e198236bc7ab0cc114b63bc852c89ab1dc426a46d58ee613520b5c6d702d51b3e36c816a8d5f1b540b540098d5e0022354c6a900111a8e35180088d3f1a7c00444c9832612dc26487650f461b3c09081470f42186c31e87630f5a1c14162833c891f12e424744578976115a22ac4bb08a9116625d845887db12f41f643df87660f7a1f1c3b307c50f761d983dc881f0ed42075233896e131a262c4b7098948960cf921ea41b0e5c90640ed897e03b28fdc1ad23f547d61cb91f4a4070ee490151b78a2e46da8e1c19d2385469e34a91a6a3a714ac8e951bb8b4646ea8c6c3af231946560259194a35712fc8d5517d873645f28bcc39722f109ae1cd826a84e30e6c13843f589860fd2117c1af045d08ce0d78232846306bc1184493897e124a8b0c1b122c10bfe1cc82fe86070e6418143058732)) (q (ReplayFast.packedGroup 6 0x27ae2238d568ce333a4338866913d6193aa01c00b079533a667e8c3705a631aa4f4c9e91ad24924674497f92fe500c4f984ab13ed500e24f84a513f927be2418d5693d333a46af84bf13d227bc63582c7059a0ad467e8c37199a16640648c05055e0e0c1a08c97048626b44d5849d136527be6358ce9059a30dc4f5d1811aad27a6674864d19fa0b1c6354909898212fc4848ce9247627a44f58d5f093a27c4a0185bd13dd500e33484c10cee18344f7c31b13dd096e049825aa803152c1ff5249859e31aa91dc4c108fa355a8e1d249075926e634891c3132b48ec2c24909898226e44ca9401135224244f6828b196d2426260899507fa01b4484805d1785500626094010a9e27b2a00c4c11372265414a8cb6a493492438a49b9898232dc63589b90a9e301412489a8937332dc260867b030e27b460294011786082c1378283137150060c384c102ea015c05c80ad12114ffe0cf86950c3212741ba937d27fb4a5431e53fb9aae2eec1ec8d1097332e6460253f9809201aa9fbc4c1097e4fd220fc597083d4fd60658420a7e70ee48dd53f189822fce2f4848297ab2fcc9028bd4a7df012c1e54b998982130c1e98bf307b20f2c0258b98a7db293c24e8a48a7d718bc09b835aa7d306b410744c7896e129c2d584c7268f362c2fa497f92fe4d1c4c053e78d36184a30ac6990c294f9605b83fe9b03010c0df4d7d9b020b0c1628d7c9b03360416c8d94a7c7134c20753e18c46124a952d2a503714f7e1018f74a7bb01d404153db890a4f5c34d867ea7b304b424b53d7890a176c23e46e785da0762351c6e70d454f5617682aca7a7179c9a453d1806200b46b953cf844e04cc1aa53cda41e0eea9e5c1df03714f2601c850307754eae34783a9274f344c2fa538b872e4e2a2c8c0c30b22103a698c5050b9532fe15d8cbe9a271c643cc4cff8cd60e6433c860b0659334e39383ba99871b940df4c7fa41e0f0a638cbc1037131561cb839918e1307e1cb839925fd26d6189832513692f5e21983ba978331fc3704bab85b2307a36fc6df274e2eaa5d8c07509120f8a5d5cbab17821b7c9cf8cc307a632fa5d5cc550dbe2eac11c93bb17622f5c11d8bda97631b7c11c93bb18aa09241218c8697572f0436f939f1756015c6988cfe9757334c62a8bc109fa1b7c9cf8d13037207749c08bb11755344e6698c5517821b7c9cf8d1317620f4c9d582b519b1344e37086b50dbe2fac5d58d050092020c04380a91a2604fc9848c1e994b0f4c6524cd398aa00b401c82b517561b7c9d58cd2a77b11043094bc18dbe2f049d58ce718aa0ad49de4bc1978234c468c53c780924c229e2c6b10e520f8262acc4f0dbe4e7c62a4d318dbe4e7c1ec83d51a614f0e1cb839b2781341603a8d04a78309442998236a34714ac8d191d2a77f1bac10f4bb187a60f645d853bda74e332a9ddc39707320e6c9cdc231273608ba67fccff07ae2eaa9dcd3b909fa13ec62753b99a32140c63453b78502299a9dad183022d4c36142930d0de647aa9d9c4470c254ec627485c498ab31a41e98c54a75f165c065844523e14eb6005801701dd4eae105938086570e6419553a9858632fa9d3c39707320e6c9d2c2ab0552138c00b81daa74701cc04153a18a560f829cfc39907364e7628b805503b54e6e270801503b54e5e2f4848498f301d463c538d88b64e1e02583cea70701dc29583e2990701d40434c7f8e4a0eea63cc6e10d6a021a63ac5970b8531ce1888ae098770e5c1cd92988dbf1b7c61d4c718b320aaa608c073010d2f4e00e80ee8dbf4e0c0ee938d18e20b0415d82c3182231d4641939b18e631fc27e938717a600c40dc8c790d671acc36f5387872e4e1c0374c7982722f4c043807518f131ce9c68c71056a4e5c639539ba71a31c41618c83057631d41cb823927154e66303832ca72f0e6419653958bd20cb29c9c45b23ed4e4601d8445271f032c077538d872e0e6415592ff0b32304416c8c8286574e14195538b8c9a0e329c4c39906514e1633583990cf20ca4306538398764e0c6388399056a4e129c3c5bd071d4e161948c72a7070e5c1cc82ab25fe16646088c8305b230ea9c0c39907364dfe02481d2a61b157c986537d86ea47129bdc61b0dad4de637f870ea6ef3d5c1e98f58a6eb138c1e6841ca6e706bc0d6826a883b107423b459d8b421672975c02524464baa9b8c5b90b82477a9b7d17304de08940e384f4a557024c955536d893a1864343819322ca0e0497c536b8342055293bc13724ed4bee34392faa6d3066402d92b0a6cf025404b8024a5c711e49715365870a479a9b1c5e506094d8634a935ea58b0674962535f833a132a9aec0fd0ba2115a36ac6e30da9417e82f83d520a54d6e2558aa6a37b07e47b94641a37a19029acd35926b63e540fa903aa6b7080c0fe8f64a6b336d46eb81f71b2d4d5e3b387690f221dec2fc865d0afd4d5626593510e061dba9a9c4a509462dda99ec31526794d4618a80fb0ba60baa9a7c51b156d4d363b384ca9c2705040a18e129447288c588849f1455288e24e84ab14454d2e28d8ac0a693042c23b5347893a261a900c61924014d162e885f4a67b03ec99e5343824e053a069c0d3019e06229a0c15523ca04a411a533f801a0054035533d8d1a4a260cc9288a677065c1ba868906320ea299cc3970256062299bc12b06b5) (ReplayFast.packedGroup 6 0xfc68183d70a122ebc1e08c77034e010c1d98cc10ac2030a1d9c3c118ee069c01d807502ea05f406480e9027205541d982a90b2215860188c5287670ecc2b0459185ba0c9c03680a918a602040f286b10dca07022b0c3350682323c6298243234500fe5e18d0d091201d4260817502fa12fc261920507920f2c63b84e3001600fc00b804b034e2ebc01481f101863304157916101d20c9c0aa8383068229c46298243191d030e1d98c0501861aa2296c08f1aba4fec01d8c63058633244f780c9080f112407743c18076082c9fc40bf817e35345e18d54817f023c05f80071ac6101c68b84f908520eec38f86a50e4e1adc29685e907820f645df43c19a82345c03a84c3078215e41ff80a9010632cc1248c6687830f0429183d303ba34bc02591ec8a5b023c05f84010892122e2608482880f00cc68b43c18982130c285850918fa4814697408f8de2001c04780bf93563552047c08f017e10ac4d58d10817f107c260847d1a91023e0478075083e02fc2448d0d09f600cc1dd87270d6e0f0404381390286129467b864d13d110162998558817f023c03a841f017e343427d803307761c7439387290d6e0f8c20280870783317c1248caa817f023c0ba817d097e02fc1e0815519e2050c52443c1897e13045b488cb09862d6c28280750766193462985cb0062138c2cc8cc1180a030c3a38009007e0f048df8d02817f130c25f8b5b16da023c03a85a702ea05f425a84fb00660eec38e87270e461ca43a086b70ebe2ec42698529081e02fc0608405149212cc04081550d0e02340ce835f0c7605ac3d34405811e149c25f8b6d0272050c09d871b095627a4326854b189a2dbc12483eb8d22490a047c41f1a72350468484fb006610ac1dd871d0e8214140478591198a16642e5864d1212050c67a408f9a82107c69c842b006613ec1dd871d076a1304261848b18262dac5ae88cf080a101c0478c151a4e14241e084d50d3e158403983eb0e7e14b260ac4c109860f2c0258bb787b22eda609cd410a0a127c4848c5d0b96171c2cc8cc5056a337c3038d3c921305d40be85570c9a055467a8c5d049a287a38dc4bf0e362db457c84ab0aae2dc238dc4bf095212b4585855717151bc6003817502fa10a43788c331852054403a8c2b184613ec01983bb0e3a1c9c35b86e3010e050c60e8909049e304c60a871b181d30ae3788c0f04923052602c4890b21242632687410e5210a41c98909185612245d885910a56305c1a08c129213110461746f1888e35540038429088a111c4848c931a7a14ac6028d0d09122ec439b87330de21aac2c88cc1149e0cd48ee824318a5301629584fb00660eec38e87270e521b8c5d88c5f0e3632aa527c59913d703241574909888a10a4003890918a6319c62f8c5d09f600cc1dd848900ea1c7439387230e821adc3af8591188a166406482af068231340a1808706fe12ca484c4470852001c27e8031121234441dd87270dc606e40fb8cae921309246574007980a293c91d800713d6242468e8c6b0a063014019923b08520eec68e8c0500661c9c35b808700ea350a4f5c9eb186d2426602813f1abd1b662f987910db1001e0038d1c8d531aac35440079ad2001c2148908800f001c01c8c6a8123362c2fc40078122001ca028d5e812335a426084bf0121001e6b484c1097e001c048cd4f077246ec6668d5701222f0e22193f6800f001c6af4671a46248ca003cd6909fe0eec38e87410b1e103c05e80c1000e19c420480fd0e461dcc39386b70cd212d433b84bf09862f0c5b68b5b1aae06648fe85e90c1a16cc18384ab022e500c3614bc38ce235a427f83bb0e4610042c7871d0e82102420780bd186e02ec07e875f08922f0c02b803b249203a409c84b3096218d49444bc3978613fc1dd871d0e82163c20780bd017619c420480fd0e461d7c9248ce90c6a3202a01c6af180a02340404c81986e19c426084c31a6612c409c83d5190203a2699c19919fb045c363934c99d31dcc27f84c117e616ca484c43d0862242461b4cb78982130c9f74c81a80634ca527cce918d527a625f8a4f16e2127c5bb49cf866a0e3a4ddc599055d26ae260847c92134fdc6a74091858a30da047c08f01221a7a3c5c7910bf119c60ba817d097e357c338897f02a224243388d5f13fa12fc4fb849b13ce27ac3c549099abe12fc338897f190226ac65b838306be1e2c2d389e9060e242426084c3049e26ec9028d33139e0efc4ec49cf8d1212748a189cf0e22186c3bc863a996f0dd467e4c97a52a18ea640ccb7180a0924635478b980a31ac674878a98e30d041c6478b9abe19c46b48c710f1630dca038c6b0586333425f897f13d226ac1c1824f25fe0bb44dd49ab897e26ac24e89ac9377325c33d8187190209c44dd849d281226f24ddc4bf1376502612a8cb6a80f357c25f86711ad227dc63582c3199a27bc6a794058912350a638cd6919fa0b54635478b9ad20b64635467198d61e2c61b867105b235a2338c64d0ce127be26084bf27e51e2e60285570f1631ac6af89ef18e2127c67489ac98e312fc67489aa93df33a44bb47ad807231c23c5cc6b0f16333433882c30c9a35a23c5c671180a0e1c3198d5f01920abc3d6858d0b32353c6b4842d18d6140401889ef0bd216cc3c58725077634724f7c4c113dd33a61248cb68ce305d40be81550ce1))) (q (q (ReplayFast.packedGroup 6 0x132c3b394238d8e1c043c882e9022e0b142fa54219e3a2fcc79d541f8d0616b42fa541da67e08ca7a4cfc703d63d22a0dc049008e0c12a0cc68d282f06642655405a80a26baa0ac31b06122b82a09d15f03864de418f940a84ff504c13f8297125d1bb607d9288837f1bb40df5413923a0a145335411a7da0e52a07c3ef00aa0f32a06d2d9257d4de614189a0a6a34d449bc83a8a8170a0c568472d8e5a132aa04c34700f64a0aa03c347046950165899403832e4c029fbc29513114fae14a8a688f47065c1d493010e264fac3d153f1833e02429f6c1a1253d4fae07d8adca7c7068451253d181b633f29c9c3bf08b14dd614c8904a6df037c08b53658996037c918535d85060a5453353538a4229d29a4c19f26014a7e94f933582fe02e2986d2252352329a980c69524f6329a97ec29514ed4bae14c893c95ff2c042d68afea5870a0c28d8ad0a57f0a0c14c892ea56f0a6449f40918122132a958c1c306054a8606f8a1ea53f136426b867d237602e426180990aed1e2e30384848113174c2fc40858ba61e2a000c08900020212932c299052a24726c5cd8b0995497e0388082a4ab026413452518ed249263bd857ea4830c6c18c89fea4770a3c55e521f84c615da577c37506c22bba900c319136147f626d84d909ae19bc6a182ed055a005c09781db04c60d6a8eec36115d546fe1418a16a37b16c42d78b1ca37705b40bc80b8a34706840a7519387a639d28b3c0fd2511459602583cca28715d46154ee987f215da6b4c3ef1855357e0d080b89aaf064c68e4d4f94f20dec5024d4986ea2c6a6a3c0150465350e337835706b2098c6a0c07b046534f613182309a734dcc9754d2fa3be4dba694c199256102ce0ca80b29a4f066c928479b89de1e6a3abc49b0ead2f5e01b8bd6898f1a0c2634d1d893a4802681c55f261933de02892b699eb1a1c9804cf1832a4cd2674c62f24c913261b584c88f134e043c44bc181a22f0230ac3970c29337e01983ba999b127c9a94c2587064a7a5cdc10718491fee2f387fa817f0ddc5cd402d805a02fa662c03927a110762ef841c9983110c9c94caf870a4afa655c19125411db60c99164835306a43b64ca78d2a450a64cc4bf22cd324e13a827b1049323e1c68c85872a04ac1ae4c81a6b207cc1008da098fb00ec0774c7b8bce4bf2174c5d305d131de11093ea98d710449ec4c378c4e30da62fc053079531760bb816f02a130de096841b092d30be00b810526e930ae28783cc9853013c0c44c2583920c0a611c1ff040a46f260acc151dd60aec7584c1585a60af47c14c138342025c0c44bf3886e10f479b4bd597aa0b0c1608f2497ab3ba416c909497972f2c85182d91dd92f2e16182c11e752f1e36f81e503c2339a5e0c17d02f62efe2ce82ae8987130c04d81889773065c08b4bb7835a0edc28b86208ff74d24085844108e91fe63fc87fb09e92ece3ae8742975f067c0cb89fa975312a47984ba59b3e372415d8dde974315b427a414983261a540a44b9f8d0a160a5cdc28f24a92e6634b860a8eaf1e043ab921e971b064c0a34b6f851e0a6449c4b6986260c444fd4b5b8d1a4d12524c68d03324b0c9ae46f185b20b1462240c38de2164406149e98b2e109a38dc04900cd1bc626086f10e3616ca378c6f10a0a314c1698cf10c9a0b341608cd71982181c484c5990b89233e9f68a4a919712249f18bb08e3f08849b246f187a6030e378871f07b2130426180c281e3032407846f1996e315c27e8ca70de234bc6818005005e103c21c8bc08ee71b840dc471f8982130c5d99205173d1c6e223847c8de313042618bd48d53082c8fd469f97322fba31ac2ed055516ce0028bca8b230f4c6884561863214b608b8509a4820ea226aca63171a127c5c944b58272021a245c0c901d1103e01884fd049207dc0dc40ff87764b6c04340c18a1601040f881be817f13f48c940bb89fa06e2047c533046900fe0cf8695075a46a49124005800e0014611803f184a32dc1ec8b9a807f0f4c6114005817e023c003852d178600fc1d784fb0066001405d8d391a8e10ac2c783bb0e3a030426a81a518b9030626084c30a16142463d92051a4d02ee00384fb01820f6405d40c1806610ac5d886ad077502ee0038bc30175001605f808f0a5a00fc0038bc3000a0f6405dcbb9196e0f4c6944005817e023c296803f000e00145db808f000a02fc296803f000e32dc1e98d26800b02fc047852d007e00cc00384fb08560eec38e87410dca134c2688669098205d40be86770a561224602840f000a02ec0608c99199e31bc1ec8bc70076120c30683c101d232140aa81e503820d0416e82a88183134c04780bf0a5a00fc2158033000e13ec1dd871d0e82122420780bb0e5201d41ef8c050a561c8c3af87730e4e1adc29280c109164fc42d9863707b22e945d48ba101fe0d04127800d0469122e03a84c100ae00ec5f980fe87671b0c3a5845881ff16cc31a80e90272021c04084b10492023492f40c189a6023c05f852d007e10ac019800709f60eec38e87410912103c060840901fe02ec394807507be1c8c3af87730e4e1adc25a83b300764fc42d9863501d204e404084b1011a067426586af0ec50ece04780bf0a5a00fc00383d9173900fe01f8d08818731dc9028d02807f348c5e18d0d085a163c00384f900ea19a433b848b0c1a) (ReplayFast.packedGroup 6 0x2c6c32b8637091d1cee92887870a0a199c33a8a390f4618341838371291d0fb639d83ec8f4718d43c39251147252442ba87a307fd2746146890c8f47135ca48857522ca156c4ed89ff13f21a3c0cf84cb0ece1d8c3a787390f4650e44f683ed0ba205949c947a3833e1a3c26587670f220264031806109be137433e86750f462724189808926920d8c1bb8247047a27444c19377045606848d94a39a4a21e1c31a8a390a0a19d4333860d064e015c1838ee901f60c1c0cb811b0d8e1c4c1b88307032e329c8e28551172528e69288a3928c92d361928311169928e6a50857524a21e1c31a80570cea28e4a5194a717222e1434a80fd24824a22a53c6750c6a1e1c92894a10aea28e4a518057064a065ca4f941396c6504c5bf54a389ae459402b87a308ea03d4a518b91169a52961889482a947015c347832524fe2cfe123824b1c5528e626b857522ca026402b85050cea120c3d18a3917222d3418880fb290528e651c83250cde199c5a380fb288a0d7c1bc864f172528e633d83252806520c99e836301ea28e459f81a1267152869288787285609d459c949f864a525e1b89402a8ff0f4c79d545d8342130a928c78724a218d2a09c0fd1a9e4fb68cd811aa4a3015c28286670cea26bc9288b190c1a0c9c1838adf01f6520c5895251935e2c4c2829250a5fb12ac1bd930ca4a30c9434781970cde199c26594030ede0d7c38c933b0c9e2c6a3c3c28f0f0e0a54349863500ae1414333867524a2183430593f7060e29cc9448d2901fa29bc06f847914d949461478787052a156c97e911d14e53cce0cc92508ea3035c227473d820a10920aec0fb077e175422c87510ea61cf4366924702ba046a790cf191e420f4c7994787851e1e1a3d1c1c32826083a3c3c63500ae14143c386670ab619d43498b6f223a4bac3068327060e517437693748f0f18d402b85050cce19d434987870c1a0c9c18393ed135a1e8c1ba8551162d4fb628286750cce1e1c30683070c6a02dc9a4929f06be154457791e506ea28aa3c3c6350d26156c9f6855128fe2c544d68b170a36065c2bf8787292b1c649be547f8d26015c88e89b1163a500c694837b06be035c0ab8a28a82751fc92a53ed860e504a6a7c0fd293d18d66a7863524ca525414393eca87f199c33a8307287e183491d53ed956e067c33793ed14220ddc2a88abf2376126468e8ab0a92b353c31a92650a0a199c33a94970c1a0c1ca4a54979a9e18d453a926516320c8ca4ad495162550460bb8304a3fb03ec1744d4f851e18d414a8a73033e499428286670ab619d49f6911d25fa183418393010aa2353a88ec51b033e4942774cb471d030dc49a446359dd215d41ff8215060e084488e94970a0a136c33793ed0aa250448dd849923fa0dc431a93491d02296c5c98b87049212947d1549f877e52762e88458947327245a38a3906ee500aa4dc19926a9526634884ca9d5b2f2c75a4bd597aa3ab2a4bc28f2239516ea2d86c2a23b447496c8ee8a8f708440e1832d0429447688e947b042952569f69349144e0dec2a88b1a95ab0d8456a530f86e6286294fc3732691447694f8ee89bd744746f5529f8422098c10a83070cde154494f91bb0932062c349949503164f8c5858b17094a0dec8e29295261d5256183866f26020d7c1ad8aeea57f50a495f9451a8da24ea9aed45128664d7413d8ace9f530f641eb8fa8a927268414189aea9230a3c13a89bea91f4d244fc548d80720eeaa45d1750219522633e867b0cea0c14a43c34d0311521628d92518d22494426554838d2a4a22284c19701b60dcc2848118a90303440c45183a306046aa3fc20b09be13749e9810b060a03543d7822b0b9951f63489288a827504c107547b96260844183934906be47f48ee5479a8be0842a34c4850822120a774c4d909ae3ba4a345477864a2682a3ac283159951ce2298482a8e304dc0978424a8df046c8c185f4a8d30ffc2ba942928d224ec2ba946d85022b3aa35c10b060551a6a32940c9987330c36d5467802e019aa32d2d9285136062868d80a8c70ab41ac546181be2bf2a2fc1c30659517614c8930a8b71bfc17554599e660b0484d545781a250b2a2ac2d31a51514e18c9402a8a350cc9ae8a74a89f0c44a014d7d806235f49d15427806200046bec6b30371056e6be8d8f0582373208ec5fb0f2e1b2c08cc11d02b604620a3c161028d09fe8d28a7084e709cc13f8a75127609f45675265a84e499453a82931275481634384c8a37348148dc8268a89b0f340508268a28750c402a9142a89704bc2e654499eee0b1475354478402079c7a554458d1e49faa21c31f15795106a20831f061a2722a20cb4d061627faa14c28f285150fe192899aa87b01440ec543b86122a3a91dc287247550e64f683bf13b549fe0cb927e9f7308ac1c64ead9f723ab41628f7ca86f1ebc1825435808e11da148c48505171fec241427384e60a4413c828b123d509e1479426a8670a3c1438275150550c602a81d6a81336440f58da0a6a335f46d153478d1e065c9a84dff9c0244fc1ec910e9be716b49a384ca9bd737fc6f98dea9bef05e4a048268851337dc70383d31bdd09ce144892904e6252a144c27705122a0aa17c05308c60f3aa16c343055d50ae13a8b32a84b0664a125429851a09d44a554258ba603ec3469424a84f0a341438928a84b)) (q (ReplayFast.packedGroup 6 0x15ac0ae80c1135e15ac58c8afd160a2c4c07e85d103320c6c36640c18ad605744d7856b02ba106c0ee8253298a02a414d86f90dca18d42b785730aea19d45898b1904a606643468091a9922b7c9aa933d062a174c0608090977319d491f4b6f81fa484c3b387910d8e0c6ca55811705ae2d6a366c68f0d992b5691781148a5b042c29693d290c748fc9f584f490af0c64395c19729811b3606f85af254114b62d1830482bb106c31a872b16de26b442b86930ae615bc3d1857515e219d42968b03079203f41df86cd00ae218c56e831102b9218e0e1832705fe166418c8f8f24fe0b5486046cd81fa065c2ba8af125aa2b7418885d527261d4c38187190d9a4bb41d482bd177114b6349886310c215cc2ba8675298e48fc6178add01f60c44296805700c6173493f835f01de142451293e3261d14b657d81970132357c51280dd0a59215e4d68b150a3615cc34985750ade19d40cb832510ae5324a588b0300ae461242bc325032e1a4c56e80fb01121e5c3c787990d961bfc38c8bb905d20af41d4472ba98a3d2420d856f0ae615d431a86750e56215c0cf94990ece1d3c56a8ee900c61fac4d2886924ea26a491f8c2f0b9a03bc1848d43269225dc1af81a1261f04a40a74ee995aa02646af89771a870c2494f4ad58ade15cc333867510d2268c0e183270eaa0bfa42bc72b298a3d2404c8691083615bc2b985750c6a19d40cc94990ece1b1c3a78ad501f6215c18892891772015c6af930f1dd2350c2db8100a61f15d404c8d5f0ae619d4774923f88f2526a6e5c0fb03320c2c9e8485781f6209c27a927507720edc42d846f062211e49448bb910ae015c06e8d5f10152b5604c869115da372c56a8d5e9b970c64987934895ab015c18c934915aa34a2576c0990cea070c19383030ec203d405c805715c30c64944472b8d22106c2b785730aea18d433a819f29321d9c395879115c22bb404489b095db268ca5894c9134a26c402b89a90a3648fa570c19f29321d9c3c894c50d22372c6398ae1269203ec67e8aed0113146c0444dcb8c6a15d42b9856f083619d4a5894c900ae532c18c8dcaa997156c88e4ae18ab6447457054c9838652c40859165060a29249e954c783860c9ca3554c58aea15ac1ff54c181b614b61b9852ca963070c10852d583860c9c1094ad586be035c98792d515a9526e20993f788e611bc08483cca7d70ee41db846e98e70c946394aed81ae0d7c1b094b115da4b560d0922a9a874a7c5104a4983620ee42d184f490d7526c96a933c90d31fa43f584f490ab21a443584f4904f214c42a84f48f47218443184f48f0f1e1c0ad47558b321832044c3130111106e2b5863524ca3d2420d8867135e477c2b58a750642017c33a8b130d2a4a2407a80fb01fa2b7c58294c108ee165c3d1441b852a4fdc31a866f0cce19d4539882708ae29dc20d85b70c1a0c1ca01835f06ea193c53c441b8ad64fdc539819729321d8c3aa86930c6a209c9328a6d1a864fac20d8a6f01fa292220dc56f021653049e9841b0b460d7c35394c3860e4c02a60c56f0ae615d433a9143079a49541828015054608d222bc1970ab65212080c5d5020219bc33a874f0e02115aa5fc2d71f9152f61628f82a463066406e92311af152ee86681f71f21350e2b58a75032e1a4c9328099062203ec9448cfd00ae03746af8a0494930c649b2448f81fa29249a2843519f9106e33a810b27a610042d1841b060a29c46a1849b14d61874092848e9f6f3edc1ea8fb0a973104c24253538a364d4a7a4c1af035a49522fdc5fb1e9152de77489a701c225da7f6d16b08e917ee0fb85fa88af115c9768401053a16922fdc1df1fd917de2fd86510bed1efe3df87bd09e9209e412882723bd320664081ff26b152d649e828115a14d469a88938a3c71d9c3b287910ef217d432b91e28e7b11d439e846ea96701e411954b181b628a4a128a18a95f024c1f6c10107d952b613a828715012e163c88779170952ae1929402970b16b45c243ed877e17541f654a986ea4c32a53c27b1599528e07d948ea94307dc0ef8da8a92f03f4a47c687251151961ba93488407080c0f481f51e9551861af87130751131e0cc84c70b56195c67a46358a8e18d2a1fc275129150e613a8906a76f0a0456953b5863e0dd4a015377850226829a8c28115994a869da85f4a4a30d0411852138d1a132a172c6ff0e0a0b9412a833a925f484c928828704f624ba928d213123a09d448f521385260a349db51b382160c125c6c0db07021db425587670eca1b1c8d6811502c22e328b3cbcb17aa0f5c0ad464189561db41c086409ea716bc06f8eb704923852774c0db254105160cc84cb0eca46b406d8cfd1a52058405681449d5b484c9194a8b81fa2a2a71ec1c3041d387e3468abc8f0f080c0fa878697972f2c3c3cead0f0e3f3a6e5cb15160e1a448b3415b82b64d425c2c63b0cae17d251cd197260927b64f68e1f047638f24f6c249047e3d4a4edc23f1c451e1e16282d91f0d1cee1618dca8c6b1cec31a878713b60a1c4cd49db8c6a1e1c4d746358e764d742ba87870c6a141426b916513b60a1ca1f9497156d276e02b8a750f470c840cb8b130d2a500ca418d2902c203ec07e8adf160a4f4c63d87a308f251823d1c4011626132c3b187550ece1e441af866f0cce2c6424285210bf610443278091161a) (q (ReplayFast.packedGroup 6 0xc4c74043ed8ad6007c1f6825f247619c45a68e808ce338f41838e808acb21ac23b43eda93e007a12fc28f003d05762cb85b9090a4fda080c31503321a3404883710e26329a048c0fb0ba6508a00fc01f02ba097c2b385690aca024431a86670ab619d4338810115e22b343d180930b6e2ee43068b03064e0fb456e41018c6a007c0ae86710ace15a42b280910cce156c33a81010c26183423c85b70b7a212443488270f0631cc0cc86870ad904062ad809102ba159c2b4825f003e19c431a8307064e1efc5dc85b70d2a067c431854b0d2a067c08094651611218e56b8ac30ada2b6a3dfc5670ad21594333855b0cea209c3c1923f295e212423c886327ee182c0d88445182a4d22080c101269919c60ae83fd0ce202449a8467182ba0ff4048801f0cce19d49098ac903321efc338860d0b6a1e8434384a7159648ca338c25f003e0244193867101f64d52338c091060e0574338854b0f411efe3df815c84bf097c1fe815c90b719342e5484990b6216490547839092211c9054755871a055212fc091125d0576048815d159e007c4d7825f26f20fe45898af3012612f40cb855b0cea1a542b684cb160a1d8c23c873924f20ef423a8c7b08de03d40bf8adf08221abc1888b0d2906048c02b8d5f144d097e0ae89af04be2c4c56f831101f62bf40cb869526c9097e0ae937901224d7400f863504be2c4a39ac50f281d097e19389af0cce19d412f847d0c251bbe18c930e8adb0efc98384ca84bf0c9c43388650cfa19bc33d86670cea51ac35391f904be15b43aa84f484bf199c33e867b0cde19d4193946b23f206ec353810b0d2a2e6c57e819710ce2194567855b15e630ac2bb809327a6149427484cb01aa1d8c21291b10e72097c95586ef0f06173419382148ddf01dc24381a1144e46bc8e986ef0e6a0f8a9bcc15d01225142983d30724f14dde00c83cca6ab2b0c1408930a61f129ca5452a189c613a42bb414781b60dcc0c6814707511efe2b38565012218d43df92a10502211a950c5670aca024431a87bf24160a044244ac995920a0449a47a1a76e24fa0a3c7130e2e1b1c3688146803f057400f87a107fa26ba3d0c01f02ba1e841fe8b18a39b0dd4a29429b8d2a0c6414d47a1803e05743d093549a834dac09481270b9a46ea3d0c01f25421e8418d83fd02ba47a4575836128051e8634692a102ba0c6c3d0854b144e4c3c56f47a186361a34950815d012218d48e694ab14360d7c2b2866f1a821e84405c37310151e8633e866f0cf619d490587a1035e06c48f14a1b86e60d8450d51cd944e0dcc395930d01fa127c2548b05161a473457e52a1803e0574950935587fa2c4a987c0fb0e554a860ae801f07fa4a8296ac30105fe041c0eb52a1a76a2c6a6a0c2a306ae35041ac5275826608ca338c6870ce12dbe34380db09562dba91fc84d1096482a908c66f0cea0a8c8f1d211060947363378411092531ce436886f09e921aea5c8474803f05740488635125e4d44a5a9213239a31cc49d801f10d624c2860c325267616b49d34c73812252d49099351218231cc14091e2a1830c6c04890c124274ddc48251cd81224d440ae8635239a24ec196801fa426244c00f94aaa4270dcca55401f86be0d8400f893285370dcc14d51cda39a0cb28f1c19924261d9c3638cf11585473618390c181224d4486091cd01220574a3686352956478c1af801ea3c70244a558281158b0d84562401f8aca19bc095933706b206bc11982a3003d430634690c0a39b0a0450b411380ae044a435c68d10d5007e00f920aa183036c9b4415d812205749bc46f982ee03b20aec09128ea0664860866f0cce19d40ae86f90b7a1d641af94c30c192b2e3b7871926751b36275857682bb0c6437c80910836037ca3a81990af24d74366869109961d9c36390c102ba19f4337867b0cce19d408b80f501f603f48f18acb064e2e6c180830323f247a41fc87af1b970f349e946f9812251d40cc869109961dbc38c933b0df11b3604894750d9a02448df86910af24d7486086670cea47342de8dcb23c648c6193860ca39b02448df80db0d221be4255838106322dba366c091237e51d420d83190d990da6090836923991b3634880910af24d74860867d0cde19ec3338675246203ec07e91e315960c9c353946b23f2503c9e985a30d9919c60cc80df094e19c2917d22f246548460bb835c882f105c24951ef8a3617e28f1c283158546162978558958f0a0c56350c1812251d4048845728153ba60d681b105fd2e8633786670c9d2dbe0c692330ece1d9436391ad028f051c08b4aeda3c648ca565c28315951be61418ad28d9b024431a82830cce19f433d866f23f206b442491ee88370a0c564429b8332036c91884a91af20584908415d8af25032060c5711741024631a82530aea15cc2b5841b03ba0574432886723be5314054829b0df21b94060809117722c144d78b130ad6065c2ba8af30d2a132c3b3874f15da49d456f40918ad62c4c2b589af0ad62c640488b0503322dba048c1990ad62c6434685750ade15cc12986750121030620d815d298a18d4060856b135e15ac589869515fa3ba4582809910ca219c8ef86670cea03f48608adf06221b32860c1c3064e0bfc2cc847d0c1d3ba62b58afd013219d4a6389af15be03ec18889af16261a54366d231144e4a2402b8d5e8183) (ReplayFast.packedGroup 6 0xcf2598c29924292bb62d584a725f504760ae854f023925ae2d6933b1a2617da4b2c0670421251e8c782108ea706bc12844c78f5e4f4a22bc043038104760ae85570239051607e91832689047608e8145120e115c0ca8a3312920a6490a91d306ea131c3a9849d23224854337828127e22cc4635896a88af05742ab811d028a2ce45198949129e241c33784570b5a1a3c86093ff261e17444b2895918d6251a22bc457120d0516a09811d120e28cc5768281146225241b9868f063e0512a09c29915d9194e256865295db2bb4a07c55702b92bb608e89071466253ca078919146a2bb2a07c91507022bb64a4831f16dd25065768940a7e316b4341819b06364df46899344a7d744fc1e9910ea7c70a648c8521585022cea8c8c281165545164ac828312894476778907b05823e2a85ec19f09953fb6095838306b135062a984f498e71de431c4aed85322bb25a6d09f004924561418914967b03542124b3986320c6c4874b2f809e11da4a0c94112a12c7e34793f08fb30a0c3ec4aed85022c7a4a0c2831281253e4a7828312e125864b5894792c2251a4a4caed129125ae140896a95db0a64576496b85322cba4a4c94912d52586141896095db0a045994a33946645141408b38946745144b7490794660a6414189069467243414089be92930a0c4a44a01819611224dec4831bd5260e18d89fa8f2b0c4c3f8472da17a4644866411d87fa0472366c3111135130e1e98ef2823b350408e84c303420fe436693b7258226f48e9872d2691130e08e815d0ab626f47f6819f290a474c4c192fd0aae2802150c67d0cf619d41828189213e50b208ecd410a5e04743ca81a123a628cc15093e915da130c0bb817f27d61cb61af81548987068403180610cfa19ec33a83010e5a026c2619339213e04a43cd82ae95db068402b867d172223ec9608695223a2cf2150ca331a8204740ae879523a6018c02b8aed0d1e0a840bb817f05de447447888f327d645a41af8361279e2d4a150c20b0342018c030867505420c1412881b107060fe495086cd13d64b040a84aed8416018c030805717221a5488e82a104a20d7c5a64a339a82018419693e28f2b05742ab8d4123a61e543478057146a31ca3cac11d1a8229845c88057281d04760ae85571a821e540ae811d242a28cc22b8b370a3616b486985050b8a0fe49504a3380ae2bb43488a331a5250361c4924981ae055a90ac11d034235043ca93e90a5e19f48a5941325822cf6261872c823b474c08e47959a82018c030815d060e082c08e832d167a1e541c4825122b60a860d781a10cfa19d4182921502560a8426186cc8f2b1a2c2ad8457166e146c2d685f724921e5288ec0f525112cf60ae8307023a06846a0805715da1a44a3e8a3301ea34a41c480d704a2468c095921494671a440cc84cb0ede1c6459e411d9a82015c0ae855b1466155c88e811c94672bb4519940ca13f19f433d80cd29013f2e79b8fcb0582427aa09c057063e2bb4348819909961d9c36380f5022a035c62e4b3d85064cec59e5307844e01f290ac67d0cf64c1ca099214a88b04cca2554398d260ea2639d4ab0a1231caa11c30104160c12a09c07b260d04763458b370a3616b408e80db18e5503e8e986950a1150363488d28a7ef121403453eb80ae19f433d80b7031203d4a22472d8aee144410743db8e5a0f6a9f1c25f041d4f460d880d10b994ede27384ed0aed4e9e34783a89a8316242978d4087a3143c1e8537985da0842519cfed01b628ca59bc283166d4d962cc82aca3a70c6c8e94415882a11ca9aad4591f8d4d3688782c3211d4cd633e867b22f5377e87690d907b2377a983c535046d4a0e8a98210a47f143c1e4523b82de4cd28e9c3191fdb3fb44ff5121a15e3bc4162907a9fdb0a0c4e045658cea15926a0c3f91a8126f64de89f88acb11dc2b283b9018126f614189bc9aef4fac7f64d4f86c20dcc1ba8a448e5703f43954d418aee14441084a3394660a0c5304c7394b60a0c51744198cde19d427785a5083200925dcc37306c22902366c4e50d9928d65dc828306e60dd451a4bb986e60dd4531425f8cfa19bc33d866704bd2d8e1ae838e969b4d245c84af3a2420f548884aed97220a0c59a4adb81a20d0c154404f809e0f3256bc53504652b3e05c809926b9209e03d818884bf47e40ed415d803e097c0ae88272921097e00f827504bd2b3622584510b2e17124a6c449019603a2440c3d91aed218e20984828f7f16bc788425f8f7e209c0ae825f10c628c4441888116722ccc9ae83251a8221ae1af934890c7209c12f815d1672007c599832506ee4d22413c3fd0f7f057400f87bf051a50e23dfc01f051a007c0ae87bf293e50fa3dfc275051a25323c1c0f506091d4e2d6868d15d90fb629a823082bb15ac1f6815d04be27e20aec8271e9202643df825f07da15ac2b98575003e18d433a8b9111e6477c14381970d1e0c9455b875302ba2e843c194608ea70c94347819716c62dfca098d4f00ae1d4c6af871914b60ddc1d4482784be0fb42b58827003d212600a80a12505209e146896a8f7f097c1f6856b003e18d45c88b930d060de41438325032e2adc1d487130f071d3c2b5857516c62e442b785730cea353c5bf94c901222d1a338c04702190fb62b5801f07da19c414789fe8ce30fb42b5801f04be0a1c4cd86711392))))) (q (q (q (ReplayFast.packedGroup 6 0x1262a8fc5950b2e4f62369c1370c5e0d62329c4ad0da6194a098c1310049547696383a88c4f189c31584f49947341c9e587370dc6328c628551b9982138c9c65519886e354a951c03b2545545609f873307cb1d7c2584077897a12e403b852b07c954162bc85229947103c65153cb897a12e49e5458f897212ec2c78408a79701d41ef4bb3827e102c5d984b0a59304fc258440b897212ec05e840a8eb70f7c394875aa28f140c9e55015a9324b2422c500f8b6a16ec06045498732177433f453d8a7a15227dbc28d2a09367602a8d9c9f53176c3064ee7a28e076a746d51505b20b0c7734dada01e40541eb8dac9b433a1474683d31d31366e6cd8fa91f6d367628b83cc8e77366c0fb873a9b3736846cd83d31b393f6e1618db28bf717ec7ed55178bc611d2a8aceab058a3deaa89c56b22fa542ea85826aaa231674155550faa1e235c2d78900aa1f16c42d688d4aa1b005404e81d922f9166e2cf859b0cfd177e2ef867f0b3e11da7d5c42d1f553f062188fc0aa17027411a55098b2a164c33f44178c4e105aa83c62506b918e630c84a10c7154160cd91c6aa0703940739222a5f30c2414f8ca7264a0cea672c687094e16c430d92f90989338e6728ce3031147ae2b181bd23d5540632882eaa9ff1a4c8c854fd8bb2175c27a4d418a823502a7dc69b244e175c2da860ca9f3176c23c860aa9ef0a6493a549d81fa5272989c195262553d6348935e8b0b19742c254f3864a469aa78c1a102a1532e2da8b98a7c70e641988a91178f2f1c623472f8e5e41f2838c46900a60f3a390c5db08e912ce39084b28a130c642844dc19b8241c41ec904e923f247c5418281125145169f191449fbb532c7ee81fb03de3cfaa77c5130cfd247e14c8283123d48fe970826f0aea48fa89cc42b086e44e2a76d373004a488c024826ea9d724ac14c8abc9fcb077c0f98fe484e306b413854e9833651824f4c45113d2112a608c19b07551ace3598c10a1d3157c2c186f304b9435e86b90e907b23772a72d4e505320a3457e54e792de0a3458c4ae586e20d8457254e592b20a3c49a537789ce4ddaa5cc4e3009d3b76a5c905120ee10f476e54e388724132a70c4d709c21562a65d03b29963d9265ad05107b2370a652cca1194a32d2a6fd05120d210cc76e54dd8a621562a6dc2950aba16125acc68b16b150de0858c7b231650c4a1b5191833e4642061c0c3000d499e3499267074d536650382831421535e89f83d7223d535609f81431da5298e1b38a62a9a72e1c5c984a514b5534655794099576129450753ff89525022599cb3327fd417683a905d07a641422c0c51f0b01533e72e82431ff953361418a8499ef033467b474d89361d3290fc535243d531e2ee94c6a3fb0c548fe452d8bce14b293cc56324f134f629a8d3c985f177c617546b8bce51aaa18c51728611076082841ca64318ac92d4e71870e4c82735ce711cd60f4c7345031a07640bc1e99030a86b012ca1a4fdd9fba07847b951438a22450a63fc58f017a31faa65c1e51fa92b560cc8ad4a993003c00b806a840f081c3748712a987004400c806aa983012c6154fdb9ede41c40f28fdaa8970124a16475d895e1c863ae8720a413385c1228f3c9d5f10c421e8eae8f67512c3d992089c6739740f28e32a943528482254b9a9723b8421b8ed4a97310ec21c9054a95309ec14a8b2aa9433d9c0f28fd6a47b026405c41d58a220752599c27b052a2cca8dac691247a160a101c2032369527e4cd828313152a3e53d8283151d526e9229274a43f144490f548593120c9453b546d94d229cc4c4933d14ed519628783ef0aed51869229252a8b340ec81783d91b6935ee9a48a729aeb35d41e98d7aa24b0f641ea9124a48b491490a53a180ee4e82718c24d048238c26fec437085637f2a04c49b1419080e10194a1281145fe53e828315453d2e27f8fce9b533bcc78084311df136460fc8da483db07b46d48da11b2207bc6cb4da99e9607ec0f08da89e9745fc6eb41eda8b208140f681f91e955166a2c8f4103e23e52a2cc1fd03c63f92a16c51103ad45fe0f28da6a19345fc280850320a910d621a843d0866432221ad0bb086a42ca8dad1b51b8a50b46c951b5a8b246d479f545983fa078c7ee54519b8a07ec6c9544ba41210d421e904ca85b07f40f28da48dab14ac36a5413a0b637041eb9070a7ff2adc1418a80a0bf417c14a827b1105417e41f8283105541269e984829b7741246e28dbb07a636e2824d05f07ae0f648244b4d83622d32351c0bd0d452cf62d18b3ca7e3140c6be4b69a05e40c41ea8db495d72bac513836314812d66a4c851b13291e565b48b59064a271a366c7950d993cb679684311e354d1682d907107a6413a940ce5920e23dbc7fd84fd1af949d634983ac8f2b0c943ca52158d26160a3d9c7b31db1464693d91a6a30740dc83885f120e53a3e1ea8e8e975303745d44ae9833e1a549404a3f95d228fc1b18a2495d70ddc1b28aea95d30ddc1b28ae89afb090c6be50c1a41a49d48fa4981833e065c0c88980a13f427c1b3837b147d427e5aa836514bd37ce110812b07060d6a689c66f025e427c1ae470b8eda1c2c94d4b5996d22d22366c6cd1005290e5ac836706f6290a5acca6506ca2d62635c50512110b963468df282c31c3c382816105c90cf63468d8b16b50ba6174816182c2) (ReplayFast.packedGroup 6 0x165c2e54eeb9e6a3ac41618eeaa75315542a184f492e30a4c4b8538ba3be13d42999172850f24ac143893c96f70bdca43490d921a266a526ca4d16e64bf45bd4ba9956e2a8c4cd8ba914214cce33185a4a5f31a5c30952eb8a5e14cc9274b579f42092473d4a6394e6281497e8a789483298c520837b16ad298e1b28a62a5bb13649d8491992320a0451849c98612272296dcfad1f7e10cc758490d8526243296ac9030532266a956c6970b9549c62cb8424882b176c20a52438cea199c309519b8b6a16ec27a496fa9d60a54149896e92b3539c14792ea8bab25641498aa288ab03f408d919b08a90ece07d81990baa0ecc08d51d995560a0c53f51d18bce0cba4e4c319139146d601992dca3671774182511f8bb611ca7f5c26f22fa18d48c24d598a6635627f4c24f26453ef675a82bd1f0d3d167de8f4503d63ec27dec1f703be3fa27a3cf4703ee077c7f54f479f7a07ac7a34a3989d228e288bc1eb1c5d252e14a827b0526252a87ccfe51e8207ac7ca4fe583ee3f926f9c56b02393566047823100f209ba67cc20103e63f1a663c0fd27da5272656c09904dd2476656891d00be2412656c05d00b62622648c5e72365318681582c11dc130b66768fb297f737940569046947308943c64a0385860b5416c8ee493ff27fc16082d3211527fe78882bb1ddd27d60e1826e898f131c35349d389b213a42e549cb86224aea487c295053224b2359d1d10b8919ee25a8bfb121e32cc648867b0c9a318401c86df072e090c1c78139195a1acc8a3490f98c2243c66382bb19f119ee33d8d58930b10dc66f490f872e0e6462a8d5905b24bfc6164801856e338a33dcc61072e0e6416c82c3185a4bfc6634657853e41ea173c2e713fe27d488f453d8186542219dc4c125590b9e2a5833b140627ec4fa890f051a0a4c4d8899d05ce2614255837b0cf649c498642e793ea243c149899d051a26c419d853d02e20b9a29ec9f5121e0a4c4ce828d13620a644ff8baf140627ec3438a3902fe195c919876f0e3237cc29e465782f2200c40084a702a2540c4f2453d86ea0cec401880104d6085c11089d30c36195c97c89cb060617842f2853c94730cec173c26f22e649ac10b82e693eb0cec04c826f22e6085c1fe89ff052a0a3c4ce89b124da0b9e17389d28edb104493b42b18b3a0ac219dc9fb0cde1db4501833b09564ccc92d898486770cec2b589ff0ab627d23b6c33b0ad627fc2ad876d13eb067c8da476d94721db44c2866f0cce200c400864f0a0a4dc48ef89e52a3e126c4fa4a3986760d7c51c476d867615ac4ff86910ab6064c92140bf8ede1c6405f433b8676503c501433b8ad627fc88f833b130a05743b6899d222e48144e9476d82ba0cec4c2867b24aa1db43b78719032637ce0e190f88cf7085c110870b13a50cee0ae856b13fe1a443378df313a62ebc14a867b06ce186c919899d261a1d8c3b2876f060e1c143bc871923b243e415c92e5042e0cea88fc299121d19ee2b589ff0532243c04c8295133a05744fd866f0cf649540e2911f0aae280a88fc803100218cc25584a7266626144f29293025a06849824a3993f615ac4ff8baf254d19ee10b89fb0ad627fc33d839b1006200414c815d121e0884111855713a6280c999870b094e26144f2812d1abe068451c42e793f606ec0e182e71395195e2b5826b042e09bc050807902e205e41b08307261a195c2a68a028caf200c400870b094e261498289e485cf0a7c1b08baf0d2a457c97c83a90cae1c4c38082e6a22f0a5414989ff2472243a87cd15f26f93f5608585e70d4e0c140e183329e9745d40774e53885617e62818cde8b0b1a2c38987150f221dec2c285f88e9303ec367443fa46610fc3a487649b5317846c8c333060502be13b808b015d358e6ce8c7a9a330b147ba422f845e08c400e8d189aab371c83c83d920a9353626b84e30b9519661bf865885d30dac1744827845e01e441341e383c2078c6da4d1f9b223f524cac2850abe1a444ca94f4886b10d46d44d1989c213a415792d49a2f522c0c44d05a5b60202676ce8d21220b0478f4cbf8a0613f485c4ca189f63d2a266c4cd21f109c60d78270991b31eca18946a98cf0c6c1ba85ad05b5313e1cc810329022eae2ee8300958b02b404144b599420e5c1cd84b5175630ec6468c67047a2b125f5c01d001a03a25d5cc4f096a0e5c1cd8bab191a14cc11b801d197e0e5c1cc82a897570d7c10b8250896b32846768d19175608e45f58c4f0062103c37086b50aae2fac6828397096a0e3a5d5cced189e4e2c68f8bab072e0e6497f93a89967093c61d4c678dbe09546464c33a2ea31f2485c1970336242a600c563295d2f0ea6a8e0b0282394a5c2c44f08f9107e6338b851a2e30040188cb30a0606e43708725077610a45e18d63083e35342198004978710f42188d5518662f0c6a64cc387b2001a659ccb3049230025c2c00703ee32ca388c689063647143898b850e21133688f8431222d08762de8b98837f01cc66184cf099a06fc10e4cc38372330c36d84d10dd60872661ccc303711e3e4cd80db14210ba6186829f0ba6186c174878f283d0ba637f870505d154a6a1880a51b39549e255819325f553dea7a91a929ed1e062508780aa4b176c23755238b7e16dc27a4cef873615cc33f4131826a04c260dccfb19de10e460d55218c4e)) (q (ReplayFast.packedGroup 6 0x1c444808807226213bc26e85c507721a3c0cb83710ea215824f6c9ed2435130e2618ef4a58f0dd418d8ca69f8b0ee436b937b0c323f12388d14b06ea137427785c50e22200c99d87170ed64b1c40f92f111ea23ac24e9224a58f008c00983b9027203a422747118e2249eca0f87990e32329c3fe527b89de137427584e5076e0ee42e885d30ff24f4c3f84711832e1c4290dcff11eca090c7285217813227d28e4c19f0d0e49ec8e4456d8ac615b28ffd4eb07f6417a793c297242d238690d887e8db32364795851b0db123661db83b90ba2174ca97489b897612e446c488f811a022c79347c5876e0ee444793d311751e4e1db83b90f891d260c992330ede12dc1db83b90f261d2407e88e1113544fe241953aa2630edc1dc80fd01f654d25adc68d076e0ee42fa8b5b2257174ca9a510b8a362262438c3b7077221c49e9887698e731cc3b250ffaa4e4bec0cc87e4a1c321fc14188f2a0cf0efc93c4fc591ce49dc4554f2b8aba157c793c8c129d621fa78cc37b26224b1c99d452ba9d621d210fc075048614ac10f4e9380ea00c428182430a560eec9df871c9d233dbc723ce911c8e09247fd4e918476090c72c4c0582fa19fa0dbc0390a0643820dacfc5058206d41dc8f1908963c9c7958f31091210ac89541b581d63f141dc81b7036a3a4c1249066836f03ac748824920c506d60758fc5036a3a14124904e836b03ac7e281b5036e004c01180ef08520eec38e8741180a3a5c124906ea1c34f346024fc5876e2ec65d88fac85ff177417f4fbf82560d527ddd0e107a643b25d8cfb507a63f1a266c3b7077213341e99131086244fa075d53b0036004c07580668f5b140c3d640eb9f8a0ee405480eb1f5a3eec7df91ff1c5600cc03a80830d621adc39487272a82337a075c0a91f8a54ec011801b00260ee403581dd01d643fc8818489221644ac22580e902723a14a138001099e1ac43948bb0a2572334a9492f12a56235a885c3b92206008c0098429085e03bc78c40ebaa76004c00d806b03ba02a401183b90a0600e40dc86e10e4a0eec214842b08723cac0758139284e3a4a7e2c02300263f14885912b0a0600e4a6880a91d2e01d404186b70e4e0eec21480ef29995346a68953aaa870b541698f34aa83133c5d88fc4aa7f0ee48ff8fc4837f00c40df4833906e0efc419553d855e0884972553b876e37aaa9cc3e7274154de28181b88a1b157c2ae88c529d6221222bc50d08ad487690e910f1e6a10cc89948e1a7a62382a9ac89f27a6238a7eecebf1fb92f566168bd507a62f2a8d6c47d27ae11da1b4d1ad06d1280e0e182ac93ff280c4ff553385ea0762a98c3b7077203ec07e952f912e4f4c46e47c58f8a4f4c3e7552d8d1a1312279c4f3040544ee1dc913b226210ac88646bf8d7e23d434888fa8d7f1a2c34688f28b03160402e86beaa5754ac25684ab11a154ae40a84a7103554a61dc93e0a9d715d41db80a507e9534600d801300cd20ae415829304f61f02415c7bb050220aa88dd11b22160f4c89d4569876e15a41fa513d89de13741dc85c3090a44be897910b086244f2a66c3b9225e442c2198f30a5e304b497854af87ae43ea8b8c0a522e152b644893d311914c9616a8f82a34b4c948d24f099e0e3c342448f0894c7521453154a7967e3e82a52c28d124d5206a949172a8c70fdc6ce5447a5c24bbc9f75437a86e0b544ff5437a86e3adc15f8ea4a86f0af416b8f88a7ff4ffca68533da5de30ac137522b849e0e528ecc50527152a3e547806d236b0fe46ce4a8f951e012c9778c2b04de02640364a8f951e01b2746c59b084938de1c1922a9b2352bc55b4a8fa86e153c8ec8e37236a50c402b949f1d1a4cf4a558a8f073a47b4a4180f51b2150dea188e3707fa4fb2983c45b089d47b628985e7270d47668ec91ed295a529a8f6d48123b3012ca64933f1c6e50c402b91d9236a47b49f783cd0666138ca358a911572266454e8a8d0d1e065c25e80930ac6174c07d811b24fe1b0c1af86af0dae4f0408f861728c547b61fd8b32a3b32a048dace3728620ccc75f50f982664c1a7f7c6910a360f6a756c193093e3ab2746d4cd157938de7f78e37299243e41fe804b1ad250c465b805707f22ccc9f783cd09c63a3288bc075236a337a87cc3fd1d4202d405b9431196e015ca4f8b330c1219ac340935d060e4a2407a80fd01f606248ec8a8f286e32441a6834304a13fbe71b83fd2862015c1fc93ef28d6527c54780fb294a2cca7f2c6970c1a184c2de847c9e9b0fe49f74f3da9c20fe48b24eb599220ca2750c5130bb64e1a71bd4310096385c75a8ebf1d4238dc7a34ebf9fca511c87c4eb58472092411f933f26463cf40f58f609d43009c0354e37a8623d1470b8075016a02dc02580a9196e020c35b87271c6e3a840ef85030dbe0eec2148eb51fde10f46198ebe9d43012c70b8e371d42337c6508eb58c0e17ea750c5fb23da181c75a843d1f9d38de0f581f709f60eec2fd91ed0c0e3a8421e8f4c9c2f385c0ef91169c2f38dc0fb8e16a9cf0e3c8404e8da93e4d74183948301f62a3c2a4832919220abc1a7834504a130b67468c2c905320f41418828a9ab141430554af924e0a14540549d8a5e14c433f53eda7da4d72a45d2fd1221521e3dc828110515206a568a72a81f262c1428902a7db49940ae8caca5ab0a5496a53b18a0a) (q (ReplayFast.packedGroup 6 0x100e18c8307010a13bc01183090fe2070ca9e82fe87d31a6c30641b58abe06d21b6c1e31a3d0da602d87ba867f0f6480c4313a2da10320dac1bb04b903ae2ee8302810b17dc042854b036a0edc0758da1268a0a3c124953f11a5021619f88f906da13142d58683067e100c25e84ef09ba06d42e18085076e0ee445588d924ee239c250863922461e7c7e283e906250cfe262836d067e129c1b4433f867e0db404284c5077222dc93b88ef093654b43b3879116b60c7c403440386da131426685ab118e100c47c44cd86da13bc26e81b50b8617dc266910e880753ac262888907f20fdc3f188fd0a3626521b6c1b511ae0ee404288a324ee233426288d1093a0da6a96876f0e324b1a19fc1b52a1d0c4e1dc9101224e10c489641258cda193a042c3130c360da426281b5010a206c40a952b0b560dac87f4085862606d4978808511a2239c2508124810b4bc418984c5036a17b4466849d010a0ba444841258626131404282e9112d021626283130d06186c0da83b707724f4c44d80850a562344466812506da22e494687090e2e1dc42b1887506ce329c191833f060e20d410b92e486db53ac1fc83f710ea1f2c46994f50abe467a042c3b707724f4c44d84c506261a0c30d84ef09ba06d404285c30b560db446e88d911ce1e04201870d225244643b883e91e5623041fb88f286db0c4c26283b707724f4c30d863d06da15ea31ec1b508f603aa2f6c313098a0dac30d857b833e2bb2189c369010a13140da83b70772235c411831327a6238c47c874d25e223ba247c19f0d1a0c942474313810a23e4189808506d2208c2bd84c5225606d446b84b70d1a18f4477849b2a5a1d8c36b8661118e53ac2f646618aba23f41b1854f10dd0c4e042836910464bc4189463d810a0da497888228627021447c808511de227c26281b511ae126ca96876f0e320c4c65345ed8c7a22222bdc3b90c2e18749ec88ee86d315ec04284c511f2064c34681b511ae17b41b4463d8ac6157c46383f711f917b625488f88af704e40da952b036a15ec3fb857b06de06d42628325261a23422bdc36f098a16ac341861b0c7a1e9c36887a50f220484988914b24f617d2042d529010914ae26281b5076e0ee42f644c99c624822042c54b098a06d41db83b9010a234c47988e90e9a126c46f93d311320c4c98683630aae219a042c08511ce132445e94eb07f221ec3e9850d8abe067414283ea86d335e41b4876489931574046828f0aae217a046c19f07d5021630e808509721afc26281b511a216bc36c40858d7e13140da808d09920fe4286855d11721d3424d87c50626489401f87670af60212286c6bf098a06d41db83b90a1a14ac2f6c5d10ba652b2295c61d09721b5c3b190bc8a1b13140da84850a3644ea264c61d097213140da87cb0e9a126c3c985d309921b5c3b1952c899315742af87c929d61f02046c1250c3a12e426281b5033a53d43b1808d0ba21d5c264408da9ea1d8c25c84c5036a0edc1dc808d11924f4c44885d309931b5c2ae855f0a5622e2046d4f50ec612e424d808d053213242e986d70aba157c45d94eb10ed1326a7a8763033a198436b89b90bda53da046d4f50ede1d8c0ce83b70772132433086d70b9e11dc07a86cf0116023428646618aba157c286c7c529d621c2264c5d3033a146c2d79136898b131433086bf11f614343b4877b036a160c14786ca898b23d40da88d5099223ac24d86610d7e1312264c4c925e2207a264c8f52a5224041dc92771166198435f84c88d971214075466191ea1984a948901036a2354253913c8cc323ac2a588f5036a235424d913c8bef06d424243ab9bda37d41e98e02836b06d41d587df10061c44a9488eb09de137427584e50d960dc437d885511ea1a5436688c5011a4d7c3308885195e17dc40f46cd836a23d434a880307561f7c0ca94eb110a132c330c1b507561f7c140866111e91b2e0da86cb11e90eae0da88f507561b2e8a59348875706d41d588fb11ea1b3444284ef09ba13ac27283710df648e442a43ab836a23d436688851006066438884ef0046137427584e50756215436582951086452c980835f0df608849068a0324a91bee0da836111650eae0da88f50d2a42f43b7871910060664147837107551b360da86cb05060ff447d46cb8d2a42f4330c76f0e32452c8d345f78246127c3a4431587fa019a0dac1b50a961c420dac3b7077206d49e983150d9a0edc1dc93d30d1a42f43b387910bee169c22780d70cc21fc404487fe8cc3067c1db83b927a61a3467e80f501f611dc88585cf163d17de2fa85f70ba6442a0dad13f09d613940da84dd09de1fe418a83b900ae50643b386c70906112c06b831f02310c560da8711076e0ee446c88dd27a6225c3fe83150a961afc4798f2b0cc2206c37d86cb0f2e47ba37dc7fd031a0edc1dc93d325d2225a330c8972a52239c25c88d909de008c1568e711156187414f86610e0647f219ec19f06360cf20dac711036a1ff48a584ef09ba13ac2728e810aae21a2362c1a124790b6e2af855d0fde53ac3fa41b5a8e654ec02b80eb063e0ee4224844b0b4e06d406b81190d8a1bec1b882da911b0c7c3638791022e0b5c2fa481189de008c15688111ce2223277ac3d31da91c4638889011dea03ac4038483063e0edc1dc93d3113e509447c512b876e0ee42e8912a9deb) (ReplayFast.packedGroup 6 0x6b40d786d88e1b1b4413881b1035a06bc8a882c30e133d5412a8f428e0709c40d681af1da63b1c12a8eba8df706c40d6832705fd1b668238fe704aa4032368c271036206b40d79001204209547ef43a7874e09c43a98c9310da209442788610d120d9c25b819f249a1c5c3878271036206b40d78fd71fe640840de825904ae0cdc425937b02d61b3e2e78782874f0e9c422852b113a06c40d783550256208413881bd04f606b41b98fd6874f0dd413886cf074e06f43a988248d9f06c40d7835502560d5c30b852b05d609c4449882d101e09ec0c884a5252d0e9e0d68f4303623f7c0d7835502560d5c30b82eb0ea60e9a366c49d10311b2e25584a511c90e9e1388c93104a2174404830f094a0b0c1d3452b836206b40d7835706aa19b4a0842718a5606b40d7925504e11afe18b8361106109c629582710d7e0ffa364c33905c20b8c8c446bf835a06bc3d84661aa0e0e2a328c5cf060918f63448fb68c730d9c42745f78bee20241b2884e8bef0d8c1bb88128ad321941b188ac84e302942ba82708a571fb443e85690a56500a2e1c1af0b8617542f6ce21047e3d522eac23b049238fa2e1c1af265514ae2958371108d16ae38b876b26bd14ae2ab852a8af743cc7d182c3210d158e0d881af070a4832295c8870ac620342bd887905d614aa2bdc123094a3c643f645638ac615a618c87ec8ac7221c2b1887306ce21f4a0187ec8ac706c40d783831f7d14ae1c7875289e706b47eb42eb826e0baa277c38902ad13ae1df92b886270c4c9b044e588b64b82032c19f0aba019226ec4790e4113362fe86030cfd13162c4858b2a110fee28184fb1ee50ee633a86670c150ede2ec8518874f1a249fe83a6875345448234369894612b42548b8a862b2f0c72d42eb836206bc317835c811b252c48f40858baa0a6414a892480cb1a4c8e1405da5aa2432011c0231bb20f5c86e402387aa0f4c6f140138026023402e8013004602341478e8106e2065c795946080bb3a043fe401b8d2234ca009c05d0ffa54c4009808500ca026400d4085aa62008c2bc808d0fae0ffc447805b032a4c4ca7586c910fe1aec14280b08037008c2bc83b721c236ea009c7fd2a62008c046801b0026015c03380b70d26215c93f881b06be0d840aa812b115501960118d5f0d26215c40d405d804615e402e83ff29d60da202ec023011a02149a4828306ea0dcc1b0805d0aae222441188b70132309202ec80b10de47a44284023811a13bc26e84eb09ca0edc03283a9099a065c01180571b36017442680fb0f464d2434a82d319f901761d4802300b6023474087d707fa1312011c4cd00ca0234011884d1d02225a011c3a9032e1334277806500460ab404683150d8e1c4c9be805d06e20ee202ec3a9032e0c5436186ff01f60fec02e808d24fe194494282ea87f7131426683a900ca0234277801b09ba13ac272801300ce0fec44b95310f460dc40cb927f062a194436186c70dfe1c4c17583a5037609d447044cd8a9e1316032889909de008c156808d11e64d246a1837506c2207447e8e71115d0fee1d4805700ca023434a93490dda34a406d84c506c220421dcc80b06c221bc738885087531ff403287f109de008c156808d2692350c1ba83610fca201c73887f286d34524042405d8036004c035806509e6017218ac08d2575017602e8065105e1f9c07d808d290620ea042c08d05b5017602e83fd0751019604283b707724f4c032832706d20c521d4c7ff00be20fa1b4c057011a0edc1b487e7106e20ec07e8d9b0d2a500c1698d3286d30edc02b8dbb03ea366a02ec36900ba1f9a18ac08500ca0c9c00d801300d614ac3f3808500ca065c1db83270026006c035953b1b3636ec303828907724f4c046831505b24d2408c86c30d8e1d2c38983a90ca213341fd88c10a5620dc07e93928a570edc042953b1b76181c144820305da1cea1fdd4eb07f620aa266c08500ca0c9c009801b00d60edc6dd83b927a6237c82f80fd272653ac461436980be0da218ac3b71b360b5414442db8d2a4642032c2db00ca20fc3ff808d0036004c1db806b00be0f6c6e8406585b602141db83b927a60ff418a80eb244253ac032405d80ba1ed218ac17f0ad20edc1dc93d300cb019404683b70a560c543f387bb1066133218ac08d076e0a4c3e787b5062a1f22295c065011a0edc5b4431580be0c52266c05b1ba50b6e1db83b927a60b6c3ff84cd0a5615ec2b188c28af723cc046809b1abe4a7c40e456385b61ffc1db83b927a6237c29588f30d2a065c2b6888303860832295c8df01fa015c479808d2905133616d87db05b61ffc1db83b927a6237c07e808d11e61a549454315877e374a16dc01b00260c5416d44c5811a520c9a4837522610b6e1db808d05b6100e85890b907ae374216dc3b7011a0b6c1edcdd307a6375a16dc08d076e07fe1ea83d9217d02360ff801b00260edc04683151b7502360ff83190ffe0b6c04687fc87470fd41ff43a187a6424a0ffc1ff06320e841d182990ffd0e8e18c87b48743153c0ff83190fd60a343da41ff880647fc1d183a1063213bc26e84eb09ca0edc1dc87e70fea1ff410081ff061e0f6c3f883bf0989100e20183190fd60a3c1fe87fe88070e8c1d0831909de137427584e5076e0ee420183090fde1fc414193d30ffe1fe41fd87f50ada1ff2262d3d30ff1)))) (q (q (ReplayFast.packedGroup 6 0x44c1af811f240d0a7e17587d1093e048c089835f0ac61f8434a930d26da0b44756421982c208644e78112843308642a6833884fb095c13e421982c2044c19a838a82c30584089835f04322ba43ea4219822609c414f87fd11ee22fc1c383891152218410c825b0dea4a3c383926311c90a7e14f87fd02260d7c13881b1035a22fc44a86891922304446d87170e7e419a14fc11306be09c43fe88bf0d12304438b870f0d7a46c4206865100ae20e40d6821082c300640d6801102c2259413e4161823e044c13881b1035a1f543de827b07060e243dc87c70fc2186c0b087c319221bec3e687dd0b5a0cf20b0c11306be09c4184829f02c2329a3fec11306be2ba219cc8f102260d7c19c8ae884fb09c4129827d290d1fe60bd817302a11fde282885a8feb04b4a7847f39a62182a3f8c05318511fbe14794608fdb01fc1468d268fd71d240a847e983421f9e3d181508fcb3e9c1628f788fc7028c01247df86324c3237cc4110df24c6a3edc34b071d1f6607d8d328faf19d4333860c8a1f143ca77401380264e2a3e9c01323b11f3e009919a8f97004c9d447c980264bca3e2c01314711f0600995228f77004c6a047b580265482313c0130c4d04c600981308f4f004ca7647a58026540a3d1c01325791e6e00994fa8f2f004ca7e4793802649f23c6c013201d1e0e0098b4c8f03004ca22477d80264b023b8c01327a1030600980c08ed3004c9b84765802634e23abc01326cd1d4e0098d2e8e9b004c982474b8026477a3a4c01325a51cae00992268e23004c905470d80261e32384c0132381056600981588c43004c3104703802645da36cc01322d11b5e009916a8b9b004c2e640258026009227ac01309e91b4668c8f628d9f07740d694c304051b3608985630712204a365c38301d103b6076838e8d9305ec60246bf836206b48d942df83360b7a0dbc42b036d05ae0b588288a7b0d7ca1b41e38dbe14f20efc1df03c51abe0cf94f68caf00e48a3465184fa47aa264c68f099111d6209847484f313c413c4641807254da20ac479082918e634a90bc8c3b15ac4fa45f78c4612622e2c4ff1309170e2818ca08b07067c48545698bae532a295c01304a609c4911441989e21062048c30d012113ce0c98b8c89930c9439541478632051a246c38116dd11d62718dca866f1a1c32042e38aba3cca13cc5e10f3509661889346824348d48dc4113891a11d412c8121066e1d4c089827910ca212c1718861249a1c3c382936b025a4c0c42e4113899206c40d681dd066e02a412c8121022600840d7801122b6055c18286650cda193c0778447201239ec86c93f11f4113263a984c904b209c40d68c9329422092264c47504b209c412981af28664aba19cc27105021f6413843378ea60964368827908ea09c40d881ad035e1ef4432808b0abe0a140cd869324a63fcc7eb8c9f0e1e0cdc19c86af0d921b5c07a8651109512362a5811288eb06c40d78113241a09e42ab884e84f3170c12cc75309e609e417181b1035e044c906884f024209649b5812d10ba18744308691096e055c8ad82710abe13c401083f910a64ddc0498583256a1e142e7873f248e216423b847508861092171c28304e109e61718271043213cc13c81af091a093471c448d835e3d3a171c27109e609e42af8259024206c40d78113241a06b49b584c9115204b41fc84b70d22229c450858301261e143be873f23624aac923825b114a09041228c911c3a38b4445848d05c64ad2279c753036206bc089920d0ad20ff412cc1130a960962170ce390482386a16fc281075909661b08259036206bc089920d04e21f1c45682810336157c922927506360c2431c4259836206bc089920d04e2094c04683610f8e22b40cd855f0d7e526a12bc019035a00444b2416b84f609c2090c75305be06c40d78113241a09c40d682e109e6213c40488610242064c29586d11fae0ce412c8257053e05ac425452b836206bc089920d0bed05ae25b81b1035a1a5492687170e1e05ac36786d689e706c40d78113241a17dc2e142e185be0b8411e823b0e110b8613881b1035e044c9068861192617dc27884df09da139c3f494ab10aa1beca27884a85bf1d4c0d881af022648342fb90011eaa008400882c101d21c0a08fc27504e1044e089811f0b8506f636586cd102d047e08f83790225047e08981b1035e047c1b18377116a3efc410411f822609c413a81af023e211416f81bd113a14ac95788b485bf044c138827509e5047e089827109e206c426f81af023e22d410c90011eaa0a7c161889d201a1bec2e2411f822609c413a81af1fe60b7c183811304e209d40d881af06aa04ac4108191074a1c5c17588ed097214ac44e811f104206441388021035a004440280e901f6036c0b582571d750b7e089827104ea06c40d782df043222d417583550a5604ac476811f113a208425c819106120b8438b83a485bf06c40d681af1fa2400480382df113a1bec47f8325100918e644586fb11610e9e1b083a685c309c40d881ad035e0c2483d8fe3200e0b8412b816a874f0c2432b4113836206bc3a9886d022618e41bd835502562022089c3a70ea621b4388811309e2137c2e2870d0db1044e18381ad064e212c3f480fb06ea4cec0cb86d10e121c4c16086c702260842388d3e9074d1c2613881ad035e1c247b346d984e2) (ReplayFast.packedGroup 6 0x4c8c42ed18f0429216e59f8b56909b032401246d1909a1b4242cc1a10256054242ac2cd05a23dd2429c9a31342269460089a8892f04c424b48518c4e124a427d0731ede0b0c813484d85b23182400c5331001212e01893dc908f41cc81b82cf1edd211675182cf1dc1210e7b58ff70486395a1dfc3bf20b520fe16c90ee90771674156483985aa0aec84c449189221b2241bcb0915ee2b4c6008ae2906b495c1c748339ede3b6c160902690631ebc92b93f2905f1d5c0128427026201f2416c2d305aa3b82415ceeb05b20b0484e4829858e0ad4810482785820b3483e4823826620860978024903f00a4562446d88da4b3a40ecc8506ad206ea0c91a929e520660d0869e8fcb27fc3f28ea8902f08ac099929d22e5200e40181f503ee381a40ac41f000a35a2409c051009a062206ac0d50b464f52408c34d0311203e8a194812861203601d84569017202c4068f2f086e3c5a406c42b085a3c7a405cf2d1e71201ea18939d064e1a9a402c07b0311200e7ba907903fa371a400c24f24a11ffe0c487a308ad1fc622293b0800b00143f8450f800a143a3f5c0050fd5131600284c4899b001426647fd800a54423f6c00529391f860028e8c8fbb00145bd47d5800a345a3e6c0051e951ee600288268563001415847b7800a33ba3c4c00518651d260028c4e8bbf00142ef4709800a2efa2cdc0050b351c1e00295088e0700147734549800a1522366c0051825185600286148d8300149ed459d800a167235dc00526511a7e002933881a70014069467f800a1d2233bc005255119a6002919684cf0014133462d800a47e22d9c0050f11164600287088983001431644bf800a1c0a22bc00522f511360029174883f001433f4189800a062210dc30718463204a2841f183220d94a8e921883df00143f883cc830f00140d686430c9214fc8fc84f4830714cc1279257046105f628286ba82eb13ec5eb410f846a13a415740e3803a08d2061c90701be4512003c00b2395001620f81830cee1ee42c880050f6e001433484c1090605d2002c0050d3e1132002c00501c60c2c3dc80e3000e030c0f780050b66043c21487e10f7a1c743728457059a315c65b8b9c81c7164466b800707b22e9c1e98186800b16440f887b908521f5400380e30186079400282c1197a035c27e84bf09824fcc67080bd0f9a19dc0c181bb06061664155834119160ed401a817d174e069466b948d196e1c743938cdb0dca1b8c0218d810372086c004400583e216440028be483e3164433b818301c6030c0dd83030faa1ee40f885b3088e1b32071c7d501c60b3407187d5000a0b3c60540e38b222f9400387d509fa1ee4214859119ae523439386c101c600120f8c2cd0fa9038e2c887b90852130425f813f005e038c0f880bd0e0e32f23eacc53000e05f45ce8cb707a6315a0f8c591056e0b146754187996e336a0bec1f10b6619a4260848303e216cc3ea81758b22061c0c1817502fa338c63182cf1ab91f562c887b9030619dc3dbc0c3088e06ec18187b68cd316443dc86690cee4ecc30641f18b221ee4334867703e21f543ee93bd0c191f760f887d513de05d40c18591030e13040be8483100233223eaccc31a1907c602b80d7000e100422680c303e21f5424487dc8fc30b3462947dd998634223eac591018606ec25f8213132d11362c887b90cd2130433b860d090611323e8c7290e82232a3e6c7cd0fa230641638c1c8fa30b341698cd08f9b312460782c918991ede2c88187030605d40be8ce318c61b368ae82b51991194601d80e88b23001c2c8865109821b3430384828d9b035c3dc844b13de1b322c8c6510f7216cc22385911a220f643db8bba8f8f127450646bb8a66193412785588d3f27bc35d4651800e19443dc87c70fa21a7c5e8800501ae0b1422789ef18891a7e34f87cd17dd1a7e00387b90852523439386e3081e1a7a3e8cc4317ba1f3616c80048f8f001c3288cbb18de348c3dc8429291a1c9c371840f18151f0e28d851f14251ef627d803707751ee64d593fb000e16443dbccb71a551c1e9f98ce08df72c0424e8af88deb129c24d8b108de3255c25389688967122425946cf81fa34ca366ccc90582318a35dc6bb1872303c1618c168d771bc466782c118dd194627c84fd18dd186618f896a8ac71a1c945440d86f60d9c4bd433d8a76151c27a43398a7e15443cb42eb817a10cc1e1429f836206bc71d8e4d0586386213ec2d91dc509de648832c84af386c72782c31cbd086681e8f650586407a057c219015e09c412b827b0f71086613e80af815e0fdc12b86cf02260d7c138883d0f72157ca74411f9b264c2c6d940af815e047c138811306be0a0c57441bd8abe0faa08fc7d5015e09c4142811e82c33b8476782c31d45047e2af811306be53a2057c11306be09c419c81610432047c0578277115220641758563031e239447b8619050206f494b427784ee044c1af82710502481c255849f053e153445a429f85d6158c476427782260d7c13888130d9a0bac41081bd081902be138811f0432058419c811306be0cf4057880904ee2ba2057c19d02260d7c1388651053e09dc03f80af0d761c54926465182260d7c138849f081b0a04903433d84e2022c089835f10c220643f686890a9623da14fc84f05d6217208fc21902c21edc3ea87c705d61f4424f829f0f7a)) (q (ReplayFast.packedGroup 6 0x15cc2b787c107711e9e34b825304e217fc3db87ce8903082c444441995aa505a203c45f0b490dfe2ff8605083d08f63e8871c80a712040298419041e07140e181c71102234411c825304e208f4299826106fe184411c80670fa600ec203944708b611e444f448184a609c411c8419047a232410781c70736014c975855110e1101e12c82491cd509667c68f9507a63e3a029c419041e070c0dd80530472256412c87a680a708e40ba825304e2106411e924f1162083c0e3809925d60dfc4408063038a070c1cd88c90c8e192c20f915f016e0624029848111860e2c232810508d6101ca78448180c602641cd822b116a120439648c98472094c1388419047a493c440806325d6083c0e281c3119205d2469cda104922ec220cc8810416234c20c888891af019c00787ea91a72204105823902ba09ac0ba88cd06820d2413780a1195a0e6c033803b11a6192c326841f065a47b45ea48d39102082c11c815d04de0284656806700761e9c1358533013a05c44ac81751bee094c13885590a0a0e547a9874d29c9220610881c5042a51ec1cd817511ae234c46d8175047222041c648dba46a367446a488191ae0e6c0ba8349114e220412488d99b3e3f1c1ec8fac91a7191c32588d291af098c2ba8c2b11ab366c11d833e91a7229c20f85db25c237aa0adcc2d02b60f645e548d18fa627b2466cd5904d5232e29984f4919322c404c839b072a0e340d0869f045622d43ea8c5c88330184031809904a609c41cd81750472082c19392ef1bee32b47f592550cea199c31a874b0c9a2e6420c838b0342054435d80ef29f21f5220cc06100c6094c138822b0682173420c8c2f08f91e0e3c180d30b49231e91a83fe918b3e441248e6c91870e6c13088b1011e0624460c01d021922fe7b0823f1c5d22f67238e2b047e3d7245dc43b1d0d22e61298271073614cc131887084b305d41af828d051e0962240c18909021f5408680d3089d22de2328482916b094c138839b046a1b5c45648b38d7605340a5885a91630d1c457c07b011d22b61a381889157191c325841e91530cb4453c6010c12107a452d4630ced228e35384829143367433b489f886a5392236c0fb10ad014e029846c913b01e4053489ba8d6120a44cc5cd0eae01f244bd0a921da17c4877489596420c444e0489389064c1c242488b82261e041ad433f9b5a222c19f8dae91170f4c1ea8db0910f1e5c3064677804619dc86a48819d3222047424885a376468a11ec5730479220e28a953290e322442ac47d3851e27223d3c28f13a117b60dd86df0b3a0be43f684f485d7005c3d3424b88f24b820a9c17902e2054a123c66d0cc6183211ec6750cce18d40ae852f230a1f3c3064175848e220c1258e2302ea0f646b64175848e08e411e824b1c46044c2f681750132220c1cd80b707a6529c7128a8f288e118c3e98188849708e4123823d0a6617b40ba8099110a220c125887105d522160898feb04de199c337815d0ae61f3c3274871848e092c7cc8175016e17b404c823d0736044c11c83d310e23e6c0c48a8f0fa701ec3c0808e8967012c6ce933c86fb0ddc1bc8a1482eb05d412582471c5e0df4443437f87361f4a1bec24702ea092c71785ed1c460f4ca538e250096511c713930908b6382471484330f7a38b41be837f09651f4e28287d310fe15620bac24705d6091c7d28f9907a63e6c02585ed02ea4bbc1e582471f3a3e9471084fb294e4c2422d8ea91f3e02f42198bd70e3a1f447d14175848e3e940ba8f9b07a63e620bac2471f4a015428b92e108a605d4175c8771f3105d61238f99048e08f42998113110a13d42c694a726124e347548f9f02ea483c1754885848e14147d38f99294e4c249c68ea91f3e3abc63f918c90b704340c4425984b2254233bd0e507b2376a2ead0af05b23bc2123c5d50a6617b44458239110a544c8be81790ad6162c33b8247049239fc1cd8113067a39cc73e8e7707b20f4c6b88e7510b6511c287845b069e39e40db8e60910b222c1fe888490cf151434c84c50c86219a445c5ed11160264089823911263fac13786670cde18d40ae874b0b6a193a449c247049239fc4458249048e39cc1fc8d9d23250a9e15384f491231e5c2c8488b8bda2214444d2ef07fd221612482471cfe09241238e730bda22140e381c30492091c1ec8d71278e1aa470782cd1ccd2216124824707a60f6473a8a8f1ae121fe324870690f71144a7245d5848e17522f6c87f10f6220c2f68889110a17b643d888b049608e411e93231c4630ec03c807b016e06241e985ed1c49223e23183ca911721ec11c823d26463e6461d807900f602dc0c483d31f3617b6a5384631e9908f62f6823d0496386243fc87b110621fc44288898496221e6b683d91c45221643d8d9907b23e6243fc87b047221fc43d82391c4208fc4378f5491073e941258e2e90ff08f4125886f1c3121f61fb83c890f721ec12382491cfe091c12482390baa4c8c739807b00f200545f383d307b239d46b8885b016e062423183f9079521ee1238249047217549918e731cfe0f648c78d7090f30bb49ce48779b320f647d2487187a63e6c43894a690eb4cfc99148739ce635c41ec8e7e90e3145ca17486fa31e4c8a436c2d11f4d21a631681da8f371a6c31285450f2e107c2b3879a90cf18b427a4861a7ce1844282879690bf) (q (ReplayFast.packedGroup 6 0x21be98a917c8ea310ec6f6460f845a0d0426ac5e10609130638388e2869301ec11a42f98d1a1a0c5c94095812a1d32147d26f004909d626a84ab093a295211fccad0cea199c3074103872e107c26088a8820318a41ae40538202040c029806c82eb22b43dc40538206014c1fe943282bb1e5c30541038206152c0ae81750202014c11c886f1179057608081750472014c437815d00964c24081823f0a8e0fdc8b293ef09c6116c97a8484847f04040ba823900a621bc0ae804b2612040c1fb8d9d27de083c23c845b0c0e22ec13a417587fa040e0298239257e040c080805302ea08e4030828f047e184410788bd05f2249211fc0530206524411f8199051e0404030805702ea08e410781bb05f21b7ca708f3d0d2a02dc05a81db06920574a0b87490c0622c420281830ece062426d86c701ea042c08a847d084e1d4217cc64b0c9a0be21a4c10300a605d4107815d02fa0be2147c053060e0a3c740942a868f1fb42ac42f9a45218342ee81da847f0a3ca15423b8a6e0d22081c05304724afc11f817511a6192c323810100c2083c0dd86df0205057645f834707a608ea081c23902ba107c0808053041e18b40ed82f90d4e47b408148d380a608e4a70810100c208fc10781db27d2234c0ba42498fda18c211fc175128a191c325823902ba0cb41cc841f0bce247c24181af117908ee11f823b0492390a4a2c23909da53840808175065a234e1ca877d02020fe48b281a10732234c05a84830216062222ec48308ba1212146c505098a172a13ac28d04ea2512492c5050809248628292dd0ab1247e2a8853f0bc121ae0978189019a0d7240ec707263113b627684df0ab104060298101047224bc10a8307103a21ac0ba48c1802a230246dc6a725c10d1e1a3823b049239021a4c349046123562cd91f0917f22fc11d82491c952076146943e82030ff4080418582e6061405c448d8fea18c21e8ca87140e12345404107800a0f3a080c1010732014ca14943302ea08e41088215064e0bd41e8838d07f220746ce834911a904060299429286605d411c8211042a06ec9ce86df11aa0404083939b0c4a0d0419686970c5a076c00a800715ae0dfc8b3410780a650a411c943304224e7446a8101020d0f460ba82390c8e192c1e8481d82ba1a7420f46e78cda0d1418246358c5a1c0a1e8c1bb0dbe0bd4193815d083d04069dd91bb1abe0684a5984e10e05014e029810111b60f44925806c87a3014c46d8a8f0202094c13881750472499492792550cce19bc31a815d0ae615bc02485b30e9620741e887cf07821b9c5ea48db923e0404029823924ca236c92a491f8202236c3d8490d8ad6094c138839b121714e434c85450c8e240e2f0841e903b0e34151881c92030e6c1359173009a23ca47fc04d03b10bae00a82ea91fb51247cb48f191e235d41ec8e8e91f7016c49448f980922122470c6970a910f462b988e0820f0e540ba41018202152c0ba823900a6499404c8107070e023c99f8d5e820f08e40ba838b04560d04080854b00a649942a8864d0c8e192c299825304e20e6c47c8797083e1834131857506520c1464881070db248ec1e8803b17a923e611c854b0aa205d432686470c96094c138839b02ba4fb420f862d0bc213d4479833b000e23de24186a88207120c469410182ea08e41c6834904560e54458853300a6040c2a383fd11f223dc299817504720e341a488b10456040247cc56b04a609c41cd869b0f2e107a47bc33300da3202080c17504720e54029810307fa15ac2a3825304e20e6ca52858b083e17843cb8239051a240c14381011241040e129827107365384932809903423fac05c88130312076408187ea91eb0c4454948f38c5a0762478ce831d120f5c6b9434793b63d5a11fce25047e3d62029c34700a605d411c854b0719235e21c880a9057202c21e9112868f014c1a387b1038e48dc0bc856b04a609c41cd882b0d32541c2ce872a9057014c1a387b1105608e491b804d013a05c40bc924b04a609c41cd817511ae0e52415c82b068e014c3d881c3038e48dc0bc856b04a609c41cd8215065a1a6c476835d0b3a0cf2476c66d29aa2312415c053068e1ec40e3923702f215ac12982710736085441588c506ba229c8a948c58a6222a631484f49057151c029434780a6152c1a342eb80160baa360c33b0bc613d2186c5d3061a0b92354ceeb105652f47e4434782ea08e41c6834704560e5447688a900a6094c138839b0d5245f40b880a111ad1aa60ba8239071a0d2411688ed1152014c0e381c3038a1aa4033803b0d82014c2b5825304e20e6c2a3833d118a16dc3cb83e8918b2b34241858b06751b062b5825304e20e6c360886122be2312477c4e90469117622e844e91db0ff402948eb890a3ea423e48e988524f5c3f0921c91cf0f641eb90f721fa10b487d48e586920e32454c0530a960e6c0ba8239071a08440e180530ad608541a488a9038e094c138832d0d360dfc30585d70679237623481888de31bc424d849d12b922ee8f9880b0492237445d8e8a91c7166c22748e184a609c40ae856f11bf1f3c3eb48dd886610f474a48d191a210e421d90ba91a342dc21e90d0919310dc77e48c38a1e0f3245ac8b51e3a36341ea8f22916b22d41ec83d31b1122d66c383d71e2517862f285e109e9227e3138881826212623e9c25304e2) (ReplayFast.packedGroup 6 0x2dee76f82d920f1286e1cc85dd0fd927463028a1a82c32dec0b045878b0e274201ac0390069336e7878fa505b243d25f9d42117e610e48a04cd78d2e221a327c6970c9d240e1cc8902994f329ca1d45538aa62dba629ce97027a3cc2518ca31052a536258fc22518a5268e4d18b1e98df00e46374c8d809612cc64683ca99a352a48bf49cf8066273a01ac031006a3842667c51f1499332611b8397083e0d4c5ce4cc38256277265ec04b1ad132ee33686630c1532de6d48c7e995f10ac8994ca7850629ec188898a993f12ac4be4367931e0d9c4cf4a87993e4d24550430f85062a1a0f3c30f03cd019628f80649943068433f4c9f952a0d9c5534c97954e0dec5054433a05e3b44219903482d7310c0b54c93a0e6413c21b906e95174a243768a8a96df1a5c5b74c8b91c622ac1704c8789b6156262bcc5720a51f0e3e18a610a422842642ccf929752a665088abf156e481454c470b94262ae4560870b15352aae5558abf156e525c4cd4c7f8e9609ba639ce55005e3b52637c0331c35318e85390ad07a6429259dca3106f62cec13d8abe9463536413d8a3098c3445421d91108a3b055c18a8a27145214745024c579fb207947b4426da70201249bf809904d91d169fc874498a7074427a4121a862145c0904c4f80a63dbc72c824d208131361fe806c884710a42114c49a08241cc16b8eda988b311416982bb1dd9311684482c11e1d30be76f8f73058240a25e3d00505823b323cec1a90f3a4e0a50dc5ff0fda1f020c3c551030d16060cc936e852f0a5c2c040139886004a0dfc243037d052602981488f930dc450d41fb86e207ea3e2d3730f91136626c87c4973f1a4c61748b183ba4f8a40bc053173d1d4e62187528e1b310c38641e183c22f1a17cc68b05f1027604e8816867b311419e465780a6195a20ac24f116104160828414988b0ff40574c439e9202ba316c1bb0c59194e0c6865298731a2c9ab4561832e1582619c29929d10226349808888ab066422a431d863a510a3eec3990fb930be28f94da985b0dac6724c29888231d2611cea31d86090c705401f80a6007a60ec29305b524d653682931269306635381d114910c8e16982d51e0108a61919484825f04bc1144c179d7a0b047f04c139daa3da41609022982341547b482d91da9303ea0d8a0c97df0dd45f74c0b85aa0afc7c248bd86320c5c4cc42fd917a06b417e434b8696094246bc42f11ae4422602c1d122f93006a648251069e1c225f7c37314bd2f9e2d194710f5d11d6241847509091e4e774879293cb0c6c18c89e4938f0c6418489c697cb0c445a04229822608a41ad49ff81a206220f3c9ff1325078636f81e103ce30fa187c321061e2712368c6d11da1270e18c89c285d32a449a482e897bb0c2418c898c951b34c49d8847d09c6459423b48f591ea267a174ca8d15762ae41748a9697af30545444bd18f0227721c0c689192e4712153cabb0702283a114c229054e0d62239c6d708e527c603185cd0dae034c23b49dd80f608da415d1131056441440549cd8896034c4f447e181a61f824e1c9dd13e2270c60089cc97871a1c5e14bcb8d0e185c5e1cc7324652efe1ba8a7897770c6c900472b8a8a1a6439586210675219e9f4820f03761b7c34c85450a72219c4434ba7935a0c9458a4b9d816e02d40c44b8d931229e453686ef14e51b06360841e96f7035c36841e9935a26cc97e897683bf077c7b28d9703d23d021b6cd9b116a0b4c33b41df86da077c0fa81f31b4d2dbe3cb815d0c86107a5b4c81303ad2d6e241848508864f4a5abc3450e112d368a7902d10aa3b4a102c12d040920661ca881907192cfe16c8ed093470c8418789a289d70b6c58a42498d1e1a2458e420582f61b24095824883fb03f408d84eb0d8507ee1ba8373145507e60fe81fb1f4a07e46f141fb83f608146cc41fda15a3e2c0fe8dce8cc319841ca4b219f2243340fe8dd486470c8c19089b0963f26241888a688c5b1b7c31641078a1e041a588c85907192c261e2885a95f312845854af78d1218ec94a933a95db3fd41ec8daa95ab044c0aa815700761e8a562c13109292a4e71682451ebd090612682411c912a26785908505823e8252cd35b141529560bb807d0db1108e211921c948b0d6c097883b06ad28e68058e7d04863e8a506c3990db200940c480d106090256366809493bf277c4f0849d13cd281e1568c8e940726641888a8c93ff0c44544485b8cd2216a4f7c4a9094e285210dc21b26b1276e00a932293a3177ca8b84f4939f00dc70445e38bc614620dbd02f206640e480f9035036e3d924e4ce5f1eea090c7ff49b99c66386a4d5cf6920aa0b0c81149a9872e0622246c7090b3a032424649a580a639547b482431fe9126e24d8a58932f3244241437986ee0de24cacae91575223e002888f0311261e199889a930b06241a9841e92f7358c6484811873220424b5c31b1339204608588110d4d25a68228db707b240fa1bcc36306f229124b2c40d130d255e7b98f6b07a63da2170c05312ae0b8412682451e9d0b8602982e092bb3d9c82382d91da5238e11c8c3b11c5255e029932a92a3014c8168e51049a3d924a5c5390a8a188448149459dbe3bd476b4925889e1212471c053190e4cc45ed48d380a63a4245fc7571abd22f62f08300917714c431848ad80f6501a454d1d10905)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15c3a28b330d2a1d2475f8303293e03d462e84191803036c5184749989a0004547806d15c2180c9ae85dd016e02d43a4839900ae512c2668c5713760d146004c57860231745188c61062e09640fb89b895c31cb479082cd17611d1600085b70b7e0e64626816b00a631fc3a581d122e61f0458f8537099a2f046428d18821f3134000806d05d204dc2ee80570c1a1f5c340810f1d7e0c0c656949f01ea2b84599410f80da3134000933f07322a3c087935d24c22f5427182f7173a515c4bd410f826e0ba43eb85dd00da02d405b8749267e184423c8fe50e8a45cc087926d18ae1ebc2274c578e8a02dc1808177250e539a087cc570fba043a62bc30102ee4a1c1ca9080906b0e3c10081f31a9e3e9209bc83505d211e4303806d00022a3c194839917aa04dc227497ba7820d34128497592f625d24f4c0c107e920d662682e9065217741cc8001151e31eca64821d00da05ac64d8c73267e02dc02b84510c0a20d46708c57046e38dc4f491a10a2217ec6b6483584a227a43fa883498e70e643e9924f03c231ca64dc00106520e64626816b05d201b400f935d249e32b40e88c7388a2315e67087c090230ab45ea42e998ae155c0008a8f066625ac62682e91666096426182d326910ba6626869d00022a3c0368333152e120c62b881104da08846398ebf05d20d7c0ab8d4e98e747ec68684d709c651a497a44c389863bfa408c0b7016a0e64353810b27a620442d18b9d28ae094262bc96b152e120ca648333189a01b405b80b500022a3c0298057003e4d749f6924f04b220448fd946d09c607dc15689b8902320442634bc1951e1cb254bc00106662a3c4b5872c951b014c7a28e171e8e170c88b413785de1ebc9f98137173926e677f8f95058241fa4bdc98f240a267a47cc5050fda190c2ac47e189ae172a0f0c1d1076d03662ab891f0c86007c20f4001a67e01b406c803b299201ac9fc80ef008e000447c844712f603ac3f081e117ba326a3f0d4c90ca202d405b803b00d6011c34f87e092f7036401d806b009600044b5903091f3036401d806b00964d123f0c6690c8b052c993400181b200eca6480ef0c8a111c183865100da02d405b806b008e1a7c214813900964fe4a6180a9189a015c19983290bba1374304941b18e62f044f5814b0ab619bc864875907f24a8447c823900022aac16d926706c22a5a000c9b918ae000463786b719a5191606c94c90ca201b405a80b7007601ac023869f01de0ccc19485dd2836293c3d784488a3b19142e544339daa10ac76c434b8732042ca3586a7173a26ec5f3834d101e4f4a06cc0d90a3a01b43f0834b0c0e180c2fe94c307f211f468484330c9a190c2ab853f19f21f3c4d187b719c510cea64936512f6530c28293b11a622a3421994df09c631744288d809a13141450d946b1b3a34246a0434b8fc20364a64834b26ca0ca44bd8d27a09e3b6c21c906e92f7079c69c426d84da49521a5c06d01b20fe41a547e18fc21fee19488448fc31fec06c851d00da0fe4422839908fa042c5ce87e129824f4c5f381608fc318241cc810b173a1774a6480b7016a229c24893d31b3a25ec64886250e11124624887e092f731344bd8f3c8ff7036428e806d07f21fea617c2ad02c125eea64816116ae30023fdc61106520d2e3fd83990216462c4bd823d97ce2e7206cc51d00da0d2c23c8d270c0e110430194c9085203649b283f9047a4fbc6178c1307a63b5c15b902481b316fc2de94c9085202dc6268a1b0ab20fe49f7823d20ba03644dd8e3724ee360618c897e81b3417442a8c2f1756304c0bb8c5d09f60eec1e9849512fe1c7472b8ed720ae416406c87d0847b3d947688e51205e40cc81c9035047a4f226bccedf20f20b148144d278696147423c844f10620582664cc11191b0f4c76b8d2720c10d2e03683f90ff64d14036851d08a2112c1fc85bd299202d46268f3d069632346bc434ba2ca138420885db0b7a4e24302834a8ff74fbc9a2434b816e02d40258d69096611a42878cc903120d2c8e7451d8a3a121428e8a1d0a0a17242cc88328a3b532428e87fb26ca0cbc4b58d389af34d9441947fb8a3a35e403683f909061fec6ce8986847b02f411e4d7980da0fe49a2806d016a0ccc6464d75a6ca16644d4c0d1019a26a41554a1d9db641cc16c8f6e8a3b147419788448a3b11440368399189a02dc05a83f9089e120c22f8413031205843d79457069a216418a825105c2289450e8977144e14741714d73987250626b6ca3116663186630949e9ac74d244cc4b3f8d2e1832422c845167d3576a07899a98c31a542844bf3a8422fcc6304d438b32172a6a0d38124c2138c0c38d309a733d9476882c1203d34be95087069a57007c927935c994318942e5411981b60462639c3991941215663980370066382a422c8551089349e16c8f6a9a470b5c7ba4d1f8f821f5a68cc3191311345e00f82eb26b934460d08e369a1b47ec13685b30442473a684cc1927a533f608c8199245d2cfe7b28b3f20792dee5bd8f7299f3181c3268f651da20b4c8164ca187823284182496b862e0c644b54ceb8d2e31340b5801f26ba0bac9278cad19d6476c29b8cbb065207443e74cef82d6007c9ae924f25d633942024ceb8a9223ca672c5690e962dba2c8c5911156044a650c03b1942122a671d32305c1338629b853506fd) (ReplayFast.packedGroup 6 0x2e3628285570d652e261e289cc96d301d47ad4a9d98163f3415d90a0900b20144d4c9a9057e4c924d4d09d05763f22402d0ef210a0b0c7d0479b8cda19d433c86c08e2326a41564537885a440a158c50f09e90a26144912521fa0f5c88a40e38a6e0d3c07182b08c2712b4507460d86f6481a2f9d321186e13d2201d02d1b9e02b473343db8d1a362c34685f285ff0bfc16882b91dc90bfe78882b721150016002818903de027c012422d80f220120bad4b302e90836064870883ff100c0ff83da80d7153c03541df88fa230c23b406b85fe084c029820d07fa02bc00f892f00d60e6c3d888cd02fe08b43cd80eb1346077c54e42ff841a2da417f869b0bba18342cc80eb02fe184c0b7817707320ff40578a1b0a0a1c4427a83b707ee223a5b4c213081a5162590cae9138d23d62ec88f48ac703ec2b14b1f86e22efa570c3c508f92aae4bb8311143118c61a7863095530b6c5394a9d94d224744c48a73294629e2545c2bf203d08362a7820c913739741ec8d6e841b083444d8471090651ac548489b8426077c54e854f07fa11c444d8a8a953b014ca2c4a97924e2444496920512452a369a4892691a3249ca45892c9193234477988c91e012a2e48e946c94ab05fc52a4a8782e21e940a849838632260a516c5190205280e2528b888f8f12ac3e349ffa8c637aa2e0c5b90b8213d24dfc2ff081925960728764881b0c5c5ee4365881a25941b289d4933f0abc1a946318a6e18c24ccc62d16d126366ce898c931f033415643a794d20e9c53547e1879e48fc6a34645a29e19143f09046931b51ac1e48c5f0a260c0a4c3c5e1020523d62ed83ce91af367c1eb8fb4905714fc27a47f580a6471a3a4c19724e911a623487fe88e31d2423882291baa2c8441544718e9225ac3fa446fa316458c23784710a2a50f23a4c7491baa20d68cc90cc8e93086c92191db0e8a0c644cc8835133e23843a4483580a64722415c91d14ee0ff49a990cc90230ae47b1480b813252ca3fac053206d1f96068835a8bab17547c547e1859e3d9a3e9c0cd055d1d1618b8d188c8b453c816460ba4ea0eb43478b9089370da4253849a8b6719a405344c38c0a1c1c261456789d2321a2a9d34f157115062b583fd015e14ec19e85e103a2146229ec55f0aba28b2261c63106fd10d617783430311108e21182d505764242211cfb3057e3dea1d0c5410aa50d4e29e87e4869731147d242e985d23a1c0a08e1085d3050c09e8f1a84db1924321890281bb28c406e8cd0844b0ff49ae801f195907f633c866b0c15079e26b922c82d7348c7514165a93e0a5413d89be819b03344ff4137867a037e2b3851880d749948be892e8003037c01d81e702ca01b405b80b501be00eca6493f900d61944023869f026e03ac0008447270a19145ce400181be00ec9fc806b008e03ac0368001151e31340fe82e8826f0004547816501be00ec035804709ba01b405a80b72992194434f8c4d1a2e4fe499f8429015205ac06b8057060e0ca41cc85dd173a303c0a58a4f12f6155c9778a8d15561a4c112899915760dd409b4225a69234a41b341fd8fa632b20b2c0df007605940f3d4c901dd059606f94c90ca201b405a80b7007601ac023869f27f225ac19980011782111c2218483130e50d497f86792102052c5ce41378d264d240cb927f15522a740b281fc821f20ac405843b11ad03862ee860a81bf043c0708485299211f40368001151e313409b86070696079c668937f1fba527c18c80df0985079e08780e1090a01b409b860708fa53241a58603267e530c0008a8f04da0d4c110822507423f74656857311be108c0f38a0311ea0c64616898e8847130c12c8a8701be0b4c6b143a18b66190c0dd91fb0a22078c698435384da0e6c301801f0e0e32b426691fb0a6e135c6508234847b0aa45ea4137821e038423e8353189a00040878cd100da2a3c5ea823d06524dfc8ce8fdd026e10d211ec399021608f49e94353821e038424294c900da0004547835306521f5c65691fb09c620421a9c39b021e038423e806d00022a3c08593d3173a2f9c5ea40e181c20d4c54b810f00da00045478c4d0652476c9218f21190a0e846568cd101be527a1d0d1fb0b66135c27192ac81c3313454b810f00022a3c1a98f21074233449ae80e101be28c4a4f8c850bf618140dd944b24c2078c27787e0874301b40878a9706a600045478c4d1e4205ac05a842301be1d141d08d310b7631fc3a58b1f22e50e862cc859725b60b041d0474580020e640298c4d19d62e342dfc295135d108e036810f152e0d4c0008a8f1e42108c5d882c10aaa0e842ab8d4287434d541d0908e884700041cc8053189a33ac5c6829515f90d4e1a98a97065218421a9cc4d000201b40878a97151e31ec30883b90d520bb42118cad19a10ba61948ebf0e5a04de18c949e821f0ba4087813700022a3c626805706a64dfc5998ebf0d2a2b84a4f847906322a2a1a9c745021e53249b282e90b7a16dc2df8c4d000201b409b816b016e02d41cd826d18fe1d2c8fd84e1131a11e4266885b06a618c43fa8835071e353c88e498d989a0004547813705d201b4087874502d616fc2db874b04da0e6c2de8cef049e49b40ab872d106b0c6441a897592ea26623a4c30913191d160878001151e2f548ce844e821f0ba4087806d189a000409b85dd016a)) (q (ReplayFast.packedGroup 6 0x614089821103961a742ef8482866337ac17cc2f9000900261e18331000a1b1404c8113060e48ec8dd81a5001219dc2aa83f91b3a32da1e1c0050d8a0c1c8dd81a500120d9633b82f9a36a08420d2d26d04424a72004ca4314820d9484f851b1ae5001617c8005001236ec0d283af8c0e37aa0d2cd9b05120b6407b400985f200142ab8009049e08e46b5943106be02346e0860704060c1c5468995034a016c6b141a5a192080c6e28dc71b2636946dc8dab1b7a16a40d28cc50372142c1d786d4800b0be40028dbb011a00146dd82f90aae084408e81bb0dbe0f0a1e3cdf11bf20f4c6f343c3865e0a2434e881c865f28cc2d682a6800b1554002432b83121f6c20f400586660be42a194650aae002405782111b3a4e749cf851705e60bd41f884f50d3a166c20f8a09118a12141c784c10d76052c0a6800485f3002412788c6857f11245008426854f2cc44a741ab980e19da0add23502b5028691f80a1014a0f2a02cc2210422353c4504023a8f20cca004c023015e0ffc0ab85550a86035c8ad80090f2e016407b8dbb1b820fbc30486071ad60caca18832904a2229c182834f041903de183808d12920c9c34a89070fb2250202cc009004645640ab80d70a8615542ab83ff027202bc11c8307073630946c092ef0aea48fc02a851712ca17cc26180f712d2016414840f787fe4bbc6c080d7060e03dc8db80850af6124402c845b194210ac86b40f781ae0c1c0ee832725fe15ec02c8873194221dc2818ce3086e2feca13405996aa275434a93690de10026011915b02ae0ffc0578307001236ec4b48dc107de1214241846101ca039c1e387650f4600940aa932d044e062c59140098012023401181570aae0ffc6c08d9f25de15d40e791b712ca171c2428804801309441ff802322b202bc0ab85570aaa0a9c08e83f501ae150c09c8239060e27741088173120e1a74519832d1292350443c851725c22074481868f0af64da411b87cb0c4e114c2cf8d331a521bc4038858d01ee03e402c842900120afc86b4009876a0f0c3a386b70012021c0d281ab1c390afe41c8f81057e3f0a153d2ef0aea07144b2848505f2377a011c02304a10a4665a907482b71c346ce84d72899008e2ab8da300460c1c6b68d6b011a25a416d8bee8047155c6d1815b0522080c011896907a23642011c307042e155c6d1815b0522080c01183ff015e0a9c1e88dbb1b820cbc24183c519220a8c3e543d1972e0c1c4688d5d07a24da4142878e85f3236416a82bb1bfe24245d2908f07b2426a011c70b05f225a401188731b222a646d38a9685f30be41538c3912450a46a188b950cee37ac1488c0682b7368c2aa8557042235b434e8d4102b535b633b8a351b75350629994651ad9056e34e81bb0dbe14cc11b8d411a9e003400a801d0cee35a4074881d02b5368e2ab82211a9e368c1cd80af1bbe19dc304860707fe4bbc2ba851725c2229c3e594f90b4201bc0ad4da7833a02b47f74c39a6be2a6428d8c389b4708841cd85550aae14cc0578d4f0d3a19dc1ff83f125de15d491f85170d821f2c2d08fd50659367e1ff8b9525dd365e1c7832d118a33e4151835c94032804228478784060bb43c3480390063f3c9ef8da2972b458c1ff8d8103a91e1e3c3816093df27bc52c452b8a5609a2501ca03172936365608ab90956284a381d1bb0e05001607380049b171c34a1845f58d1a17d23dfd19d02c1030e0378a35018645143df8a328d3f1a7c11b4d89885201bc96849dd82aa47944ee4d87a09a41542169050885f537c21794e2917f46ec45f91a29b0345c41ff4d6d8a6606bc28b939d118a240a6b5c211064e4e726a3cd4f141e285492b87c692cb039c4b245df8bbe1f2a6a0c2ed27492826970918b27390d861b08a08966f2cdc5c94d39a3ee4fd427187b48e1b48d46ce870d297209a2691c1db064e075a68ccc6b1a2d104e20987ca9a2f4b7426a832c9a1b06ec36f4d0984220c9c3814cf982ee0d0c18248bf81ca039c45f4cef97a603bc36c80c906091b2617782f106a21b240c44ceb872e353a4eac36106ea2752671c5c310ee190492e8cde99c3317c6be41d5a862074c0ea804d07e9334e8ae919d08950f1e2418443078e11da657c53d07d52e5e17c86870d222e5a4d4c9a9083d1f8e04f87e298171fb4a32841e96470d8416d8b2318162d4a092c6650249248e4918910986f0f142f14c0785120b546cd4bf78abe499a5e9c00d17a526a6316857691bb3c54708821f1d911b5e03e86d691ab2fdc2188c06892326a461b90ea88cf124433a846711a912463f6946511aa124446e4ca19f32420c16190de98e74bfc8b085a1266d0d460c483510fa50ba66b58c9b05d20f6479b813d1d3916162c2874898bf170c28084fd22292f0616d8bc0977f317c5df8c729937378486d83d921e1321e9a58abe98c344e463045378a6e44ba639cfab1f653186883842d2229317e7e68fc11f5d315e8a09111086244d2626cdfd1bd210b46f74537989a10dc29b4c4d995e443a5aac37506c22d5252cca59154130de877843721b12dde3328a9c86f7292c1bd8b76981f065c605c55f29352f9e09684949783526c5c944a194be12845294a9d8cda19d4360457b953a15ea5dfc43708563f0a496cda3057e3652491c92d06de248a522ca4505564a843fe4a4586b629140bc92a1131d) (q (ReplayFast.packedGroup 6 0x3dc03180b7016a08f4231811304a214cc5e8832f064e0d4c195c25102260caa197c063016e02d411e832d07322e74177835286570cac00e93c301990cae2e68227055108f607480c508ae4cd400e86790cd60cac9e140f7865e0014061846901ee0f441938157070608f21e8c0f7000a0cbc10580c3065a0f449a281570706121422787af132d0f46196839901ee0014234832f08c6082c0618557023a2f5417883d107061a7438443d1a31e4f0415184d881ef0014234832f08c60774061855704720c1c06b803b261203bc022842909860ffc07b8543194a41741fa83d10ab609444ee818b178215ec31b848d207d15ee82a906107a641e2261c469007603bc06b8057060e0cb426193450a57110c82444c3854e241c51986831a5225221e8d309078705340a58668865f118c00281dd0186155c02b8239060e4784197832707862f545bd8c11233a0f4c3d987ad1ed50f0e4a082a7120e03eca478948865f0014231820b09860f441278397000a030c2ab8057060e463c196832f0d3a0f0c33a866f242233e48f182ef0a564f942d982a087870e5c0c08996865f4d1463d832f27d60f0a1e8c4c3072e0014231820b0186155c8c7832d0af609441e884830a5a3244085897b0a564f94334889d291114ae057852a87a3120c05783d08af74d141978a3521dd14ae2b887ca89b302bc28c87ca898700142318557071e463c9e04463800a082c231824f092349544444463800a0944111820b25de310c26c855508c61e5c1ff839b00c632b403080b7016a173433787830e9512363d68f9b07a63e92240d0e321e20f4c86d446384a2088c1058c43091a12040318061016e118c2e6448d84164bbc65683fe88d3003ca33446798be170c7d984f91f61104e2f1841288c7007433a825104ca28341964453872e2314453421f806a087a187c03b18fa4e3c06485a483030bc41a2841e8187001465e80c30aae060400286070906118c282800104164c6448484f11a2d06060c08005018600042298ea10c12082c65680a903ba155c11c80b7016a3d341fc845b08c611e48b2937709c60c3c09c877d26d62e7412784b52772119c3d681f517990c3e037832b04a20c3c00e8227133d119e25a88d5284e2efa229c0c3000a0604241845b0002018c242804b016e02d41fc844f26ee114a22ac5d301f651ba1e1c96114660f0c48343b39ee21eb48284181800a030c05780010416155c2aa81810c0e120c2318d188303001402580c300ce00ec00780af0002082c18381810c120c9c1d9845b08f2043c1ff8ae125de1f2c8a281610b3a10061cb82a88767012c033803b001e0ef402b80a1270e138c1d98c2e8303001402580c300ce00ec44940c3818632f40024105844614aa061c401000a0004061806303ba012c2ab8239016a150c1fc916526ee4fbc0f38d4d020a10a42e690f903021fa4225838f1a9e104426184b50f5a312a0c0c7f10ca2447c5f381810985100600280010416030c65680050002018c0258557016e02d41fc916526ee4fbc2718401064e07f44c7845508a211a42244455800a1e243544401800a02d405b800100c6012c200845108a7114c19644018cf61002229c39902161ffa200c32d0d3a10048c544279f5a3a1467090128803034c23343c7920e25044a480fb0d2a305493f43b3920e25044a483b312c10f0e0cb8cc686570e3c1cb832a861f09449e189852781087e05d86db0dd62374160908d2006087c73140c3800a012c033800f018600041938307041600ec2ab8ea1231e15542a1830f26ca181405783bd00ae0ffc1f892ef07860f1c1c187f90986107c5f3862708020f144198907129211544b043c7864e02bc1c781a3072e107c3ed8b0911d90f0e057815727864f040d1841f0e0e495c4768b891a610c3e22883ff25de1aa48ce921d228a2872061c557000a0ffc1f885430aaa02bc025800100ce082c007803b04de1acc33d82f901861a746058b570d51030e2aa8acd0d660014000820b04de055c06142f98cca2a7496740c3818631220fac03307761c9c35b86e301064e8c3208b6880b31e240a740098132310c105806300c249541968223141900160048dbb05f2093c0ad81f51ad650c46e086010c1200140c287ed28ca302c2ab923b0fda016217cc00904f6155c00291bb1b7625a41fc829126d636740a182f90406351a17cc00905f236ea13dc89b1ca907d600480051b7646d40d2c2110665016619486e7060a12341c740098aae01641278009000a02a411c81a511e2366c19f8cc5061e4e8c6be86b103ea1bac1e3827b03510c3e6cd850318be13f4303910c834b46ec91d8185049e056c6b58b3328620fe40d281a10706054436681ef0796138c19489eb192106966b58307061d01662ab800900b2001418381a5166646ec9b583afa53e28c20d2c059000a46ec18386c5034a353c6ef86770c12181c05094f908b601bc24a8cdb1936043c66783c280b3155c12880591ad619dc1d78c0680b3001436283f900b10c3e5188d9d04064d2459d92fd061d0f0e9ff8a5880130ccc004824f07860cfc6cd88f1000a06142ab80a903ba08440d6832d22a6070c0e482f5039615542a183f90f9635f434e84bf08ea170c9a643c385f20cca198c15b2739002619985570012047419882f907850f462f1852d0f950f0e19680052476) (ReplayFast.packedGroup 6 0x3b524a5c05307fa524a496c1fb1bbd106e029841a9247007c6dd490fa9562c62457c8af05c1242628783ce8da7007c0b045538da6284a191c3230aa520960d68fdd104923fe1fe8d2a91f346fc51348f183f619da256c4ad0952129c515441b88362bf2477c5510c4112b658b84ad1449109e08984268c43044c310864e91db2ba457d4245848a19da19fcb130a362c52122c33f048a23c21a6c07b069a23bc3e948e9887e11da46ecedf07b235fa15dc92d05760b546e648d99fd219820a4c49f0291235e2bd840491ab366c19f824311e123460ff8d9b059e0a221a5cc451f7a0d2a467c66d0cc623e2076d27701d9232e5a58a37094a2d0a093c127119e232c7e348cf91ae0b0c6e483d7212518ae93b82350c56124a465c2c3213522861fe8ace8647148428f83228aa70b6c2a947c38ba6148464388a10f85231e51186cc914312942558aae913b29c4539849d14f100fe01f8adc9137159c69843fb87f63da427e90529133533c7b9489380a652d243bc57b05c121ce00f89f5257d21b60e192ee8f7f1efc22742a1900a4584150442388463282432c53f0d8120ee00f92bf0736107a200c401107520ae0298ac885631fb415845698ad22e642ec85511055213621b842b20d920fe0a580e8907b48dc47f826a8f6f24dc49c849d127d17962f287b6905702bc4154839a6922bea419c7ed135120860e5832c8fff12dc25d84bd16bd184e4f7861315751c8631b87208ff3153c00247f58f9e1e5c3db47e58c5a076a097c01d025e08da3edc355279e20823ecd069086241da3eacc6118ad1ece0298c228de30e64378479ba64e0b5a0f0c57303c11e4e6218c7e8dab198c36a478f86e22bba2b8c571186d14d634487f484cb14d41324783836221323b2c1af11951d1e05783fd10c91c3605783fd10791c2e03188988de31a644a5460f835e183a373c24f257d17b60d885ec8daf3064a3546d58cde2d5a250c37515ed126e467849b09411b4e559849f15711b3658b8b0b094a2892359d2570c464a4c047421f843e136c8fb45d38ba62974532849d14ad0b2e16590728d5f4adc58d467185ae4584840424184822a4c51c463782ee05fc36b462797424612302c5c30286050470645f384de23340bc91f48bbf0b6c58945d5a9c2159c009402581ce039401245d3940612ac24f8b8e85570ab43f282aa8b873bc4855813f1ccd16ce8ab90ba8b532954180459f944a289c35789128b1b007c46692be8af714cc860929889b30b6c4d644c3803e09ac95f448d92720a6458944638a664a64a59898f2181034615682ab01a2479a132c265296509061208a3888bb070ca3544138e9645ca0e7d31d039e19d43c9432385b62e4216bc2d708260c8c4368ea886470b2c1648eb685af17541918f9705ae3a9a21fc6650f35109e462835a88270b3416382cf1e210f1e6268dfa86871ca41ef42ff85fe4482197d02d151640f2195c0cd05510a861509543297e3ac2187c12900f90a86785883f1f410a7e31a821083ab458c8b881d485173ae416c8f3e847b243c4b88abe843f4fd40968d3883eb371c6e1842d1b7d049ea6b8e0081ef129c21f4009838a1d92002c00500120002061cfbb21b1002607b80050416077406185570472049c0fa821f049e49541fc8009004213c49db93191a62181c19386050bfe10a410294f10fe254943388b9d096a1eb45d8400983ea049c2ab80f7043e150c002824f0012181c3be81a100c2018c05a94f11132031433d87fe843f06841a1800483eb155c07b828b071e150c19a8127000a082c127925500c607740618239016e02d411e83f921f207d40d884f104e24c64698860708524d145d887ad182e087c12a8bc683eb0e3c1cb8505041607d42e686050bfe344c1db84be8517044c002812700c603dc061855704a214cc0048607064e18142ff80b7016a0fe411e832b151233ac6a78221044e1b4c6978d77139a34c2004c505000a082c1968d1926320e642f0816f00120fe434e8d2e83eb141470281e70b26365a093c0af01ee001410580c30aae015c183812708d207d4127828b0c0e0c9c9b293451b020f1a145c5051c0a34640f3859318ba365a0fac0050aae030c07b820b024e11a4128815703ea181c193934526ca2a246a78221146907d62ab80f701860cb42e3828b1719049e0578505261211a4023804518fa34642db89e907fd03de00280f70416030c11c832f08c6093c14f8327061e31741cc80b5016e02a423381dd173a1df40968127036213c4a1182a10cca1174474842703ea3682187c327073204e405481dd02962e740858467090612345d8429f865e118c1c1800501ee02dc0308063053e06c497f87e6853f030c5ea800501ee0cb41978463049e02d405b806100c6082c0ee80c30472052c14f86790cfa19cc36f84b5194a0edc03e830f004209c4077825508521eb461e430f8f961d34187429f8472001406180f7065e118c0a5832d027202d405b80610152119c10581dd0f121f542148479077254949a28bb1082609c4a1387ad053e095471a448da84e3682231c32f000a03dc1e8c0b70687018456a432f800a03dc05a80b700c6030c2ab823d065e0e3c1cb83d106862f521e8c557065e0e3c1cb824f000a03dc03180b7016a08f406183d117a90d0e177834317390f460d88adb019a2262197c557000a)))) (q (q (ReplayFast.packedGroup 6 0x141426d8551031e38f495f83b8831f18441ca81fb112e063c338406d80d201b21c9c273151e45c20c7c35f0726495c2e98435031e024448d8a6114ca196452e418f831e25b44b98d5712cd063e0c7807f161e2c5468e8b1c886b39bc74f82cf1c590ee61ca8644869b15742af8b26857f118c0b9c34d0af501a6282806919fe05cc03480c50a0a004c199832919760ee447081fd872a24b20b9c0690152031428284df09b602dc05a800103fa2034105817300a60afc196884f0fa60bbc3c08b9c857f0c9c388816082e705cc19387110d5105ce19682df071610d447b4069815203142828611091e02dc05a81fd101a21140298068818b05cc05485050a8e154406281fd0c221a741fc81a109be136c24780b502f600040a881550312018c10786bb071a1fac077870b24ae08ac224823b057e11ac41940c5860e05cc2a3855107f20684054850509be07f42cf80b502f600048ca818902a2055407a80c501ae0d7c1c687eb0e1608ac9a2805312c2252a2cfc1a1002622846e041fd8a0a0e640fe8c3b1162457c19689ee82f71df400041738c2a17442a8859f02f605cc1cb87548ba305e40b88045261205422cfc5470b3e136c282861507fe15440008469231e082c97793230ba20cb41568cbb0772323c1fa92a302ad17462cf86150002151c10584db09be0ffc97792bf231e11a42a883270d3a18f40b7868528460abc2e88cbd0096060498481568d0b19d48f683f48c7b1fac095838d115e0f040ab46158a8e154428284df09b618541ff863d22b2370443982a08c7b08441c692571b82174495f805502b60d0411586a9004a480c29b94e48c2b151c9328dc08b3f167c282861100d117468b892bf2689167e2a885470a0a014c308848f2306324c2cf84510076000438d820e8b3f256c5be8b790d0a18f438b876b26be2dd22c0c6c90e21123e10a847085bf055c477809192ee289404891cd145502465128091140a0b7c1fe848f12250b7e0488a05144a0664513869129321dbc38c83ac81230b7c5148319144a1a540cc863905b64d243b385811442024451a85e70f9218542cf921711f1160631c876726921a540cc80fd0ba2223216fc31905be1a5c2de94f91442160450c85dd2461160651286950c724d2436787670e020af497642df944a1604489848f140a0b7c18c859e891f0c8460e42df8b02289431c876f0e321a544898a351012123c514872b142e0c6416f472b8736219c29c854516de0c1c45393490c4a1f22247c581144a287c31c876f0e321d9c3c88695122628d44048325091e0b7c5108a17073614e42a2872b16ee071c51c4581943e28941fe8a270d22505c3b787190ece1b1c0cc83ad140a160418c94fe8b0328941fe8a3511f232b40e18a19155603ec2c043ad852a0c841d64a4381fa4c4a520c00108e128e630a95128b0b0c942c24a3592ee289400f831905b528763468687163902460488a18941b082c00f8cad00a6015c18383fd03d21d1c34a897b19f91a2e34586911c3d1a2e55b868b1571280e221938e8043004401080ee92c32584a024a01a4a205824dfc9bf12d5273e01a89ce93eb093c20249ef896a2f8462393f1191127a616b908126d6122a4eac01f10e127361ca8b4c935340bc3d68f6480d32eec034499fa16a1eb47c849959f261eb485b4985a05e3d9481c903d11cf10dc3d648d9a0aa1eb47ba4613a18a432a2fdc61314b101b6036847087833dbc82780390cf6370401d83c1000217ec32086e1268a1ad40258067015202dc05a9281089a39640d7925f0b99200621593c88f73107c17887fc882b00c40dc43ed8aea093c3dc841507da20041c388d905f3093c3dc864d05f2007c2ba880102c10be61278cb30f7206bc14788ab11ce14cc0d793232966005417c83f491cf02848b847b987ee1012381c54d0009178e22d85e286cb5434047429f878e239c3ea407da47602e404c87b8802726141fe800500260a7c327862500fa26543e4429f80260ff4002807d132a07ea03ec3650027004c1fe8005130a0fe419387030a7e191c2a8864b133e01f40d0814b053d01f64c283f907fa0014381853f0c8e15444cf832700fa08424cfcc4319ca08444538d9d12451c0e1fe8005130a0c9ca7087030729265e6ce8dea91b32fac46c470383421c0a2efc4d912c2177a4cac1a1237605524c7c665266521963468864812b48ec8dd81a1012a357a4c2c3f9042236744c2848522a6049a4c2c3f904223674009832d22a614ac09344eb8bbe146c27542f5883e0bd44344703a47a1c0a4bdc3fd11f2036c4a5497188020d4a477c8ef1c26314a477cf0b1cf604fc87548658d222c623a3c05328ea2c4a351c2830e8d0ed6089833917310db61da86a2851f192c323886480270a3c9bc8013042223bc9ce836c91df004c4b8832d0422071c1fc88851b3a19dc47781fa851f0d4c009c3fd12e208448dd94f107f2004c17a82ed072a22ac90f8660802708441fc8971237653c4009807d835a0ff41ca832d0c96191c19c883280270ff44b880992962310c10881c7038a357c8dd803d072a0cb41c585511172004c03e828e92e30ff4002496585da1c42381c703042125863498560869b0bbc1a6818891ef324447b44a59616129458b47b58bee53843da494f88a2113c22d883091f3014c47c46318b3a18c420f48dd91ba) (ReplayFast.packedGroup 6 0x5d40c586470c960e1c1958329081a023c231800d002a280c4798225036d062e0848557034214cc9a041758132155c61d81a10a6606bc91e934102f6018c030818929e222cc3e6846508f222ac196826305410426299810902ea093c45680991abe02641cd94f10d7606840d78fb90cfd05d608481a10a664d0404c839b034206bc6af8223000217342269342821314cc661936b049e0424a598d5e821304242148057034204e407980a90a66093c4fa88ad24a23fa40ba84f729e201c407a80d7031e252c3a38695083104260f1853308fa04240c541e38a66003401d93231a2208da084c1a1002a025c084869e82eb14cc1278cb302e9062e0d787a3034214cc0c5824f196652cc3e694f08317068429989dc81e714cc0d7850502fa03cc00082e903c616543b281c717a24dac079817d0002018c030818b0a0a1014174820b03c616543b281c7075e145c30b823903ba015c239847d08521104250839f12fe0e72250c1af15890e7682e8995073a1202239c5050b2a1d946a6859508f24c621cfc5a708fa10a42508319135209646318b37073e51521d7c59523b64c62174c5050316101442780f283c703cc0008533035e14140f18765038e2f4428881cb02fa06ec36f818b2632133405a80b70e224dac4068bd683c705f4079800103761b7c282818b080a018c0d785970b26078c110822304c61c1c34e860308e602841e88d4f0185078e2c9859909c605f4079800103761b7c282818b0a6610140308063035e04bc5e881db0eae0d64a11816f07f212fc9b5869d0c06115c6a78a88831705f42828533035e19240c584f50b320ba40dd81e304c6155c46b42e981e614140d785330316170427a85990f9e0004030817d109e30ec2bd887f01324cf400f84852689062e2ab850509c61924321862d057e03cc0be8533187652cc15080b70ea903ce17480f302fa1414202818b02fa1414196833329624a0c46b42e987f205f428280f3080a19240c58643187614cc0d782e910fe107c36087650a2626f2174c01f243e5164109896a81e7155c07987f9018a08540be91bb26d617ec03782e919360dd450a40f38ff208540be91bb030a141429981af117e155c1fc80f30f8216dc3c683af081a26346cd82c70ced0ebe23583af16651e3611080991a9e1e4c28b867681e71a74062868b085208e42d3881d263225ac63592a12356267c8c080f2857f02643c9418b8b7a06bc28286970a66190c3fa87cf0c5a219c3cb85b51876235c11992992966107c28786b3167a00745e991e9003e1e349b293d31fca0afc19386070316080c18a8ba9195e283a433c5050a66213c46b8233003a4cfc9b283270541213e00282a0909b21a415045778a5e15da425c0990ea5210e6ce820e900f2fac3c145d380a624d2207c40f0002174a207cee11e3e3adc281803900a607740dc86e10d6a103c0548e151d6e3b84029884b1e51103e78f8eb70072140c770805303ba06e436d8729081e38543d68f391e5201d409384a307be0f9c1ff45d39b1e174c79d440f881e210c792440f9e3e385479a88071d6e3cec7708053081e1eb436e86a528c610a44038f3b1d6e13f42bc8ec10a164e5c29148079e76201c75b4843a8fe3c7a403c1f71dc11f0e0ee80008ba70f6478f4461856a1b22189cad3062624fa21ac9a511320f4c42143db82ae10d2185c17902e20542173c6a70bda51aa079c4830d4e03140798a91132a1f0c4dc40f383ba083c0dd80f3132a0ecca208fcb0a360b9c1858b4f16920cdc51d40f38ba625fc13a851b01e6232c79981990cba0f6a19dc50500aa145c1e78461079a4e7c0d686030fda13d42ca8599067615d4403483f888e1e2a13ac27529a5129651184a48b6720fc2d990d0907f20fc8638431216d20fe8ab842d216520ce3c78676905f4afc6dd482da042411c15c902c865f45541974809973a343415046f58dea2be458b40ff806603fa3f5c349029d1f668118ed5058a4152080d203167a04021aac12b18e60d52063c0c7107d1676009821488a32534228458181a620ba212c59d0b0104c609884248eab0afc20246cb81921b2c97f422d918208b2103c05f032e1a4c28f8207075907067ad90110382405c1e9901c838307048da8fd2838340748088e451ff2195c370872500a600e427e81e501520eeca138429027201bc7658439203503e607c81c08e571414a6e918506fe248238dc03b22dd1b26851909107b21b246e647018bba2cfa364c7011f121b248514701a14640ac7c480a903ee13f40298e65082a1b8435a884b212d1b3e10580008d9340ac0fb8053212213f41e9909525463bbc7329097024e04fc85046a9844a24ba34cc6c112111a1634c926482d72574416816a8cb3499400083f9044a367447f935d0132357c31ed22b11e118568b188d08ba3107c26692cb02b1167ea359431098d157618d83191381137e95f816088d70004a2c4463915a05421dccd87109a1f62150c20f0001063e4d5825718de341466f4127806231e420a40c583ba000410d406d877201a403680c50a8e141426d818f000e4c246e0926529620cb48b081270142176c5cc83950541063e03480c50a8e14140c78551072a07ec6c4887a886b0b8418a80908773151c03492bf018a15441ca81fb2081063e2a88505018a0e540fd895c80db01b406280690a8e)) (q (ReplayFast.packedGroup 6 0xe6419686df056a142c25a86570dba1a9436d86e500ae010c0df81eb09f619cc3358679073617a429185790afa001441d894b0e8e51f437680f8808706fc15a86df03d606ec107818519122f846238a8f04aa010a0dfc3070425010e0df804319b1084e36f81bb0542061636f81bb0736084c035818501190ad61d78c1f19960ed4634867b107e0ad467343b598d235941d78c1f0586332a1d7cc69186a0ebc6b28c550582332a1d7cc6905b230d21d6c59719810e7e1dc88ec824311bc090439d87fa266a1bec0531b6d0d46029904486930f9c6ce40d987320362191c03d0dcd0ba60cb83ac85bf0e5c43542ada7d2209213bc5570d6505ce339817281c7198c071426d864e0002131c6730da900f61fe803c83c7076427181ad09ae104c0e941dfa7ae077a0edcd09042906ae8d3860a831f0e6c67241839dd216a2010c02119dd05d62a3854081b3192406c41738b420d42071c66f01c5046e0ee88bc81e7141413640cf8c4a0e1c3ac407d87fa00f412840698efa46ea01ec0cf007a01a4202817300fa03cc08d81750306007c42341838c96191c29988ad187606bc147890311822e720bac0010c224c8c0478e3d0682457c397417380fa03cc067811b007a14cc4058c3b016e4d04406884500a60b7a08dc03d00d21014067807d01e6046c1da80010416189c6568172823730ec29981af0c8e192c0ae800100c20fe4461832d1206007c9a24069807a01f403440cf80fa00f4299880b019e30ec07981af017205bc0d088190aa2191c325811b0466060c0068015003a0fe422888c30b0e108429b841b1b81046e0678533007a202c05c816f103215440d0838b02ea046c131860e82eb01f401e80f31876063a067c0cf0a6600f44058175187601f4079818f8356063c23841ab80260ca2067c03d0a664a64405817500fa03cc06786250c9e0cb42474175819e154401e807d01e614cc05c81a10c4e046c1198beb189e0b7a08dc07d04de07440e188b9066611c2067c03d00fa01a4202403d80fa03cc299824f0aaa033c8dd923b07f21fe49b5803d131a31ec17e8831089201bc16b403d849e033c3fc91bb26d601f4079811b007a01bc224919d2101046e8dd89e8819f093c079800100c6018400280b7016a213c56a81bb0dbe115c16b407d80fa155c03e81db019e046c04c839b01e614cc0d7801f04de15441fc81091b3a22ac0d5407d81e6046c1cd80cf03b605d4002807c82eb167432c407d83b6046c91e8221049e033c029807d01e6353c0ba8761038603144ba831904ed076e067811b013200040ed81e31c7a0ab40bac24f02e90ab608d800103b6026406781e31c7a01f40798567245619c20f1c0050d9e3faa0edc0cf0236076c131884f003d076e29981af03b6154408441db8002046c04c826f0d9e070c05b80cf00a60e6c03e80f3167e22ac0ba8091282a20340c54175823603cc110879a819f076c06786cf023602dc04c839b00fa03cc4068844819f076c0008061019e046c04c807d01e632b499e867502ea078a12dc3232075076e0ed822b87f236746dd41db823632b4067807d01e6076c0f1c55707162e820edc11b195a19bc33a80cf01e6154415f8ba1068236ec2d2845b0141063e1cd80f30b39033e067824f000a03cc32240cf8236033c1fc8291013212cc82e40cfa9c2046c04c839b00fa03cc1fc80cf014212cc6ce83cd08b616741018cad109249dc4c0889d0ab609d41be87ee819f046c04c839b01e606bc0c7822b1b76000405b87810b9a05d40c480cf089a113c9eb418f831e0c1c299807d01e60d24047800d072227a20c7c533023603cc0c792570692126424a866f28d2233412386cf1b75063e08d807d04ea36ec8188001041632b42ad8981293505d605b8099073606bc11587810b9a27c45ce80cf089a2e1208dc07d0a66085c0ba818f187653841199299002a01ec92b83f9079a076c18381e300ae50745ce80f5055a417413a897f28fa1b3408d8a4714be14f451788170de6096a08dc18d02361b1c3898748855b014c04884a51419078e61d80f30b3a4d746dd41db8a66063c119801502ea53841fc83cd2532495c03d801d0ace01f40798beb0c7a202415081db02164bdc23e418f82ea063c000923b049e001403e80f3018a0ab41ce80eb05d2078a1cec0f300fa05d41278005031e1034062823904ee0ba61ba837314290ab64b58239018a09dc2358373146109de85590a5215e239c7c541e3a86219da0c7c005049e01f40798533031e08dc5f582d6831f0014127807d01e60e5c10a80b5016e203416b41758aae14cc61d8233253200543128175031e120c0f182770c964944353884c84ef078c0ba85510a6608cc99f9299003a00540d7857b0542088e8a684f503960ab20f1c18f02ea120c2998233267e082c0f18173865a02dc0b941e3a4a209da0c7c5510a6608cc94c80f30c4a193c00e807d02ea19449288c3b035e335c36988a6831718142e18e6f027a3bf20bac0f30a6608cc03e8beb02ea062c61d859c83174d74422417581e64a643128c3b0a66004c9ae83331402193a0b9c533253215eca59839902e61f741504109887e1e5c241407d8212155c03e91e9253101f60ba80990212155c61d81a101e614cc0c58647115a0e1c0c4810b0906238403e8001064e1f5a0bac1090132155c61d81a10a66) (q (ReplayFast.packedGroup 6 0xba634a866905d106ce4f18321149902760d983fd16e627841bd829524a61c543bd8321052a081c5cf81bb25de2d72034c05914fa2a8404c80011abe01a4a29899280d30dcc505405f80b2027402f832b154e01a41bb8363141647a454a406987fa2a8c4c98aa1032e01a4953432b9542264c0cb86690a69017e1fe805900d2017c4f18b7306420b6a02fc1b3062e017a0d9c19f032e278202fc3fd00b201a493a87150ef6017c1fc832a80bf0ff402c806924ea1c4c374809d00be147c0d9432b973e275a17fc0012825027602c8a6d07fa2bf434989a705d21c5c3b5863915f501a60298afd052a29b202cc65900d2016404e8255803e08fe01e924e813b027410a82110f1646d4a09409d813a02643678061267a1e2c9a2409d813a026481883f909650276183809d0386095202cc0690cb209c402c409d86320c244e24059813a016404c823f00261b3c264423f87fa08fc41c934900a6292c4f08b73206e1a4c242847d298e11b45a0423f85fe11740e189e508fa08fa17fc66b15d2014c56c8311134d016604c8d5f00b2068404c877d02920bfc2e683b918b90bfe04c8237807a0c3a02cc237034202641048059195a09a42b787ea80b3068404c8209046e02740e1832b00b2004c17f405983421df402c4237834202641048858813b2b9407c835f013a08dc1b88375160108de0d080991ce2357c06685cc81f30dcc1b8809080d303e4034410591be1282034c659013209c403486590ae607140e38105013209c42ce80630d9e08dc03e8673071d08de11b8b3f27ae1842339d26b0442208c3eb91d70f95167608286590b3a08dc8dd807d071e08848eb8d308ae7196404c84c9807a09a2082c659013209c40828069834201a410494f0820b196408281c3065a27949fb81c3065a01bc4f280990ea6121477d8f91104e0b642cc90ce820b09c432c8cad0cea04142b992ef13ca1214a3d806322ca35dc9a489e114962dd42648b6a84ab0264656825504d119c664f89e68cd72f944f046698e2e1dac31c465987fa26dc18c865916520b6c2ab841a8cb326dc596933b0caf1c5c3b5863916510826224803b017106ce0d982088c7b0f6c31ac01f22e64afa192c90308010b060e3832484fb23f413e840f05821b2213ec2c304f906460c880908c630b6c55c403980725172116c0390459160601c85808b3b00e42ce43c380720f0a2e8c0390ba1183e01c86988c1700e4395428f80720a3a302c03913a9004e01c80128b8700e43dc44258072109217ac03905e9025601c80948b5300e4318432b80720caa0c0c03903010ac601c82b08b4300e44854059807201622cdc0391489164601c8c0a83b700e40ed43a180720e82106c0390419077e01c81de81c700e40714587807226622bec0390fa5033601c80cc868f00e41a345418072233a29ec0390b2114de01c88aa8a2700e44e8450f80722e72146c039051913de01c86c089b300e45b744cd8072216a083c039020d131601c888e898300e426044bf8072207225ac039118512b601c863486ff00e41bf44a58072229a250c0391121126e01c8870891f00e4409447380722052237c039101907be01c81ee88d700e428744638072131222bc0390999114601c87fc889b00e43f6444980721f32210c0390f11107e01c8708883300e42cd441380721c1a1dcc0390d75034e01c80d2876b00e433f43af807219a21cdc03908ad062601c841e829300e40c441238246052213cc27909e90e6624d8ccd06d22dc42558b6c827710e409d4397859e103a1c9c0011b750d0e0bf8b2e865f06549484325aa161e4a0c3c039030d0b261498295127e0ff458d42b5832e272a159c74b249d0a5e9528522831b06349734009801a00740044105801a041213ac325274d09561fe8575243e083a11bc5bb0b6a212a082c01d0209002600487c4842703f434a885683d714140d6859918d613d432186490c5906a60ee8001040504be08984f5046e18a4097413b886e103a055c0ab0a9e02ac2a58ed3003e3c0c786805307ee3c3c70781571e0e13ec1e988c7095a337c782848724ae1c746ce87291ab24e0c76340ab83523c0c7868ed300a60ffc70781571e0e0f9c03a81eb012204ec10983df093e128c49c8b1301560a5c76980530f5a3aa2109cf0700ea3b4c02987370d6e1b8c40f8d85072607743208ea883d73c1c78183e71e1a3b4c0028ef11d5201d4029850303e6079609386410f5a1b6c2518342835300e47818f0d1da6014c054803d1d8e383c0ab8f0700664e8c35886b70dd61ca439381a92706171412a84871e12103c75d8597030e0a0c13a41bf858e0acc1648ea4830b07ec07cc35f00f902ee1b983751479010e508807f14e900fe197882c80731b7c01c81bb054203e201cc1bf060e010c36f82b5096a0e6461f803903ca2f6c47180bb030a1b842bc8725065a19ec3038cb90b8a00fc26c82d905aa03ec4b041bf847200142bc818580861b7c15a850b096a13ec1cc8c3f03ca190436e86a5272a148a07cc043056a12d41ec8ba28087084c02186df03760e5c33e87f91ab1010e36f81bb0736010c07c82110ff21aa207cc6df00a603e461e8255030a1dd437581a918b1061636f80f9187a095402b8043037e0ad40f580530a1612d427d839907360cb42f485230af215f400289a115861bb43a340f98086) (ReplayFast.packedGroup 6 0x55c27791bb025200040bd8771027619340b0413b84e2014c3514115a8a6214a052c053139102760298a73052a2c4a03fc327080101de029881e806f24fc02d89b28067236c1984003896e12e4019811514a600dc25e8b6100060fe44b1807f16160fdc5c3809d0402306c2ab824f06d232c464a8d3f050a1e72001c13b006612e425b811514a600dc25e8b6107f2258c03f815f02d2197c32a83f7170e3c9c3d6809d181a12e425b81150066294c01b813d027e000c32d865500ee029467d877f0c9a1de431f8b8a814b12e425b8033097a2d8432f865507ee15fc5c34077827600dc27d81c11a7d00ce01983fd022a00dc25e84b707ee291c4aa807f0a9e2bc2019c115000600cc11c80a524ae0fe405785050a821ed424981790b2e03041fa80cb06f20e4403b40cb8a0a192429f846b09e9029625e84b70066045452389d9040208e400185a70cb6058c32a80770a8219342498b670ca6032a019c0a5097a12dc08a83f9148e08044ec8af10152027401b813b0066000c2d3865b02c6195401e855700d22d9c04186530d62032c39493cb028101de04e803719e602ac60d807719f5080604e8037027a050c61840a5822a197c25b80a5162624e492b8a3f1865029608a80030b4e196c32a84b724ae14142ab83ff213e08040528b9316a618ec3cf87a90e0a1c6494d82071955029605780030cbe12ec25b926918660a544a4895f124e45c405283c50ea6165c4284207842e48d44a442018cbe12dc48b8c3314b5045604e8037027600cc00184b7027208041fc83f7015e14140ab82f9040e04b43da8239246a04544a48ca8840f02740ab835f04020fdc1fc865f097212dc5c38c3312c5080625c84b7097a2d8409687ff00064a3c24a84112761059e9848214813b027400187f10401027600182010b2e059c8fb809d097a12dc94786230bee05dc28281f30c92155c29f8277022610fc27a84f70562545c060871b048a2bc2100c09d02ce000c9f084930b2a34c20b3c09d0006197c25d84b7088a111c92b93e1092612545f3866d02ee4c6c3ff8a5117062d441fc83f706de257c6198b7e813b12e425b89f3097a2d8406b815f02ce05a41fc83f712c62e1c14c809c83e711142cb87f6828312e425b8d3f184e2ecc69b413b9a36328c01b4115a796461c641403797da2ff408a8003006e2f246018bff08562fe42cb8cc107a62fc208ac115006e2f2400193af08b62fc41e98c02822b12f425c84bb17f20b1438e87290e82102426983dd17e900de00184bd097204542148bed006e2fd45fe844117f2102c3a186ab0e621c8c1ee84cf07750456601811517e20f4c5f6411597fa2ffc25d84b717da10e43de871d0e82102c5fc845b16d5032e25e84b70ffe10445ae407780ea12f425c875b0281000e0018115027607cc1748bed00ee308468a93cb0e661aac0658d0b085a163a065c4430196046c6808d1b07ae081a08dc4431982116c10084e309d2136c27883c907de128423d400385d207cc08a84ff000607042148431086e046c6a580cb065634b4660845b09c613c41e7821f0f550cae1ea8c7d1779000e17481f300ee04ec08a8bc9000610dc5ff400397fe12f425c84bb096e0b1438e87230d421ca43a0875f07be0f742c784af000613445fc8633076208045f842e983e6045468784ff2a3207045fe42c5a7922f3a0f9c077027604545fa8d07184e34fc25c84b70b8a10dc38e87230e821d7c2c784b11a6e04e40f98d2507aa2ed438d82e883e707cc21b85c50e3a1d042c78d370c6634ec100ccc108b6138c43e856680ef04ec08a84b9096e01dc1008d07087a0caa100c115027601dc1b184f904020dc41b184f900ee08041974141897212dc9644077897a12e425b8bed17ea10f48c68bff0e3a1c8c394875f00ee0f7c1ee84b117b201c42928141046a2fa41a082c517bd0d8e601837b097212dc1b18d070657463469f832b0e450dee21e8371887634521b1c32f09fe0702197c4b9096e4f2ca8a8d14865704fc1f24201887a07020f9c4b9096e171421b875c83834f2c3568cde827708043fc813b022a070466a82391a0e4f2c1958736838308043fc81c1027608e40f9811485d313fc01983bb0e3a1ca49e58d3a83e713fc01983bb0e3a1ca49e58cdd006613fc1dd871d0e4e1ca437193cb03e6316a100c23903822fb43fc8be3180604ec10087ad179d070608a813b03822fb42148d15087610b461082e91a150cae3718c5103e714040f9841485d3032c11c8d0700ea4f2c39b86b7103e081e63e8bac838308e421b84310236354c5ff8d4b006634fc0e08c95049e319416a8cfa838312f403993a10e6e1adc641881f02721c6c5de41b3828603fa09dc11518821fe41678c9c823710dc21e8c30822b045408d8bc4822b348408a8c6d1a8a358460493cb0e521c742fc880102763544a8d8d5a822b34d408a8d20823734841ec8d66822b0f4c6b3409d80b60cbc35c8114810b10345d5896a80d301cc03a81c080bf3344042825300bd01962a2853909b101661fe805900d2017c4db8b2b19a20c8432b874880bf027402f809900b200046af806907fa46ec1fc871f062e080c0dd811b0366278c4eb829500c906ce0dd811b03662ee4a01411b96e6278408d81b3852a081a04ec09900b200046af806907fa02740d9829505d2279c4be86710c19))))) (q (q (q (ReplayFast.packedGroup 6 0x25ac23f931f018a25443538e71074d02960c3820e80e700ac3269159014a034433a9173012e00ac326815722b2034405280cf0aae01ca03cc20f042a01243f240738b2619d428286430c9201cc03c85c9275a083c2a487e480f30774214854b0b7a18d403c4073815e17fc03940d18056193405292b30c8619242ab8189003e03442da85b92a3e01c6242807081a3155c01586430c92062400f844d0c9a055c05292b3149e456c2828097015e13d4288820f04224d8c1968607272216f464c8070814b00ac32681570a0a190c3248557012e02bc05240cf8056141432686430c92155c04b80af02ae0b84052c533014a16648ae876501e614442f2894715ad0296299802b0c9a190c3248557012e02bc738857b046a02940c4876917a5029629985050cea164c16087648007000c3bb408f80a6123203ccbbb135101c68378ae7208100ae2ab802a80634acc5e993228057152c0158031012e01c495f88448057025c0388031005602bc03c808f2532033c325814b029a191c1078215095a123c316803b014a11342a8932f04f1033e03880970a964afc0188644811f01c4018802b012e217c9594079812e5002038c071012e5312038c54b00e20e1c2ab802b012e02bc3258647119a07142a8853f0c1e3602038c0310056025c1ff815725de07140b3403180f20e1c018864b0c8e023c33a85c302c201e42a58387071201c401580970b1a517c95f408f8a9601e432380970c960e2441d853700620d7c03880af07fe154417c80c1251e023c0b08b3d090a234c1cf408fa4b2218c22740798062055a039c91f065901c62a580970056155c0388327015e4afc00f86970a7e154419c86050a6e062427181c70be6038c06840718aa2152c34b80710c0211340158097064e00c405783ff02ae0be491a83870a6e519406081610f7e0aa420e847c80e3025c2b44041808e4c22018c0970e0600ac05781390a961544020842900e62e84092807908ce00c434b80cf0c4208340e681c70af6009495f8c8b00e2108c07f8256806300ac03c820b00e601043818031012e02bc8a9832d28f615ec0e48087861e009203cc073024a2e8402085510a7e152c04b8703006200ac13792bf00f20cb4108918f254608cc2958c8b078101e60928ba10c420844951851880e7010407285510a7e025c018802b070e05340a5864b0c8e052403983af00a20842039c0af261201ca020c5510a7e025c018802b015e01041c3814d0296192c32383b9084205249d6807384220bcc31692ff065a043427a8797080e0572020c5510a96025c381803100562e84a0083f5254608445db864f090a0cb46278873078100c68ac86470c96154429f8097015e50041f9853712061e5c196402b8aae00ac01881550002010404b9159070e0ca40af891d05da1ebc6c98db903ea080c3d640318082155c3a280970282155c015808f070e01e4020813920723fc47b2903d1ca201cc01880870d6e1c9c2e2902e811f4564015c557012e050404780410056155c04b832906661774083853706660004327861f0c4a27ac0afc91d023d041e0838ba0811f01042ab8745012e155c047815f0082000448e8db482bf499491b892e811f155c0158097015e14cc04786251ce20e1c064864524ca007c34285450649023e02085570056025c09c808f00e21d145e984290282432472880ff205d01062ab802b02be01040d38387029a052c32586470a6e08340e08001029211c42328201011e356417d822c840327b48b98587137d07060d38387008200ac325820d02be155c0bf8079010a27b203cc079011d069e0af816380a61912020cba10cea057c2ab802b012e0e1c0b181a7008227b20d3c52f0cea08bc69e95131111058e02992ff081a08620afc0530aae00ac04b815f0cea199c3378163029a052c083817f034e099400081c10cde199c33a88d50b1216420e0d2ef2801069e1338586820f00ac0a5814d0cde199c00081490652042c0838dba82c72e840afc55106661a5c015832911c2189410685dd0a6e155c310815f0be621da0afc1d110ed029604b80af123d010659f896a8057058c029884500561a5c199402b8382058c029815f070e155c04b802b2532243496c808f003a0054323853711c2356420f888312d61b42015c2070382058c02988990002057c0b187b3014a0b7402983870056058410082d905161ebc70d8f4f1b26069c2858f6d00e601041b69316840f07040b18053035208060b082ed108907060b180530ff5058e0af83870aae025c057816324ca24bc00f86850c8e168429b88cd120214541b2416992720a4c539416382c2025c2ab815f06be0e1c14e87af193205a40cd81c10e1e1c140b1884506521f0c3c341c1874a493418b8a7282d324e44998937234a49320b1c27f14d5057e2ab816b02ab025c0a0c54b24c904f6217843329bd04a6123864e812f068404b811322b205540bd8d5e812f0fe404b83890276007c1af805307fa00f432586470a7e1544927890309ee04543a340978252357c04d809722b2192c32384b51b7504a609481a10002018456a814b016a0ee41c4814901ea04f40af93e90281057e1af80d707fa0c1c2ef413d800201840d08ad5025202d41dc814b029204f40a0c237076904f60ee83fd015206bc62193e90c8e0fe494093b71916129445b4129a9e2) (ReplayFast.packedGroup 6 0x6a42e4820f08522a440d142358826061a08ac643022908be1fe833f135a1d1c58a8585162508a63be936a825316f40944225824e08a4116903700a6077485a8f911cda430c11290ca8453016481b4127a06e3e4411c8c85216a267c73690c32196184c2818127087208a2116c20f106a00046ea4229886e050c04e90cf03e642a2112c1e506921cb210fc14b029a052210bc5a90c5e107a103cb1102ad0816a3b8ad083d715043248413019507461678460834727b44d441698dea1bec57d40678ad6019c0b4418ba96e02aa033c3fd015e019c29d886080cf019c34d83fd015e151c289853b02b9019e2a7806682eb01646e040678ad60ff405780650d360fdc270886109ae057428384e302c617a42bc81fb072a377c061800104da0bac23480670ca24fbc1608cd3004e1db41a5904100a605d44638fa282eb07dc27e829682c714ec1fe80af0d3621842a3815d02ea1f040b1917d180a071c19441758ad605a629d816787fa02bc032869b0a8e0a340ae416382f22a1a0a8c053242504fe017813f02cd027677f8ef307b202746c141158c92062204ec00103ba0272070ca4905f9027677b8ea7013a014c768409d9c1a01d477e8ef30a0619043d681270db61b74214842b1192062c25187290d4a3be4282864d27060f8c63a8ec509a23bfc2f4824f2a0a101202cc05301c20ff411288ff26ba00041308151013a016453a8321022905065759348822b014c94f8d5f0121016607083fd013a05040a8811526ba094c029829502c6016423c8a6f02d2084c048416981c20ff49ae822511fe09840008d5e82c703841fe809d02a208949ae88ff04c200040298d5f053602420a0c0e107fa027402982290282068494f809082a303841fe80530b7e26220a0c0e10002228208ac0e1000208941fc899681c3050408a81630ba649940a8869b125e04ec00f81690bba038450d87c103c20744050815b10de4b8c2d44169822a49940a8801f00da058c2e9892f027605a4270832910c105a634d883d0a661f040ae411582a2058c2e9892f08f202840008053022a268c19481fe822b05440b185d3125e11e40508053123a0004932869b003e05a4183860703c204544018547035217b439d416982a2007c932869b0a9224bc0b185d308f20284123841302e9058e02981690d2a067c265876f0e32058c0298a79267626220b1c15102c6014c34a819f09960a4c3b386c703d6068c482891d056907ae00f92650d36152430b84a70b622f0a0d1c05314d20a4c498415182a2014c0488229034624fc97e81688347014c1498a6282a3014c114891d02a226241248169269234a41af924882a305440b1852100a60a4c30c890482c7014c164415185260a1a08acb1f1af502c6a3581cb05cd022e2a7802b022a022c058830717760e340b140b18162068c2c5858907fa02bc183820f039614ec2a38986816304548af408b860e04548af808b034600ac1078207097e199496e81eb18ba0c02045c56b060e04542ae83fd1672068c6f9855b01160ff410782150376015c12e86f70d7a160c0584115860e0ff4057869b022a13a426d8463110d04562a7833d060e081c0d18c5d022a072c0754115840e0ff405783070b1200ac34d833d0bb208140a8817102ae0fdc27084d7110e21841af869b0bb206246a689c711ca11e491b811500a62c82103c307040e068a104d3c7041d081e1fe8203841e4f1c10a41a38a9e0c1c015874500a6031458f8ae911790416075840c819f26d444a407b8aa214fc082401d803a00ac5f59322803b01ec29982310c4a4c8c00a803d003a068c06781a9040624bc01583150eb20244509831b12a1080e0d1807b007a1934497884483474c8c03d803d10b900769918015001a06bc29982310c4a220403d802b003a00f48c782150436033c0358273108a19349388315027a282a03dd323002a00f400685330406019c03d83230462192c0d1862504020bd4a328dba840701ec32581a3007a14cc99182310c4a00542c482f5040101ee299932300f608c431283590406068c01e9323003a136c9ea8200840700f4991801d0a6608c4312807b06b200540d181af044608020d1c875264600f4299807b04621894015892f06520ccc0d185dd0d2e11cc6dd4201928e4c8a0f2c50300ea07920aac06f03420822054c1551d660b447e64083a8a625fa034c0a900d2020a0facae9162507060cd93aa834f54942cb873c834b00dc189416d898212120b3c7d10d62320a0afc47707e20d0a0aac2cd072d043603a81271906133c9e2410785322452072c37306c103462cc80d10b760cb419980e505de03fe0d8850f016a02dc3c0857c81cb454c0d240d181a205b432686490c8600f41ad8a4f0b86038e03e80fe81a319341fe859901c61924321803d01a2166c178818901ca0d6c527803d0aae03fe00f83da81cb00f40bc857d2376222c00040e3857e02644b240d18362030404d8424819f18b40eb409784a609c43a5407392d6096a018cf71058e40e2015c02b0c9a190c32480730aae025c057815722b6033c194833311c2286c2de87a70f9e4eb4018942d149e4d8a067c02b0c9a456c0ab80730002141432186490aae025c0578471088e17445e9852f019e16d43fa8187018a4c8c01880eb05c2293c1d340cf805619340ab80730aae000423884470a0a)) (q (ReplayFast.packedGroup 6 0x2b0207bcab907fa24ac0158ac10d124d7c3b7871926762672078c99d1582284c3448d8d028d036e4ce80db142503b60038027100d039e47d899a81cb176c37c4099871a00ac1c5408382ce016495f80990386020a04cc01f001a1f1406485f2810714fc2a8802b257e016400f800d0226020c24585f3038e126c2e0832d2101020e29f855100a600ac04892bf00b2007c006811301e253942f981c706e6126ca0a8261011d01961ec9028804f1fe401d800d0022153c013803b001a08e410d827b00ca0ffc1f38083027204348258dbd07b24192041c03b001a08e410a821b28b237041488557001a17ec2148447059e2362032c3fb007a01a435a8773002100e62098d30806f08640e888111ee900467b48d9307b23dca007c18910de085c3d8400d807200dc2aa803b029e0044640896b001e00dc0058065001a07fc4b5898d1ad20fc40ca946b2862362c11f926b049e03942018a8c80cb25ac035858b0b1207fc4c692e1078a0b9a008c037001e177403283e927ce153400840658076053c01b800d00de019401e824f07fe023409492ef0442353c8b8824b1bbd0196006814f00ca0ffc91a808c80cb00ec00785dd029e48ec075806525f218443f881211bd50196007803b247603ac0a7880f23022342007c00f00731fe401b400f829e003a012c5bb0fe9003e194803b001e01ac8b1840d007607fa008c4470519003e01b80050076002c00781d922c618546f584d709c614542888115088e172a007c00f011a00dc002803b03da00440ad8bdd03fd0046007808d007600dc00281ed001a088412780e50f3646046ef400f8016003c04c803d03c609a2007c329081a002c0e9803b03da0034112806f085200dc03e835f007646ec029844301da26542ab80831665003601b803b0022003400580250056003c032923b237605543628039000a0854206805f03a608b40ff83cb009e116c08b400f81ce00ac008800d0016009401b803b01ee01f491d91bb0d8a00e41c18005131a2344008800f0016274c4dd81d71a6103de01b800500ba00ec07b831903fd03de008800d0016009402f802b047a16c402e808d006e00ec00780d7131a056c050857504421a9c4dd820d13d6168c3ea85b3078e1a041ec88bd022203da032c02b002200340058025006e00ec0738329081a023409381ff02b601948b1822125de1e6c61585c7048a34c2032c0e7011a00ec008800d00160094194840d00be00ac01b812703fe028422d814b029a019497781ef022f35342d940658652458c03240e7806e00ec002821480cb10340ff4037822e016401d8215042200dc12a8013107e11145048dea806f00ec02c8211042a014c08b80e70122007c0088065065a008c0e592bf0de2016410a8023112605440298145006e1a3c284406580b200ec10a8327042206ec1838053022e039c048801101ae054c0b181fd003e019410e825d0b9e063407d945a82c700ec02c82150422045c073847925c2058c2a5819b84ce4afa0b1c1fb072a19da0a9c05304ca152c0f44117803e014c01d800f01ae09c418381a102c620fc037802b03b6129430b8117120a269c4d9819b0b620dd41c04117803e0164304807f064e08440dd830700a6065c0a98ae301f6045c01b86c305761bfca80856083b70c1c011882b0056014c3d08053261e4d420b1c25b03b600ec0b1805304e600ac12985c71bfd09ce2a5839484b700ec02c821102c609c4037802b0b8e454c40241db807601640b181a128f64afa0b3c25b028a09920b1c27100b201bc0d0803b001608440b3816304cd059e00f92bf1a4613840b341a184e2016401d91bb04aa004c03781a1005635340ed85c684e3053c02c40358d2e0ce40c4402f939e00d4711802f1d5509ae9848210832b120c0934145828a4ed4056414584d602b418f85ad0d06054c0298939032a016c22a814515ba2c0c2f3810b26a2016401092b084d70ff4056805304d64ed4589426b815a146c30c40ad82a602b40e0c0531632256412a940a82a7473402c805306324cec38986c702a624e49a88a4319e22c0ca638adc82a70ff412a8746829f00ec10a40ad80a60ff449e8633162a2874565935e804300840298b15060e0164196886d269209c41ba8b1c8043099c183825500b2007c029832d038621b430e826b02fe09c40108b17127226b42d6837526761c4c37e814f053a31c463380ad01b602420a7c3050b9e0702056c059065a099c8ac861c804309542c18307015a0084a4a87988043014c18380ad25fa024400f8059065a070c135886d04e209542c182670c3a05fc0a78c710042054a0a7c3050b9e0b92010c0590c3a070c62180530f4a094c2fa85cf004200ec10840ad8d1a0164196886d04e2099c30e830700a626cca55835f03f6014c12a893f136605c40bc8c43029e035c3d28d290b8e094c05684851d3509c612a940084cf0954029826706e60dd4048802b04b5099e12a808f060e4d2212ec05304ba24c2132c05326ea26ba130c4a92619097614c8ade806300c4821425b80a61aba12bc98b24f226420ebc4e309b6075c26a4253a37a2bfa124c0ab223a0b3415b8f78848b165422b4237814252cc3f0407189064d1200ed1710c9a192495f801d046e16d42dc859723aa4f840384237a2e2192400e92bf0aa214fc05780c109ea061c07983b7065a) (q (ReplayFast.packedGroup 6 0x41c1cd80ad036203342e6870b02ee04cc07f81730716159c32780d3024102b61a9866101321e0409d8160804b1fe4083803d000a1504086864d01a20d5c3e4802500c602dc05a839b024202b40554025821a1fe432681130a7e047c09180250c0e51946f5411f807a043406887f90a8219341ab8107000a1f24089853f0c92141419694b11206519433b410d8ff2182a083c03d000a00ac3fc84ed01e6182c00940f380c2018c0bd80b507a21fa41dc870a80cb2fcc14488b5087a10eca5782890ea222d2002c7f90002041c002805907fe04340ea8127246a14cc057857501e60bb40088d55023e26ac1618064824f016408694310725043608380050ff206a401a805907fe4bbc1838001024e09ec008824d05b6043208cc115097d041e2a78059020e518c1c9410787ee151c2a780590b16162400281a9020e04c40c4854b02ce00040578165023235641a78eb482cb010c6ac8a2d0142276c1e541318c0222a2083c54f000205d2002c3fd000a041a086c10d1501048e2a0837e820f0ff408341198002010a083c107000200f4183805924aa06a401a804300b226246078a66820f000402c822a804b190c012401981fa0064083820b1bd5041e00c87f900da03f419381191bd6041c29f9345003e04ec26c41078ace53742ac8107055645e43c780c2820f0e54503838d191e11a4064885880331fe407e832700da041c08c84910032138427485310a7e048c1e683f907e2130c6e084692612281c31e41238096084200cc06d0ab2519426c84e7003223d429e4119835e14cc01e8405128e063c1194107835a145c39a83310a66126a07ec0fd020e1fe403681190352145ca1888b91b15046608387f900b20bfa083c0fd023229042a18555020e4d1208cc0fd00b2150c2aa80011bd6041e07b81a881fb03f408380590a86155408c83f9011a45c407b92ee82330ffc000801b1bd5041e0008dc081fb00043fc817481f700741f781ea81ef50c48b192e10dae462a073cf8707a63df2021c11704f600441218aec806b010c01a8aa313361bbc55b40b38b62186c1b58cf480872afc01a802b13362a8c508829b156d00d655b8035157e1a1c07d8929033a0dd402185ab2389010e18c899a806b2adc07d89290e1a02cc2ab805901ca00ac508804306ee048c9268ab10e2e188c35e8551006a4b1407b8a9e8167266c55b868b01f624a4073935f0ece1b1c059831d02324da4a068a10816703ec4948059016600ac02140fb81fa03ec55140fd956e0e7418c839d05364c3c508802b157d03ee1ce8ab706321c34000929f012a284207ac5d70b490376083891881af250c592828112a5034e0028151060e015c029802b045e21940568d2881731e0416f84cc81370524069813081130ff4600816480370ff401e815b00362a0c4cd83bd156e1a54a0b87630e7249e41fc8a9e803700f40ad80f5077a00f40ad818d032e0004a1883fd0506006c4c6946b013629fc59980fd202a173c181816f0171006e14183bd007a056c0c6800107fa329c53d80fb166618e400d822526921d9c06b874f0f2249cc0448a7f017e11e406e835f110903d61de9431031a03d40cb8a810abe22f4a4d40f5832e18e440d81bd05b60fac3b380bf062219743a78a7b01d651ac07a845914fd06361fe898b02ca157c90a87850e7e0fe412b4007843e001a0a0d15f044903e69f487ba81e71414079855881ef105c06040e581ee03940158d4881ef04b40fa40e596261a540728b05135e03f442b809081cb26bc0728b13239a0632072cb1301ca473458d40e581222c4c072829b15f903965898091063203e407b849f161a0394487412d962626bc18c80f703262bf40968091093e2c340d5825503421db40a041ab81ee04b4048849f161a4afc0a3940306be33a48ee412d80562c6c24e8b0d025a06ac95f936b06be50120d5c02b1636016413382551276068422e8adf0ac626ba0d0c0a11b01064e25484a7031a024207bd30d01ee35220c6c02b163503de986802b01f103c613e80f1059e03da072c47901c9059e53c8a73239a2622082c10512d5058e184831b169d05565a2831113ed009634b802482a7192411a4151828e0542005c00b039d053e62182b28297065c13a414784aa252a094c1ad0445049e02c8aa8824309441ed411780a62262088c551051d04361418bf6815b09544bd407f80a64d42023c1130fb501160008209007702bc01d80010d9e20fc9848015002e011c025804518fa280c003842900560f0c3fc810d22fa14ec2a3932311d20424170848301be16242f4826d0c12114c03f878f07ee0ea442980ad106d0436041802b0ace07741ff92ef26460b8446c83a30cde4cdc157878f22a103de15c82d11d4903c620786c9056e09f206dc80f035102fe55c80f701e2043408880db017e29dc4b780f7070a045c63b855314260dcc9034117821a044455e892b0a1a2a12088c0db017e29dc0868abd02220a0c0008a8523761c7a088c96b021a03dc50981930cd206aa05fc10d0d162af407b8a13032602fc26540db81b62a9454d80f7142646bc4ce40db953603dc509899d021a1a2c420896b0666036c10981f1013a2ab42a980070822188c24b800d0c61043634a899d07fa24ac07b896b01b64da207bc0f70056043457440f781ee2af44b78283150a0004362410d86ea) (ReplayFast.packedGroup 6 0xf4002802f07f2004c000806100c602dc01d80470a36045a023c001007a0fe400283fd005e01345d78046809b1e545b2869325ca263459a8093009a51ac0dd90e8809b120c1df8b80808f000401e83f9000a0ff4017915f25ca0d341f5403ba7d250545d392e5131a1a44102855f007626c457a94170332024c2b68763160e46c40da946a8077460c5ac8b5b0fce2602017c9ed09d640ea012c25507fa106a009c06900a21414000800527d200f4030806307f2004c2e593b10b2a0094301847d0c6e077a012c0690a0a014400985cb0bae1654000806300c200149f48d4d113e0fe41e6803d01e6016c05a80b7034e02e403f401387f201a4000800527d200f40308063016a02dc2db802500d2019c0008505007a16dc0a78429016a02dc1fe8051000a4fa4079846f07f2014c02d8d750b4e018403181dd158a112c23c86030bfa00ec1a3807f008e02e41af8617005e004c12c8cbf03721eb4370804d1cd1004e4e380132a4e270a03fc38f1a9e120463189c70026127c255815480d301442828001000a4fa401e806100c602d405b85c703ce4b7498c859707f203cc1e6846f159a120c31b88e880cf01440338d31000200149f4803d00c2018c05a80b707f201a4012c4410b021c84012916480d302d405b800107fa0144282803d000a4fa4079846f00ce34c402d8d7500c2018c2258ac50c0617f41a380691176011c1af8b21036d01a6282860300ce000401e8005029e016c03c4067800200149f4805100c2018c05a80b709c6165c2ca85b7092e11241fc87e707320f3482e405b800200149f4803d00c6177452a81830b3203fa028c0b5016e00ac237803d0c9a0484000800527d2036402885bb0b6a00f40a780010c86001434b807880a301442dc8001000a0292028c001016a02dc015846f25960014282803d0c9a19249f4815901c60462026c6b5007a01a201dc3f9000201841e680258a2e008600282a0802b009c9c7401386320c244bc400f817a04fa003d2df07fd001600980210a8e003c3fc802b07fa02bc002858b0b120fdc003802506be013492b80150416367417a88c503960cb4028803b08f236ec029815100fe05a43ef40518026001400a820b13fd005602680250026001c1fb85890b16151c29d83fd015e00540c085e119220f2c5164015801e004c1fe83f7000e151c3fc8005128e029c2c58021009a04ac19a8025005614ec2c48015015e15e40ee832d0f2e06240818a2d068a18a41e580510fe610a402d8017802e01fa02dcffb1cb2418c8278e931edd0146283832d0bd24e6423c85e3098a0534087882b10aa1f646bc84fb07764b5c291404d804a1fe404c40258026001c010802b0ff20fdc1fe80150a8e00140ab930904223674419812b084e072c1aa4015802600842a3853b001e1fe401583fd015e0014991823107ee00542c58589231e251c6ce82f5047623148ad8157004a072c5e984dd007736ec0298151028a20da012c821128d005e0298151239a0692007c017002615ac3fc802100560ff405780050a8e001c0078067004a082c0e38d9d08a6026441940258ad60ff4137826b0615003e009858b0a8e14ec2b5802100560ff4057800528f60cb4012820b0bc2003a012c46928f5005e1fb8012800f0054009854f000a009410881c52646073419e81c900aa0144026801703ba162c2c484630802106446a8d9b053e1eb467680070845009600280130096082c1fe80af002e14ec2a3854f004a016c08480df00760cb49cc869b01021624081408181320aa41a9405b8026151c29d83fd015e0cb434d879702ba118c09b402580260014105854f0a7600842a3804b07fa02bc01583270bc2506c09b82a30a5a02643c7848301850086009854f0026152c012802100260ff40fd83950b12162c02d84690ca225c202dc0130b120ff42c584632632181c234865108022a22012c013000a08440fd83951149008600985890b160ff40028327097e07ec183802500424d2403f402580260ff40fd839512d247840b54023a4ae496c1c5401982fa2d8a009c0050046004c1ff820b25de1fe401292bf00b611a400c803b0c0218245bd816b1822137c13185911919016e002802300260ffc10592ef0ff24afc012805b090600ec2b88485089e4e346648b7a80b70014011801307fe082c97787f907ce080495f81dd209e3964831906f1ede234c0f2402380261fe40cd8022805318ac09a84948047004c3fc83ff004a0f9c00280231b8e370c6de8d6f015a01d438e872907be12246df82111b2603547ed402384f600a439480130ff2008ca7083ff07ce016c6dd8dc105220f64832807527420f841ef8ffd0a4a122411b845b20d5016e00987f9004653841ff83e72096414403a93a107c20f7c6dd8dc11fea1494244823708b64132014c0130ff2008ca7083ff004a1ac438e80cd01a241546dd83f11b8250bc014903f05aa3da2014d04b00ea414401483950132087c09c92571dba020402d89df129e1f62068c3d920f2171483a40cd9cba0f6472a402380261fe41ff802322e220ba056cdc71b8617146dc4023800a084400983ff07de1fe40128551015e4b8428b81110c42008c00987f907fe0fbc05792e1022200940cd802b10f221dc04883730751009600980af01f6182a009c005004a004c01e820b24aa02d405b80630ff2)))) (q (q (ReplayFast.packedGroup 6 0x3f40028215000a083c06292430c22005c00c85dd1c7a072c0438093018216640bf94228033005c002820f009200b405680c5248602748ed861126ca006c1278331018205e41858018818b00140628140819b15d412f40c58aaa031406680011bd5033600280c5044a005c71e91d326890316002898d018a083c71e81cb141241c42a180e0818b000400285431b8203dc977805c8137001410780b125c1021e002820f039628242cb809280c71654123400d8b2a1472005c2d70f360034005878280bb005c0434021800a008200fc375003d008600b805d018a0c6401a8299004200ac05b83750135008603183730135007e00f8021000a0f64852831900b9004e00987b68197004c06b40078026001a022c0130089020e0098082811f004c047405f80be07aa00ec013003901ee02f807a8187004c10140c180260e8a020c013008102f602f80ca8177004c44440b98026037205bc013047902d602f8cd6815f017c19c40ad802611a2055c013054d029e02f87e2814b017c21f409d80be0e8204dc0131519026602f8902812f017c48f409580264afa02ec01300b9024e02f87ca8123017c3e0408d8026160a045c05f0f2d022600994e4810f004c046408580262502040c013228901fe009890680fb004c4a4407780be1592037c013146501ae02f80c080d3017c3a6406780be1b62032c01307fd018e009891080c313d402fc013015d01460288ab50f8e2aba02dc607041d0136a3580eb0905011e21493b1027900b60099308804337646cc837d005a007c01086e10e4a1eb433b8ddf1bc235c42e28e530872379405583ad1bb900b600f8d9903ee36da010c4fd005a10546b8401f803e0014856401f8042007c055402180420c1c0fc8fa521ba140c6f18e7f06a2105437086b521ce01d403b904480430c1c00080130411007e1668fa4802f153c00b801f268a014c002872d0a963684045911b0122231c0a192570722030a00bc0210a9e0014000820f07fa011429d8047038e005a023c58b0b120ff405780050a8e0cf4231888702d9005e1fe8045003e001400b8043a06225141668956802f152c1fe80168043153c0028215004100f61d5803b95e60f64a57402180b2008201cc6430c5900866dd801f803e00041fb80051b3a01aa00fd4630041006e12481bf013a0b4c15e8f76801f3e1c7bd800f0aae006c0028f6300a6016400f82ad01ce083c0f592e102224202007c03b0472003c36484f9000a3dec7c28f7f1c3a10dc03a8cdf03661c747bc8729049e3d44a9c8038807700f4009803a807b003c00280f0807700147b1820300b1003e70e8f7f1ef6004c28280051ec6014c1ec80e71b2a2a3c7c18045041e0cec6148ea51f0a3e048f9800e80733d8c1ec80e71b2a210c547401b800a153c7b18059041e0fdc6ce80e71ef5004e01d8039000a004c91d8047003625ac2068085020a010c35f804d01da00f445a8089047e4bac0f08d1e807b00f4407401b808e00f4002801303fe036c00d404d809a00e201dc013000a085401d40439b82092c6dd403b807a004c02c803b00861d1201dc013000a0164a2c401b800a004c00d403980c211f49eb800500be00f400983fd0072016c44d94e1247646ec123849900c620641c6803b0202057a031c01323764dac031806f03f6062a02dc00500260ff434b8b3f0b6a14143218115012e164449140398aae017c002806500b6198c01c824680cb018402f803d000a004c1fe87d71a9a4ec41fc85772476056c8d6405b808e018402f8457047e11f4002801307fa0314033859f28d650c49e980151a2217ec032805a80cf0014009840d0037006c0ff4047800a011a030c005002608540304063a6d60e64120406180be0ff407e405f800a1214112896b000a1214112803d22be4b940028485044a0ff492089830aba067c14181bc80b72a8402f8c97240d014624394090f8e127c50a404d80260252023c013042900ee1038394805f146c28f80be804b05dc17b8660800717ac2f785f100050086002820e8027001401e800100c2018c05a80b727d2004c224808708dd004e00093e900c2018c3f4802f002618440108479016a00f4123800127d202dc0128701167e049405c85d70bb203e404c40258002004c12393e900760e3c16b4021805e004c30888eb0d2e11f400093e900c2018c05a80b70fce011c026810f00420092026c45f0b46026a012c0251399008603e800100c601849f480b70fce00bc009861111d61a5c01e80b50fae45cc123838f0f020d742878cf70041011e00980f0805f00141fc803d002600041fe804d005e49048af92e5008e1574241828305962ba2017c04d005e000400293e926920d7c114855703090136026802f000a004c1fe89f913f6260c28d90d30b5a155c4fe404d805e000400293e907f2015c1fe819706320654023804d00a20ad4363871300b650e40a58b9080b700041af82290aae2fba028cb4716921a4c284851b146e18640158b4a809b0fe4002802f06320654023800127d2015c34a93490dda0d7c11485570175011e4c6800100c231ec353810b08ea03fa017c3fd005e014c096825507f201349618046809b014c563404787fa00bc12a874700a604b41718146807700f400080b5016e1e0416f870a805f0ff401e8005005e0fe401d80e52882263421a403b87fa) (ReplayFast.packedGroup 5 0x16640328575003a235c01940098006001434b820f0aa214fc03d80390169000e0038017000a019400180af167e005c2da8643017a0072001c017000e016429f855100ca00ac00280030352075404b839307de03dc28b85370002228c03082a30f9225a2001c017000e019401a80bf00b20f9c0028017005e0e4c81d905320ea419472e83ef00ea017c83c85c50e3a1ca41f085270a52000a003c0170012003c2ab869d00ca002c0028011000e48d42ba886d08a2093c25f803e8023005c2aa854300ca002c0048019000a004433a806b28ca083c00a88a317360a9409484c709050056002800b002e003c008820f0a86519412f80491b75004600b80090aae1a742aa800b003212fc00880050162120a008c017001e002c0ee8009002200543ca9441019e2ebc0de4015847200144c24011801e155c00581dd001208e400280110b5e16b40b189a88023003c004800522be40f2007c00b0012006400b80050aaa155c34e800f00de047403e80ab09060234058830d0109003e00b80090aae1a74032800b000a48d496f857510da093c22880c300350036002820f01364e72005c00b00ba000400b80650aae48d405b824f003d002e0048017000a01ca004c0170012008400c80010aaa003c2a1808b00ca155c11c80050016093c91a8031001a00dc4228027259a00541c180ec801b005c3018dbb00221644166800d088e2372018c00528b1002e0108239001600543228d43002220a4a2c4015804210a44d488bd06320d9c574400b84a2495c00a81570016111c322401580a200c2005c2270442055c8ad800b002a46b423e83c5025d003e002821a801300642ab80170012019401e805b000a0854031804503ba08e402389a918261eb475182b7001d018e30185550b32024c03581cb015a100201ec01700120194002803d004e00dc32280c9049e03a405386cb018e05349978067029100f600288448077001402288448017009c07740098a86001410785570032005c004866f0fae14442d3833b012602442cc808700fa02ac0408c2d066e032c7f680b88013001410780190012092c043800900320014107824b002e019400b80c102f205c4051809f00d202e400b807d0aae02ac255807f007613ca004c5570032005c004800b010e01f405584a7007a01140cf80630b4e2f2c22b4063800a02a4464400b800a083c2ab8019002e1394970851700aa0cec7d48093131e002c03f807d0156453405980ca801700141078d9d1c7a4b7c10a80ad0551002600c8005041e005c04081c70012024c03184570016021e00b917100c9002e00284e51b3a056c07a92df049e002a00cc0c5002e)) (q (ReplayFast.packedGroup 4 0x14148c2854108ae349c00680091d4206243408065080a48d400280fd0242077410781a30376008c46980e50766004c68183191341003600380030002005c0058505230a150422b8dc080170014422800b0012005c03283f1000e000ca70800500021844a1782470236124c10a821b0c8a087c007400b800a000401d8610800300240008007002e000ca7083f1009d000600480070006005c000800b0d3a001410780170e6a01b42ea800c8017001c0018009000a000410784e50016011449280171241002e0028215000300240038003002e00140328001017648d405085750baa07542f386a700161394014869d0b51003e02c80510521002e003806c8003001c0028a41000e000c00b8009286253840028001285e01640268a9128b1002600580050011002e0438007002e0252004cdbb268a01140214003800a000c10a8007002e002c004802b0022003c032401180ae014c07283bd0382023c0c88fee801f001c00b91710129002e0028003041e002c32280050006005c032800f22e214fc2a880090056001c323864b00f202641f6820f004a01dc038400f8a7e15440028003041e4b8405280070056002c00b8065001e14dc0028644801f0014107851700c2015497080170c4e033435382a30715002e2a88007002e0014326818702a6) (q (ReplayFast.packedGroup 1 0x43c044400f9b3a005c2828405246a0252006c00500b2083c9708017042a01140208611223e07cc041400b80120034025802d0002001c00b80030016) (ReplayFast.packedGroup 0 0x7002e000c00280090002002c02c820f001a003c30884e50496)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32989 : (runProg 6 (evenMask 217) (s32989,get4 s32989 0) p32989).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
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
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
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
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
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
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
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
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h26 h32 h36 h44 h76 h82 h88 h90 h96 h100 h102 h104 h112 h116 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u101 := (R u118 (R u104 (R u102 Z1953 102) 104) 118)
  have u98 := (R u118 (R u104 (R u102 Z1962 102) 104) 118)
  have u110 := (R u118 (R u104 (R u102 Z1964 102) 104) 118)
  have u70 := (R u118 (R u104 (R u102 Z1966 102) 104) 118)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s32989 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4114 u76 76),Z7412,(R u1 Z4 1)⟩,⟨Z988,(R Z5055 u76 76),Z988,Z988⟩,⟨Z2083,(R (R Z6088 u70 70) u110 110),Z2083,Z2083⟩,⟨Z3107,(R Z6877 u44 44),Z3107,Z3107⟩⟩,⟨⟨(R Z269 u38 38),Z4358,Z7577,(R Z269 u38 38)⟩,⟨(R u32 Z1190 32),(R Z5218 u112 112),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6284 u116 116),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3264,(R Z6991 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z531 15),Z4732,(R (R (R Z7744 u98 98) u101 101) u110 110),(R u15 Z531 15)⟩,⟨Z1390,Z5402,Z1390,Z1390⟩,⟨(R u49 Z2550 49),(R Z6535 u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3575,Z7117,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4917 u76 76) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u26 Z1519 26),(R Z5858 u112 112),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R (R Z2882 u40 40) u54 54),Z6735,(R (R Z2882 u40 40) u54 54),(R (R Z2882 u40 40) u54 54)⟩,⟨Z3829,(R Z7221 u82 82),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4186,(R Z7490 u88 88),(R u65 Z31 65)⟩,⟨Z1051,Z5082,Z1051,Z1051⟩,⟨Z2131,(R Z6131 u98 98),Z2131,Z2131⟩,⟨(R u127 Z3152 127),(R (R Z6906 u70 70) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4482,(R Z7629 u110 110),(R u79 Z343 79)⟩,⟨Z1273,(R Z5294 u112 112),Z1273,Z1273⟩,⟨Z2354,(R (R Z6362 u88 88) u98 98),Z2354,Z2354⟩,⟨Z3318,(R Z7037 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z621 15),Z4771,(R (R Z7791 u110 110) u116 116),(R u15 Z621 15)⟩,⟨(R u32 Z1411 32),Z5441,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u36 Z2667 36),(R Z6567 u98 98),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3635,(R Z7140 u44 44),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z786 79),(R Z4937 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u32 Z1623 32),Z5972,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u113 Z2956 113),(R (R Z6761 u82 82) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3874,(R (R Z7243 u44 44) u82 82),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4246,(R (R Z7517 u44 44) u88 88),(R u1 Z91 1)⟩,⟨Z1081,Z5135,Z1081,Z1081⟩,⟨Z2165,(R (R Z6179 u82 82) u88 88),Z2165,Z2165⟩,⟨(R Z3203 u54 54),(R (R Z6936 u70 70) u98 98),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4636 u112 112),Z7659,(R u1 Z424 1)⟩,⟨(R u26 Z1296 26),Z5312,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6412 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3420,Z7067,Z3420,Z3420⟩⟩,⟨⟨Z690,Z4800,(R (R Z7850 u110 110) u116 116),Z690⟩,⟨Z1478,(R Z5634 u112 112),Z1478,Z1478⟩,⟨(R u118 Z2788 118),(R (R Z6616 u101 101) u110 110),(R u118 Z2788 118),(R u118 Z2788 118)⟩,⟨Z3697,(R Z7176 u82 82),Z3697,Z3697⟩⟩,⟨⟨Z941,(R Z4964 u76 76),Z941,Z941⟩,⟨Z1783,(R Z6018 u116 116),Z1783,Z1783⟩,⟨Z3008,(R (R Z6801 u44 44) u88 88),Z3008,Z3008⟩,⟨Z3992,(R (R Z7279 u82 82) u110 110),Z3992,Z3992⟩⟩⟩,⟨⟨⟨Z173,(R Z4298 u112 112),(R Z7538 u88 88),Z173⟩,⟨Z1167,Z5190,Z1167,Z1167⟩,⟨Z2223,(R (R Z6214 u44 44) u82 82),Z2223,Z2223⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6960 u70 70),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u26 Z478 26),Z4688,(R Z7700 u44 44),(R u26 Z478 26)⟩,⟨Z1355,Z5350,Z1355,Z1355⟩,⟨(R u113 Z2530 113),Z6472,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3495,(R Z7094 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z731 15),Z4891,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u32 (R u26 Z1501 26) 32),(R Z5828 u112 112),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u63 Z2820 63),(R Z6699 u110 110),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3756,(R (R Z7199 u82 82) u116 116),Z3756,Z3756⟩⟩,⟨⟨Z972,(R (R Z5038 u76 76) u112 112),Z972,Z972⟩,⟨(R Z1894 u38 38),(R Z6054 u70 70),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3057 127),(R Z6835 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z4046,(R Z7322 u98 98),Z4046,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4126,(R Z7439 u44 44),(R u1 Z18 1)⟩,⟨Z996,Z5061,Z996,Z996⟩,⟨Z2104,(R Z6099 u70 70),Z2104,Z2104⟩,⟨Z3116,(R (R Z6884 u70 70) u82 82),Z3116,Z3116⟩⟩,⟨⟨(R Z273 u38 38),Z4368,(R Z7585 u116 116),(R Z273 u38 38)⟩,⟨Z1194,Z5240,Z1194,Z1194⟩,⟨Z2300,Z6302,Z2300,Z2300⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R (R Z6998 u70 70) u98 98) u116 116),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4745 u76 76),(R Z7758 u98 98),(R u79 Z556 79)⟩,⟨(R u32 (R u26 Z1395 26) 32),Z5407,(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨(R u49 Z2597 49),(R (R Z6540 u98 98) u101 101),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3595,Z7122,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z757 79),(R Z4921 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1546,(R Z5864 u112 112),Z1546,Z1546⟩,⟨(R u118 (R u104 Z2888 104) 118),Z6739,(R u118 (R u104 Z2888 104) 118),(R u118 (R u104 Z2888 104) 118)⟩,⟨Z3847,(R Z7226 u82 82),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4194,(R (R Z7498 u88 88) u116 116),(R u1 Z36 1)⟩,⟨Z1058,Z5086,Z1058,Z1058⟩,⟨Z2136,(R Z6140 u101 101),Z2136,Z2136⟩,⟨(R u127 Z3163 127),(R (R Z6911 u70 70) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z353,(R Z4498 u112 112),(R Z7638 u44 44),Z353⟩,⟨(R Z1282 u90 90),(R Z5299 u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2361,(R (R Z6371 u88 88) u101 101),Z2361,Z2361⟩,⟨Z3323,(R Z7042 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z646 79),Z4781,(R Z7807 u101 101),(R u79 Z646 79)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5490 u112 112),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2717 49),Z6580,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3642,(R Z7151 u101 101),Z3642,Z3642⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4946 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5988,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u26 Z2972 26),(R Z6776 u116 116),(R u26 Z2972 26),(R u26 Z2972 26)⟩,⟨Z3879,(R (R Z7248 u82 82) u98 98),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4256,(R (R Z7522 u88 88) u98 98),(R u65 Z117 65)⟩,⟨Z1088,Z5173,Z1088,Z1088⟩,⟨(R (R Z2183 u98 98) u110 110),(R Z6188 u82 82),(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨(R u118 Z3214 118),(R (R Z6942 u70 70) u110 110),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u65 Z440 65),Z4652,Z7677,(R u65 Z440 65)⟩,⟨(R u26 Z1300 26),Z5320,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2478 u40 40),(R Z6432 u44 44),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3436,(R Z7072 u98 98),Z3436,Z3436⟩⟩,⟨⟨Z695,(R Z4809 u112 112),Z695,Z695⟩,⟨Z1482,(R Z5648 u112 112),Z1482,Z1482⟩,⟨(R u118 Z2792 118),(R Z6656 u44 44),(R u118 Z2792 118),(R u118 Z2792 118)⟩,⟨Z3708,(R (R Z7183 u44 44) u82 82),Z3708,Z3708⟩⟩,⟨⟨Z951,(R Z4988 u76 76),Z951,Z951⟩,⟨(R Z1812 u100 100),(R Z6031 u70 70),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z3015 u90 90),(R Z6813 u44 44),(R Z3015 u90 90),(R Z3015 u90 90)⟩,⟨Z4020,(R (R Z7286 u44 44) u82 82),Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4306,(R (R Z7553 u88 88) u110 110),(R Z190 u100 100)⟩,⟨(R Z1176 u88 88),Z5195,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2230,(R (R Z6222 u82 82) u116 116),Z2230,Z2230⟩,⟨(R u127 Z3251 127),(R (R Z6972 u70 70) u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4700,(R Z7720 u116 116),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1364 u31 31),(R Z5359 u112 112),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u113 Z2534 113),(R Z6484 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3510,Z7098,Z3510,Z3510⟩⟩,⟨⟨(R u15 Z739 15),Z4897,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u26 Z1506 26),Z5838,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u127 Z2840 127),(R Z6708 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3761,(R (R (R Z7205 u82 82) u88 88) u98 98),Z3761,Z3761⟩⟩,⟨⟨Z976,(R Z5042 u76 76),Z976,Z976⟩,⟨Z1989,(R Z6059 u70 70),Z1989,Z1989⟩,⟨Z3071,(R Z6842 u98 98),Z3071,Z3071⟩,⟨(R Z4058 u76 76),(R (R Z7359 u98 98) u116 116),(R Z4058 u76 76),(R Z4058 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4140,(R (R Z7445 u98 98) u101 101),(R u65 Z22 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z5070,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2110,Z6106,Z2110,Z2110⟩,⟨(R Z3121 u116 116),(R (R Z6891 u70 70) u98 98),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u15 Z318 15),Z4444,(R Z7596 u98 98),(R u15 Z318 15)⟩,⟨Z1198,Z5245,Z1198,Z1198⟩,⟨Z2340,(R Z6330 u44 44),Z2340,Z2340⟩,⟨(R u63 Z3272 63),(R (R (R Z7011 u44 44) u70 70) u101 101),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z582,Z4751,(R (R (R Z7763 u98 98) u110 110) u116 116),Z582⟩,⟨(R u32 Z1400 32),Z5411,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u113 Z2633 113),(R (R Z6552 u44 44) u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3615,Z7127,Z3615,Z3615⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4929 u76 76),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1550 u96 96),(R Z5869 u112 112),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2932 49),(R Z6748 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3860,(R (R Z7233 u44 44) u82 82),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4206,(R Z7503 u88 88),(R u1 Z41 1)⟩,⟨Z1071,Z5099,Z1071,Z1071⟩,⟨Z2144,(R Z6155 u110 110),Z2144,Z2144⟩,⟨Z3175,(R Z6917 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R Z378 u40 40),Z4506,(R Z7643 u98 98),(R Z378 u40 40)⟩,⟨Z1287,Z5304,Z1287,Z1287⟩,⟨(R Z2370 u38 38),(R (R Z6387 u88 88) u110 110),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3372,(R (R Z7048 u44 44) u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z657 79),Z4786,(R (R Z7834 u44 44) u116 116),(R u79 Z657 79)⟩,⟨(R (R Z1445 u76 76) u96 96),Z5500,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6590 u116 116),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3665,(R (R Z7163 u44 44) u110 110),Z3665,Z3665⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4950 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5994,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u26 Z2984 26),(R Z6790 u116 116),(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨Z3885,(R (R (R Z7254 u82 82) u98 98) u116 116),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4268,(R (R (R Z7527 u88 88) u98 98) u110 110),(R u65 Z128 65)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R Z5179 u112 112),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨(R (R Z2188 u98 98) u110 110),(R (R Z6195 u82 82) u98 98),(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨(R u63 Z3233 63),(R (R Z6947 u70 70) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4660 u112 112),(R Z7684 u110 110),(R u65 Z449 65)⟩,⟨(R u26 Z1304 26),Z5325,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u49 Z2514 49),Z6452,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3456,(R Z7083 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z4835,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1492,(R Z5694 u112 112),Z1492,Z1492⟩,⟨(R u118 (R u102 Z2796 102) 118),Z6671,(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩,⟨Z3721,(R Z7189 u82 82),Z3721,Z3721⟩⟩,⟨⟨Z961,(R Z4999 u76 76),Z961,Z961⟩,⟨Z1817,(R (R Z6036 u70 70) u82 82),Z1817,Z1817⟩,⟨(R u63 Z3024 63),(R Z6819 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z4030,Z7296,Z4030,Z4030⟩⟩⟩,⟨⟨⟨Z194,Z4320,(R (R (R Z7558 u44 44) u88 88) u116 116),Z194⟩,⟨Z1181,Z5203,Z1181,Z1181⟩,⟨Z2237,Z6242,Z2237,Z2237⟩,⟨(R u127 Z3255 127),(R (R Z6979 u70 70) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4710 u112 112),(R (R Z7727 u110 110) u116 116),(R Z510 u90 90)⟩,⟨Z1371,(R Z5393 u112 112),Z1371,Z1371⟩,⟨(R u113 Z2538 113),(R Z6496 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3525,Z7107,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z744 79),Z4902,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u32 (R u26 Z1511 26) 32),Z5846,(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u127 Z2849 127),(R Z6720 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3765,(R (R (R Z7211 u82 82) u88 88) u110 110),Z3765,Z3765⟩⟩,⟨⟨Z980,(R Z5046 u76 76),Z980,Z980⟩,⟨(R u104 Z2010 104),(R Z6067 u70 70),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3086,(R Z6848 u101 101),Z3086,Z3086⟩,⟨(R Z4072 u76 76),(R Z7399 u88 88),(R Z4072 u76 76),(R Z4072 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4174 u112 112),(R Z7458 u116 116),(R u65 Z26 65)⟩,⟨Z1025,Z5075,Z1025,Z1025⟩,⟨Z2119,Z6124,Z2119,Z2119⟩,⟨(R u63 Z3127 63),(R (R Z6902 u70 70) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4460,Z7622,(R u79 Z334 79)⟩,⟨(R u32 Z1202 32),Z5255,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R Z2345 u101 101) u110 110),Z6348,(R (R Z2345 u101 101) u110 110),(R (R Z2345 u101 101) u110 110)⟩,⟨(R u127 Z3292 127),(R (R (R Z7028 u44 44) u70 70) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4765,Z7786,(R Z589 u44 44)⟩,⟨(R u32 (R u26 Z1406 26) 32),Z5415,(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨(R Z2645 u116 116),(R (R Z6558 u98 98) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3619,(R (R Z7132 u44 44) u98 98),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4933 u76 76) u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5956 u70 70),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2947 113),(R Z6753 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3864,(R (R Z7238 u82 82) u98 98),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4238 u112 112),(R (R Z7508 u88 88) u110 110),(R u1 Z45 1)⟩,⟨Z1076,Z5124,Z1076,Z1076⟩,⟨Z2154,Z6168,Z2154,Z2154⟩,⟨(R Z3198 u54 54),(R (R Z6932 u70 70) u88 88),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4624,(R (R Z7649 u98 98) u116 116),(R (R Z400 u70 70) u88 88)⟩,⟨(R u26 Z1292 26),(R Z5308 u112 112),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6398 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3394,(R Z7054 u88 88),Z3394,Z3394⟩⟩,⟨⟨Z671,(R Z4795 u112 112),(R Z7841 u116 116),Z671⟩,⟨Z1465,Z5506,Z1465,Z1465⟩,⟨(R u118 Z2781 118),(R Z6608 u101 101),(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3680,(R Z7169 u110 110),Z3680,Z3680⟩⟩,⟨⟨Z887,(R Z4960 u76 76),Z887,Z887⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6008,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2997,(R (R Z6796 u88 88) u98 98),Z2997,Z2997⟩,⟨Z3982,(R Z7264 u82 82),Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4290,(R Z7533 u88 88),(R u36 Z156 36)⟩,⟨Z1142,Z5186,Z1142,Z1142⟩,⟨(R Z2214 u44 44),(R (R Z6202 u82 82) u101 101),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3238 63),(R (R (R Z6954 u44 44) u70 70) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u26 Z462 26),Z4676,(R (R Z7692 u44 44) u98 98),(R u26 Z462 26)⟩,⟨(R u26 Z1308 26),Z5345,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u113 Z2526 113),Z6458,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3467,(R Z7089 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z4886,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨Z1496,Z5707,Z1496,Z1496⟩,⟨(R u118 Z2801 118),(R Z6686 u44 44),(R u118 Z2801 118),(R u118 Z2801 118)⟩,⟨Z3739,(R Z7193 u82 82),Z3739,Z3739⟩⟩,⟨⟨Z967,(R (R Z5032 u76 76) u112 112),Z967,Z967⟩,⟨(R u36 Z1834 36),(R Z6043 u70 70),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z3049 127),(R Z6829 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z4038,(R (R Z7310 u88 88) u98 98),Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4350,(R (R Z7565 u88 88) u116 116),(R u65 Z232 65)⟩,⟨Z1186,Z5207,Z1186,Z1186⟩,⟨Z2271,(R Z6262 u101 101),Z2271,Z2271⟩,⟨(R u127 Z3259 127),(R Z6986 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4720 u112 112),(R (R Z7736 u44 44) u98 98),(R u15 Z517 15)⟩,⟨Z1382,Z5398,Z1382,Z1382⟩,⟨(R u49 Z2543 49),(R Z6514 u44 44),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3545,Z7112,Z3545,Z3545⟩⟩,⟨⟨(R u79 Z748 79),(R Z4908 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 Z1515 32),Z5850,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2859,(R (R Z6727 u70 70) u110 110),Z2859,Z2859⟩,⟨Z3808,(R Z7216 u82 82),Z3808,Z3808⟩⟩,⟨⟨Z984,(R (R Z5051 u76 76) u112 112),Z984,Z984⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6079 u70 70),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R Z3096 u44 44),(R (R Z6860 u101 101) u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩,⟨(R Z4098 u76 76),(R (R Z7403 u88 88) u101 101),(R Z4098 u76 76),(R Z4098 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4116 u76 76),(R Z7413 u98 98),(R u1 Z8 1)⟩,⟨Z989,(R Z5056 u76 76),Z989,Z989⟩,⟨Z2084,(R (R Z6091 u70 70) u116 116),Z2084,Z2084⟩,⟨Z3109,(R (R Z6878 u110 110) u116 116),Z3109,Z3109⟩⟩,⟨⟨(R Z270 u38 38),Z4360,(R Z7578 u98 98),(R Z270 u38 38)⟩,⟨(R u32 Z1191 32),Z5219,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z6290,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R u63 Z3265 63),(R (R Z6992 u70 70) u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4734 u76 76),(R (R Z7754 u44 44) u98 98),(R u79 Z550 79)⟩,⟨Z1392,(R Z5404 u112 112),Z1392,Z1392⟩,⟨(R u49 Z2551 49),(R Z6536 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3579,(R Z7118 u98 98),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z753 79),(R Z4918 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1534,(R Z5859 u112 112),Z1534,Z1534⟩,⟨(R (R Z2883 u40 40) u54 54),Z6736,(R (R Z2883 u40 40) u54 54),(R (R Z2883 u40 40) u54 54)⟩,⟨Z3830,(R (R Z7222 u44 44) u82 82),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4188,(R (R Z7491 u88 88) u98 98),(R u65 Z32 65)⟩,⟨Z1052,Z5083,Z1052,Z1052⟩,⟨Z2133,(R Z6132 u98 98),Z2133,Z2133⟩,⟨(R u127 Z3153 127),(R (R (R Z6907 u70 70) u82 82) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4488,(R Z7631 u116 116),(R u79 Z344 79)⟩,⟨Z1274,Z5295,Z1274,Z1274⟩,⟨Z2355,(R (R Z6363 u88 88) u98 98),Z2355,Z2355⟩,⟨Z3319,(R (R Z7039 u82 82) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z622 15),Z4772,(R Z7793 u110 110),(R u15 Z622 15)⟩,⟨(R u32 Z1412 32),(R Z5450 u112 112),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2669,(R Z6568 u98 98),Z2669,Z2669⟩,⟨Z3637,(R Z7142 u116 116),Z3637,Z3637⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z4939 u76 76),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u32 Z1624 32),(R Z5974 u88 88),(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u113 Z2958 113),(R Z6763 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3875,(R (R Z7244 u82 82) u110 110),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4248,(R (R Z7518 u88 88) u110 110),(R u1 Z104 1)⟩,⟨Z1082,Z5136,Z1082,Z1082⟩,⟨Z2166,(R (R Z6180 u82 82) u88 88),Z2166,Z2166⟩,⟨(R u118 Z3208 118),(R Z6937 u70 70),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u1 Z426 1),Z4640,(R (R Z7662 u44 44) u101 101),(R u1 Z426 1)⟩,⟨(R u26 Z1297 26),Z5314,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6414,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3432,(R Z7068 u88 88),Z3432,Z3432⟩⟩,⟨⟨Z691,Z4801,Z691,Z691⟩,⟨Z1479,(R Z5643 u112 112),Z1479,Z1479⟩,⟨(R u118 (R u102 Z2789 102) 118),(R (R Z6620 u101 101) u116 116),(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩,⟨Z3701,(R Z7177 u82 82),Z3701,Z3701⟩⟩,⟨⟨Z948,(R Z4965 u76 76),Z948,Z948⟩,⟨Z1791,(R Z6020 u116 116),Z1791,Z1791⟩,⟨Z3012,(R (R Z6802 u88 88) u110 110),Z3012,Z3012⟩,⟨Z3998,(R Z7282 u82 82),Z3998,Z3998⟩⟩⟩,⟨⟨⟨Z179,(R Z4300 u112 112),(R (R (R Z7541 u44 44) u88 88) u101 101),Z179⟩,⟨Z1168,Z5191,Z1168,Z1168⟩,⟨Z2224,(R (R Z6216 u44 44) u82 82),Z2224,Z2224⟩,⟨(R u127 Z3248 127),(R (R Z6961 u70 70) u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z481,Z4692,(R Z7701 u110 110),Z481⟩,⟨Z1356,Z5351,Z1356,Z1356⟩,⟨(R u113 Z2531 113),(R Z6474 u44 44),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3496,Z7095,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z734 15),(R Z4894 u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u32 Z1502 32),(R Z5832 u112 112),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u63 Z2826 63),(R Z6700 u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3758,(R (R Z7202 u82 82) u88 88),Z3758,Z3758⟩⟩,⟨⟨Z973,(R Z5039 u76 76),Z973,Z973⟩,⟨(R Z1896 u38 38),(R Z6055 u70 70),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3061 127),(R Z6836 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z4048,Z7332,Z4048,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4128,(R Z7440 u110 110),(R u65 Z19 65)⟩,⟨Z1004,Z5066,Z1004,Z1004⟩,⟨Z2105,(R Z6100 u70 70),Z2105,Z2105⟩,⟨(R Z3118 u116 116),(R (R Z6887 u70 70) u88 88),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u15 Z308 15),Z4422,Z7587,(R u15 Z308 15)⟩,⟨Z1195,Z5241,Z1195,Z1195⟩,⟨Z2301,Z6304,Z2301,Z2301⟩,⟨(R u63 Z3269 63),(R (R Z7000 u70 70) u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4747 u76 76) u112 112),(R (R (R Z7759 u44 44) u98 98) u110 110),(R u79 Z557 79)⟩,⟨(R u26 Z1397 26),(R Z5408 u112 112),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2598 49),(R Z6547 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3596,(R Z7123 u44 44),Z3596,Z3596⟩⟩,⟨⟨Z758,(R Z4922 u76 76),Z758,Z758⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5865 u112 112),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u118 (R u104 Z2899 104) 118),(R Z6744 u110 110),(R u118 (R u104 Z2899 104) 118),(R u118 (R u104 Z2899 104) 118)⟩,⟨Z3848,(R Z7227 u82 82),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4196,(R Z7500 u88 88),(R u1 Z37 1)⟩,⟨Z1063,Z5087,Z1063,Z1063⟩,⟨Z2141,Z6148,Z2141,Z2141⟩,⟨(R u127 Z3164 127),(R (R (R Z6912 u44 44) u70 70) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z356,(R Z4500 u112 112),(R Z7639 u110 110),Z356⟩,⟨(R Z1283 u90 90),Z5300,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2364,(R Z6380 u88 88),Z2364,Z2364⟩,⟨Z3324,(R (R Z7043 u82 82) u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z647 79),Z4782,(R (R (R Z7808 u44 44) u101 101) u110 110),(R u79 Z647 79)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5491,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u49 Z2719 49),(R Z6584 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3654,(R Z7158 u44 44),Z3654,Z3654⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4947 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z5990 u98 98),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨Z2977,(R Z6779 u88 88),Z2977,Z2977⟩,⟨Z3880,(R (R Z7251 u82 82) u98 98),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4262,(R (R (R Z7523 u88 88) u98 98) u101 101),(R u65 Z118 65)⟩,⟨Z1090,(R Z5174 u112 112),Z1090,Z1090⟩,⟨(R (R Z2184 u98 98) u110 110),(R Z6190 u82 82),(R (R Z2184 u98 98) u110 110),(R (R Z2184 u98 98) u110 110)⟩,⟨(R u118 Z3218 118),(R (R Z6943 u70 70) u116 116),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u65 Z441 65),Z4653,(R (R Z7678 u44 44) u110 110),(R u65 Z441 65)⟩,⟨(R u26 Z1301 26),Z5321,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6438 u116 116),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3437,(R Z7074 u101 101),Z3437,Z3437⟩⟩,⟨⟨Z703,Z4810,Z703,Z703⟩,⟨Z1483,(R Z5649 u112 112),Z1483,Z1483⟩,⟨(R u118 (R u102 Z2793 102) 118),(R Z6659 u110 110),(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩,⟨Z3716,(R (R Z7185 u82 82) u116 116),Z3716,Z3716⟩⟩,⟨⟨Z952,(R Z4989 u76 76),Z952,Z952⟩,⟨(R Z1813 u100 100),(R Z6032 u70 70),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z3016 u90 90),(R Z6815 u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩,⟨Z4024,(R (R (R Z7287 u82 82) u110 110) u116 116),Z4024,Z4024⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4308,(R (R Z7554 u88 88) u116 116),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1177 u88 88),Z5196,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2231,(R (R Z6224 u82 82) u116 116),Z2231,Z2231⟩,⟨(R u127 Z3252 127),(R Z6973 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4704,(R (R Z7723 u44 44) u110 110),(R Z507 u76 76)⟩,⟨(R Z1366 u31 31),Z5360,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u113 Z2535 113),Z6492,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3517,(R Z7102 u44 44),Z3517,Z3517⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4898 u112 112),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u26 Z1507 26),(R Z5839 u112 112),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u127 Z2841 127),(R Z6713 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3762,(R (R Z7206 u82 82) u88 88),Z3762,Z3762⟩⟩,⟨⟨Z977,(R (R Z5043 u76 76) u112 112),Z977,Z977⟩,⟨(R Z2001 u40 40),(R (R Z6062 u70 70) u98 98),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3075,(R (R Z6843 u44 44) u98 98),Z3075,Z3075⟩,⟨(R Z4060 u76 76),(R (R Z7374 u101 101) u116 116),(R Z4060 u76 76),(R Z4060 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4142,(R (R Z7448 u44 44) u98 98),(R u65 Z23 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5071,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2112,Z6112,Z2112,Z2112⟩,⟨(R Z3122 u116 116),(R (R Z6896 u44 44) u70 70),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u15 Z320 15),Z4450,(R Z7600 u44 44),(R u15 Z320 15)⟩,⟨(R u32 Z1199 32),Z5246,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R (R Z2342 u101 101) u110 110),(R Z6332 u44 44),(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R Z7022 u44 44) u70 70),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z586,Z4752,(R (R Z7765 u98 98) u110 110),Z586⟩,⟨(R u32 Z1401 32),(R Z5412 u112 112),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u113 Z2634 113),(R (R Z6554 u98 98) u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3616,(R Z7128 u98 98),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z762 15),(R Z4930 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1551 u90 90),(R Z5870 u112 112),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2940 113),(R (R Z6750 u82 82) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3861,(R (R Z7234 u82 82) u110 110),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4224,(R (R Z7504 u88 88) u101 101),(R u1 Z42 1)⟩,⟨Z1072,Z5100,Z1072,Z1072⟩,⟨Z2145,(R Z6156 u110 110),Z2145,Z2145⟩,⟨Z3177,(R (R Z6918 u70 70) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R Z379 u40 40),Z4508,(R Z7646 u98 98),(R Z379 u40 40)⟩,⟨(R u26 Z1289 26),Z5305,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R Z2373 u38 38),(R (R Z6388 u88 88) u110 110),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3375,(R (R Z7049 u82 82) u110 110),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z658 79),Z4787,(R Z7836 u44 44),(R u79 Z658 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5503 u112 112),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6592 u116 116),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3666,(R (R Z7164 u44 44) u116 116),Z3666,Z3666⟩⟩,⟨⟨(R u26 Z875 26),(R Z4951 u76 76),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5996,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2986,(R Z6793 u88 88),Z2986,Z2986⟩,⟨Z3886,(R (R Z7256 u82 82) u98 98),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4282,(R (R (R Z7528 u88 88) u98 98) u116 116),(R u65 Z129 65)⟩,⟨Z1129,(R Z5183 u112 112),Z1129,Z1129⟩,⟨Z2189,(R (R Z6196 u82 82) u98 98),Z2189,Z2189⟩,⟨(R u63 Z3234 63),(R (R Z6948 u70 70) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4664,(R Z7686 u116 116),(R u65 Z450 65)⟩,⟨(R u26 Z1305 26),Z5326,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u49 Z2518 49),(R Z6454 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3458,(R Z7084 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R Z720 u110 110),Z4846,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1493,(R Z5702 u112 112),Z1493,Z1493⟩,⟨(R u118 Z2797 118),(R (R Z6675 u44 44) u110 110),(R u118 Z2797 118),(R u118 Z2797 118)⟩,⟨Z3724,(R Z7190 u82 82),Z3724,Z3724⟩⟩,⟨⟨Z964,(R Z5000 u76 76),Z964,Z964⟩,⟨(R u36 Z1821 36),(R Z6038 u70 70),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u63 Z3025 63),Z6820,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z4032,(R Z7299 u101 101),Z4032,Z4032⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4322,(R (R Z7560 u44 44) u88 88),(R u1 Z200 1)⟩,⟨Z1183,(R Z5204 u112 112),Z1183,Z1183⟩,⟨Z2238,Z6246,Z2238,Z2238⟩,⟨(R u127 Z3256 127),(R (R Z6982 u70 70) u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4712 u112 112),(R Z7729 u110 110),(R (R Z511 u76 76) u90 90)⟩,⟨Z1375,Z5394,Z1375,Z1375⟩,⟨(R u113 Z2539 113),(R Z6503 u101 101),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3536,(R Z7108 u98 98),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z745 79),Z4903,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u32 (R u26 Z1512 26) 32),(R Z5847 u112 112),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u127 Z2850 127),(R (R Z6721 u70 70) u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3774,(R (R (R Z7212 u82 82) u88 88) u116 116),Z3774,Z3774⟩⟩,⟨⟨Z981,(R (R Z5047 u76 76) u112 112),Z981,Z981⟩,⟨(R u104 Z2013 104),(R Z6068 u70 70),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z3092 u44 44),(R Z6851 u44 44),(R Z3092 u44 44),(R Z3092 u44 44)⟩,⟨(R Z4076 u76 76),(R Z7400 u88 88),(R Z4076 u76 76),(R Z4076 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4176 u112 112),(R (R Z7464 u101 101) u110 110),(R u65 Z27 65)⟩,⟨Z1026,Z5076,Z1026,Z1026⟩,⟨Z2121,Z6127,Z2121,Z2121⟩,⟨(R u63 Z3128 63),(R (R (R Z6903 u70 70) u82 82) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4464,(R (R Z7624 u44 44) u116 116),(R u79 Z335 79)⟩,⟨Z1205,Z5256,Z1205,Z1205⟩,⟨Z2349,(R Z6354 u88 88),Z2349,Z2349⟩,⟨(R u127 Z3295 127),(R (R Z7030 u44 44) u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4766,(R (R Z7787 u44 44) u110 110),(R Z590 u44 44)⟩,⟨(R u32 (R u26 Z1407 26) 32),Z5416,(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R u36 Z2664 36),(R (R Z6559 u98 98) u116 116),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3620,(R (R Z7133 u98 98) u110 110),Z3620,Z3620⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4934 u76 76),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5960,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2952 113),(R (R Z6754 u82 82) u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3866,(R Z7239 u82 82),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4240 u112 112),(R (R Z7509 u88 88) u116 116),(R u65 Z63 65)⟩,⟨Z1077,Z5125,Z1077,Z1077⟩,⟨Z2155,(R Z6170 u82 82),Z2155,Z2155⟩,⟨(R Z3199 u54 54),(R Z6933 u70 70),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z406,Z4628,(R Z7651 u98 98),Z406⟩,⟨(R u26 Z1293 26),(R Z5309 u112 112),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6400 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3395,Z7057,Z3395,Z3395⟩⟩,⟨⟨Z686,Z4796,(R (R (R Z7843 u44 44) u110 110) u116 116),Z686⟩,⟨(R Z1469 u31 31),Z5507,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u118 (R u102 Z2782 102) 118),(R (R Z6611 u44 44) u101 101),(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩,⟨Z3683,(R Z7171 u116 116),Z3683,Z3683⟩⟩,⟨⟨Z917,(R Z4961 u76 76),Z917,Z917⟩,⟨(R Z1737 u38 38),(R Z6012 u44 44),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z3002,(R Z6797 u88 88),Z3002,Z3002⟩,⟨Z3984,(R (R (R Z7267 u44 44) u82 82) u101 101),Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4292,(R (R Z7534 u44 44) u88 88),(R u36 Z159 36)⟩,⟨(R Z1153 u31 31),(R Z5187 u112 112),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2217,(R (R Z6203 u82 82) u101 101),Z2217,Z2217⟩,⟨(R u63 Z3239 63),(R (R (R Z6955 u70 70) u88 88) u110 110),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4678 u112 112),(R (R Z7693 u98 98) u110 110),(R u26 Z471 26)⟩,⟨(R u26 Z1311 26),Z5346,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u113 Z2527 113),Z6460,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3488,(R (R Z7090 u44 44) u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z727 15),Z4887,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1497,Z5818,Z1497,Z1497⟩,⟨Z2806,(R Z6687 u44 44),Z2806,Z2806⟩,⟨Z3742,(R (R Z7194 u82 82) u101 101),Z3742,Z3742⟩⟩,⟨⟨Z969,(R Z5033 u76 76),Z969,Z969⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R Z6046 u70 70) u88 88),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u127 Z3050 127),Z6830,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z4040,(R (R Z7315 u44 44) u88 88),Z4040,Z4040⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4352,Z7567,(R u65 Z237 65)⟩,⟨(R u32 Z1187 32),Z5209,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z6264 u101 101),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨(R u127 Z3260 127),(R (R Z6987 u44 44) u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4724,(R (R Z7737 u98 98) u110 110),(R u15 Z518 15)⟩,⟨Z1387,(R Z5399 u112 112),Z1387,Z1387⟩,⟨(R u49 Z2544 49),(R Z6519 u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3564,(R Z7113 u44 44),Z3564,Z3564⟩⟩,⟨⟨(R u79 Z749 79),(R Z4909 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u32 Z1516 32),Z5851,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2866,(R (R Z6728 u70 70) u116 116),Z2866,Z2866⟩,⟨Z3823,(R (R Z7217 u82 82) u98 98),Z3823,Z3823⟩⟩,⟨⟨Z985,(R (R Z5052 u76 76) u112 112),Z985,Z985⟩,⟨(R u104 Z2066 104),(R (R Z6082 u44 44) u70 70),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z3097 u44 44),(R Z6870 u110 110),(R Z3097 u44 44),(R Z3097 u44 44)⟩,⟨(R Z4100 u76 76),(R (R Z7406 u44 44) u88 88),(R Z4100 u76 76),(R Z4100 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4118 u76 76),(R Z7420 u116 116),(R u1 Z9 1)⟩,⟨Z990,Z5057,Z990,Z990⟩,⟨Z2095,(R (R Z6092 u70 70) u116 116),Z2095,Z2095⟩,⟨Z3110,(R Z6880 u110 110),Z3110,Z3110⟩⟩,⟨⟨(R Z271 u38 38),Z4364,(R Z7583 u44 44),(R Z271 u38 38)⟩,⟨Z1192,Z5220,Z1192,Z1192⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z6292,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨(R u63 Z3266 63),(R (R (R Z6996 u44 44) u70 70) u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4735 u76 76),(R (R Z7755 u98 98) u110 110),(R u79 Z551 79)⟩,⟨Z1393,Z5405,Z1393,Z1393⟩,⟨(R u118 (R u113 Z2572 113) 118),(R (R Z6538 u98 98) u101 101),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3589,Z7119,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z754 79),(R Z4919 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1535,Z5860,Z1535,Z1535⟩,⟨(R Z2884 u40 40),Z6737,(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3831,(R (R Z7223 u82 82) u110 110),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4190,(R Z7492 u88 88),(R u65 Z34 65)⟩,⟨Z1053,(R Z5084 u112 112),Z1053,Z1053⟩,⟨Z2134,Z6136,Z2134,Z2134⟩,⟨(R u127 Z3154 127),(R (R Z6908 u70 70) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4490,(R Z7633 u98 98),(R u79 Z346 79)⟩,⟨Z1277,Z5296,Z1277,Z1277⟩,⟨Z2358,(R Z6366 u88 88),Z2358,Z2358⟩,⟨Z3320,(R Z7040 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z634 15),Z4777,(R Z7795 u116 116),(R u15 Z634 15)⟩,⟨(R u32 Z1413 32),Z5451,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2700,(R Z6571 u101 101),Z2700,Z2700⟩,⟨Z3639,Z7144,Z3639,Z3639⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4944 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u32 (R Z1627 u31 31) 32),Z5980,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨Z2961,(R Z6765 u88 88),Z2961,Z2961⟩,⟨Z3876,(R (R Z7245 u82 82) u116 116),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4250,(R (R Z7519 u88 88) u116 116),(R u65 Z115 65)⟩,⟨Z1084,Z5137,Z1084,Z1084⟩,⟨Z2172,(R Z6184 u82 82),Z2172,Z2172⟩,⟨Z3210,(R (R Z6938 u70 70) u101 101),Z3210,Z3210⟩⟩,⟨⟨(R u65 Z434 65),Z4644,(R Z7673 u44 44),(R u65 Z434 65)⟩,⟨(R u26 Z1298 26),Z5315,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6420 u101 101),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3433,Z7070,Z3433,Z3433⟩⟩,⟨⟨Z692,Z4806,Z692,Z692⟩,⟨Z1480,Z5646,Z1480,Z1480⟩,⟨(R u118 Z2790 118),(R Z6627 u101 101),(R u118 Z2790 118),(R u118 Z2790 118)⟩,⟨Z3703,(R (R Z7178 u82 82) u98 98),Z3703,Z3703⟩⟩,⟨⟨Z949,(R Z4984 u76 76),Z949,Z949⟩,⟨Z1808,Z6027,Z1808,Z1808⟩,⟨(R Z3013 u90 90),(R (R Z6803 u88 88) u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z4000,(R (R (R Z7283 u44 44) u82 82) u110 110),Z4000,Z4000⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4302,(R (R (R Z7543 u88 88) u101 101) u116 116),(R Z188 u76 76)⟩,⟨Z1171,Z5192,Z1171,Z1171⟩,⟨Z2225,(R (R Z6219 u82 82) u110 110),Z2225,Z2225⟩,⟨(R u127 Z3249 127),(R Z6970 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z492,(R Z4694 u112 112),(R Z7702 u116 116),Z492⟩,⟨(R Z1362 u31 31),Z5356,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u113 Z2532 113),(R Z6476 u44 44),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3498,Z7096,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z735 15),Z4895,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u32 Z1503 32),(R Z5833 u112 112),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u127 Z2834 127),(R Z6706 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3759,(R (R Z7203 u82 82) u88 88),Z3759,Z3759⟩⟩,⟨⟨Z974,(R Z5040 u76 76),Z974,Z974⟩,⟨Z1897,(R Z6056 u70 70),Z1897,Z1897⟩,⟨(R u127 Z3062 127),Z6838,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R Z4052 u76 76),(R Z7340 u116 116),(R Z4052 u76 76),(R Z4052 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4130,Z7443,(R u65 Z20 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5068,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2107,(R Z6103 u82 82),Z2107,Z2107⟩,⟨(R Z3119 u116 116),(R Z6889 u70 70),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z309 15),Z4424,(R (R Z7589 u98 98) u101 101),(R u15 Z309 15)⟩,⟨(R u32 Z1196 32),(R Z5243 u112 112),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2303,(R Z6310 u98 98),Z2303,Z2303⟩,⟨(R u63 Z3270 63),(R (R Z7004 u44 44) u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4748 u76 76),(R (R (R Z7760 u44 44) u98 98) u116 116),(R Z562 u76 76)⟩,⟨(R u26 Z1398 26),Z5409,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2610 49),(R Z6548 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3613,(R Z7124 u110 110),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z759 15),(R Z4924 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5867,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2912,(R Z6745 u116 116),Z2912,Z2912⟩,⟨Z3854,(R (R Z7228 u82 82) u98 98),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4202,(R Z7501 u88 88),(R u1 Z38 1)⟩,⟨Z1064,Z5094,Z1064,Z1064⟩,⟨Z2142,(R Z6150 u44 44),Z2142,Z2142⟩,⟨(R u127 Z3165 127),(R (R (R Z6913 u70 70) u82 82) u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z365,Z4502,(R Z7640 u116 116),Z365⟩,⟨(R Z1285 u90 90),Z5301,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2367,(R (R Z6382 u44 44) u88 88),Z2367,Z2367⟩,⟨Z3326,(R Z7044 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z648 79),Z4783,(R (R Z7814 u101 101) u110 110),(R u79 Z648 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5493,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2724 u54 54),(R Z6587 u110 110),(R Z2724 u54 54),(R Z2724 u54 54)⟩,⟨Z3656,(R Z7159 u110 110),Z3656,Z3656⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4948 u76 76) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z5991 u98 98),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u26 Z2978 26),(R Z6783 u98 98),(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3881,(R (R (R Z7252 u44 44) u82 82) u98 98),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4264,(R (R Z7525 u88 88) u98 98),(R u65 Z126 65)⟩,⟨Z1093,Z5175,Z1093,Z1093⟩,⟨(R Z2185 u110 110),(R Z6192 u82 82),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u118 Z3221 118),(R Z6945 u70 70),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u65 Z446 65),Z4656,(R (R Z7679 u44 44) u116 116),(R u65 Z446 65)⟩,⟨(R u26 Z1302 26),(R Z5323 u112 112),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u49 Z2509 49),(R Z6440 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3439,(R Z7079 u116 116),Z3439,Z3439⟩⟩,⟨⟨Z709,Z4811,Z709,Z709⟩,⟨Z1490,Z5650,Z1490,Z1490⟩,⟨(R u118 Z2794 118),(R Z6660 u110 110),(R u118 Z2794 118),(R u118 Z2794 118)⟩,⟨Z3718,(R Z7187 u82 82),Z3718,Z3718⟩⟩,⟨⟨Z953,(R Z4990 u76 76),Z953,Z953⟩,⟨(R Z1814 u100 100),(R (R Z6034 u70 70) u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z3017 u90 90),Z6817,(R Z3017 u90 90),(R Z3017 u90 90)⟩,⟨Z4026,(R (R Z7289 u82 82) u110 110),Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4310,(R Z7556 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1179 u88 88),Z5201,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2235,(R Z6231 u82 82),Z2235,Z2235⟩,⟨(R u127 Z3253 127),(R (R Z6977 u44 44) u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4706,(R (R Z7724 u44 44) u116 116),(R (R Z508 u76 76) u90 90)⟩,⟨Z1369,Z5361,Z1369,Z1369⟩,⟨(R u113 Z2536 113),(R Z6494 u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3519,(R Z7104 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z742 79),(R Z4899 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1509,(R Z5843 u112 112),Z1509,Z1509⟩,⟨(R u127 Z2846 127),(R (R Z6714 u70 70) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3763,(R (R Z7209 u82 82) u88 88),Z3763,Z3763⟩⟩,⟨⟨Z978,(R Z5044 u76 76),Z978,Z978⟩,⟨(R Z2002 u40 40),(R (R Z6063 u70 70) u98 98),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3080,(R (R Z6844 u98 98) u110 110),Z3080,Z3080⟩,⟨(R Z4062 u76 76),(R (R Z7389 u44 44) u116 116),(R Z4062 u76 76),(R Z4062 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4164,(R (R Z7450 u98 98) u116 116),(R u65 Z24 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z5072,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2113,(R Z6116 u88 88),Z2113,Z2113⟩,⟨(R Z3123 u116 116),(R Z6900 u70 70),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4454 u112 112),Z7604,(R u79 Z328 79)⟩,⟨(R u32 Z1200 32),Z5251,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R Z2343 u101 101) u110 110),(R Z6335 u110 110),(R (R Z2343 u101 101) u110 110),(R (R Z2343 u101 101) u110 110)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7026 u70 70),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4753,(R (R Z7767 u98 98) u116 116),(R Z587 u44 44)⟩,⟨Z1404,(R Z5413 u112 112),Z1404,Z1404⟩,⟨(R u113 Z2635 113),(R (R Z6555 u98 98) u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3617,(R (R Z7129 u98 98) u101 101),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z763 15),(R Z4931 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5871 u112 112),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2943 113),(R Z6751 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3862,(R (R Z7235 u82 82) u116 116),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4228,(R Z7506 u88 88),(R u1 Z43 1)⟩,⟨Z1074,Z5101,Z1074,Z1074⟩,⟨Z2146,(R Z6158 u116 116),Z2146,Z2146⟩,⟨Z3189,(R (R Z6922 u70 70) u98 98),Z3189,Z3189⟩⟩,⟨⟨(R u104 Z386 104),Z4510,(R (R Z7647 u44 44) u98 98),(R u104 Z386 104)⟩,⟨(R u26 Z1290 26),Z5306,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2401,(R (R Z6390 u88 88) u116 116),Z2401,Z2401⟩,⟨Z3378,(R (R Z7050 u82 82) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z659 79),Z4792,(R (R Z7837 u110 110) u116 116),(R u79 Z659 79)⟩,⟨Z1447,(R Z5504 u112 112),Z1447,Z1447⟩,⟨(R u113 Z2739 113),Z6599,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3668,(R Z7166 u44 44),Z3668,Z3668⟩⟩,⟨⟨(R u26 Z881 26),(R Z4953 u76 76),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5999 u101 101),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2992,(R Z6794 u88 88),Z2992,Z2992⟩,⟨(R Z3976 u76 76),(R (R Z7260 u44 44) u82 82),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4284,(R (R Z7530 u88 88) u98 98),(R u65 Z130 65)⟩,⟨Z1130,Z5184,Z1130,Z1130⟩,⟨(R Z2211 u44 44),(R Z6198 u82 82),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3235 63),(R (R (R Z6949 u70 70) u88 88) u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4668,(R Z7688 u98 98),(R u65 Z452 65)⟩,⟨(R u26 Z1306 26),Z5340,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u49 Z2524 49),(R Z6455 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,(R (R Z7085 u88 88) u98 98),Z3460,Z3460⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R Z4879 u112 112),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1494,(R Z5704 u112 112),Z1494,Z1494⟩,⟨(R u118 (R u102 Z2798 102) 118),(R (R Z6676 u44 44) u110 110),(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩,⟨Z3733,(R Z7191 u82 82),Z3733,Z3733⟩⟩,⟨⟨Z965,(R Z5001 u76 76),Z965,Z965⟩,⟨(R u36 Z1822 36),(R Z6040 u70 70),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z3037 63),(R Z6824 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R Z4034 u112 112),(R Z7308 u88 88),(R Z4034 u112 112),(R Z4034 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4344,(R (R (R Z7561 u88 88) u110 110) u116 116),(R u1 Z201 1)⟩,⟨(R u32 Z1184 32),Z5205,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2240,Z6250,Z2240,Z2240⟩,⟨(R u127 Z3257 127),(R Z6983 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z512,(R Z4716 u112 112),(R Z7731 u116 116),Z512⟩,⟨Z1376,Z5395,Z1376,Z1376⟩,⟨(R u113 Z2540 113),(R Z6504 u101 101),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3538,Z7109,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z746 79),(R Z4904 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u32 (R u26 Z1513 26) 32),(R Z5848 u112 112),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u127 Z2852 127),(R Z6722 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3793,(R (R Z7214 u82 82) u88 88),Z3793,Z3793⟩⟩,⟨⟨Z982,(R Z5049 u76 76),Z982,Z982⟩,⟨(R Z2029 u101 101),(R (R Z6071 u70 70) u101 101),(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R Z3094 u44 44),(R Z6852 u110 110),(R Z3094 u44 44),(R Z3094 u44 44)⟩,⟨(R Z4092 u76 76),(R (R Z7401 u88 88) u98 98),(R Z4092 u76 76),(R Z4092 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4180,(R (R Z7465 u101 101) u116 116),(R u65 Z28 65)⟩,⟨Z1046,Z5080,Z1046,Z1046⟩,⟨Z2125,Z6128,Z2125,Z2125⟩,⟨(R u63 Z3140 63),(R (R Z6904 u70 70) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4466,(R Z7626 u44 44),(R u79 Z340 79)⟩,⟨Z1235,(R Z5288 u112 112),Z1235,Z1235⟩,⟨Z2351,(R Z6355 u88 88),Z2351,Z2351⟩,⟨(R (R Z3316 u96 96) u112 112),(R (R (R Z7031 u70 70) u110 110) u116 116),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R Z591 u44 44),Z4768,(R (R Z7788 u44 44) u116 116),(R Z591 u44 44)⟩,⟨(R u26 Z1408 26),Z5417,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2665,(R (R Z6560 u98 98) u116 116),Z2665,Z2665⟩,⟨Z3632,(R (R Z7134 u98 98) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z767 15),(R Z4935 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u32 Z1617 32),(R Z5964 u82 82),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u113 Z2953 113),(R Z6755 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3868,(R (R Z7240 u82 82) u101 101),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u82 82) u98 98),Z4242,(R Z7511 u88 88),(R (R (R Z87 u70 70) u82 82) u98 98)⟩,⟨Z1078,Z5126,Z1078,Z1078⟩,⟨Z2156,(R Z6174 u82 82),Z2156,Z2156⟩,⟨Z3200,(R Z6934 u70 70),Z3200,Z3200⟩⟩,⟨⟨(R u1 Z415 1),Z4632,(R Z7655 u44 44),(R u1 Z415 1)⟩,⟨(R u26 Z1294 26),Z5310,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6404,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3397,(R Z7058 u98 98),Z3397,Z3397⟩⟩,⟨⟨Z688,Z4797,(R (R Z7845 u44 44) u110 110),Z688⟩,⟨(R Z1470 u31 31),Z5508,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u118 Z2783 118),(R (R Z6612 u44 44) u101 101),(R u118 Z2783 118),(R u118 Z2783 118)⟩,⟨Z3684,(R Z7173 u82 82),Z3684,Z3684⟩⟩,⟨⟨Z922,(R (R Z4962 u76 76) u112 112),Z922,Z922⟩,⟨Z1765,(R Z6015 u110 110),Z1765,Z1765⟩,⟨Z3003,(R (R Z6798 u88 88) u101 101),Z3003,Z3003⟩,⟨Z3986,(R (R (R Z7269 u82 82) u101 101) u116 116),Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4294,(R (R Z7535 u88 88) u110 110),(R u36 Z160 36)⟩,⟨(R Z1154 u31 31),(R Z5188 u112 112),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2218,(R (R Z6204 u82 82) u101 101),Z2218,Z2218⟩,⟨(R u63 Z3241 63),(R (R (R Z6956 u70 70) u88 88) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z472,(R Z4680 u112 112),(R (R Z7694 u98 98) u116 116),Z472⟩,⟨Z1341,(R Z5348 u112 112),Z1341,Z1341⟩,⟨(R u113 Z2528 113),(R Z6463 u101 101),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3489,(R (R Z7091 u88 88) u110 110),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z728 15),Z4888,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1499,(R Z5819 u112 112),Z1499,Z1499⟩,⟨(R u63 Z2814 63),(R Z6688 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3745,(R (R Z7197 u44 44) u82 82),Z3745,Z3745⟩⟩,⟨⟨Z970,(R Z5035 u76 76),Z970,Z970⟩,⟨(R Z1892 u38 38),(R (R Z6048 u70 70) u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z3051 127),Z6833,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z4042,(R (R Z7317 u88 88) u116 116),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u101 101),(R Z4354 u112 112),(R Z7573 u44 44),(R (R Z244 u70 70) u101 101)⟩,⟨Z1188,Z5215,Z1188,Z1188⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z6280 u110 110),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3261 127),(R (R Z6988 u70 70) u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4728,(R Z7740 u98 98),(R u15 Z519 15)⟩,⟨Z1388,Z5400,Z1388,Z1388⟩,⟨(R u49 Z2545 49),(R Z6524 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3566,(R Z7114 u110 110),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z750 79),(R Z4914 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u26 Z1517 26),Z5852,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2877,(R Z6731 u82 82),Z2877,Z2877⟩,⟨Z3826,(R Z7218 u82 82),Z3826,Z3826⟩⟩,⟨⟨Z986,(R (R Z5053 u76 76) u112 112),Z986,Z986⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z6083 u44 44) u70 70),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z3100,Z6873,Z3100,Z3100⟩,⟨(R (R Z4108 u76 76) u112 112),(R (R Z7408 u88 88) u116 116),(R (R Z4108 u76 76) u112 112),(R (R Z4108 u76 76) u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4120 u76 76),Z7423,(R u1 Z12 1)⟩,⟨Z995,Z5058,Z995,Z995⟩,⟨Z2096,(R Z6098 u70 70),Z2096,Z2096⟩,⟨Z3113,(R Z6882 u116 116),Z3113,Z3113⟩⟩,⟨⟨(R Z272 u38 38),Z4366,(R Z7584 u110 110),(R Z272 u38 38)⟩,⟨(R u32 Z1193 32),Z5221,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2295,(R Z6294 u88 88),Z2295,Z2295⟩,⟨(R u63 Z3267 63),(R (R (R Z6997 u70 70) u98 98) u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4736 u76 76),(R (R Z7756 u98 98) u116 116),(R u79 Z555 79)⟩,⟨Z1394,Z5406,Z1394,Z1394⟩,⟨Z2594,(R (R Z6539 u98 98) u101 101),Z2594,Z2594⟩,⟨Z3591,(R Z7120 u101 101),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z755 79),(R Z4920 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1536,(R Z5863 u112 112),Z1536,Z1536⟩,⟨(R (R Z2885 u40 40) u54 54),(R Z6738 u98 98),(R (R Z2885 u40 40) u54 54),(R (R Z2885 u40 40) u54 54)⟩,⟨Z3832,(R (R Z7224 u82 82) u116 116),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z35,Z4192,(R (R Z7496 u44 44) u88 88),Z35⟩,⟨Z1057,Z5085,Z1057,Z1057⟩,⟨Z2135,(R Z6139 u101 101),Z2135,Z2135⟩,⟨(R u127 Z3162 127),(R (R (R Z6909 u70 70) u82 82) u101 101),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z349,Z4494,Z7634,Z349⟩,⟨Z1280,Z5297,Z1280,Z1280⟩,⟨Z2360,(R Z6368 u88 88),Z2360,Z2360⟩,⟨Z3322,(R Z7041 u82 82),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z645 79),(R Z4780 u112 112),(R (R Z7804 u101 101) u110 110),(R u79 Z645 79)⟩,⟨Z1429,Z5486,Z1429,Z1429⟩,⟨(R u49 Z2712 49),(R Z6572 u101 101),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3641,(R (R Z7147 u44 44) u101 101),Z3641,Z3641⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4945 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u32 (R Z1628 u31 31) 32),Z5984,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨Z2965,Z6767,Z2965,Z2965⟩,⟨Z3878,(R Z7247 u82 82),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4254,(R Z7521 u88 88),(R u65 Z116 65)⟩,⟨Z1087,(R Z5168 u112 112),Z1087,Z1087⟩,⟨Z2178,(R Z6186 u82 82),Z2178,Z2178⟩,⟨(R u118 Z3212 118),(R (R Z6941 u44 44) u70 70),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u65 Z437 65),Z4648,(R Z7674 u110 110),(R u65 Z437 65)⟩,⟨(R u26 Z1299 26),Z5319,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2477 u44 44),(R Z6430 u44 44),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3434,Z7071,Z3434,Z3434⟩⟩,⟨⟨Z694,Z4807,Z694,Z694⟩,⟨Z1481,(R Z5647 u112 112),Z1481,Z1481⟩,⟨(R u118 (R u102 Z2791 102) 118),(R Z6628 u101 101),(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩,⟨Z3706,(R (R Z7180 u82 82) u101 101),Z3706,Z3706⟩⟩,⟨⟨Z950,(R (R Z4987 u76 76) u112 112),Z950,Z950⟩,⟨Z1809,Z6028,Z1809,Z1809⟩,⟨(R Z3014 u90 90),(R Z6805 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩,⟨Z4002,(R (R (R Z7284 u44 44) u82 82) u116 116),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4304,(R (R Z7552 u44 44) u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z1174,Z5193,Z1174,Z1174⟩,⟨Z2229,(R (R Z6220 u82 82) u110 110),Z2229,Z2229⟩,⟨(R u127 Z3250 127),(R Z6971 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z503,(R Z4696 u112 112),(R (R Z7709 u101 101) u116 116),Z503⟩,⟨(R Z1363 u31 31),Z5358,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u113 Z2533 113),(R Z6482 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3500,(R Z7097 u98 98),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z737 15),Z4896,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u32 Z1504 32),(R Z5834 u112 112),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u127 Z2837 127),(R Z6707 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3760,(R (R Z7204 u82 82) u88 88),Z3760,Z3760⟩⟩,⟨⟨Z975,(R Z5041 u76 76),Z975,Z975⟩,⟨Z1977,(R Z6058 u70 70),Z1977,Z1977⟩,⟨(R u127 Z3063 127),(R (R Z6840 u98 98) u101 101),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R Z4056 u76 76),Z7352,(R Z4056 u76 76),(R Z4056 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4138,(R Z7444 u98 98),(R u65 Z21 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5069 u112 112),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2108,(R Z6104 u82 82),Z2108,Z2108⟩,⟨Z3120,(R Z6890 u70 70),Z3120,Z3120⟩⟩,⟨⟨(R u15 Z315 15),Z4440,(R (R Z7592 u44 44) u98 98),(R u15 Z315 15)⟩,⟨(R u32 Z1197 32),Z5244,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2318,(R Z6312 u98 98),Z2318,Z2318⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7006 u70 70) u116 116),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z579,(R Z4749 u76 76),(R (R Z7762 u44 44) u98 98),Z579⟩,⟨(R u32 Z1399 32),Z5410,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u113 Z2632 113),(R (R Z6551 u44 44) u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3614,(R Z7125 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z760 15),(R Z4925 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5868,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2920 49),Z6747,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3858,(R Z7229 u82 82),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4204,(R (R Z7502 u88 88) u98 98),(R u1 Z40 1)⟩,⟨Z1070,(R Z5098 u112 112),Z1070,Z1070⟩,⟨Z2143,(R Z6152 u44 44),Z2143,Z2143⟩,⟨(R u127 Z3166 127),(R (R (R Z6914 u70 70) u82 82) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z377 u40 40),Z4504,Z7642,(R Z377 u40 40)⟩,⟨(R Z1286 u90 90),(R Z5303 u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2369 u38 38),(R (R Z6384 u44 44) u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3327,(R Z7047 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z656 79),Z4784,(R (R Z7833 u44 44) u110 110),(R u79 Z656 79)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5496,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6588 u110 110),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3661,Z7162,Z3661,Z3661⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4949 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5992 u98 98),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u26 Z2981 26),Z6784,(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨Z3883,(R (R (R Z7253 u82 82) u98 98) u110 110),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4266,(R (R (R Z7526 u44 44) u88 88) u98 98),(R u65 Z127 65)⟩,⟨(R u118 Z1111 118),Z5177,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨(R (R Z2187 u98 98) u110 110),(R (R Z6194 u82 82) u98 98),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨(R Z3226 u110 110),(R (R Z6946 u70 70) u88 88),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4657 u112 112),(R Z7681 u44 44),(R u65 Z447 65)⟩,⟨(R u26 Z1303 26),Z5324,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u49 Z2510 49),Z6448,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3452,(R Z7082 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R Z718 u70 70),Z4812,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1491,Z5652,Z1491,Z1491⟩,⟨(R u118 (R u102 Z2795 102) 118),(R Z6664 u116 116),(R u118 (R u102 Z2795 102) 118),(R u118 (R u102 Z2795 102) 118)⟩,⟨Z3719,(R (R Z7188 u82 82) u88 88),Z3719,Z3719⟩⟩,⟨⟨Z960,(R Z4997 u76 76),Z960,Z960⟩,⟨(R Z1815 u100 100),(R (R Z6035 u70 70) u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z3018,Z6818,Z3018,Z3018⟩,⟨Z4028,(R (R Z7291 u82 82) u116 116),Z4028,Z4028⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4312,(R (R (R Z7557 u44 44) u88 88) u110 110),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1180 u88 88),Z5202,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2236,(R Z6232 u82 82),Z2236,Z2236⟩,⟨(R u127 Z3254 127),(R (R Z6978 u70 70) u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4708,(R Z7726 u44 44),(R (R Z509 u76 76) u90 90)⟩,⟨Z1370,Z5362,Z1370,Z1370⟩,⟨(R u113 Z2537 113),(R Z6495 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3524,Z7106,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z743 79),Z4901,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1510,Z5844,Z1510,Z1510⟩,⟨(R u127 Z2847 127),(R (R Z6717 u70 70) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3764,(R (R (R Z7210 u44 44) u82 82) u88 88),Z3764,Z3764⟩⟩,⟨⟨Z979,(R Z5045 u76 76),Z979,Z979⟩,⟨(R u104 Z2009 104),(R (R Z6064 u70 70) u98 98),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3084,(R Z6847 u98 98),Z3084,Z3084⟩,⟨(R Z4064 u76 76),(R Z7396 u116 116),(R Z4064 u76 76),(R Z4064 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4170,(R Z7453 u101 101),(R u65 Z25 65)⟩,⟨Z1023,Z5073,Z1023,Z1023⟩,⟨Z2115,Z6120,Z2115,Z2115⟩,⟨Z3124,(R (R Z6901 u70 70) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z331 79),(R Z4456 u112 112),(R Z7611 u101 101),(R u79 Z331 79)⟩,⟨Z1201,(R Z5254 u112 112),Z1201,Z1201⟩,⟨(R Z2344 u110 110),(R Z6340 u116 116),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3291 127),(R (R (R Z7027 u44 44) u70 70) u110 110),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4764 u112 112),(R Z7782 u44 44),(R Z588 u44 44)⟩,⟨(R u32 (R u26 Z1405 26) 32),(R Z5414 u112 112),(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨(R u113 Z2636 113),(R (R Z6556 u98 98) u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3618,(R Z7131 u98 98),Z3618,Z3618⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4932 u76 76),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5872,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2946 113),(R Z6752 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3863,(R Z7237 u82 82),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4232,(R (R Z7507 u44 44) u88 88),(R u1 Z44 1)⟩,⟨Z1075,(R Z5123 u112 112),Z1075,Z1075⟩,⟨Z2153,(R Z6160 u116 116),Z2153,Z2153⟩,⟨Z3196,(R (R Z6929 u70 70) u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u104 Z397 104),Z4512,(R (R Z7648 u98 98) u110 110),(R u104 Z397 104)⟩,⟨(R u26 Z1291 26),(R Z5307 u112 112),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6392 u88 88) u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3380,(R Z7052 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z660 79),Z4794,(R Z7839 u110 110),(R u79 Z660 79)⟩,⟨Z1464,(R Z5505 u112 112),Z1464,Z1464⟩,⟨(R u113 Z2744 113),(R Z6607 u101 101),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3670,(R (R Z7167 u110 110) u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u26 Z882 26),(R Z4959 u76 76),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6000 u101 101),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2994,(R Z6795 u88 88),Z2994,Z2994⟩,⟨Z3978,(R (R Z7262 u82 82) u116 116),Z3978,Z3978⟩⟩⟩,⟨⟨⟨Z141,Z4288,(R (R Z7531 u88 88) u101 101),Z141⟩,⟨Z1141,Z5185,Z1141,Z1141⟩,⟨(R Z2212 u44 44),(R Z6200 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3237 63),(R (R Z6950 u70 70) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z459,Z4672,(R Z7691 u98 98),Z459⟩,⟨(R u26 Z1307 26),Z5344,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u113 Z2525 113),(R Z6456 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3465,(R Z7086 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z4884,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z1495,Z5706,Z1495,Z1495⟩,⟨(R u118 (R u102 Z2799 102) 118),(R (R Z6680 u44 44) u116 116),(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩,⟨Z3735,(R (R Z7192 u82 82) u98 98),Z3735,Z3735⟩⟩,⟨⟨Z966,(R Z5029 u76 76),Z966,Z966⟩,⟨(R u36 Z1828 36),(R Z6042 u70 70),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z3045 127),(R Z6826 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨(R Z4036 u112 112),(R Z7309 u88 88),(R Z4036 u112 112),(R Z4036 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4348,(R (R Z7563 u88 88) u110 110),(R u1 Z213 1)⟩,⟨Z1185,Z5206,Z1185,Z1185⟩,⟨Z2241,(R Z6256 u98 98),Z2241,Z2241⟩,⟨(R u127 Z3258 127),(R (R Z6984 u70 70) u101 101),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4718 u112 112),(R Z7735 u98 98),(R u15 Z513 15)⟩,⟨Z1381,Z5396,Z1381,Z1381⟩,⟨Z2541,Z6512,Z2541,Z2541⟩,⟨Z3542,(R Z7110 u101 101),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z747 79),(R Z4905 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u32 Z1514 32),(R Z5849 u112 112),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2855,(R (R Z6726 u44 44) u70 70),Z2855,Z2855⟩,⟨Z3794,(R Z7215 u82 82),Z3794,Z3794⟩⟩,⟨⟨Z983,(R Z5050 u76 76),Z983,Z983⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6078 u70 70),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R Z3095 u44 44),Z6855,(R Z3095 u44 44),(R Z3095 u44 44)⟩,⟨(R Z4096 u76 76),(R Z7402 u88 88),(R Z4096 u76 76),(R Z4096 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4184,(R Z7489 u88 88),(R u65 Z30 65)⟩,⟨Z1048,Z5081,Z1048,Z1048⟩,⟨Z2130,(R Z6130 u98 98),Z2130,Z2130⟩,⟨(R u127 Z3151 127),(R (R Z6905 u70 70) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4468,(R (R Z7627 u110 110) u116 116),(R u79 Z341 79)⟩,⟨(R u26 Z1236 26),Z5289,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2352,(R Z6359 u88 88),Z2352,Z2352⟩,⟨Z3317,(R (R Z7033 u70 70) u110 110),Z3317,Z3317⟩⟩,⟨⟨Z618,Z4769,(R Z7790 u44 44),Z618⟩,⟨(R u26 Z1410 26),Z5440,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u36 Z2666 36),(R Z6566 u98 98),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3633,(R Z7136 u98 98),Z3633,Z3633⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4936 u76 76),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u32 Z1621 32),Z5968,(R u32 Z1621 32),(R u32 Z1621 32)⟩,⟨(R u113 Z2955 113),(R (R Z6759 u44 44) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3873,(R Z7242 u82 82),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z88,Z4244,(R (R Z7512 u88 88) u98 98),Z88⟩,⟨Z1079,(R Z5134 u112 112),Z1079,Z1079⟩,⟨(R Z2162 u44 44),(R (R Z6178 u82 82) u88 88),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3201 u54 54),(R Z6935 u70 70),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4634 u112 112),(R Z7657 u116 116),(R u1 Z421 1)⟩,⟨(R u26 Z1295 26),Z5311,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6410 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3399,(R Z7065 u116 116),Z3399,Z3399⟩⟩,⟨⟨Z689,Z4798,(R (R Z7847 u44 44) u116 116),Z689⟩,⟨(R Z1471 u31 31),Z5595,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u118 (R u102 Z2787 102) 118),(R (R Z6615 u101 101) u110 110),(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩,⟨Z3686,(R (R Z7174 u82 82) u88 88),Z3686,Z3686⟩⟩,⟨⟨Z940,(R Z4963 u76 76),Z940,Z940⟩,⟨(R u36 Z1770 36),(R Z6016 u110 110),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z3005,(R Z6800 u88 88),Z3005,Z3005⟩,⟨Z3988,(R (R Z7278 u44 44) u82 82),Z3988,Z3988⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4296,(R (R Z7536 u88 88) u116 116),(R u36 Z161 36)⟩,⟨(R Z1155 u31 31),(R Z5189 u112 112),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2219,(R Z6212 u82 82),Z2219,Z2219⟩,⟨(R u63 Z3244 63),(R (R Z6958 u70 70) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u26 Z475 26),Z4684,(R Z7696 u98 98),(R u26 Z475 26)⟩,⟨Z1343,Z5349,Z1343,Z1343⟩,⟨(R u113 Z2529 113),(R Z6464 u101 101),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3491,(R (R Z7092 u88 88) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z730 15),(R Z4890 u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1500,(R Z5824 u112 112),Z1500,Z1500⟩,⟨(R u63 Z2815 63),(R (R Z6692 u110 110) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3746,(R (R Z7198 u82 82) u110 110),Z3746,Z3746⟩⟩,⟨⟨Z971,(R Z5037 u76 76),Z971,Z971⟩,⟨(R Z1893 u38 38),(R Z6051 u70 70),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3056 127),(R Z6834 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z4044,Z7321,Z4044,Z4044⟩⟩⟩,⟨⟨⟨Z261,(R Z4356 u112 112),(R Z7575 u116 116),Z261⟩,⟨Z1189,Z5216,Z1189,Z1189⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6282 u116 116),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R u127 Z3263 127),(R (R Z6989 u70 70) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4730,(R (R (R Z7743 u44 44) u98 98) u101 101),(R u15 Z525 15)⟩,⟨Z1389,Z5401,Z1389,Z1389⟩,⟨(R u49 Z2549 49),(R Z6534 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3572,(R Z7115 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z751 79),(R Z4916 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u26 Z1518 26),(R Z5857 u112 112),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R (R Z2880 u40 40) u54 54),(R Z6734 u88 88),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,⟨Z3827,(R (R Z7219 u82 82) u101 101),Z3827,Z3827⟩⟩,⟨⟨Z987,(R Z5054 u76 76),Z987,Z987⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R Z6087 u70 70) u110 110),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨Z3101,(R (R Z6875 u44 44) u116 116),Z3101,Z3101⟩,⟨(R Z4112 u76 76),(R Z7410 u88 88),(R Z4112 u76 76),(R Z4112 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32989 ok32989)
