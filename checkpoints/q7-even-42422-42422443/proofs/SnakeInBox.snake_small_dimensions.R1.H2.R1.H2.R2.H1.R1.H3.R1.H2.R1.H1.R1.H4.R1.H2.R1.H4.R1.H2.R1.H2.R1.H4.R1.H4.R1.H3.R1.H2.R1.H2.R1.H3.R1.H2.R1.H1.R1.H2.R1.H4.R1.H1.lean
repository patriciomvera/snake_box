import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s33211 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 1062952873400696868) (lf 57349)) (node (lf 1400995) (lf 7896071233846752313360) (lf 1400995) (lf 1400995)) (node (lf 129207314768011) (lf 1062926485121916940) (lf 129207314768011) (lf 129207314768011)) (node (lf 16980484325) (lf 882780298319003656) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476787339) (lf 107212047581200) (lf 9002983976757023670310) (lf 11476787339)) (node (lf 35737416622097) (lf 1008923970718318616) (lf 35737416622097) (lf 35737416622097)) (node (lf 7852417093) (lf 120959097602084) (lf 7852417093) (lf 7852417093)) (node (lf 138554908754148) (lf 8117540244724680163336) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 12013723795) (lf 927848737299611694) (lf 134148203872304) (lf 12013723795)) (node (lf 66524816023607) (lf 9298239972726016966702) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369947) (lf 1004411581171810364) (lf 8389369947) (lf 8389369947)) (node (lf 9445872510601273245884) (lf 9002758786880050085908) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 121506572230805) (lf 1008923977362178134) (lf 972880879511273532) (lf 121506572230805)) (node (lf 96716463925156082222497824) (lf 8855446081551400173658) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7852630117) (lf 127558314950736) (lf 7852630117) (lf 7852630117)) (node (lf 3391773) (lf 8117540251321749930004) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597579) (lf 3490145) (lf 127550328799268) (lf 1597579)) (node (lf 3288653833) (lf 8265123208911926280208) (lf 3288653833) (lf 3288653833)) (node (lf 1062970471896088716) (lf 882786897200971796) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040911055) (lf 6789167505832317108232) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155211) (lf 981891930814890000) (lf 9003001993354556440618) (lf 1155211)) (node (lf 1089971177395601554) (lf 7895990175650529263644) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1761367) (lf 1004421475300212774) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943320) (lf 828739301008506892) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10000416900) (lf 927841589735833654) (lf 828760193340211250) (lf 10000416900)) (node (lf 12886417590) (lf 981886981401952314) (lf 12886417590) (lf 12886417590)) (node (lf 139103322218653) (lf 1004421477313478724) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056439) (lf 1062930883168043028) (lf 2056439) (lf 2056439))) (node (node (lf 8117414155484147122316) (lf 123158389522528) (lf 9002920942854914785348) (lf 8117414155484147122316)) (node (lf 614467) (lf 105012487651336) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 1099000918718709842) (lf 6912794663) (lf 6912794663)) (node (lf 3424565) (lf 972868784883023908) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 1099008059235991588) (lf 10000343173)) (node (lf 10994736874783047434250) (lf 85769960259608) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1071978770998018190) (lf 1044957719029415956) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 111225898279994892218925104) (lf 9002812823478508863496) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 13892722831) (lf 117658683621400) (lf 1044936275599491120) (lf 13892722831)) (node (lf 3825508373) (lf 8855364982673246896156) (lf 3825508373) (lf 3825508373)) (node (lf 6510288983) (lf 107758515421232) (lf 6510288983) (lf 6510288983)) (node (lf 16980598971) (lf 1098955282677366796) (lf 16980598971) (lf 16980598971))) (node (node (lf 48932092846089) (lf 981891933633462330) (lf 8560262125584258891826) (lf 48932092846089)) (node (lf 9224227823600260169882) (lf 981890279936835648) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106390194929471084095537184) (lf 1004421477447696454) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658034785) (lf 7969822183543728963604) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826977) (lf 1080943082922508304) (lf 9002956972751445442630) (lf 1826977)) (node (lf 14430101703) (lf 990866691188293640) (lf 14430101703) (lf 14430101703)) (node (lf 16175145189) (lf 1062977062656868447) (lf 16175145189) (lf 16175145189)) (node (lf 3473729) (lf 111055640854564) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355901063) (lf 3441021) (lf 9002839861568947552294) (lf 13355901063)) (node (lf 129754989936780) (lf 1135007169977434136) (lf 129754989936780) (lf 129754989936780)) (node (lf 133605361377491) (lf 105015977410596) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315731) (lf 8560136001704948105224) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429028706310520840) (lf 927848736091652124) (lf 972886377069330480) (lf 82209907429028706310520840)) (node (lf 135802102669491) (lf 9297996778346138517550) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357895706) (lf 1004403883919212594) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245789) (lf 846758097832935444) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111123) (lf 107215269593152) (lf 1044936275599687736) (lf 14698111123)) (node (lf 16980091067) (lf 9298140911126400680014) (lf 16980091067) (lf 16980091067)) (node (lf 1876131) (lf 990902975072010314) (lf 1876131) (lf 1876131)) (node (lf 3227907) (lf 7748524305053594992660) (lf 3227907) (lf 3227907))) (node (node (lf 4362346521) (lf 7084333429808762830864) (lf 9002984000946279481426) (lf 4362346521)) (node (lf 127557845958852) (lf 860285394758287372) (lf 127557845958852) (lf 127557845958852)) (node (lf 1941613) (lf 666607514862911496) (lf 1941613) (lf 1941613)) (node (lf 3293515) (lf 846777889042399268) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 90119) (lf 3539287) (lf 972885277557686308) (lf 90119)) (node (lf 100617059360903) (lf 864770301345923088) (lf 100617059360903) (lf 100617059360903)) (node (lf 13624713357) (lf 81370236092436) (lf 13624713357) (lf 13624713357)) (node (lf 7584211051) (lf 1044909887320260616) (lf 7584211051) (lf 7584211051))) (node (node (lf 13624500363) (lf 878297594512916496) (lf 9003074048749571244070) (lf 13624500363)) (node (lf 7583834161) (lf 1008926169741606936) (lf 7583834161) (lf 7583834161)) (node (lf 7852499033) (lf 127550328922148) (lf 7852499033) (lf 7852499033)) (node (lf 8121147479) (lf 8707908112678497615880) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161436819) (lf 981891932828155950) (lf 990910671452045360) (lf 14161436819)) (node (lf 8120705081) (lf 8855301946572114755638) (lf 8120705081) (lf 8120705081)) (node (lf 6510321693) (lf 1004421476776607804) (lf 6510321693) (lf 6510321693)) (node (lf 1056863) (lf 9002776801278559600660) (lf 1056863) (lf 1056863))) (node (node (lf 103914654638229) (lf 1135024764781297750) (lf 7969939299124273365052) (lf 103914654638229)) (node (lf 96718788228421268019740704) (lf 9298240000213807661152) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852564517) (lf 134155384815696) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 9003001981259928535060) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3342691) (lf 990907372917112868) (lf 1089541)) (node (lf 7046750217) (lf 1008885489422041104) (lf 7046750217) (lf 7046750217)) (node (lf 61028331806795) (lf 909808494965243924) (lf 61028331806795) (lf 61028331806795)) (node (lf 1974385) (lf 846751500763267080) (lf 1974385) (lf 1974385))) (node (node (lf 1187981) (lf 1080971122617221136) (lf 972875381952888880) (lf 1187981)) (node (lf 3825623077) (lf 9297942725255005323292) (lf 3825623077) (lf 3825623077)) (node (lf 103367511432038939215151126) (lf 1099000915765919782) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445145505848) (lf 972854491231846412) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1677910023) (lf 1008913531129298998) (lf 846774591849726002) (lf 1677910023)) (node (lf 94902964506261946789871642) (lf 8043708263219759530048) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 794719) (lf 1044957722250641476) (lf 794719) (lf 794719)) (node (lf 2023647) (lf 7231925398996240449556) (lf 2023647) (lf 2023647))) (node (node (lf 270351) (lf 1135039058432458864) (lf 8117513256112264724548) (lf 270351)) (node (lf 1663171) (lf 1004406080123928584) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 1044957723592818776) (lf 15638257831) (lf 15638257831)) (node (lf 3424567) (lf 1098969576328445988) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 846767993437683750) (lf 13221666949)) (node (lf 15772016811) (lf 864786790262095896) (lf 15772016811) (lf 15772016811)) (node (lf 62127843434513) (lf 1098959680724262932) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507124990184) (lf 7453313342881852227592) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 13892706439) (lf 131952334995480) (lf 909830483788398640) (lf 13892706439)) (node (lf 7852236837) (lf 8265123215508996046876) (lf 7852236837) (lf 7852236837)) (node (lf 53332287348761) (lf 111057050353712) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846119099) (lf 7969822179145682452492) (lf 16846119099) (lf 16846119099))) (node (node (lf 84628054252196339615170568) (lf 107214866939962) (lf 9003056040948131495986) (lf 84628054252196339615170568)) (node (lf 68723839311931) (lf 9298167925027583557696) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564942040) (lf 1044957722384859206) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8657838145) (lf 7231970434992514236436) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826971) (lf 6715317483540607893520) (lf 9002956974950468698186) (lf 1826971)) (node (lf 14430036103) (lf 1044957718224109576) (lf 14430036103) (lf 14430036103)) (node (lf 7315742763) (lf 1099008059235991647) (lf 7315742763) (lf 7315742763)) (node (lf 3178821) (lf 127550328537124) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1677860873) (lf 3383707) (lf 882796791798988838) (lf 1677860873)) (node (lf 91277957943850287122137102) (lf 981890277923356696) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1089990970954113218) (lf 122608700391460) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2007157) (lf 7748515291257270468616) (lf 2007157) (lf 2007157))) (node (node (lf 79724190736521) (lf 981891931620196380) (lf 1098987168514752560) (lf 79724190736521)) (node (lf 135801968418983) (lf 8855301942174068244526) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733373595) (lf 882803389875388466) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224719069) (lf 945837291111481364) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8043618171440365453450) (lf 981897979403911246) (lf 9002956965054864048184) (lf 8043618171440365453450)) (node (lf 139101174472861) (lf 1080977168320561230) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892515) (lf 1062960569982378058) (lf 1892515) (lf 1892515)) (node (lf 3244301) (lf 7969903248337021779988) (lf 3244301) (lf 3244301))) (node (node (lf 6510092321) (lf 8264925050528321617936) (lf 9003002018643323879512) (lf 6510092321)) (node (lf 127557845942408) (lf 909804096918732812) (lf 127557845942408) (lf 127557845942408)) (node (lf 1639378441600868458) (lf 7231790284410349322248) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3490127) (lf 972878680487821348) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 1098986069003108388) (lf 1204357)) (node (lf 1035923583015338118) (lf 8265069165716397735952) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15906611397) (lf 860280997248581652) (lf 15906611397) (lf 15906611397)) (node (lf 7449927759) (lf 6567788562548890320904) (lf 7449927759) (lf 7449927759))) (node (node (lf 1206973497100812292) (lf 878304191582781456) (lf 1044928579018031146) (lf 1206973497100812292)) (node (lf 3959873587) (lf 1080987063388209176) (lf 3959873587) (lf 3959873587)) (node (lf 7852466197) (lf 134153237332004) (lf 7852466197) (lf 7852466197)) (node (lf 16577880247) (lf 666609713886167052) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946361877) (lf 1080971124630487086) (lf 1044956066809086000) (lf 1946361877)) (node (lf 4362543129) (lf 8265123229802647207990) (lf 4362543129) (lf 4362543129)) (node (lf 15101305051) (lf 1004411581708681284) (lf 15101305051) (lf 15101305051)) (node (lf 974959) (lf 882786895388868628) (lf 974959) (lf 974959))) (node (node (lf 103914386137229) (lf 1080983768276009050) (lf 9002983988851651575868) (lf 103914386137229)) (node (lf 869299194305118368) (lf 630578720997998600) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15638241477) (lf 1004423677276291154) (lf 15638241477) (lf 15638241477)) (node (lf 3473695) (lf 91262686642212) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630585349) (lf 3195245) (lf 1044953867785797668) (lf 4630585349)) (node (lf 3825508361) (lf 1134986279257047056) (lf 3825508361) (lf 3825508361)) (node (lf 100949364644900102929465358) (lf 945860935041040404) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722695761) (lf 990866690986606600) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1140973579) (lf 107212852920344) (lf 846777889042399280) (lf 1140973579)) (node (lf 4094058517) (lf 9297996768450533867548) (lf 4094058517) (lf 4094058517)) (node (lf 119311441649815) (lf 93464864358442) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615675) (lf 747674509326467084) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159251) (lf 1135007172595253302) (lf 882803388868755506) (lf 12282159251)) (node (lf 103916399648939) (lf 9298086860234290741312) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843423) (lf 1098986069003329604) (lf 1843423) (lf 1843423)) (node (lf 1827007) (lf 7969795161945964691476) (lf 1827007) (lf 1827007))) (node (node (lf 778267) (lf 783705503086870544) (lf 9002983993249698086980) (lf 778267)) (node (lf 1876165) (lf 909801897895477256) (lf 1876165) (lf 1876165)) (node (lf 9076870068535266164902) (lf 1098997064119607384) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391803) (lf 93463857414180) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4765048839) (lf 3473785) (lf 1044926379994775590) (lf 4765048839)) (node (lf 12684976269) (lf 95665565057048) (lf 12684976269) (lf 12684976269)) (node (lf 1513271052884099088) (lf 122606955348004) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1990771) (lf 8117396129536604045320) (lf 1990771) (lf 1990771))) (node (node (lf 26939175854093) (lf 138551552344088) (lf 1062952873400696880) (lf 26939175854093)) (node (lf 11363716799950966112292) (lf 9298239962830412316700) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 8120901657) (lf 115455096930352) (lf 8120901657) (lf 8120901657)) (node (lf 68727329366109) (lf 1062926485121794060) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959660571) (lf 963875879145439267) (lf 882806687403638840) (lf 3959660571)) (node (lf 4362575901) (lf 8043744299713359953998) (lf 4362575901) (lf 4362575901)) (node (lf 1153045214564909216) (lf 1098987168514957382) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17248952545) (lf 9002857866071852417044) (lf 17248952545) (lf 17248952545))) (node (node (lf 1564815) (lf 7895909104260166680592) (lf 1098993765584617552) (lf 1564815)) (node (lf 13356277897) (lf 1099000913752653832) (lf 13356277897) (lf 13356277897)) (node (lf 16040960235) (lf 630578717843881992) (lf 16040960235) (lf 16040960235)) (node (lf 3342661) (lf 846774590507466788) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1138699) (lf 3539327) (lf 9002893904764476096550) (lf 1138699)) (node (lf 855780147877691534) (lf 1135012667535654936) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206034056095482002) (lf 122609103093796) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389599349) (lf 945830694042075144) (lf 8389599349) (lf 8389599349))) (node (node (lf 79724123619464) (lf 107212853674012) (lf 1044946171204288560) (lf 79724123619464)) (node (lf 9076653869361651826838) (lf 8265105211006091182126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 1004423675128807474) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664527037) (lf 1062930883167944724) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 51131384569869) (lf 1080977171206242382) (lf 8560280143281303289912) (lf 51131384569869)) (node (lf 516155) (lf 8855419057754612645974) (lf 516155) (lf 516155)) (node (lf 1990851) (lf 1099000918181838922) (lf 1990851) (lf 1990851)) (node (lf 3490065) (lf 990873288056635412) (lf 3490065) (lf 3490065))) (node (node (lf 12953329809) (lf 7084369458605781860368) (lf 12953329809) (lf 12953329809)) (node (lf 12175328513094792527882) (lf 945832893937762316) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177963) (lf 8559955857719852957704) (lf 16175177963) (lf 16175177963)) (node (lf 3244369) (lf 1098979471933243428) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 972888576092618788) (lf 1204359)) (node (lf 3825524773) (lf 8265105194513416765456) (lf 3825524773) (lf 3825524773)) (node (lf 129757137682628) (lf 1004400583371014164) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175194319) (lf 747672310303211528) (lf 16175194319) (lf 16175194319))) (node (node (lf 86321394720907) (lf 927848735286345744) (lf 828755795293700138) (lf 86321394720907)) (node (lf 133602945163411) (lf 1135039055815114776) (lf 133602945163411) (lf 133602945163411)) (node (lf 7852302357) (lf 860285396503117862) (lf 7852302357) (lf 7852302357)) (node (lf 66528306077785) (lf 8559955859918876213260) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 237589) (lf 1135014320159031342) (lf 1099005860212703280) (lf 237589)) (node (lf 12886417590) (lf 8855301948771138011194) (lf 12886417590) (lf 12886417590)) (node (lf 14832853149) (lf 122608700489796) (lf 14832853149) (lf 14832853149)) (node (lf 2105591) (lf 945837291111579668) (lf 2105591) (lf 2105591))) (node (node (lf 6936696433977169445004) (lf 1135026965952036954) (lf 8707755023276515573828) (lf 6936696433977169445004)) (node (lf 1153027620231119008) (lf 105012487553032) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1099008067021611204) (lf 1062972121699680338) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3309867) (lf 882796790993436708) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 1062970465587003428) (lf 2483200005)) (node (lf 7046897713) (lf 927827290380009496) (lf 7046897713) (lf 7046897713)) (node (lf 131405532684431) (lf 990896931314827284) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129454063665) (lf 6789203534629336137736) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5301985295) (lf 105557411520536) (lf 101160438923312) (lf 5301985295)) (node (lf 7852154901) (lf 9298023790048298139676) (lf 7852154901) (lf 7852154901)) (node (lf 9076798002144061571222) (lf 122607492284464) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255135803) (lf 76971183046668) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429905047) (lf 927848738104918074) (lf 990889780731052082) (lf 14429905047)) (node (lf 7010609527555859234970) (lf 963875881427320896) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843297) (lf 122608834707526) (lf 1843297) (lf 1843297)) (node (lf 8658067569) (lf 6936804515414115024916) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319067) (lf 927820693310210064) (lf 9003056050843736145988) (lf 1319067)) (node (lf 12027736550504854511682) (lf 945830694914506760) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 66528037642341) (lf 1062970465587028060) (lf 66528037642341) (lf 66528037642341)) (node (lf 3350935) (lf 101158828245028) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 6936804525309719674918) (lf 13355786375)) (node (lf 12617859212) (lf 927841584031383576) (lf 12617859212) (lf 12617859212)) (node (lf 6107619411) (lf 105015306240036) (lf 6107619411) (lf 6107619411)) (node (lf 16443662547) (lf 7231970428395444469768) (lf 16443662547) (lf 16443662547))) (node (node (lf 44533509398541) (lf 878301993364799516) (lf 972885277557686320) (lf 44533509398541)) (node (lf 93696104730989123407855654) (lf 9297978763947629002798) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1794139) (lf 127550328922160) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419772) (lf 765693303332306964) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537361547) (lf 1080969474624847936) (lf 8560172056890246201400) (lf 10537361547)) (node (lf 12953559227) (lf 9298122896727891165262) (lf 12953559227) (lf 12953559227)) (node (lf 1892581) (lf 945866978798223434) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 7969876226739257507860) (lf 3162371) (lf 3162371))) (node (node (lf 2214830097) (lf 702640714760290320) (lf 1098999263142838352) (lf 2214830097)) (node (lf 15638143173) (lf 76972189581324) (lf 15638143173) (lf 15638143173)) (node (lf 16040943787) (lf 7969624018563054534664) (lf 16040943787) (lf 16040943787)) (node (lf 3260743) (lf 972875381952888868) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9597722763) (lf 119859854393379) (lf 1098969576328790054) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 1080977167783411736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5973368853) (lf 115455096930340) (lf 5973368853) (lf 5973368853)) (node (lf 138554908754148) (lf 1062924286098538504) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10134659219) (lf 878301994572759086) (lf 118753162035248) (lf 10134659219)) (node (lf 466999) (lf 8265123225404600696878) (lf 466999) (lf 466999)) (node (lf 1810525) (lf 1004406083345154104) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131196) (lf 747678907372978196) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85837127663781805736280076) (lf 1135020368882270286) (lf 7748515319844572790844) (lf 85837127663781805736280076)) (node (lf 1564859) (lf 1008923972329013334) (lf 1564859) (lf 1564859)) (node (lf 7315726437) (lf 122610042732624) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 7969939277134040809492) (lf 3424537) (lf 3424537))) (node (node (lf 303139) (lf 7084387473004291375120) (lf 303139) (lf 303139)) (node (lf 15772278987) (lf 990868890211549196) (lf 15772278987) (lf 15772278987)) (node (lf 16980517101) (lf 74770012209160) (lf 16980517101) (lf 16980517101)) (node (lf 3375445) (lf 103359462211620) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 90117) (lf 3408215) (lf 1098981670956531748) (lf 90117)) (node (lf 1466531) (lf 8043645186436697161744) (lf 1466531) (lf 1466531)) (node (lf 8634058124478159274122) (lf 1098955282677751820) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941733) (lf 74772159692808) (lf 1941733) (lf 1941733))) (node (node (lf 13624270987) (lf 734172510832263184) (lf 8560280133385698639910) (lf 13624270987)) (node (lf 62126769446959) (lf 1080981565829988376) (lf 62126769446959) (lf 62126769446959)) (node (lf 5570600981) (lf 120952655151140) (lf 5570600981) (lf 5570600981)) (node (lf 16913440996) (lf 9002983960264349253640) (lf 16913440996) (lf 16913440996))) (node (node (lf 14161207443) (lf 963865988708352046) (lf 990907372917112880) (lf 14161207443)) (node (lf 66524279136281) (lf 1135002771931463726) (lf 66524279136281) (lf 66524279136281)) (node (lf 6241869853) (lf 909830485197799484) (lf 6241869853) (lf 6241869853)) (node (lf 1056891) (lf 6567806583544469602324) (lf 1056891) (lf 1056891))) (node (node (lf 121506572230797) (lf 1080981569252753494) (lf 1044938474622943292) (lf 121506572230797)) (node (lf 96718788228421268288241712) (lf 1008926171352268890) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315693637) (lf 129749620613200) (lf 7315693637) (lf 7315693637)) (node (lf 3440925) (lf 8560262109091584475156) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335443) (lf 3514795) (lf 129749620490276) (lf 1335443)) (node (lf 7046832167) (lf 8855419019271705673744) (lf 7046832167) (lf 7046832167)) (node (lf 129757137633420) (lf 1004410478975811604) (lf 129757137633420) (lf 129757137633420)) (node (lf 16040911023) (lf 765686708812726280) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731940485) (lf 1008895936393117712) (lf 828760191729549360) (lf 9731940485)) (node (lf 1089973376418857106) (lf 8264925057125391384604) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 48934106587207) (lf 1004423674323501094) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950943288) (lf 846753699786424332) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85771907383428) (lf 927848737836482614) (lf 7969822200036403380274) (lf 85771907383428)) (node (lf 1573049) (lf 9298167921729048674362) (lf 1573049) (lf 1573049)) (node (lf 16980353181) (lf 990899676537126980) (lf 16980353181) (lf 16980353181)) (node (lf 2056431) (lf 1098959680723877908) (lf 2056431) (lf 2056431))) (node (node (lf 8117414157133615890572) (lf 1135030262339436640) (lf 1044942872669454404) (lf 8117414157133615890572)) (node (lf 680003) (lf 122604673695752) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 990910671653404760) (lf 16040927463) (lf 16040927463)) (node (lf 3506485) (lf 990883183660941348) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221568645) (lf 3506545) (lf 765703201487142950) (lf 13221568645)) (node (lf 10994736881380117200906) (lf 1134992876326060056) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092016033906830) (lf 1062954525352886292) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107241) (lf 6936804508817045258248) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745222795) (lf 117660831105048) (lf 1062950674377408560) (lf 11745222795)) (node (lf 7852204069) (lf 927827293198991388) (lf 7852204069) (lf 7852204069)) (node (lf 8120901719) (lf 122608700391472) (lf 8120901719) (lf 8120901719)) (node (lf 16846315739) (lf 7305739392490930634764) (lf 16846315739) (lf 16846315739))) (node (node (lf 84626873552489231146975240) (lf 1008913531397734458) (lf 9002983983354093436978) (lf 84626873552489231146975240)) (node (lf 1548349) (lf 9298140903429819285568) (lf 1548349) (lf 1548349)) (node (lf 106390194929471084095471648) (lf 990900776048754758) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658034753) (lf 8117396136133673811988) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269911) (lf 79172890460176) (lf 945866977925791818) (lf 1269911)) (node (lf 15503843527) (lf 1004423672310235144) (lf 15503843527) (lf 15503843527)) (node (lf 131957033582820) (lf 1062977070374420584) (lf 131957033582820) (lf 131957033582820)) (node (lf 3506497) (lf 5369102372) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13356032135) (lf 3506557) (lf 846767994779959334) (lf 13356032135)) (node (lf 15839232140) (lf 102262634922008) (lf 15839232140) (lf 15839232140)) (node (lf 120410953375891) (lf 122608163455012) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315699) (lf 8707709954294892953608) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907429036952849072140) (lf 963859940924637212) (lf 990900775847247920) (lf 82209907429036952849072140)) (node (lf 101717107859607) (lf 7600923345159537033262) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439179) (lf 860290894866645042) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245757) (lf 882786895388770324) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12550627467) (lf 1135014321366990912) (lf 1062950674377605176) (lf 12550627467)) (node (lf 139100906021021) (lf 8855446074954330406990) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925351) (lf 1004423676739420234) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 9002902902068126203924) (lf 3285391) (lf 3285391))) (node (node (lf 6509830169) (lf 7600842263873569800208) (lf 9003002015344788996178) (lf 6509830169)) (node (lf 118760544960648) (lf 1004400582834143244) (lf 118760544960648) (lf 118760544960648)) (node (lf 68727060930661) (lf 6567707497755597504520) (lf 68727060930661) (lf 68727060930661)) (node (lf 3342667) (lf 882806686598234148) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 990899676335603748) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 9298023783451228373008) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906611403) (lf 122605478903828) (lf 15906611403) (lf 15906611403)) (node (lf 7584211047) (lf 1062924286098178056) (lf 7584211047) (lf 7584211047))) (node (node (lf 7453250302387237781643) (lf 819744752043212816) (lf 828755793683021866) (lf 7453250302387237781643)) (node (lf 7583703057) (lf 1080983764853276696) (lf 7583703057) (lf 7583703057)) (node (lf 6241853461) (lf 127558314950692) (lf 6241853461) (lf 6241853461)) (node (lf 8121147447) (lf 9003056017858387312648) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 1008901984982138926) (lf 1044953867785797680) (lf 7748434236364146507923)) (node (lf 466969) (lf 864791192066850870) (lf 466969) (lf 466969)) (node (lf 68725987057693) (lf 1044957721713770556) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007735) (lf 801722100888240148) (lf 1007735) (lf 1007735))) (node (node (lf 121506840682645) (lf 1135024766928781398) (lf 9002956967253887303740) (lf 121506840682645)) (node (lf 106115557171361) (lf 1135030259722158176) (lf 106115557171361) (lf 106115557171361)) (node (lf 6778560549) (lf 972892974609006674) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 8707908119275567382548) (lf 3359007) (lf 3359007)))) (node (node (node (lf 872488965) (lf 3211625) (lf 1044950569250865188) (lf 872488965)) (node (lf 3825606693) (lf 9298167898639304491024) (lf 3825606693) (lf 3825606693)) (node (lf 61028331806791) (lf 1004413777510744084) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129856946281) (lf 882780298319101960) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1155205) (lf 107212048367632) (lf 1044932977064558640) (lf 1155205)) (node (lf 3825623061) (lf 819740902141902876) (lf 3825623061) (lf 3825623061)) (node (lf 119311441748167) (lf 93464864096298) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955257345633878072) (lf 1044912086343516172) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3691192343) (lf 1080963977066709046) (lf 7969840214434912895026) (lf 3691192343)) (node (lf 94905178124558541550665770) (lf 8265069192104676802624) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778331) (lf 1062957271447494724) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 7305712375291212873748) (lf 2023615) (lf 2023615))) (node (node (lf 778273) (lf 1135039060579942512) (lf 8560235113882099269700) (lf 778273)) (node (lf 1728707) (lf 882780300131205128) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 1062968266563772504) (lf 16040911015) (lf 16040911015)) (node (lf 3506487) (lf 93461709930532) (lf 3506487) (lf 3506487)))) (node (node (node (lf 882786900221427845) (lf 3408249) (lf 882796790993518630) (lf 882786900221427845)) (node (lf 15772115115) (lf 963865983540641816) (lf 15772115115) (lf 15772115115)) (node (lf 62128917192721) (lf 1099000914557960212) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753663541484) (lf 828737103596027912) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13892968591) (lf 131954482479128) (lf 103359462211632) (lf 13892968591)) (node (lf 7852236821) (lf 9298140883638609985564) (lf 7852236821) (lf 7852236821)) (node (lf 66526426882073) (lf 122609103093808) (lf 66526426882073) (lf 66526426882073)) (node (lf 9298289549712696230074) (lf 8560117989505461846028) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84628054252200188107210760) (lf 1135009371618508858) (lf 9003074055346641010738) (lf 84628054252200188107210760)) (node (lf 4094124061) (lf 1080969471739166784) (lf 4094124061) (lf 4094124061)) (node (lf 1013431976714764448) (lf 1062958370959122502) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17249050865) (lf 846758099175309332) (lf 17249050865) (lf 17249050865))) (node (node (lf 1237135) (lf 6862891436130552741904) (lf 9002983996548232970314) (lf 1237135)) (node (lf 8486466157489704943750) (lf 1062924286098661384) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960523) (lf 1099008066416705644) (lf 7449960523) (lf 7449960523)) (node (lf 3195205) (lf 129749620228132) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9731907719) (lf 3408255) (lf 7748515307749944885286) (lf 9731907719)) (node (lf 96218744414351) (lf 1008911876090232856) (lf 96218744414351) (lf 96218744414351)) (node (lf 981902380672499858) (lf 108858027065380) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121131123) (lf 7969876220142187741192) (lf 8121131123) (lf 8121131123))) (node (node (lf 88520417976457) (lf 1008895937198424092) (lf 111056043720752) (lf 88520417976457)) (node (lf 7010591510958326464662) (lf 864786794020339758) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139035) (lf 97862910869554) (lf 138003542139035) (lf 138003542139035)) (node (lf 141304224719037) (lf 972858889278357524) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1286173) (lf 981897981551394894) (lf 8560262128882793775160) (lf 1286173)) (node (lf 16980091037) (lf 9298239990318203011150) (lf 16980091037) (lf 16980091037)) (node (lf 1990891) (lf 1062972121162809418) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 9002920916466635718676) (lf 3293453) (lf 3293453))) (node (node (lf 10805813393) (lf 8855220860888101011472) (lf 8707908156658962727000) (lf 10805813393)) (node (lf 1663051) (lf 1004413776973873164) (lf 1663051) (lf 1663051)) (node (lf 1639378441399517284) (lf 666607517010395144) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3539279) (lf 990893079265738788) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335429) (lf 3178845) (lf 972886377069330468) (lf 1335429)) (node (lf 1035927981061849222) (lf 8855364976076177129488) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14832672909) (lf 81370236190740) (lf 14832672909) (lf 14832672909)) (node (lf 7449731119) (lf 6789149491433807593480) (lf 7449731119) (lf 7449731119))) (node (node (lf 1206980094371930122) (lf 864780748316999696) (lf 1062942977795948586) (lf 1206980094371930122)) (node (lf 7718002739) (lf 123153356161048) (lf 7718002739) (lf 7718002739)) (node (lf 7852499013) (lf 134148203995172) (lf 7852499013) (lf 7852499013)) (node (lf 16577781975) (lf 6789068428839538032652) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946361877) (lf 95668451344430) (lf 1062970465587003440) (lf 1946361877)) (node (lf 8120705081) (lf 1008906380142968886) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218715) (lf 909834883244310596) (lf 139103322218715) (lf 139103322218715)) (node (lf 974943) (lf 891794094777827348) (lf 974943) (lf 974943))) (node (node (lf 121506572181645) (lf 1080983770423492698) (lf 9003002003250161090620) (lf 121506572181645)) (node (lf 1153027620231151800) (lf 1004379691844468744) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443613413) (lf 1044950569250971730) (lf 16443613413) (lf 16443613413)) (node (lf 3490079) (lf 801731996492808228) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409392645) (lf 3244397) (lf 1062968266563715108) (lf 1409392645)) (node (lf 7046897701) (lf 783712100156669976) (lf 7046897701) (lf 7046897701)) (node (lf 100949364644900102929432590) (lf 1004418175557320724) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722695729) (lf 1044909887320358920) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1140973575) (lf 95668450738200) (lf 882806686598234160) (lf 1140973575)) (node (lf 7852236851) (lf 7600923335263932383260) (lf 7852236851) (lf 7852236851)) (node (lf 118211661586583) (lf 990896932791222314) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255332443) (lf 8560036924712169029644) (lf 8255332443) (lf 8255332443))) (node (node (lf 14429642899) (lf 1135014320695902262) (lf 7969876243231931924530) (lf 14429642899)) (node (lf 103916399648923) (lf 8043744292016778559552) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827035) (lf 1099000917779185732) (lf 1827035) (lf 1827035)) (node (lf 9445859000902036996286) (lf 8560090972305744085012) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 188431) (lf 819734300642705424) (lf 8560280149878373056580) (lf 188431)) (node (lf 1613957) (lf 1004413776705437704) (lf 1613957) (lf 1613957)) (node (lf 1908841) (lf 1099000919121363032) (lf 1908841) (lf 1908841)) (node (lf 3440955) (lf 972870983906312228) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9597689991) (lf 3506553) (lf 1062940778772693030) (lf 9597689991)) (node (lf 15906349227) (lf 1135002771930857496) (lf 15906349227) (lf 15906349227)) (node (lf 12396716473473078771728) (lf 12818186276) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7718199347) (lf 8560117987306438590472) (lf 7718199347) (lf 7718199347))) (node (node (lf 26939175854089) (lf 783715955829489692) (lf 1098981670956531760) (lf 26939175854089)) (node (lf 11363716799950966112276) (lf 7084369475098456277038) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 66526963769369) (lf 118753631862832) (lf 66526963769369) (lf 66526963769369)) (node (lf 68727329366077) (lf 1098955282677628940) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107144219) (lf 963877535526600768) (lf 7748515317645549535288) (lf 6107144219)) (node (lf 8389140541) (lf 8265105228598277226574) (lf 8389140541) (lf 8389140541)) (node (lf 876645) (lf 1099000917913403462) (lf 876645) (lf 876645)) (node (lf 17248952513) (lf 7305793440084505690132) (lf 17248952513) (lf 17248952513))) (node (node (lf 1826959) (lf 8043483056850111528976) (lf 1044953867785797712) (lf 1826959)) (node (lf 15638143175) (lf 860268902083624972) (lf 15638143175) (lf 15638143175)) (node (lf 15906726091) (lf 6567671468958578475016) (lf 15906726091) (lf 15906726091)) (node (lf 3162439) (lf 882803388063301668) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2885787659) (lf 107215269134371) (lf 8560199068592405823526) (lf 2885787659)) (node (lf 1071961176664260774) (lf 963883575726948376) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6241853523) (lf 6375997476) (lf 6241853523) (lf 6241853523)) (node (lf 8121131109) (lf 972852292208951304) (lf 8121131109) (lf 8121131109))) (node (node (lf 87970662170764) (lf 1134996726765027356) (lf 1062960569982206000) (lf 87970662170764)) (node (lf 9076653868811560468630) (lf 8855401021365870575662) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 1044957721042681906) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664395965) (lf 1098959680723779604) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85835946946058649289785356) (lf 1080977173353726030) (lf 9003002001051137835064) (lf 85835946946058649289785356)) (node (lf 516151) (lf 981902374564741206) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 115455096930384) (lf 1990819) (lf 1990819)) (node (lf 3522833) (lf 1044916484390387732) (lf 3522833) (lf 3522833))) (node (node (lf 15100813457) (lf 8855256889685120040976) (lf 15100813457) (lf 15100813457)) (node (lf 12175328519691862294538) (lf 1004418175020449804) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980484331) (lf 8707529810309797806088) (lf 16980484331) (lf 16980484331)) (node (lf 3293521) (lf 882808885621522468) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 1044946171204288548) (lf 1335431)) (node (lf 2617548809) (lf 8855401004873196158992) (lf 2617548809) (lf 2617548809)) (node (lf 120959836651660) (lf 1004403881905946644) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175194287) (lf 7969741112153366380552) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731940491) (lf 963859940119330832) (lf 7969822195638356869162) (lf 9731940491)) (node (lf 133603213598867) (lf 138546787581976) (lf 133603213598867) (lf 133603213598867)) (node (lf 12544308438262711205956) (lf 860288695038050342) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 66528306077753) (lf 747674506507878412) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85771907383428) (lf 837769597188259894) (lf 1099008059235991600) (lf 85771907383428)) (node (lf 12886417590) (lf 864793391090106426) (lf 12886417590) (lf 12886417590)) (node (lf 139103053766813) (lf 945863680263340100) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105583) (lf 972858889278455828) (lf 2105583) (lf 2105583))) (node (node (lf 8117288054694580748428) (lf 1080987066810892384) (lf 9002902928456405270596) (lf 8117288054694580748428)) (node (lf 1597507) (lf 74773166325768) (lf 1597507) (lf 1597507)) (node (lf 7047274567) (lf 1098993765584617535) (lf 7047274567) (lf 7047274567)) (node (lf 3326251) (lf 909818389160312868) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630683653) (lf 3375473) (lf 1098999263142838308) (lf 4630683653)) (node (lf 7046832137) (lf 963856087935844376) (lf 7046832137) (lf 7046832137)) (node (lf 1071978770998051014) (lf 990873288258060308) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 111225344864161882050265136) (lf 6936777487219280986120) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 9731956875) (lf 105557613084696) (lf 945857082320945200) (lf 9731956875)) (node (lf 4094107685) (lf 7896134290838605381660) (lf 4094107685) (lf 4094107685)) (node (lf 9076798002144061472918) (lf 105015708942384) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599027) (lf 972854491231944716) (lf 16980599027) (lf 16980599027))) (node (node (lf 31337759285257) (lf 963872585778118714) (lf 1044932977064804402) (lf 31337759285257)) (node (lf 9224227824150620029098) (lf 9298122889031309770816) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555800657) (lf 945864779774967878) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658067553) (lf 7231952420594004721684) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319063) (lf 963849490866044944) (lf 9003074065242245660740) (lf 1319063)) (node (lf 12027664488512300269574) (lf 1004418174752014344) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8121098345) (lf 1062972122370768988) (lf 8121098345) (lf 8121098345)) (node (lf 3375425) (lf 103358119936036) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208351879) (lf 3375485) (lf 828753596270444582) (lf 11208351879)) (node (lf 15839232170) (lf 1008906378532012056) (lf 15839232170) (lf 15839232170)) (node (lf 7718264915) (lf 122607492284452) (lf 7718264915) (lf 7718264915)) (node (lf 16443662515) (lf 846751502105542664) (lf 16443662515) (lf 16443662515))) (node (node (lf 44533509398537) (lf 837759151358033948) (lf 990899676335603760) (lf 44533509398537)) (node (lf 93696104730989123407855638) (lf 7084387489496965791790) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 129749620613168) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658288700) (lf 81367081975828) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550643867) (lf 1080971125838446656) (lf 9002893914660080746552) (lf 12550643867)) (node (lf 106115557187741) (lf 8265123242996786741326) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925349) (lf 1004418179181199434) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 8117450179329202356244) (lf 3187075) (lf 3187075))) (node (node (lf 4362346525) (lf 9297861653864642740240) (lf 1099005860212703312) (lf 4362346525)) (node (lf 14564237449) (lf 122604942032908) (lf 14564237449) (lf 14564237449)) (node (lf 16846250187) (lf 9002641686692668473352) (lf 16846250187) (lf 16846250187)) (node (lf 3162443) (lf 1044932977064558628) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10403029131) (lf 119857706909763) (lf 8560235097389424853030) (lf 10403029131)) (node (lf 4362477615) (lf 113257751363608) (lf 4362477615) (lf 4362477615)) (node (lf 6241804357) (lf 122609640030244) (lf 6241804357) (lf 6241804357)) (node (lf 138554908754148) (lf 1098953083654373384) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10403094675) (lf 837765199141748782) (lf 120952453726256) (lf 10403094675)) (node (lf 3825655833) (lf 8855446057362144362542) (lf 3825655833) (lf 3825655833)) (node (lf 6510321755) (lf 1004423675531460664) (lf 6510321755) (lf 6510321755)) (node (lf 9445872513900345000124) (lf 7748380189865518874644) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127663781805736230924) (lf 981902377450422358) (lf 7969876248729490063420) (lf 85837127663781805736230924)) (node (lf 1564855) (lf 9298167937122211463254) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 120952655151184) (lf 7852597349) (lf 7852597349)) (node (lf 3490073) (lf 8117513229723985657876) (lf 3490073) (lf 3490073))) (node (node (lf 352291) (lf 8855274904083629555728) (lf 352291) (lf 352291)) (node (lf 13893197963) (lf 1004423672578670604) (lf 13893197963) (lf 13893197963)) (node (lf 16980517101) (lf 801715503818375176) (lf 16980517101) (lf 16980517101)) (node (lf 3391829) (lf 972880879511109668) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 286725) (lf 3424599) (lf 107757508788260) (lf 286725)) (node (lf 1368103) (lf 8265006115321614434320) (lf 1368103) (lf 1368103)) (node (lf 14832722117) (lf 1099000914021089292) (lf 14832722117) (lf 14832722117)) (node (lf 2072813) (lf 972852292208590856) (lf 2072813) (lf 2072813))) (node (node (lf 11476885643) (lf 878287698908119056) (lf 8707908129171172032550) (lf 11476885643)) (node (lf 62125695688721) (lf 117655797940248) (lf 62125695688721) (lf 62125695688721)) (node (lf 7852417045) (lf 122610311200804) (lf 7852417045) (lf 7852417045)) (node (lf 2023543) (lf 8560280116893024223240) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 963877534318641198) (lf 1062964968028782640) (lf 12013756563)) (node (lf 532537) (lf 7600923349557583544374) (lf 532537) (lf 532537)) (node (lf 68725718605853) (lf 103360469008444) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056887) (lf 765693305882492948) (lf 1056887) (lf 1056887))) (node (node (lf 121508719730843) (lf 1080981571400237142) (lf 1062952873400860732) (lf 121508719730843)) (node (lf 96718788228421268288241696) (lf 9298167939321234718810) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693605) (lf 129757338239056) (lf 7315693605) (lf 7315693605)) (node (lf 3473693) (lf 8707836061681529323540) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597587) (lf 3539297) (lf 134148203872292) (lf 1597587)) (node (lf 3825524745) (lf 9298140877041540218896) (lf 3825524745) (lf 3825524745)) (node (lf 1695823) (lf 891794096455729172) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 801715503818473480) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537279629) (lf 1008913528579162128) (lf 846774590507466800) (lf 10537279629)) (node (lf 8929061901273685835922) (lf 8855220867485170778140) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 65426780905495) (lf 1044957720237375526) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955258445950812216) (lf 882782497342259212) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10470203524) (lf 963877534855512118) (lf 8117396152626348228658) (lf 10470203524)) (node (lf 1531963) (lf 9298239979323086733370) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520860) (lf 1004423676336767044) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056415) (lf 6789203541226405904404) (lf 2056415) (lf 2056415))) (node (node (lf 270363) (lf 1135030264486920288) (lf 1098986069003206724) (lf 270363)) (node (lf 1614019) (lf 1004400582565707784) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 1004423677678944344) (lf 16577798375) (lf 16577798375)) (node (lf 3359031) (lf 1044926379994693668) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000375941) (lf 3539313) (lf 801731996492890150) (lf 10000375941)) (node (lf 12550791339) (lf 819750793317302296) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192783) (lf 1062930883168428052) (lf 62128917192783) (lf 62128917192783)) (node (lf 1153054011731837160) (lf 7231952413996934955016) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892706443) (lf 119859854393368) (lf 1098979471933243440) (lf 13892706443)) (node (lf 7852204053) (lf 8043744272225569259548) (lf 7852204053) (lf 7852204053)) (node (lf 5973401625) (lf 108858027065392) (lf 5973401625) (lf 5973401625)) (node (lf 16846315707) (lf 7453313345080875483148) (lf 16846315707) (lf 16846315707))) (node (node (lf 84628054144109948558278664) (lf 1080966176089964602) (lf 9003001997752602951730) (lf 84628054144109948558278664)) (node (lf 4362575931) (lf 8855446067257749012544) (lf 4362575931) (lf 4362575931)) (node (lf 106390194929471083827036192) (lf 1004423676470984774) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8657969249) (lf 8560117993903508357140) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269903) (lf 1134986279256260624) (lf 1098989367538090058) (lf 1269903)) (node (lf 13893165191) (lf 1044940126038065160) (lf 13893165191) (lf 13893165191)) (node (lf 1925227) (lf 1099005860212703327) (lf 1925227) (lf 1925227)) (node (lf 3522881) (lf 118753161773092) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122313) (lf 3539325) (lf 8560136018197622521894) (lf 1122313)) (node (lf 1433647) (lf 927847081589604376) (lf 1433647) (lf 1433647)) (node (lf 133605092909203) (lf 107764957872164) (lf 133605092909203) (lf 133605092909203)) (node (lf 16309182643) (lf 9002857859474782650376) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907429036952849072136) (lf 963877533110681628) (lf 1044943972181000240) (lf 82209907429036952849072136)) (node (lf 135802102669479) (lf 7896071250339426730030) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139091) (lf 1004406082942500914) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067180221) (lf 891794094777729044) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14698111115) (lf 963883580894396494) (lf 1098979471933440056) (lf 14698111115)) (node (lf 12953559197) (lf 1008919574282502222) (lf 12953559197) (lf 12953559197)) (node (lf 1990887) (lf 1044946171204460618) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 909808493958610964) (lf 3318163) (lf 3318163))) (node (node (lf 4362346513) (lf 7895990169053459496976) (lf 9003056058540317540434) (lf 4362346513)) (node (lf 127556637982856) (lf 882782499154460684) (lf 127556637982856) (lf 127556637982856)) (node (lf 13429788193594314408036) (lf 6789068426640514777096) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359055) (lf 101160438923300) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1044942872669356068) (lf 1106053)) (node (lf 819750800901554310) (lf 7896134284241535614992) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14832722061) (lf 860278798225293332) (lf 14832722061) (lf 14832722061)) (node (lf 7584211023) (lf 1098953083654012936) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 878301992559493136) (lf 846770192460939306) (lf 1155085)) (node (lf 62126769446929) (lf 119854821228568) (lf 62126769446929) (lf 62126769446929)) (node (lf 7852466245) (lf 129749620613156) (lf 7852466245) (lf 7852466245)) (node (lf 7986667575) (lf 9003074032256896827400) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 1008913530592428078) (lf 1062968266563715120) (lf 1220629)) (node (lf 991289) (lf 8265069186607118663734) (lf 991289) (lf 991289)) (node (lf 8389369885) (lf 1099000917242314812) (lf 8389369885) (lf 8389369885)) (node (lf 1007727) (lf 828743699055116308) (lf 1007727) (lf 1007727))) (node (node (lf 121506840682637) (lf 1008926174237950042) (lf 8560262131081817030716) (lf 121506840682637)) (node (lf 141300197728441) (lf 1135039055815180400) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906709733) (lf 1004421478253002834) (lf 15906709733) (lf 15906709733)) (node (lf 3408159) (lf 9003056024455457079316) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409359877) (lf 3309929) (lf 1098993765584617508) (lf 1409359877)) (node (lf 3288637449) (lf 1080943083460100112) (lf 3288637449) (lf 3288637449)) (node (lf 61028197556295) (lf 81370236452884) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856946257) (lf 74772159791112) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1286285) (lf 1134996725959720976) (lf 1062947375842476080) (lf 1286285)) (node (lf 7852204083) (lf 7084387479601361141788) (lf 7852204083) (lf 7852204083)) (node (lf 119311441748119) (lf 846770194809847850) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056315) (lf 1098955282677268492) (lf 2056315) (lf 2056315))) (node (node (lf 5838675991) (lf 1080971125167358006) (lf 8560136024794692288562) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 8855365002464456196160) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 1062972120760156228) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 801722102901522452) (lf 1958111) (lf 1958111))) (node (node (lf 221207) (lf 138551552344184) (lf 9002956971651933814852) (lf 221207)) (node (lf 1613893) (lf 891787499385962504) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 1062972122102333528) (lf 16577781927) (lf 16577781927)) (node (lf 3522871) (lf 801734195516096548) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1105927) (lf 3424633) (lf 91264834207782) (lf 1105927)) (node (lf 102816082649227) (lf 1008901980485435416) (lf 102816082649227) (lf 102816082649227)) (node (lf 1513271053890756686) (lf 105014500835364) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 140753663541480) (lf 7748461248061741924360) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 7600842263877932630150) (lf 10939727896) (lf 990895278289027120) (lf 7600842263877932630150)) (node (lf 7852040213) (lf 8855446047466539712540) (lf 7852040213) (lf 7852040213)) (node (lf 8120967257) (lf 6375997488) (lf 8120967257) (lf 8120967257)) (node (lf 2072701) (lf 7969840193544191967244) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252200188107194376) (lf 1135014320964337722) (lf 7969840217733447778360) (lf 84628054252200188107194376)) (node (lf 8389107771) (lf 9298239982621621616704) (lf 8389107771) (lf 8389107771)) (node (lf 9445746397716005191840) (lf 1062972120894373958) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17249050849) (lf 7969840197942238478356) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564823) (lf 7084252365015470014480) (lf 9003002010946742485066) (lf 1564823)) (node (lf 14564253893) (lf 1062972116733624328) (lf 14564253893) (lf 14564253893)) (node (lf 8255266859) (lf 5460866824533992112136) (lf 8255266859) (lf 8255266859)) (node (lf 3227973) (lf 134148203610148) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9731907717) (lf 3441023) (lf 7969876236634862157862) (lf 9731907717)) (node (lf 131403384971431) (lf 1080969471201902616) (lf 131403384971431) (lf 131403384971431)) (node (lf 1089988771729391762) (lf 122608834625572) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8389566579) (lf 8117450172732132589576) (lf 8389566579) (lf 8389566579))) (node (node (lf 720655664502898824) (lf 1008913529384468508) (lf 972888576092618800) (lf 720655664502898824)) (node (lf 9076653869361651925158) (lf 9298023799943902789678) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 1004421476105519154) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224653501) (lf 990873288056274964) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 33537050976269) (lf 1008919577168183374) (lf 8707836081472738623544) (lf 33537050976269)) (node (lf 1135012671898730652) (lf 1135020364117508174) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925315) (lf 1098989367538040895) (lf 1925315) (lf 1925315)) (node (lf 3326221) (lf 945837291111841812) (lf 3326221) (lf 3326221))) (node (node (lf 12953329821) (lf 783705508053106704) (lf 9003056061838852423768) (lf 12953329821)) (node (lf 12175328519692063694914) (lf 76972189941772) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1639378441600868452) (lf 7748299118475156291592) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3178833) (lf 1044936275599491108) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597573) (lf 3277149) (lf 1044943972181000228) (lf 1597573)) (node (lf 8486322024707295297670) (lf 927820696129224720) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906414733) (lf 122605479002132) (lf 15906414733) (lf 15906414733)) (node (lf 16175194347) (lf 6936723444023752441864) (lf 16175194347) (lf 16175194347))) (node (node (lf 1206980094170578948) (lf 878307490117713936) (lf 1098971775351783466) (lf 1206980094170578948)) (node (lf 102816619585683) (lf 1135030259721961496) (lf 102816619585683) (lf 102816619585683)) (node (lf 6241689621) (lf 134155384815652) (lf 6241689621) (lf 6241689621)) (node (lf 16577781943) (lf 7231790286609372577804) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677893637) (lf 107214061633582) (lf 1098999263142838320) (lf 1677893637)) (node (lf 66524816023577) (lf 7600923351756606799930) (lf 66524816023577) (lf 66524816023577)) (node (lf 123709890977949) (lf 1004413780731969604) (lf 123709890977949) (lf 123709890977949)) (node (lf 115457138689183988937637950) (lf 909808493555744788) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121508719730837) (lf 119859854639194) (lf 8707908141265799938108) (lf 121508719730837)) (node (lf 9445602264933595545760) (lf 666607518017028104) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906676933) (lf 1044957723190165586) (lf 15906676933) (lf 15906676933)) (node (lf 3522847) (lf 828753594659684388) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483134469) (lf 3309933) (lf 1098997064119549988) (lf 2483134469)) (node (lf 7046733833) (lf 819740897712504856) (lf 7046733833) (lf 7046733833)) (node (lf 113813078204559) (lf 972858889748545556) (lf 113813078204559) (lf 113813078204559)) (node (lf 70926084186161) (lf 1062924286098276360) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 3154255887) (lf 107214597963800) (lf 891813885987192880) (lf 3154255887)) (node (lf 3422855189) (lf 8855301932278463594524) (lf 3422855189) (lf 3422855189)) (node (lf 9076798002144061571270) (lf 1004423674591936554) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8255332411) (lf 801717702841729036) (lf 8255332411) (lf 8255332411))) (node (node (lf 12282159239) (lf 878307492936286266) (lf 9002893911361545863218) (lf 12282159239)) (node (lf 102816351084699) (lf 8265105220901695832128) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827031) (lf 909835982755938374) (lf 1827031) (lf 1827031)) (node (lf 2105473) (lf 8707664924895688933396) (lf 2105473) (lf 2105473))) (node (node (lf 778263) (lf 837748699420622864) (lf 9003002007648207601732) (lf 778263)) (node (lf 1630279) (lf 74773166686216) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 1044956066809110620) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506491) (lf 1098971775351734308) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134560903) (lf 3539321) (lf 1098969576328527910) (lf 10134560903)) (node (lf 15906201741) (lf 837769590141796376) (lf 15906201741) (lf 15906201741)) (node (lf 1513271053890756624) (lf 6375735332) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16577896691) (lf 8707691939896383438856) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175837705) (lf 878297595318222876) (lf 107757508788272) (lf 26939175837705)) (node (lf 1499191) (lf 8855256906177794457646) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 122610311200816) (lf 15101272279) (lf 15101272279)) (node (lf 68726792364093) (lf 8560280119092047478796) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107389979) (lf 981891934036115520) (lf 7969876246530466807864) (lf 6107389979)) (node (lf 68723839311901) (lf 8855401038958056620110) (lf 68723839311901) (lf 68723839311901)) (node (lf 876647) (lf 111057050402890) (lf 876647) (lf 876647)) (node (lf 17248821441) (lf 882786896194338836) (lf 17248821441) (lf 17248821441))) (node (node (lf 8191210140627507527822) (lf 8264843985735028801552) (lf 1062968266563715152) (lf 8191210140627507527822)) (node (lf 14564253833) (lf 666609717040283660) (lf 14564253833) (lf 14564253833)) (node (lf 15906726059) (lf 6789032397843495747592) (lf 15906726059) (lf 15906726059)) (node (lf 3211591) (lf 891810587452260388) (lf 3211591) (lf 3211591)))) (node (node (node (lf 5033271307) (lf 117660831105059) (lf 990883183661285414) (lf 5033271307)) (node (lf 1071961176664260750) (lf 981897974504865816) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5973368901) (lf 14965932068) (lf 5973368901) (lf 5973368901)) (node (lf 991349) (lf 990866690986868744) (lf 991349) (lf 991349))) (node (node (lf 87970662154376) (lf 1135014318951071772) (lf 1098989367538040880) (lf 87970662154376)) (node (lf 1515577) (lf 963865985822670894) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 1098983324385181746) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104127525053) (lf 747678905225494548) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 85837127537679366701088780) (lf 113262784872526) (lf 8707908139066776682552) (lf 85837127537679366701088780)) (node (lf 516143) (lf 9298140915524447191126) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 122609640030288) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375385) (lf 1062930883168305172) (lf 3375385) (lf 3375385))) (node (node (lf 15101075617) (lf 819734305072136208) (lf 15101075617) (lf 15101075617)) (node (lf 99740291233317385788735498) (lf 972854491702034444) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941739) (lf 9002677715489687502856) (lf 1941739) (lf 1941739)) (node (lf 3342673) (lf 891816085010481188) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1597575) (lf 3440993) (lf 118753162035236) (lf 1597575)) (node (lf 7046750245) (lf 963849493148254224) (lf 7046750245) (lf 7046750245)) (node (lf 129755929673868) (lf 860290892853379092) (lf 129755929673868) (lf 129755929673868)) (node (lf 16040943823) (lf 8560036922513145774088) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731940491) (lf 963877532305375248) (lf 8560118005998136262698) (lf 9731940491)) (node (lf 837769598262853778) (lf 6862972507520915324956) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12544308438262711205908) (lf 1004410480183771174) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 66528305946681) (lf 76969035464716) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 85771907383428) (lf 878304194132918326) (lf 6936804531906789441586) (lf 85771907383428)) (node (lf 12886417590) (lf 9298023806540972556346) (lf 12886417590) (lf 12886417590)) (node (lf 16980386013) (lf 1004418178778546244) (lf 16980386013) (lf 16980386013)) (node (lf 2105567) (lf 990873288056373268) (lf 2105567) (lf 2105567))) (node (node (lf 8117414157133615939732) (lf 1080987068958376032) (lf 909834882237677636) (lf 8117414157133615939732)) (node (lf 565315) (lf 122604673597448) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 1098993770618060882) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 91264834125860) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630814725) (lf 3408241) (lf 1062977062656868388) (lf 4630814725)) (node (lf 7046897673) (lf 981870486713761816) (lf 7046897673) (lf 7046897673)) (node (lf 999912930287337614) (lf 1004423673115541524) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 111225898279995991998988336) (lf 801715505831755784) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 9731956871) (lf 107215269134360) (lf 972878680487821360) (lf 9731956871)) (node (lf 4094107669) (lf 8043708243428550230044) (lf 4094107669) (lf 4094107669)) (node (lf 9076798001593970114710) (lf 122607894986800) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 1044912086343614476) (lf 16980599019) (lf 16980599019))) (node (node (lf 48929945329673) (lf 963877535123947578) (lf 1098976173398556722) (lf 48929945329673)) (node (lf 9224227824150620029082) (lf 8265123235300205346880) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106390194929471084095537232) (lf 1004418178912763974) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8658067521) (lf 828743700665794580) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319055) (lf 981863889643962384) (lf 9002920943954426413126) (lf 1319055)) (node (lf 12027736546106338197510) (lf 972852292678778888) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196226605860044900) (lf 1098999263142862940) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408193) (lf 107756703318052) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355835527) (lf 3391869) (lf 7969822193439333613606) (lf 13355835527)) (node (lf 15839084684) (lf 1080963973643681816) (lf 15839084684) (lf 15839084684)) (node (lf 63227757748243) (lf 105015708942372) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577880275) (lf 7748479262460251439112) (lf 16577880275) (lf 16577880275))) (node (node (lf 44533509529617) (lf 878304192388087836) (lf 1062957271447273520) (lf 44533509529617)) (node (lf 93696104730989123407757334) (lf 8855274920576303972398) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626072694859) (lf 134148203995184) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672121417788) (lf 801722100888141844) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698127515) (lf 105561169854499) (lf 972878680488017976) (lf 14698127515)) (node (lf 139101174472891) (lf 8855419053356566134862) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990885) (lf 972888576562495562) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 8560172037099036901396) (lf 3195139) (lf 3195139))) (node (node (lf 6509830173) (lf 6715398548333900709904) (lf 1099008059235991632) (lf 6509830173)) (node (lf 15637979273) (lf 76972189679628) (lf 15637979273) (lf 15637979273)) (node (lf 15772246187) (lf 666607514057605128) (lf 15772246187) (lf 15772246187)) (node (lf 3195211) (lf 1062947375842476068) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11476770955) (lf 138551552344099) (lf 9002956955159259398182) (lf 11476770955)) (node (lf 3288719377) (lf 1135020364117164056) (lf 3288719377) (lf 3288719377)) (node (lf 7852499027) (lf 118753631862820) (lf 7852499027) (lf 7852499027)) (node (lf 16913441010) (lf 8117513223126915891208) (lf 16913441010) (lf 16913441010))) (node (node (lf 12013707411) (lf 864786796906020910) (lf 127550328799280) (lf 12013707411)) (node (lf 8120639543) (lf 1008901982096457774) (lf 8120639543) (lf 8120639543)) (node (lf 68725987057755) (lf 1099000916973879352) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513899808129212) (lf 7969741118750436147220) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 86322065875085) (lf 981902379597906006) (lf 9002893916859104002108) (lf 86322065875085)) (node (lf 1564847) (lf 1080981566367072342) (lf 1564847) (lf 1564847)) (node (lf 7047258181) (lf 122610311200848) (lf 7047258181) (lf 7047258181)) (node (lf 3522841) (lf 8560235087493820203028) (lf 3522841) (lf 3522841))) (node (node (lf 417827) (lf 9297996761853464100880) (lf 417827) (lf 417827)) (node (lf 15772377291) (lf 1044912086343999500) (lf 15772377291) (lf 15772377291)) (node (lf 1974509) (lf 828737101985251336) (lf 1974509) (lf 1974509)) (node (lf 3424597) (lf 990895278289027108) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 548869) (lf 3490135) (lf 945863679390810148) (lf 548869)) (node (lf 3691372583) (lf 8855301925681393827856) (lf 3691372583) (lf 3691372583)) (node (lf 15906463941) (lf 105013292859412) (lf 15906463941) (lf 15906463941)) (node (lf 1957999) (lf 990866690986508296) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 783715955024183312) (lf 9003056034351061729318) (lf 13624369291)) (node (lf 4362477585) (lf 1135024762163740696) (lf 4362477585) (lf 4362477585)) (node (lf 6241853509) (lf 127556167467044) (lf 6241853509) (lf 6241853509)) (node (lf 8121147495) (lf 9003001974662858768392) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 981880387217866798) (lf 1098993765584617520) (lf 14161240211)) (node (lf 4362543129) (lf 8265006136212335362102) (lf 4362543129) (lf 4362543129)) (node (lf 8389402717) (lf 1004418178241675324) (lf 8389402717) (lf 8389402717)) (node (lf 1056879) (lf 8560054943508725055508) (lf 1056879) (lf 1056879))) (node (node (lf 88521223348365) (lf 117660831383638) (lf 1098981670956695612) (lf 88521223348365)) (node (lf 96718788228421268288176160) (lf 1080987063925211232) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7852564549) (lf 134148203995216) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 9002983966861419020308) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3162467) (lf 972892974139195428) (lf 7158066364012550996100)) (node (lf 7046897703) (lf 8855446040869469945872) (lf 7046897703) (lf 7046897703)) (node (lf 44535523139655) (lf 1004411578487455764) (lf 44535523139655) (lf 44535523139655)) (node (lf 8855513644349823500462) (lf 828737101985349640) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537279629) (lf 1080953530431176720) (lf 97861903990832) (lf 10537279629)) (node (lf 4094107699) (lf 783712105122873372) (lf 4094107699) (lf 4094107699)) (node (lf 103366625961301253300994070) (lf 1098983323579875366) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113643491687329514818043960) (lf 76971182948364) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1237015) (lf 981891933365026870) (lf 9002839868166017318962) (lf 1237015)) (node (lf 33539064487979) (lf 7896134310629814681664) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826911) (lf 1044942872669577284) (lf 1826911) (lf 1826911)) (node (lf 2023663) (lf 6936777493816350752788) (lf 2023663) (lf 2023663))) (node (node (lf 270359) (lf 131954482544752) (lf 7969939303522319876164) (lf 270359)) (node (lf 1630403) (lf 1004403881100640264) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 1044953867785855064) (lf 15638257863) (lf 15638257863)) (node (lf 3408183) (lf 1062940778772611108) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 828753594659766310) (lf 13221601413)) (node (lf 11745452171) (lf 837765192095219736) (lf 11745452171) (lf 11745452171)) (node (lf 53331750412305) (lf 1098983322371915796) (lf 53331750412305) (lf 53331750412305)) (node (lf 1153054011731837160) (lf 7305739390291907379208) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11745222791) (lf 123158389325848) (lf 891816085010481200) (lf 11745222791)) (node (lf 4093943829) (lf 8265105201110486532124) (lf 4093943829) (lf 4093943829)) (node (lf 66526963769431) (lf 122608834625584) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846250203) (lf 828739302619283468) (lf 16846250203) (lf 16846250203))) (node (node (lf 84628054252200188107210772) (lf 1080971125435793466) (lf 8707908135768241799218) (lf 84628054252200188107210772)) (node (lf 35738222026781) (lf 1008911877701107776) (lf 35738222026781) (lf 35738222026781)) (node (lf 141302345474265) (lf 1044943972181205062) (lf 141302345474265) (lf 141302345474265)) (node (lf 8657969217) (lf 9002839851673342902292) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564827) (lf 6420169578360718196752) (lf 8117513259410799607882) (lf 1564827)) (node (lf 15503909063) (lf 1044909887320743944) (lf 15503909063) (lf 15503909063)) (node (lf 7315742795) (lf 1099005867393450088) (lf 7315742795) (lf 7315742795)) (node (lf 3547567) (lf 120952453464100) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1140924423) (lf 3359103) (lf 9002857875967457067046) (lf 1140924423)) (node (lf 91277957943850287122169870) (lf 963875879145439256) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 133605361344659) (lf 107758515421220) (lf 133605361344659) (lf 133605361344659)) (node (lf 9224480056519836713138) (lf 882780299124572168) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 82209907429036952849055752) (lf 981874339434151964) (lf 1062958370958917680) (lf 82209907429036952849055752)) (node (lf 100617327796375) (lf 8265006131814288850990) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439131) (lf 882810542271004722) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719085) (lf 81369229459476) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698373275) (lf 963883583041880142) (lf 8117513249515194957880) (lf 14698373275)) (node (lf 16980123837) (lf 9298167932724164952142) (lf 16980123837) (lf 16980123837)) (node (lf 1892547) (lf 1044957722653294666) (lf 1892547) (lf 1892547)) (node (lf 3178765) (lf 7748542319452104507412) (lf 3178765) (lf 3178765))) (node (node (lf 6509830161) (lf 8043564121643404345360) (lf 8560280160873489334360) (lf 6509830161)) (node (lf 127557845958792) (lf 891789698409218060) (lf 127557845958792) (lf 127557845958792)) (node (lf 1639371844329750628) (lf 6936642379230459625480) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3457359) (lf 945857082320945188) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 1062957271447273508) (lf 1138821)) (node (lf 1035927981531652258) (lf 8043708236831480463376) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15906463885) (lf 1004393986301149204) (lf 15906463885) (lf 15906463885)) (node (lf 7584210991) (lf 747672308155727880) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887580933094851559428) (lf 837759150552727568) (lf 972870983906361386) (lf 9887580933094851559428)) (node (lf 1466419) (lf 1135026961187029016) (lf 1466419) (lf 1466419)) (node (lf 5973254165) (lf 129757338239012) (lf 5973254165) (lf 5973254165)) (node (lf 16577880279) (lf 666609713080860684) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677893651) (lf 1080959579020197934) (lf 1098997064119550000) (lf 1677893651)) (node (lf 8120639513) (lf 927841586850152502) (lf 8120639513) (lf 8120639513)) (node (lf 12839492374438441861148) (lf 891820484734795844) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1007711) (lf 846758097833033748) (lf 1007711) (lf 1007711))) (node (node (lf 121508719763613) (lf 1008926176385433690) (lf 8707836083671761879100) (lf 121508719763613)) (node (lf 141300197695649) (lf 127556167467103) (lf 141300197695649) (lf 141300197695649)) (node (lf 16443580645) (lf 990907373118521426) (lf 16443580645) (lf 16443580645)) (node (lf 3440927) (lf 9003074038853966594068) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483101701) (lf 3178861) (lf 990910671452045348) (lf 2483101701)) (node (lf 7046832165) (lf 9298239956233342550032) (lf 7046832165) (lf 7046832165)) (node (lf 43435743043599) (lf 122605479264276) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856913457) (lf 972852292208689160) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1171471) (lf 1135014318145765392) (lf 1098976173398310960) (lf 1171471)) (node (lf 4094058533) (lf 8855274910680699322396) (lf 4094058533) (lf 4094058533)) (node (lf 135804250415303) (lf 882798991828877354) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389615707) (lf 747674507178983436) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838921751) (lf 107214598504502) (lf 9002857882564526833714) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 927847084408291392) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 1098986074036666436) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 7748434233061047418900) (lf 1958079) (lf 1958079))) (node (node (lf 516123) (lf 702640708586242064) (lf 8560262135479863541828) (lf 516123)) (node (lf 1459221259480481796) (lf 1004411577682149384) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15503777959) (lf 1098997064119550015) (lf 15503777959) (lf 15503777959)) (node (lf 3359035) (lf 828755793682972708) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764803079) (lf 3449251) (lf 972868784883105830) (lf 4764803079)) (node (lf 8633913991695749628042) (lf 1080959575597105176) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513262256791076880) (lf 122606686879780) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 140753663525096) (lf 7969822176946659196936) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1187857) (lf 13087211544) (lf 1044938474622779440) (lf 1187857)) (node (lf 11363464596172407341076) (lf 9298167905236374257692) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 6510288921) (lf 14965932080) (lf 6510288921) (lf 6510288921)) (node (lf 68727732084845) (lf 972854491232206860) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1269787) (lf 927848738507571264) (lf 9002857885863061717048) (lf 1269787)) (node (lf 68723570860061) (lf 1135012667536113728) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564941984) (lf 1098987168514752575) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050817) (lf 8560136008302017871892) (lf 17249050817) (lf 17249050817))) (node (node (lf 1826967) (lf 7600761199080276983824) (lf 972892974139195472) (lf 1826967)) (node (lf 15637995717) (lf 1098953083654496264) (lf 15637995717) (lf 15637995717)) (node (lf 7181262891) (lf 630578717038575624) (lf 7181262891) (lf 7181262891)) (node (lf 3293509) (lf 828760191729549348) (lf 3293509) (lf 3293509)))) (node (node (node (lf 79174032212100) (lf 3506559) (lf 8560172046994641551398) (lf 79174032212100)) (node (lf 131403384938639) (lf 105561169854488) (lf 131403384938639) (lf 131403384938639)) (node (lf 1089990970752647314) (lf 111057050353700) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389599349) (lf 9002893888271801679880) (lf 8389599349) (lf 8389599349))) (node (node (lf 720655664502898824) (lf 1080971123422527516) (lf 990902974870536240) (lf 720655664502898824)) (node (lf 9076653869361651925142) (lf 8855364992568851546158) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 990896933328093234) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664527069) (lf 1044916484390027284) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51129237020685) (lf 1008919579315667022) (lf 9002983986652628320312) (lf 51129237020685)) (node (lf 532543) (lf 8265123247394833252438) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 1098989367538212938) (lf 1925283) (lf 1925283)) (node (lf 3457297) (lf 972858889278717972) (lf 3457297) (lf 3457297))) (node (node (lf 15100813469) (lf 9297942718657935556624) (lf 9003074076237361938520) (lf 15100813469)) (node (lf 12175256455500754599946) (lf 122604942393356) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104396091627) (lf 7969660047360073564168) (lf 139104396091627) (lf 139104396091627)) (node (lf 3211601) (lf 1062950674377408548) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1098987168514752548) (lf 1138823)) (node (lf 3288653861) (lf 9298086833846011674640) (lf 3288653861) (lf 3288653861)) (node (lf 15906611341) (lf 860285395295158292) (lf 15906611341) (lf 15906611341)) (node (lf 16175194343) (lf 7231871349203642138632) (lf 16175194343) (lf 16175194343))) (node (node (lf 1206980094371930116) (lf 927831143100301328) (lf 9002812842170206535722) (lf 1206980094371930116)) (node (lf 133603213631667) (lf 131949449314328) (lf 133603213631667) (lf 133603213631667)) (node (lf 7852498965) (lf 122606686961702) (lf 7852498965) (lf 7852498965)) (node (lf 16577650871) (lf 666609716033650700) (lf 16577650871) (lf 16577650871))) (node (node (lf 204821) (lf 1135002774548742190) (lf 1062977062656868400) (lf 204821)) (node (lf 8120639513) (lf 8265006138411358617658) (lf 8120639513) (lf 8120639513)) (node (lf 16980353243) (lf 107758515519556) (lf 16980353243) (lf 16980353243)) (node (lf 2105595) (lf 81369229557780) (lf 2105595) (lf 2105595))) (node (node (lf 121508719730829) (lf 1135026963804553306) (lf 8117459212916736180292) (lf 121508719730829)) (node (lf 1153027620231151776) (lf 1004384089891045384) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16443547845) (lf 1062964968028889170) (lf 16443547845) (lf 16443547845)) (node (lf 3162411) (lf 846767993437601828) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630618117) (lf 3342701) (lf 1044956066809085988) (lf 4630618117)) (node (lf 3825606665) (lf 864776894657298456) (lf 3825606665) (lf 3825606665)) (node (lf 131405532717199) (lf 1004421474092253204) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722499121) (lf 1098953083654111240) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5301739535) (lf 107214866432024) (lf 909828284765110320) (lf 5301739535)) (node (lf 7852154917) (lf 864776898415689756) (lf 7852154917) (lf 7852154917)) (node (lf 8191327264458147414166) (lf 1098983323848310826) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255266875) (lf 828739301008605196) (lf 8255266875) (lf 8255266875))) (node (node (lf 14429642887) (lf 927843788759089210) (lf 9002902918560800620594) (lf 14429642887)) (node (lf 138001260109995) (lf 8855401031261475225664) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827023) (lf 108858027147334) (lf 1827023) (lf 1827023)) (node (lf 8658067577) (lf 9002812830075578630164) (lf 8658067577) (lf 8658067577))) (node (node (lf 86441664369572614215221262) (lf 864770297587499024) (lf 8707908145663846449220) (lf 86441664369572614215221262)) (node (lf 56630687948871) (lf 122604673957896) (lf 56630687948871) (lf 56630687948871)) (node (lf 8121032807) (lf 1044957723861254236) (lf 8121032807) (lf 8121032807)) (node (lf 3522875) (lf 97859890708516) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208302727) (lf 3187075) (lf 9002812839971183280166) (lf 11208302727)) (node (lf 15906349197) (lf 864791188308672536) (lf 15906349197) (lf 15906349197)) (node (lf 1728595) (lf 14965669924) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 9002839845076273135624) (lf 16846332147) (lf 16846332147))) (node (node (lf 44531361882121) (lf 819744752848519196) (lf 945863679390810160) (lf 44531361882121)) (node (lf 93694038668630720082395158) (lf 819750797746552878) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15034163414) (lf 127556167467056) (lf 15034163414) (lf 15034163414)) (node (lf 114852675792889672658419804) (lf 747678904554389524) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537361555) (lf 1008913531800387648) (lf 8117450199120411656248) (lf 10537361555)) (node (lf 8389107741) (lf 963883578008715342) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 122609103142986) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157563658807279808) (lf 7748515297854340235284) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 2214830105) (lf 8855139796094808195088) (lf 1098997064119550032) (lf 2214830105)) (node (lf 15637995657) (lf 105012755988492) (lf 15637995657) (lf 15637995657)) (node (lf 16040943819) (lf 7231754255613330292744) (lf 16040943819) (lf 16040943819)) (node (lf 3227975) (lf 97861903990820) (lf 3227975) (lf 3227975)))) (node (node (node (lf 5033517067) (lf 117658683621443) (lf 1044926379995037734) (lf 5033517067)) (node (lf 1071961176664227982) (lf 1008919572671741976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852466259) (lf 115461539381284) (lf 7852466259) (lf 7852466259)) (node (lf 1024117) (lf 1044909887320621064) (lf 1024117) (lf 1024117))) (node (node (lf 1204243) (lf 819750800632234030) (lf 115454224498736) (lf 1204243)) (node (lf 4362543159) (lf 9298122879135705120814) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956382669815962) (lf 1099000916571226162) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345131228) (lf 7231871355800711905300) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85837127663781805736280084) (lf 1135020366734786638) (lf 9003074058645175894072) (lf 85837127663781805736280084)) (node (lf 1581247) (lf 8855446079352376918102) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 118753631862864) (lf 1876069) (lf 1876069)) (node (lf 3408153) (lf 1098959680724140052) (lf 3408153) (lf 3408153))) (node (node (lf 1008911880453062800) (lf 9297978747454954586128) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14698537163) (lf 1004421473555382284) (lf 14698537163) (lf 14698537163)) (node (lf 16175177957) (lf 747672307484622856) (lf 16175177957) (lf 16175177957)) (node (lf 3277139) (lf 909830483788398628) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204363) (lf 3473761) (lf 120952453726244) (lf 1204363)) (node (lf 3825606695) (lf 9298122862643030704144) (lf 3825606695) (lf 3825606695)) (node (lf 129757137682572) (lf 882810540257738772) (lf 129757137682572) (lf 129757137682572)) (node (lf 16040943791) (lf 9002758780282980319240) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537246859) (lf 981874338628845584) (lf 8560280135584721895466) (lf 10537246859)) (node (lf 1089973376620322978) (lf 7084333436405832597532) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12544308438262711091220) (lf 1004418176765280294) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 66527500640313) (lf 801717702841630732) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10470203538) (lf 878307492667850806) (lf 7231952437086679138354) (lf 10470203538)) (node (lf 1515702) (lf 8043744288718243676218) (lf 1515702) (lf 1515702)) (node (lf 15101304989) (lf 972885278027612228) (lf 15101304989) (lf 15101304989)) (node (lf 2105535) (lf 1044916484390125588) (lf 2105535) (lf 2105535))) (node (node (lf 8117414157133615939724) (lf 123156242038880) (lf 8117477227315245695044) (lf 8117414157133615939724)) (node (lf 581699) (lf 1004393985495842824) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 1098993765584724050) (lf 7986798663) (lf 7986798663)) (node (lf 3375413) (lf 945847186716147748) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9463472261) (lf 3457393) (lf 1099005860212703268) (lf 9463472261)) (node (lf 1400875) (lf 1080949679992307736) (lf 1400875) (lf 1400875)) (node (lf 1071978770998050958) (lf 1044916484390510612) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 111225898279995991730552880) (lf 8560090965708674318344) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 11745239183) (lf 113262784528408) (lf 990893079265738800) (lf 11745239183)) (node (lf 7852236857) (lf 8265069172313467502620) (lf 7852236857) (lf 7852236857)) (node (lf 1777753) (lf 122608163455024) (lf 1777753) (lf 1777753)) (node (lf 16980599003) (lf 1062926485121531916) (lf 16980599003) (lf 16980599003))) (node (node (lf 48932092846101) (lf 981886984287633466) (lf 9002956961756329164850) (lf 48932092846101)) (node (lf 9224227824150619963546) (lf 8855419045659984740416) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106389051217826615441096736) (lf 972886377539240006) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 8658034801) (lf 7748461254658811691028) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564833) (lf 1008885487810838544) (lf 1098987168514834502) (lf 1564833)) (node (lf 12027736550504384708614) (lf 1004421473286946824) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175145191) (lf 1099000919389798492) (lf 16175145191) (lf 16175145191)) (node (lf 3440961) (lf 108856349163556) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208417415) (lf 3416479) (lf 8560118003799113007142) (lf 11208417415)) (node (lf 129754989936780) (lf 100063611633688) (lf 129754989936780) (lf 129754989936780)) (node (lf 102158438020456222074355730) (lf 122607894986788) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880243) (lf 8117414143935113560072) (lf 16577880243) (lf 16577880243))) (node (node (lf 82208726765350394861289480) (lf 878307490923020316) (lf 1098986069003108400) (lf 82208726765350394861289480)) (node (lf 101717107957927) (lf 837765196256067630) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 134155384815664) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245805) (lf 828743699055018004) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550627475) (lf 105561169879104) (lf 990893079265935416) (lf 12550627475)) (node (lf 12685107357) (lf 981897976518230094) (lf 12685107357) (lf 12685107357)) (node (lf 1876163) (lf 1004421477716131914) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 9002893894868871446548) (lf 3219847) (lf 3219847))) (node (node (lf 2214797329) (lf 6862972500923845558288) (lf 8117540285406610391122) (lf 2214797329)) (node (lf 15638143113) (lf 122604942131212) (lf 15638143113) (lf 15638143113)) (node (lf 9224444023324234301610) (lf 6124985639985762959368) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3244363) (lf 1098976173398310948) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13624254603) (lf 89619861536784) (lf 8560262118987189125158) (lf 13624254603)) (node (lf 7583703087) (lf 981902372551442456) (lf 7583703087) (lf 7583703087)) (node (lf 6241804309) (lf 122610042732580) (lf 6241804309) (lf 6241804309)) (node (lf 16443654372) (lf 9002956938666584981512) (lf 16443654372) (lf 16443654372))) (node (node (lf 14161191059) (lf 878307492130979886) (lf 129749620490288) (lf 14161191059)) (node (lf 35737953558553) (lf 1080959576134516782) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555816989) (lf 882808887433527356) (lf 53332555816989) (lf 53332555816989)) (node (lf 9335178535360133824700) (lf 8560036929110215540756) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 103914386186389) (lf 1008923975214694486) (lf 7969903270327254335548) (lf 103914386186389)) (node (lf 1581121) (lf 9298239994716249522262) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 127550328922192) (lf 7047258149) (lf 7047258149)) (node (lf 3375389) (lf 9002956945263654748180) (lf 3375389) (lf 3375389))) (node (node (lf 1368227) (lf 7600923328666862616592) (lf 1368227) (lf 1368227)) (node (lf 14698504331) (lf 1044957718492545036) (lf 14698504331) (lf 14698504331)) (node (lf 16980484325) (lf 846751500763168776) (lf 16980484325) (lf 16980484325)) (node (lf 3539285) (lf 1044938474622779428) (lf 3539285) (lf 3539285)))))))
set_option maxRecDepth 524288 in
private def p33211 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48d2981c1db068e4c060a88176a5ff12148d451ab893212148d552fd8e8214b497b845910162034434885f1032200c94b81a709514bee3a084cd0a124bc497cc1dd104a05dc3c4c7c70f114b660f492d8a5ef055435c845909bd4ad6360833aa0174ad48038ee308fe402a2a2c5290a89479e26884cd09862a028d7d1af1f0612548f346178c2e18542ba52f58a521d0494b86a125e72074426c84f10994bc629481dd0a121502977cb3708b22cfa976c5a90b854bae02b92e9808201ba973cf5f236211e48d652e59f1246d424191e2a5c71c6439086f688db1994236409f82b2027c0cc52e18e9617ec37c52df8a6a1a4c1e384baa0fb14d490792c30d2612ea838cf0120fa120c83852dd989636842418d32a3173d448c5848322f94b6e86f8f230906441a236c10908d94b6629487490a8249741c352d7875217742ba433d86f20cf296ac05700dd1e6e3dc879aa5a748248fa845916f14b4607f846ea59f005400e806ea59b4afc96152cb803201ba964c479090631fc1ed8c68a58f4b1c23d847320114b1e8138487200d4b1629a853109ad4b0e02b8212a58314cc29a8468a57f16b42d58732a57b091419d52bb850a2baa95cc3ab01fe11b295bc6c106794ad695a8ee908f63bb295ac495090640a28b7c74b22dd4ace3a78394a5630eac23652afa1d243d42139100a337466c8d0842723494ab60ff85a9041d09a605a8268a55707ac1b1852325510cfe1bc833ea553056c0cf52a78e6e19c436d40a583d60294079427786fa09da952c37703da0e42311c2730c3f188c30f8574848707ec03982428aa31d442a843998eaa0e62940c5c903f601cc9408243244e1d9a951d2a31c4e035c75b52a381b2036c6ea52a18e721b6a94fc1fb00ee090a3e7c8170f9d4a762c986f10cf54a6e379867c9cdb39f474384811cd91b2e2b185650d95483e2d7920ea53304640bb5297899a150294ac7550a9d4a4e3a786fca5231d540fa839684cf183c1ba8285016a099a947c0bf01e54a361b4928b8e9e0e5a944c73d07094a1e29487450896150a942c1f1072d4a0e1ce8583075d4a060399252a4ff0e9c29b8535079549ee3aa927a81eb01dc12040f181ea06f4078527d84fe0a244f0527b8a6207d42a851bba4f616242c291baa4f7403c2c09010a4f308b41108f98a0973ef410d904a88e3042423842db86e60b6a927c36f249d49de01883aea4eb0e9c02e80cb079549ce16f920ea4e3009c909829905dd49be29a9215004e055c0ea479d90d21e72936cedb04363bd2935c81b24d3217c3c0522b8c7e48ac3f246bb8d7a1aec2ba52679f86413410d8e2c842307fc108520f83fe483a932c3770731498e2c785c2a4c3054c270525f8c1e09fc31f443f8a6e032c21f525d8f8620864118820a49f07a41c4516f8c2a1cca8b6c53306f21b2439951558cca042415040ed83e203b20d1c6550cfd06860d081b9034545362ab924f0bd5448e2d08051077d3b2630d864a83f31d6c8b5859122aa163c2c6916d03f23b247f4916f059a0b2415b8f41229a448c92dc0fd008a49660c8811aa4af1d2c37b5255900221a43ba52538056035c04852518fa61f22927c82f10ae209a926c6330bcd492e31892498b8e179a923c5c90bcd426e1d785eb10671f343cbc84710651d6e7f4822f217907e67f485e122de07e42bb85610aba0eb42cc9247059a448c7a082c901fa0a8c8a683250662426c03985c904861e5c3ad882f0cee17aa923c58f1fd20adc8b752458d2e04e417747db8fb6215c3e452438cc61b2415152418d2e04e425c523f8fb6215c3b3523d82de025a91dc12d0d12052c35492398ef6208c42952378c32192a91ac61b04ed049635f84f2823f0494008811ea46714c42a845ed8b520b8c02f82128bd317b42a985e88c9f48bc08d46498c921c6c32752318b8e17aa917c0fb01f2075221fc625087d1c061be82748dff1bfc38b8700a40b080c9025223800e000c911522d8a6e10fa915c869107548a642b87da8fa71d6c3e9522790ae1e5a910c7d50fb91fde2e492208ec71d8c3fb5225800e0004415c59b07791d7e3af882a8fab1d7c3ea52238b8e0fc2910c82f0bd5487e3b28798a43b17ac3f0c7db10ae20ba138c37d04e11d963b287e0a4371cfc352521981fe048a90bc81f0edf21043b75215826604dc0135213826a04c4013439786ee0e5a908c6bf02ba13ca907c0630425483629983f7087d482e1ad81ed072d1a0e3d7886910b50e1e1b783868cfb1a0c2ae867c9617482c585830f05fa295a585d20b16160bec537520b86120bdc1838a5ea413133c26684c11509481e31c863722e9481607e865b0541480e0de81c5033d47f60ff8565052e0852893d12723fa480c80182a9225d449e89382bf054e0aec7ef51ffa3fe0afc15d8fcc8e3f1c7c38b815b0679480e15682c31fa147e68fc895b112a0a1447f51f9a3f2244414088a8a4033eec15b90a4a3fb47f4893d12705660b247e751279fe20abc89351ff9f720b2486251fd9fc2447415b914ea32b465431b8631219d465686886392329451e8fe90ad0c72451a8fec6370c6242aa8fdc3070612233a8fcc283051a22228fbc283051a27b28fad1f5099a130c5b751f5970613045b951f3808a048a016c02d23e600ac0178e8ea3e700b46ee80351b9900b601680330072373a8f8c1e90709) (ReplayFast.packedGroup 6 0xcfa197c6b1065d4e663a8854ea72f1d443cd53958e7a0e1c36e939390721ef2290c74d0a414e4628f81ef108d4e3e0ae9358a67b4cf431e538d8a8a4c5c0a5538b87d610c29c4c74d0a3a4d029abc51d0e9a4d5a9c3c3852672052a9c2d21305e14e0e36484f6a703044c0a345f78bee15d29bfc09b004d4df62fe8648a68718349a15349870e4d24071537b817e4de61228700a6ef202c3bf478da4d21e329bac40308394dce36e88658f1221929b8c15509c14dbe127825ca6db08fc12e536b817e02929b4c05704214d9e2d482108a4307bc290854ea6cb14742a7536382ba13d29b0c60d08614d7e2f08422a6bb1abc270535b8f72218a9acc3f709e94d5e0fa854ea6ab0fdc21f479b83de1e6a9a9c1670d9213d29a8c3c108794d3e08981768e0f0f042208727097519060a2877d102118ee32087070c754d363a38386a697030407953498ee21f0a9a3c0bf0e014d163a4838724ba150a9a1c0b7086121163e28844a68307cc2a7533fa4d21dda99ed3310a894cee17a814aa6731dec3e1533782a61abc99ac45909bd4cce2a193319042210a997c0bf048a4cb630d8700a657189438053298b524b0a993c4991bc14b3607292cd0c7d4c9635784dea64720e443353219072206a98fd287242e0392984c2291f910e661bb83988f37147c2a747938f361e4a97ec79510314bde029805503a94bd62c685c2a5cf06dc41452d381c618f4966c77310894af630c8440a52f005c03752958b1a4bb2944c6190c8949f61e084baa4f33ef42c38fcca4ef120478852718bfa3b22930c61b04e51ede3db8824a47b042433282a2a477003400c812284df0df4137509b86f649c21cec39d213509d60ff8274a3e31a2497e516f899a4bd283ed1e725a5188e1be8622a09707fc9664871899648ea437c1ff261121b60ff907c90d741ac9734869a4f2412a42fc741252d2176019923c90b314ac97b46bd8d7a45ba134c37504d1215e1be92bc909f0a2c93e48478a624a52420c36f251120ae1ce927681eb173c07a48238ea6192a40bc52b24c1203e1cf882a87130dbc1c4424183f609021fac3a107e9150e294854287730e7c1dc43bf873e0efa16ec37305b90fc61d083f085b30dcc16c42d786e60b5a195c37106551f1e1b791f0870b0dbc1c2438386de0e0a1c0c36f07010ebe1ce83ae87770e7c1dd43bd873e0ef222fc3a308bd138629584e0886314bc218478f8f8e1e3a3e2c7c70f891ede3e387b68f5b1f1c3d6477d8f8e1df23b9c7c70ee506de41181b68f0f208c3c347e990461fa23dcc823101d1dc641187708ef7208c3bd476d8f721db23f9c8170fe51dae40b876a907f210441f47e790821f9a3fec84f0ff91e8642787a0900b213c402483990be2172406c85f10191fee42f87fa8f63217c3d8479590d21e523b0c8690ec1202e434880a900321a440047e590d21f923d7c8690f5d1e9643487a4902b20e440a47f1908e1fc23efc8470fbd1da642387688fdf21643f7455790ae155a3acc8570eb11c56438871490cf21ac38a482990de1c52413c86d0e291e5643387148aaf209c2ab47939052155a0dbc793036d1e463c881b68f1f1e540db478b8f1e06da3b0c78b036d002e3b0800a8ebb1d7400547598eb2002a3c0c1dd0a52150c40d885f0f0205440bb885d0d621b6c40c88690f5e0ae4196432986e20ca2196c37106590cbe1b8832e89bf14ac26f44a98a5a12a2253c52d094d10ce297843287df0e841f743f387420fca1f6c3a107d9150629485408a7b14a429e453f8a5214fa8d3c1e9234d4ad61bc92b4824b14cc09245518a621542959c37725650e660fa8398a58707fc96152d784024b5a95bc379256d4aae05392aaa5a30eac96852738b5e49ca943c1e7250d493e3a4924ea53f173c94f524383e24a3a238c66508e148461019242a2470e7c891451b8a364842139c37d04e509e61be8278888714dc22144ef8a6613ba201c3a9080510f629b843c887714dc21d44418a6e1102176c37b05d90bc61bd82f085e70dec1794469875611a21a0c37906810cee1bc833a86730de419c421383fe084a107c1ff041d08560ff8214853b080c14e42a184060a82235c3ab08d508360ff820c897b14d425e44bb8a6a12ea25cc53509710bae1bd82ea85df0dec177520b86f2482a152c20305490a7e101829e8547080c151424f8402093a1e5c3a7079511be1d5846e896b14d425a44b78a6a12da1c9c37707250e561bb839487230ddc1c8454d8a62153298ec619241913de29984f689e714cc27944f18a6613c227ac53309e9152e298854a8a9314c42a4454f8a62153a983c3a7260d4b061d592c0a51b07b494652418a6a49028aac20322a949161bd92448bdb07fc2f6531b8c36193298cc147262f20743bcc84f0ef14c567f184991fe109d610682130b5609d2989c271018e02fc037478d8f1a06da988c58f0b864c3e2b2867a900f208c40347a9909e1ea2986c61b0c8d41c60348e269df73bec838530b83da0e5a984c05b260a0842137c73304de0752983c0630b5e0f2a982c0c70186009a8d3c5290e921502836c749099e142408992f124d64c0a835d06b08ee12442468f56a0d741ac24284811eb141ae7bc8499234d11b61d5846c9def3bdc83684991df93bde248848d1ded3bee9828efb093241aa982c48509023bda91ac37d017e)) (q (ReplayFast.packedGroup 6 0x162c01e83ae99230abc1638c16990317242f54c778b26522a632c38918c31f1442a4c5d8b920e7262cc74307112f5e6438c6517ae524462e4c0781fe47ca5ebcbd706f20ddc6488c5918c231dc2418c0703220db2630cc5919220de41bb8cd706da065c6404c5998c23162648cc59192231861538c60992331646978c7719ae320437982ad1921335e24a8c07008a335a697c48108f632443798c8099af064490c4c87990e31941bc837b283a0a7c603865b09323242643c37906f65074643949b06f20dec66b8c310902525c6234cd7990e526c1bc837b059a0a7c32d84831b39321e147837906f6507469782cd183d30360278cd6978b2f146438c0d045e08d491248098f1e2024a2e5225a90e2e82911c0770b9e109c1f84cd7884e0ef25e2cc0d290e53146438cd717894886213922324424892a65c64d01e618e406c8a12a99348841f84c87981a521c64354c7850a0a345244c87a98a321c629823b17315316606837b06fa4ab266bc22d19ad530e096938d298348e40a354898b265222a5fc4e308d152f60068019024152ee14f829d0aca52e600c82149a5f0de41bd8d2f292e339aa5bc12306d61a02a5ac07d049d52ce0398090a9631774044824ea95f201c41454ad8b92155a9d4c5cf07e11eae9d487aaa957132c2698a18a95328744e184c91451529e4d98301136d52961bd837d294716bc0318214a943166c1dc549f80ee173c1f9549d8cb219e2a4dc37906f6042433282a4a93315e492654978cb60a7aa4ac8370129524e0398094a9230dec1bb831ca91f064c8f9548d8dde19f2a45c65929131bbc34052b98b36013c1df4ca789564ae264dc041193303fc0904c4d8cb24b42606cc0d19320dec1bb8c4d05520c6464d4c0d86f20dec14f941d0cb6303465382cd1899521e1bd837d290b015c10654298c1e50a2a2ec4cb28b9520e1a98840a9030dc43588794a83f06f40e2941ea6931d1c0f2828d269151fe10081ff04e5198e23284bc8cbf198c32f547d8d621b72a3dcf3d22ca0b347f253f5804e4c149fa547983b205e2a3bc751268151d638c87270c8d51ce27e86af0e7607749d083572829020e0418079083951c605381eb033d51be2d983e4a8db059c36484f2a82f1ceca0b40bd817602f401353658e9a4d92a35c1510d620cb2a34c1f5108d519e34a82f2a8cb1cec27e8542a8c707cc919546186ca0e5a9e2c1e7088e4f1216ec68d025e0b72a2fc50b02f1517609686890951516e54d937314c5516688b8e89045a40f2a2bc2311f914dce1a79372a8ab5154a2b8fed045a4302a2bc23b046a3ee2a2ace271ca608bc6fe41078606041aa29c30302561a2c16e54518d124e344298821100e1514a27c1a709515136119910aa89704e425e544983c6052a9c6c6890d49041e095938c8207041c08181d4a71b1d040f184d32719511e3a98ec8a5431abc28092a0a88b07841a9873d28870c1c1c247ff893a1fe43ff880b0efa137c0d68144a8830de40ad81d4a87f05741fe84f4a87b2a6c27e8a8c942b28545c38a2d088e2da250aca15089611245b24a159452111450a543b8c4a032c2205439a83a449aa1bc5230df950d61b58605015a098aa19c15b256d0bde17b89f4a767196c33f52d382a6140c94c521783b2112c3a2850927651e4605b81d9088e4e843c5d21701c51e0e3a281e725a5050e063820904ed034e3c880e281a305441b881d901a605cc06880d50f161de40a140d38f061dfc3bc876101a6050aa18c5930cf550463129410a85f09c40e582f2a85b4cac597542b8222075c0bb5429850a18f2a00d40102ed509e15b8e36a4230a8c908866509e5509639086910d2e4ae427947e78fce207aa11c0ad06be4aa2a10c6910545507e0568198a833141c0f19418a83b03f414e541b827212eaa0cc4cf282f1504a0ad3210db5504e1d583a909e150460658276a81f0ffc0b284f4a81b0fdca06533fa67e05caa06c7170e36502e27a9409838a48b2590c6b10d5e2c82a03c677220150161ac9290a80721940bc54018f0e1ed29b9c1510d624dcc0bc53ff8ef21e2a9fec57d075d4fee10882f0a7f3219436d53f7a6ee05e23c0c50b0f014fd61238700a7e7054c26f53f1838a13d29f7c08d04b94e7e1ac939ea657032c99553ed81224fae3b687d0a7d31f441d753e78342480c0cf93e701dd4e660f79398a7cf01040358156a7cb0f0422053e384960cfa9f0c04125ee009a9efc3c108754f768c88f4d093245ea9edc04127b34bdc03753d7a64215029eac58f0cfd4d6635f9358a7a717ec32553b583ba133c08993b525e14f460ae8515033d4d160f49344a79f156c2b5867ea79b044c0ba53cb901a206a9e4c38702f24f1e3c387c2a78b02dc07152d38c1a02dc96953c38ea249c29e0c74b0bf63b229cfd39f048a0e5c0dc81bd27354efe3919378865f1d4c942415982a20cba0abc15702b2009a9dec5e104c50cbe1a7832ea77707c494553b982ba067a9dbc4df08ee1b5a3c8c76f0f214ed698b814c906f1db441b53b3a4be4a1a9d8c68f0e65197e32f8732a75f07b49d6c753072d4eae3e193a9904215129cec15b27394e9e01b8094a74b1afc28986fca7470d5439e8386a743142c39d8542a73f091438b871b067e07149bc525f903e20fc3b788190f3a0a2c05a860f24be09a411480e4a73b09149cdd3790e46) (ReplayFast.packedGroup 6 0x23ea48808d0a6214d429b841f17fe342c0478da51b2235f46528d4907a23514251842716a535266be808d03a614c429a81c10a6603bc5e180d71442116450c4ca59afa369404681d30a6a070426784c1194a35141e880ef1786035c4dd4ca58a6a14dc2138a72811f52441cf808f1b1a35d429d8d75011a14d429b8ca5084e34f498383d1193e08a45dd4ca58a6207040e485330a6e2d6c2818501157e2d9c378819e811f14c4299853709b611cc6bc808f01ae2efc1e88d41084e2d6c283844b16c217e45ae408f9af201d404681d30a6207042998537194a03bc1e88d4118fe109c01a8b5b07de14243f1876d011d32962988533194a14245104d0b9ab6357c2398d6297ff023420f949103a607041ed80ef1a16356c6b18d5717662ffc06b85310a6a116427d8a189a1702340e981c107b603bc1e694911a1636446be8d29978633cc6a24d0b811a074c0e083db01de0f34a4885310a6e2ffc26d8d75177634f406b842709f628425ffc08d038207246948d0b033e2ffa694c5310a66142428686051709342e378867c994b14c40e081c90a66274c510819f0a0e1bc45124bff8a6214cc56485070c0a2b2a5e4c22f18292a5607e82a28b432134413439f9b022ffc6d4839f292236542d084731b6d168654a8bff1b520e7c2d08d292922365429a8537080a359c6208d49260e0f4465294d31791310625184270a6214d429b84cf16a52ffe1cf85a11a5252446ca81d303820f6c1e68bc91b0235246208db7082610145ff80ef1ace33ce06b842729dd31062d08d29073e0f346a48d811882342ca488d950e4a1c7427c8dc7082a10246e186fd1ace1b542138cf29b8f13e42d08d291b020e7c1ed8bc91882342ca488d9503a614d40e081c90a662ffc0cf80ef01ae05c44e8845913a5310629885351882135c6d44c41988236dc1cf949108e63652620c39f2922365429885330de614940ca8c41258a11e46d445a1873e52446ca8475258a36a2028c0510b420ef2679c5330a6e2d8426d84091acd0e7ea6c8d29074a371c54a85350a6653c46208115090a124424b810f1b2a36a46db847129c233cc20983cd07b6370c0fe840517fe36046a48bc91ace0e7c0278075084e002e00587df188553c66e381d30382525c6ca847d08ee36dc6d48413079a0f6c5ff8d8101de35245e480d729de109c2028d66a9df14d42998537141a116450754d9a9b2371aa76d2f30d5153ae0ca811ea9d305ac08f4871862e21c2a6cc4990902536462054e381ae109c50754e189321044694439d8b060e72a6bc5330a6e533e04485dd0805533607e907d8cb60a8a645c6f30a492a5683e8da929ae074c0e08533299a365454a8bff1916359ca718d4907aa36040778bc901ae11644de4c8ba9ae53346ca94e119161cb438e85310a66102c6c0864508b2533c54454e3a9ae53346ca94e1084e3602a70c5330a6e116453a4a95a99a3654298853319162a5436685250826064c6948483188153369608535292e310432c8dc708da0ae4679507da0fa5334a6b84590a6214cc2608a88a0fb12fca718c4120fa5366a4b8d94a99f11145454a95a9b2322c396871d0a6e53846208a950a46360432294cf1a52104c2028d6729d2046451c54e983a614c40e084271a9253a45488449137e0f4407754e9a9ae13041e68da8952b53646c08531152a14dc53e872d0e3a11143228a98a9cf213435454e1a9ae14cca4b8d9529c2116454754e1a9ca322a83ec5310a6a14cc26b907d1b51536664594e129b25396291811ea9c3538462054e39b8e12446d454e199161044a678d28a9b3322c6c0841703a614c40e0853714fa2a5422380f31389322e6458db70a0e36dc29885330a022a229c9d3930db1322e6db85310a66322c54784fb1529322e64594d9188236dc15a8cf329c211fc6ca54e18a6a14cca2554d9a9b2047aa6fc6050ded53661b594d8a9b7012409054d98382072468594d929b6067c0228c8b055e33cca6ec0fd0241536e08f94d99a1631041638c8aa9af19346c094d58a6214d429b8a731502111454154d38436322aa68c72d0e3a191aa67c4990906371ca66d4911b2953163a2844b250e52ae998863e8ed31da4005464d8e5a1c7432654a9a7261b6aa4dc2df06312f7e5ef8bfea92f14d4299948aa9231964960548b81fe11aaa25c3ab08e12f7e5ed822f17bd4f2637a81950a4948963648167067d487629485070cde217c8fed2f30d4947ce16f91fd0541378ea5594a89baf16a46184d9d8f620cb2697cd2f056e0ae46ee4d2f9bc60b346fd4cf586620b7c14e4cef8d7e13ba673c5650425338e11d8fcc996f035c04b4cb38d9a17a2648c0750121321e0ae84f698bb0cc41514c4380ea310a623c59b009e0ef2621c5c707e130362cd8c0c98630b7c1094c1f8d821be260ec2df0541305e34b944a97c30f2c02c83e897af01d42e3921d07e100be01a802f1bad2f4e27192d086f30e1463086a4832f2f5c643819719ce0ad460f4197983a2f5c643819717c20ad45e9419786f2305c24a849919de065c67a437998620de261cc6590cfd30c615a8c3118720adc0cb8c469863124c23d8c47186219642c5803d0cfa4a743668c5d188530460ed93c886f309446088495093232cc65b819786f20ddc0cb86f306d930765eb8c871922338c15a8c1c99232f5c6438c9099af))) (q (q (ReplayFast.packedGroup 6 0x1024a4892c5173e14cc29b85b31abe36946c684db082a53446d68d790c62109c5ae4c8f8082048263ad2c5173e0ed42d983e098e30a2c0724c578cb619ea617d4910b6630162388bf2979b064c08f4a138a7618c42138b6288e30014016c02d142611c4a4882c7179a347423c8bffa58a34825e6d491092a120c6c8929b1a0d11c6509802d08e20b346994471942600b408685350a66126496e83ab08e2325a509c02d142631a424c8c949427284ca488c7a942700b42418c68805b2e7c01683db17fe10442098405142630bc2488479179a52446b88c051952372a617c57f1abe2fdc6bc8d291b592f362bf8bf31ab635d46948d9894274b2463f8c7b0922524464a402d973e074c0e085370b66315c2098405005a524420894d101de2f3411a8bdb18e2323c5098c74979b2e741668bd0805b043401684050e5a1c742d98c9f172610443228c2f1799327e20281d3038208d45ed8c7118f603bc6798c7498af315c64f847f18f608d45dd4c9f990a08d45e14c57874a14d429984712922315c24b8c9d992a325e15a8cf698af3214628cdbf056e33c25ffcbff292231446df84911b49314624b848b1b652ffe5ff8c47891611fc6c64bff9b2211e46d24a1381ae109c3188a12975f14d429b8bfe973f2ebc5cf823b0a6a14dc6639307192d2ebe62385370a6a4c1c1e88c9d07aa35042d98baf091e2eca5d7c5370a6a4c1c1e88c9d07aa3504a4b8475175d311e636822f198d30ae00c82a0975f14d429b8c9f260e34f25cfc5350a6e2ebc9838b9e983302b408d4bdf808a04825dbcbb3000a525c5db8c7b17b6105420b8c6908f632125dbcbb3176e2f7c20a84171a4a525c6c892c508ea36925efc00517bd2ede0028bb717be2ecc96281cf0e3a14d40e087290a6e0f841f483a7260e2f8402c856918320bcc12b8c15072e0c6260cc0450e4a072407e94cd004e01f492c833e982b305415482bb19c9305667c82af19c12ede5d99497000a10545f992c5176d2f262838b60976f11cc5fb4bb398162f241cf4ba383f615e4a564a23815a047a0fec14726720e12047cd6b09b63662002c00529ae07f404784071746288c6284ba3806e31a2511cc75080e0e7c63493fd0fa21db4a5980d918ad193600f8122877f007c007812083fb0014a6b93ef006a0e7c2bf83bf0fa20ebc0fe43bf8a66001429b85d30806007c038800f077e00d43b6809502d6046c60a41fd800a101c1df8cc2811f0014a6b93ee800b0e7c002822f011e07f4002839f0c9a53ac65f464d83821c741a18397046608741578cbd192e526c65c45578a6214cc9e443bf845e0e7a003c0fd0235001604781fd183200dc002864d292e104468e839f198602340e981c11a3203cc31c80d9144500160158037073e1cb438e8647000e001469683db17990016a4b803700560e7c396871d0c8e001c1df8005005602340e981c107b603cc5d98ba3176d0efe68e83db1775001e0158037292e30ac0038d5b1a3a2eec1e88d3d244235d2003c08d03a6070400283bf1abe03cc5d18d78800b15e401b80070006001468a8cc31a22171c926882f2452155c22d83f2877f0efc66586331a990efe0e081d3011a03cc2bc802b000214c429a85c71746333c5db863307a2493469c859b09460efc5bb4ba3805648843188a2301b22e8c1e88cc6944714d42998a22985735ac6968bcd1856361260ccc471832323a6b3c3db0839306604781fd082230646349497090231ea6abc42700a1306662b808f188e323c1cf8d671aae30646b84d579aae359e2088c689aaf01d41cf857d183236241d78d5381b24fb260cc57d1a163062623c1fd188e31c26a6cccb011a074c29a81c10a66355c07980d91445311e2f09497188d32a62bc8d89195234a69258427105e48a46214c47873e15e4396871d18ea19149258c47185e20bc41a92290f9e310c1d7842718d20f446364c8b80824b2c0904a239446116450d4c4780ea15e4925883724a530be2bc85310a6a2ecc5dd8bb700ea171c318924b105e20d4914876b18860fcc648844708b22dda615d4971b3214d429b83d107b635346d68c41084e128c5394c23832a14c42998c8a983314c429986ef0a4a05ac04a807518e12ffe627930718d928460f48749071249748d341fd985607f46178427185e02341cf872d03a61c740e08537299630521dfc82f10621f4c3af83bf098e16f20fecc27073e14dc29a9307181e088c60a408f811e284461e8c2b189607f42498c228ebb306415b8c0a83fb312c1cf81fd091230da0fec1fd1866136c617808d03a607042998537079a0f6c6138b9701de538a0fec3a500ea0e8429a853308e23064960846b03fa159407b801907b649fc5cb8c27185e00ac213804f0eba1f546234a11811e02340e98531038214cc29b8d2917fe525c6b38d81079a0f6c0778d531aea34f45dd842701ae284427d8a0e9aa7023c6948bff1ace360423e8d89011a074c0e083cd07b6354c0778cf317a13606a4b8d8108e612246d04d819b6611f46c64d67a92e356c23e8d709a2314d429b859d0b3632749838d109a8314d429b8ca1260e3502654c5350a6e32a49838d529a53023c6df94971b22358c04681d30382359c6928d7d08ee36941ed83cd01de34a26b3c08d075a106a047c08f17fd352601b80951a171db49f44ca5a66218f25ffc08d0835) (ReplayFast.packedGroup 6 0x559e11d8221045a3e923b4c76901295596a6086a4aac7134c3a08544aac320743fe849caabf007c00c80ccaabb07d426a8550aab74c6429f555982720bcaaabc22d1ddd476e8ed822f2049555609784a8aaa304ac3bc884d029608eca2b52f9a5f2150a935d26b0a813b9611d822d1dc9530e69486391a333464772cee52aa240fa694cd29204a530c77354fd9a5e53f299fc151267d554e02c843caaa30ae41668fda9c7f19d49724e099c120adc71f554f8e76141c2a0554da76a2ad2aa5c5110a9155260dc84f2aa8f116425455458a160d54a35554389aa3762aa0c13308dd54eea9d823b045e380aa9fc12b1b6d54f627a84ef02c24ac2a9dd021045a39daa9cc4d5260d1eae3a087aaa67f044499f47ab83c61eaaa9bc7450a8954d63a2853c9dcb34647774d219a423b9299fc1d7267e051aa29c51309e91eaea2984d30f5554ce34583030d514ffe9ff8146aa6348e40a5552f888a041aa96c16702be11baa95c14b24721a92a94c13905e1549e0dd84ba86670414199552583d603ca697cd2f1bea0ad47205521aa4237c2a91c45923c1548615a8e3e829b1aac429877b029305340d38148aa3f046497d551d835a05daa8dc2cd1cad546633881111ea11e0639d8780a4eb4c1c93a8270aa2f00041d74b7d89922df2a8acfcf05723b7aa89c239043e3e924fac9f5061e0bf44d949f593ea0bec4e15511a04a0b14773550fa40e458c3199160a70f0c5c536501780be084a7dac237043e37da7d6ced91f5a0ae47da4fd583c24e1a772d0171dca0ae47ea550da47a0bcaa85c5170ded542653784cf168d541e0b38340aa0b018c10855039bee088c70442e380be0b8aa80ce0504423e82a7fc9ed1362134c4f454fd9a5e3832a7dcb2d088e2d12a7cc675022e13447c354f7a9ee13442668a90a9ef2e1c2678a96a9eb19c49c654f38d16370a199c333054553c659f8501169953be0f184d30d1604ac3a094ee9453133c51454ef8a8a2074910c7790f52213491051dda3b618cc8ee52219b6e051c15c86a49f173e2c91051d5a3a618cc8ea4f8b8c7218dc7c552219eea18cc7b94d419a824882a73c7370ce21a92a71d29b08455386345812b25cd536681882231f41535602b805505e5534e75380d51c0553463a081e309a61512a65d025055a3f5aa61c2b91fad3f7615c8fdc9f270ae47c942e385c6084aa56c03107394eae0f493aaa7fb4ff431b94aca7fb4ff481e54ad8c664082a4dc117028d51ae8d3925d0f8d4eae3a493ab0f8d51960f89264a8c31ae497e545f9a163242a2bc68b0d51025e34594e68127025c0018092a8a34bcc2a2543f8b421aa2a0dc0bf04e150663388309229d4ff631c9022a7eb07ac0cc4c2b85be30ac61853e984463e729f3c4cb29854f46a3f93f4a793131ca28509b8ae2426a8a4c68f22912fbe27d8beea74700dc1d74dc38e6e370a65bc02b196d1e0e2248782a7430774a2f539d8e7650628f8c4c723e11e061a68780a097521c8254d6b8b4635aa0e3c105038d230e0ee88c2997f479c65f478b83ce1e2a617c4ff185d48c62c19230a71f0d7c9ce53378a064cda42fc52910bd4d663a99264805f00f401746638d1e198a99cc34f28d54cc628c943ea5bb076c9d152c983de4f42960c1dd2741496628b9358a4a714649c7484783e2211a07ac1fb01e91f1e3a487c68a3714cc28d524d83720714079524b9f523b5c24c8f98a443515411582391c11487603985c9048148260ca8122a29315cc2b89215004e0f2425d513783d64f9a767c3fb018a10f26ecc6972835372e2d185a50e65371e0f694609b87133490e4db78d160b6a6d6c245244936a628a93989b3301f403c87008867150c3f384329b2b05742794d8983de152a6c2c2c1058a38326c0c7270e46199c30b4d798d860574230851909e535c62eb84029ad717442c685749abf14642374d4d80ba07526a0c06528aa34e611b823d28ad34ce6998d3901ae036c75d4d399bb203647174d33a1f239cc06a8ece9a5b34b479882af1dd534b616382b11fb134a669482b5059a44f2694cf77056e3cb2690cd21056e0ad47b14d219e560b3489b4d199a3245241668f329a330adc15a8f8c97432f1410d82171741071e0e481c71a2b197c1514d118a6e03040ea4cf383c2051a678c1ff074e16bc35d48c389fe1502460c8c1118615d2672c1db03ca07844d74471898e11c2667c1e903c22a4a5bcc5290a5a2de2665c1171481331e26785091f01330e08c8117146d32fe9048a93241213145bc4cb985220b4a654c3672775187630e8574993f14441fb940d0a9e06e40de84f50e4648b23c5c285016a112c3c59286992f02dc224860d086531d638d87230ded31060f980f2985f054c5cf4c05941a111450d4bef898221649e5853e97d707740bb4bb783ce111ca324b9f83ba05e2509c30105fe2a4a238c7412719023e16682b918b500b62d992c5011e00b42388bf6805b023ca4885b3180a284c5cf808f18ea16cc251802d021a00145db8bfb29a210145f58bef18825352016c5b3005a2eca509c473185e023e63a9491173e104c64b84090e5a1c7429a85370b661054322808f1afa36446b18dbb0c62109c2518b54811f1cb438e85b30c8a14c429b8c9f011e11cc6ad8a131ae9327e239872d0e3a16cc32285310a6636646ba86310a762e0264bcc750826)) (q (ReplayFast.packedGroup 6 0x44c9f34aab860656aa52dca5b15555426a8484d12bdd1cbe397872d1627040c2354a5b862a57c2509ca1316260c5452d55bbab76578a7adcf7b09023d6ab22ca6d02262ad25f5c15309fe2faab21c747071157be2668a6aab7757bc18a95ba85b31a2c16c56418e8e18f293bd2771e311a6e85e910b0d36443a99ec7452679331e0898cc6ac7f0fdc21e563d874e0e941f1563b848e026c12e563981521072b1bc24502b60d7c19f5635848a0d8412d56338d5e054c28284de95572aac17f8a40ac6302a462047b7a5821edc0ac4b1394262c4aaf1d5e3119d58be2c98c56ac5b1e8465c562b8ce251463a084c728a211c2b14c36d04c55656397872d0bb2093caca808103a936de6db81ad0659589e12e833104c5589633784cd0a0e505ab11c51d0845588676380d51c95587e2fe95dcac3b080412c561b86ae282ab05d23d182d54c609695312719568e1a9960aa69f14349a741fd899607f29d0c30f27413676088812b06060a440a895a32a7e1c3c6ce87a6ac334b7c2ba5617878212f255cc34b069a2ae2432c35710c95856ad0833e82f704440bd5613858e3ddab08c1e103ae273288ecf39223a0ad47f0560f83d21512b06c68b0cea1a92ae4c3672b91582e1a68b18ac1318042ba56078c0a1bf2ae4c6052525556e0f1853f2b92556ab02c1172c0719d433e8f46ac0312fc9208cbeabff13447a055fd8142009aafdc10908dd549ea938a09061e26daa93c3070612270a367c7950d9e1a82a53d52724650bde17b94a7062a0c0c4f842f785ee2822afcc36725254aee1a9835113b52bce0dc854e85030a0495d89e485032bcc1428281166d2bce572828d15e54aee5008283143547deafc91f716960a0457f51f7a3ee4aeaafcd5f91459531eafd94c7136e0a0c4d855fb94da27041408a4eabf347dc50455f784b60e5c03e81b923d557d65788afd09922bd2578c4d309962bc2af9d26503760bc2af8ca37060228d2af7d5bb060222d2af6c78114c5578e4b082ff125d577e1a58b1aabb73d1431c8f3ca7af142c9eb534b83e64d2aae8c7470709565604295e6aa8b1d0c1c2513da27a0abc81251299ff244a415b9186970f551454c4b7dab2a2df4ae895df098e2a0a5bed595170e2df4af15595ab2a5744aef84c714ce0a0c52555d189a6132cae85595970e578c26495daa30b12ac1f25183822256527eed1850c66460a744cfdd1de139de73b86390c6639e273bce770c6e3a22af5c0c10879574eae98b1906962ad2af4c7410e862d12665c11919953cd615b8f34a3d71c8c128833d2bcd47568ea86390c6e47aaaf3c5d9049d578eaf18a96abaf1564aeb55e5969a2ad41a78b18abc729bc1418a50abc328dc1ab8a70abbf2a4453582831499474eabf91d2a3f747ec4b0830f11792ac61a2835106a62ac20fec12d03f95776100825cabb72bd41418b38aba3574457855d9815203c20bdc3512b6e4f1c0bd55d78ab6189aa0cc353283157560ed83512b6e4f1c0b955d386a20d1455742158e5e1c8c396871b04292e1e5c38b4705062bf2ae8cb7705062cd203cc07b00f2075210ad2bf0429573e09c957d05e5571618195c4ab4b06ecad24841862a2102ad7d5af0ee921062688840ab8704440eb87372b855186294946111852196357850502a62192ac8c6710e825642ae6c3ab28da2662ae5c1bb05dd4e8626995a8a4d7142c93593a095c7111457155c9903606b49348174ab0704b434484d1061e560aa60d4c10d51571639b95c4ab8f1344ac155c583ae134408995c38cde56aaae0c1d727014c8e3579322ab7f1c6c3cd52fba63206b497d55bd85be34a297dc11325f54886095868b244156ee45e8303123d50be10081ff040650ba70cce192b7308b47ce55b783b60d441c255b588c2199aad9c1e7088e151270dc22d1c3555a62839568ab63105c32455af82a61d82ad6c5650ad6189aa8ec51109e5210608981e106aa143442087bf0f861de43c3951c90cb05dc43292a6ab5704ac3459564826b0bbc1768135042156a639d81110a165652ad3c12d27fd56960e580f2ab3b1c8c39382972b3a0bcaad1c34b01a156860dc8396aad71434ab5559f8bf21922ac9c73703ba564aa1bc7230e3650da94cc15106964a6298bd3170a8156760e18340ab37078c6e1559983fe080c1765597a5e61a9aac9c3572b2556560eb8541103a206c3bc92692a3b54740a355938a1619c4ac8d5710a81563e29693370d5e219e40688668b47168c2e1461d8c421872ac6c3c1182d562e28481130a7e4c5c0a255818272560460b5589860e07f2ac3d23919e5561625f927a83fb07840fe5583822e19d4ab255818cca0bca0fec11106a207f2abfc3ab074e12d2abec203075619942ba51fd8cea47f2772cee529f9515e1809456aaf714442775563859640d2aa8c1e309a6558caa8881caaf30ae47ec5319899e078c089931925e153668b5822f1fd1506e10081ff28351aae35594d8aaef045c2dd873f09a219d40a651d3a42a12ea355c22f0d5541fe11791d28d57085c83f46a78d561c143535483860a520aabac0cd03a955ce28b84f4aae3207440d884d10721a9438592a6aa8312ecaa084b49e033c041118f8caadf078c095955aaadb1abc0a9956b8db621940bb53d7a7ae51f2ab4c35328d54fa611782171c3941de9f49021042e41da9f4c22f27d1) (q (ReplayFast.packedGroup 6 0x1f4c1dd43fb992634c41fd8c490a5e14ac6a88bcf19ba1fb43fa92290eda371460180d71b7a2e046b74dbd880a21746de4dc5882a37246cf84091add367e297852b0b8e0fb266ecd9f19ba37126cfcd51179e14bc2948d9f0fae1fc4b4a844e9b3f35445e78c931a6214bc29693989aa3324c6988d9f2a921fb43e98c931a6252841e88d50a94314bc29694a0aa93324c6988cdd1b3f0f746e24b8180ea0fba1fdcd9f1b92324c69883fb1ade2e043f6852f0a52113c20a96cb1805367e6498d311b3e37141fd8d6f0a5e14ac29685c707da1f743ea83dd2d914e661e796c69b6318c42264d9f992634c41fd8d6f17021fb466ec52f0a52113431c8cdc970314bc295922907da0fbc2e380751b92105460143fb992634c420283fa8c8b03fc01343fbad8636f46498d3100920e94297852d0a520fec1ff83fd07ee19144b68b53242a2e046d884731b3e1184944c3a5076258625c0cdc9192634c4297852d0a520f646e2863107b60f342268bcf1aa21fb43e992b88c8b37246de8c931a6201245c083d91b8a18c45c084bf28d20434389852f035606d4384864527322cb453c8b69062a5592322d219023a03ec27981250e2e1c8c3228ac10a1a2daa5c0c5491b12152c38b92192a910fee6de8c931a6201241fd8b811b62362490c84731b3d2e061fd852f0a5614b45c08b5189aa2d425c0d6c31b92324c69883d91b8a18c41fd852b0a5a13549448b7087f75b0c6e48dbd192634c4297852b0a5a14a45b78b5b07f65b3c1ec8dc50c6219245c056cf809236c42398d9f01fe452496856cd8ea21522b65c0d919b94a263a89288ad930f3c5e796c79aa25b1602783baad87324c2038d30ad8314bc2948cd72d7f5a942274c9399ba324c297852919ae5aac3e587ef0516113ab55c52f0a525aaa22fc65308bd5a5606d8cdcacfb148cb4a47938e9e0e4a1f9c5c707e517de1e7967c83f707ec3c945f18be217da438c1df00d221c27e9cfd3059a0adc79456738d5659cab5ec69309753f4e77182b91fa55aee32f829ea8030544a008158ad7319dc33a89acad6f01a4a7e56b58cc2197439956b389261204814531b8ea64c6ab58c61b2d5f1d4cb56c5fd0c955aae66b96a508995aa62d482128d071cdc35881590d061b6ab53c4552d4b1fc43e656a38cae195439956a18d5e140436b54158e76141c33b86b1282a14f2b04c5f32c115a7e30684490c795a761a19290ad370f0493e96998396110291fcc91247e310ab21c28d2c855a0609686890e860e243df8779100a2134679945d090a1a922a2c7450a893a7e39f844b0a8a207440f884d107e1a84388863e8a8b079c22585449d1f3a3c15c8e9eacff59fcb408233044e3e42b4bc5d308054c16a3f8027260a015c13b505f842e08ac82f427983fe09e2b3dc3a9074a10821c3c1e5070d59c6337850108b2478a8dcd0d521f6125478b4f8d9f1a46e2b27c51f1b114c26b3d964f2611436eb3890db222a126478e50d7892a435a9a4c449269159fe860967f1f71440e86d910309063c72b4ac36b2d27181437f56918e461c5c323568f8b7e170435d550d8272376492095052a19097e046825ead1b4654865568b8e461c5c325402d805a0e7ab44c58d0ac6170a568c34915a15a1e13691e4ad0b1d1439d8b4c95c709fc57156838b064e8a8f8c4fb23e1596e2c5965a980f064c60355ef8bc257bab08c1df2c2157a639f95e8a8a71afca29553f860654faac0c6972b0154a634b9528aa0b16bca8246638266198a998c6c7266150ce1b19432ad03414410c8fc8a89b51347e2567f843a411a34fc7410a811a7634d869d0d3e4462b3ec4052bd559ee984848d091e3c8ab3cc98508b2264aae7d5cf248159be83b966eacef0f046ec567590d641ac24784751efd59ce7e2910b043a413ab2ccfc5221e0b3478d51e580ae59627c6d1e509063e32947d28f2cb15946b289655acaa3bcab28c48109323ba293bd65124ee4b6ab36d66d219d59c6b388f2309263c42b38c497092a437ab37cfc321fa0874826566d9f760874824566b8fde20c42f4553586262a4a652c745194a54d2b34c5ab041d591e2608a82a7d3591c13d828915f51e4e2e7879301e94cce3a293330c7938ce9f48e32accf305c26b56659c6a08d47e54845a69a2114b2053a980ee4ea2b31c4790916478ab30c491091211dc7bd55679d3a3b6c0b78fc6aa07080412d53e9aace4fa4a81565f8b0e40fa79fcf3b1e8e120479f4e0f8462383ab2bc4130ded3876b2b823304323872b2bd6571ca5597611a821b20bd596e2c1857d207946de2bf85850b1646dab2cc5ab0421595e10e8e12a4f349e42c4858b21bd12ce25984f69cff39fc24c848322d139fe8ad848522a539a67748ef309023b8a6f6ce691bd237b42408df49cd339a424c84831cfd39a673784851cd15956241902cac9f443c24c8f1aa613437c86c84911e2138ce9848e332c9e37e2984d65526123e42b2ac23504364142b29ce33046637e2b28d2db090a126486b564f846a08747074e15ac9e39846ff821d1c29593eb278fff04523e5ab27c21b046a4192b26c7db07e1401e8038ee3090a4042b25c45902263db2b24ce2f209e086c7e25647968a09fc57355fbabf6256c13f88feabf70a2413d891094b30c0452c413b9dd604ec7f455f18cca57eaaf7c5832375578e1818b04ab57) (ReplayFast.packedGroup 6 0xe3fa83cb0aee103c00144538a5e14ac5ca43cb971e1fd41e587ed00070fec001845307f51fb65f28d1300e21f743ea87ef17962eac1ea8b8087972e3c3fa83fb08162e44691847d1a36125c61080ff17ca14bc296852919ba113c3f687d32942343c2558ca708d615941fb83d5141a2d4c0f980ef00ba0f2a5c8c57b09262fe401b83af0f921f2c3e987ef29422f041ea8d42971f1fd41fd8b91171e102c5d68d1f0926368a5c7c57b08362e3c2468be51a2601c43ee87d50fde52845e5849108ee343c5d58c211a36010490c85190a3e2f525c8c417081e2e445d6c48d0912348a5c8cd1f000635725c7cd1f17ea2fa46ae47f598022e3c20a840717222fd46ae80710fba1f543f78bcb177a0f443fa4b91975a1fb43e99229176201c45c84bb187b614b45ec8bb0975b0f6c5ee87dd0faa2e445e583cd29422eb25c8c3db0a5a2e4495c83cd17cd2f761ed8bdc97832fe45e58bc097bb2f745e5807117612f7629785291722113c06d8bdc97b34ae41e68d34979714bc2948bd8971f30046d5852f0a520f6c5e583cd1a9652843eb87f1171e113a600c3fb0a5e14a460984891b72104c2028c011ad201c43ee87d50fde52842278d4b01ae0f445e54c13882a104420383fb0a5e14a42448bf91ac201c43ee87d50fde52842278d4301ae0f445e04c09987612446d14c038912125c61a4bfd8ba615d25ecc0d7089d0fd61f58d30800715ec297852917b2095400183af0f921f2c91487ef07ea113431c8caa800714bc2958529000600f41f78c550fba18e43f7844c97b315ec5f4848d0a5e14ac5fe83af1056000c1f787dd17b21f54a504bfd8a5e14a43e587ef089a18e45ee4be9806e01c43ed83ae88a715ec5fe8be9006e114cb5283ae88a7114c6644bfd84ae31bc1648d0297b32f9c5c883d517e9114e29785290c72036422943f58a5e14ac03b85cf07e92f56297852b0a5a14a45b783c116b52e6e04c95248fc3171c6cf87e10bc920b63f787dc8feb528469f47f38c72336a293c52f0a5218c422687ef0fe620c441685e70bd2155433885bc80030ec400087f518ce16342938d268feb2e6c000852f0a5234ac3fa8bd50fda30942264bd5a452367c2068d128feb00041fd8be518ce1fd41668c208feb319c2ae8cdd006a14bc294844f0fea1db4a5982c9195e0adc67f8ce901fa31725e9c67717ad2e6e00083fb1736349c2c68d2b1a461b44660852f0a5218dcb35844c973700042bb4b81a942343a2bbcc670a4f08bc660400187f600042938b810aee00ec249855d1b7230ec5cd848d0fda368c3e994a11a8612046538d8e8aef2e042bb83af0f961fbc5cd84931b712e6e29785291b612e062ae852f0a5612345cd87c90fa648a4a508b8100e20fbc03b848117a60b345ea82c904ae09546564bd38a5e14a45cd87cb0fde113431c8c549737335c2498c8297032e0463596ab0c7233125c0c48d17362f4c5c096b32d56120431c8cd097a731f4b55863919a52e6e63796ab0c7233225c0c4ab0aba156423492b100320fdc1e5452780020fec2ae85770a4e2e0401b848d09020ebc3e487d3245252840388c7918d631bc63e84e3095611a25c0c3fb0902149c5ec841717012e563eb87d30fbe1f241f78003075d2e061fd80010a4e2f6427c8b952942123424c8b80972b15dc297852b0a521f5c3e987f10fbe1f2422683af0c62000c1f78d30970315742978529170211343188d97188a36ac6538d4a970315742bb852f0a561fb43f792290f960ebc00183ef18262f4c2068d59194e34d2293c0010b66166429396ab0c72105c5ee45278aee00f41d796c10f920364914807108163322038c52f0a562e02000c3fb0aba0004038858d18061f245fe92290a4e2f2c5cd8d9f09022ec45dc84e325a20b345ca45278f961fbc3e492290a5e14a42938d9f089e035c06d8c0917b210346374c0980ce3022609c40d185130263e4852d0fa614bc1dd8c0897ab2fc45ea8be7194e2fd2604d2291b3e12042ae8c1317a62f345f88ca717cd300e2bb882b17962e6c01e928297fb2ff42498bc097fb1f243e9855d0a5e14b4240848d092612646d18d8f1876329cb628d428a4f149cb608b8f81b6336a038cbc7171e15dc2408d930aba01349688499187d0136297852b09c6359441587c92452367c1f78dc100ea105c5fe400187f6000402c804d00e214bc29684930932120460487c90fa60eec6358c031a75302666b92831906302463c8037180e2f62000c00125d232225e9c48d0926368c6c58bd31ab9322664484991811322603896ab0c6e304e1668c1280e300042938cd70f921f4c038858d19124ba41668c44991314bc296804d00b20eec6a540718a4e335c3e487d30a5e14b41668c3f00e2013402c83bb1a8d01c62408d9319ae1f249148071171f124c6da40718ac2157c2ae852f0a56010407f92d1004e138c03883ef1ac9149e5c78c888003033c000804d00b214bc29685292d82113c3f687d3077631aa000c0cf0aba14bc2968529091a126424085272d82113c3f687ef0fa61f2c9418001077631ac6048c79194e31f2293c0cf0aee14bc29485272d7e0eba698cdb9180210346b44527807a149c5c7c58d1919149e01d8037005215842af8527171e2ff461f80eb01d248bc9bf4cdd81b23302649c07f004d309631b8cc098070b3464d8c24979f))))) (q (q (q (ReplayFast.packedGroup 6 0x18e46324a0d8006000432c871b0e3225fa4d1c3cb00021964001871b0e3214ac296852916de25fe1e0857a8797000432c80030e361c5c1fb843b079648b22bdc57b088110de1fb83c117b9000e001897f141a14844d18a0d12fe1474001843712fe28345798af8962314ac2968b33062a29fa57cd4690a5606d4384852d193e2cccac48a7e95e714ac29684bf09a215242898a7e94331fcc6e04a0d8cfa00024d1c52b0a5a327c562498d8cae19646ca497f800219f429585290a5a000c5b780010a2e14ac294852d16de1afc1fb953d0cb22f623f6c1670d920cf221bc003086e2de2363c6c924a5119e31b863119b110de001843682f70c1c0bd44378a5614b464f8b72842b0d542004003800606f421b821508ce12ce2958529170508562948709036a06ac2958713000210dc25983c10aee0004389852b035606d438485291512085461c8c168aef19a42cb858f07c20f9425f806515120c3ca9544b3800606f4233c4d5246510e61c48c610d4510de21b83f727bd10de3938003039610e425e8463000219641d5843717ba032406281c5291249642308679004e165c2c7841d007e0f92001c003078258fa230c5610ae619e2200c50d27f24d3a001d35108c2000c25f80010cd21c4c29581ab036a1c2429483a909aa0f04200898d17062a2422095f10c3a165c2c783e500ca1fb4a95446180060004389852b035606d438485290cb2100626a83c115122e0c60b821596220c0cae340038002000c9f282150cb20fee1e086c6842b1c9c1e09540809b0ea42c98bfc80074834391800303860fdc259843c80071c9c93e4001809a0854230954b08ce118410a804d000600041fd87190e2e55fc4bf8d890a9606e40dd84f509e64b7c25d83c9141a10041e78577170125fe10a851108c117de38d87192d35119e23082150a5e14b42338c9f16ad119e2308215009a0fec297852d08ce19bc2fb85492466144c0de920d16b117de1fd866f08c20854297852d0e9a2bca233c461042a013438d954a88c32e4423083c107f619d45bc446197220fec026821508c228342968529087610f439381cb24fa2f944d14461809a000c1fd84670bee0f74230446787f60004026821517220fdc57c800314322e041e7843b087a1c9c0e580c5019249f45c883a5042a0004296852912fe187423383b3004d2e066d38491187d28661fb83a50a5a14a402480ff14322f741e083c512fe009c361940e943303fc0248519024517de1fd804d042a2e441fb80030a5a14a45ec84131702286423b8d930bee2ee250ccb91009a000c29685291b4e2ef42fbc3cf0bee035c3638a1897032fc423b8bf495f32e4410a83c30c420fdc21d44619b4e11dc6c9416182c2009a200c46308c2138c2ba8401004e01246018c08941b2834246848908ee348c2718d1a941b347c24084931b16138c6d143cb838a10d427b4215809a14bc295852d0a5208541e58b6f16b62f54363c4b7096a072c3938440879714ac29683cb0d8e2be45ba46c78796013400183fb0d8e0f0450643cb809a1fd210ac04d0a5614b410a83cb17021fd45ba4b818a5a14ac1e58af9972a0fea1e5c04d042a000c1fd852f0a561b1c1e083cb009a08543fac74d0a3a1522363d27b0a5e14ac36381bb037a07bc25d872708822ca45af8a75157a044c2688bb08d8f48cc38c871b0e9a12ecb4c8a0c842b013400083fb0a5214ac2978b5b17aa50ec57c852d16de3764588898d07563b3c36381cb242a04dc22083b3042a0f8c02082071ded1b1eb5e927d0e4e1a3c21d83f90ae901361fd852b0a521b1c02687f4933f10ec21e87270af7072c25e404d8af6000c1fd8bad009a2e0421d843d0e46071427b404d975a15ec026843b0af62eb40268bdd0a2e267a026c00307f60f4c1e683d51a4e2f1c2c38493009a36d24cfcbad0d8e00041fd852d0a52267c4d1c67716f5267e1d584610c3a267c33789a297cb145c5eec43b087a1c8c9f84bd989de13c439194089797029c20d4bc182ce4e0a5d6c6c717230fec294852f0cea2d925c7c51709dd2bce64f8b588d8f13541fd852b0a5a1b1c33a8b728d8f13542bd83fb0d8e327c297852d171d1b1e3a686c6941b14bc29583ca8d8f144c57994528d871b0c36385748af714bc2968a0d07ee2eb45ab857b00062e446da8a0d07ee14b45d6852f0a522d4ca348b27097e2f041fd4b91941a0fdc2968bad0a5e15ec2948b5328d22c9c25f800307f62d5c1ec8a7317222ec25e0c52d0a5e125c5398bb1862a2ec25d6cbad141a0fdc297852909aa2d925c8c499092e348a506c57b141a2e425d8c713035606d438494c0975b19d41fd4bab818211025c8c52d0a5614a45b79469166612fc00183fb16e614ac294852d16de1c4c0da87090cde2dd42908a7f158a044c18a95870d5115ee1fd852b0a5a14a42bd8b9116de14745ba8b958cde2dca5c8c52f0a5a14a428883f716a52e3e5ab866f16b12e061e683d31a4e12046c9457b8af628361fd852b0a5213543fac67517051fb617a864d86064914588457b87f614bc29485110a2e0fdc33b8b668aef004c011811c8a4f003c32643f58b4a1a3c2ba43cb96be19bc5b0400387f615ec29383fb0af61fd40018d2b091a36ac2498499090236e46228d97079612ac6a594a10fa6114c3e48d69075e00dc1fa43cb81fe11ac2718c070839) (ReplayFast.packedGroup 6 0x4cbc4e1464d83da1932322c323248906a6917812081cf010432240e181c206a40734be586e604ac3c74bd9891612247914b99978a2e641108c5297ab2f5424b848b20692f5681d8491205d1fee2a0849f0ff6206a5e3c0b726912f0e2a193cb09c12ef611282290d512ee63a9839297630d9c3c94bad85723f325cac5fd04b92e463a99464970715649874b81869a15da5bcc2870626493a5b9c2190436389a5b8ce0f208d2d96142860f16c71d142a2844b29552d86272846896bf39fc79f4b5dabe2305a5abca6714d259c45384b5588b251725a9c72723ca0bc25a8c721097909861008260967b106cb4b8422963f3f4c89a82b51ebd2c469f580928aff162c2bf9158961b15f4b2f4af9806e2bce685809295870c4c9c34abb952e0c445a54a89898613445434a758ac6156c2e1470f884e1c3a52dc5670abe170a510c5690ac2170a13cc20104f12866920920e941f3764a829528941b0df43a8861b0e65268e18483530ce20b4a4bfc03302da02523fcc1e103ca26fa3d9d6090df11c4e41b94928e0b321438287131a4a0f3c6a287131a4a1ecc6be84091ac625fc29885350a6e109c3fc8b5316aa112c0548c048ff31ecc3898d250812358c6be842712fe14c429b87f916c60f642608da48ff335f44d187f91b75268e3898d25082a1eca4bfc7131a4a1ecc20a872d0e3a192a389c97f0e262f0a4bfc70507ae35142c5803d1afa25fc0678cd51346358c21383af0f9608ac10b87ef19f6328c22880570b5218a4618926318a1268e2c5803d0f66535c2078cb51b760ebc31b89a30f9925fe6be858b007a1ecc4bf8d6329ae103c65a8dbb075e1f343cb87f9248d25fe6be83d71a8a1ecc01f858b007a109c1d787c90fa6014496a8ca28f672fec3898bc312fe1ecc69249a38f2e491a4bfc71317860f7438247f98c6e33523d9c7b31b7e52446c8848308ea00141ef8da48f6712642408c3d292e36423cfd3ed10551c4e1168cd48e1f593466b4705873e08bc66a46578cae3cdc2408f2e8caf1264241913e8aef0bf4148868b0d621cdc33885770f3e212442d8cb929ce122c36d465583de15422bbc7a50f5e36da289c29126720464b1687b28967142c0ee941688cf151492e96428873140442c43898a064fca10ac4590cee140424e885910161fe20dac50325a64ddc42c41b1837649920d5c7050e06116425484df02cb20344014147ab5e051a001cdd31bb60adc6e740018a5e0004001852b036205942968b50800306c425f81650006000433487130a5e06ac0da87090a5a1444a3484d5164e2d5c53983150fe655943528abb021a21540f78da902ba06743e28b55068657420d8c165000210e40d885110966165c2a581b9293a119a0d8c00102ca000c387852f0a5606c40d58709071249ec59486690a3a085221cc16524f6000c00086690e1e14bc29581b103561c242898b29071210e410acb610a3e2af410a8a74887314740b243898a5e000c295816524f62ca400086690e1e06ac384854b1b1215240f98a75157a1d443a68a0f16be2d745b0828d062a0d5421c83888a27059400085130abe15842c9858f0caa195c0dc81bb1346152423387190e2e13d42bb84630976108c1f483c912fd268e28881648caf195c0b2465582ca195432bc5110a95195600085130b1e000c297816513460fa4032927b156614b455d86690e2606ac0da8709037228e432a924114b62b0c268952a8cab14b40b289a3000614bc55d84630a220004289858f02ca0f841f480590b2615842af85490e2e13d44bf84228aef0594259927b00060004334870f0a5e06c40d587090a5a2c9c32a8b58887310e49c9451382ca268c259927b00060004387852f036206ac384852d0a2615dc59386571575268e28a8d888caf2d643348655842a29ca2bbc0010caa196432b81650972070ca8e451382ca268c259c74d0a261522233c4f30e2e15220b2c52d0a5214bc0018b5309662afc23380010e2606ac0da870916ca19fc334865b14ee15dc3f9416182ca05824bfc03f19251fce08984d12ac919361b293ac8aef0bd41819245161912ce001852f0a5614a45ad85190002000c297852b0a522d6c233898d0cfd119e00085970b26163c2338dc11a5632343f996aa88cf00042c78467000600042c9858f0a5e14a43248b6286f3500c36d400386f2000c000940d0dd219f21bcc0030aee1d541bc84b30c9a1354588464d800615dc3aa8379096617dc588457b83e20e422bbc00309660de429585290a5a2dbc17a871b0e320f042bd8a892be219321bcc4b306f2000c38d80010cd21c4c29581ab036a1c24296852912fe2dbc1e085f7088212fc54480c10d4a54ac510857710aa036c33c87c507121d3c59e497f896614b400187510a5625fc5b88755166610e40008a0d0b26163c50c4a0d80061d341bc89a38cf2000221cc0010cd21c4c0d587090c6218dc21c44b3896614ac2968b72896712cc4bfc00309aa17da1e5c1f30a950de6001871b0e320004334865b0cb20f2c4d1874d0eaa283425f897f0e2614ac0d587090a5a2dd45998b7315f22c441bc4a0d8006268c3aa874d0ea20f2c5068af295f314ac296834306aa0d24562871f163d2bce296852b16e22dcc5998b75000219a4389870914fe2c4457985b30d4621543e2944495e7134400086690e2606ac3848da70d4a)) (q (ReplayFast.packedGroup 6 0x4cac044842518fa0f5c1e88059074e314465f8539191a3f8c247847518513236a87822f22b245848ba803d089a5a949414c538de6108a628c23904560f5c9fe902107a2403463b8cbf0a7211343f787cb18a63142644d009204e120c7754b77899e2dda642c4c12ad1320e4e0828714d931f60ff8c4c98f354146264c53a746123c75584751dde314c603902a98ef46dcb2d900f0af24032637c365254931ae5fe94d898cf319c14582891411319e5168287169531969ee8c651e9212347a84c65891e12448be4c619d9a46048bd918d08a215f4b5293a2894f04b4264814b24aa129a58ec357163931768ca8fdc983f1d3c60f4c55a2a611dc8ad4c5388ea121c81480ff1dd931461eb83d107aa01641d3900d206211d4247848d20563bbc81f86590082039c1008561296e096a626c3d107aa0f5cb398c3d18a6313410b8475091e40ac64d8eee989b314c1eb9077189a314431b83d1187a596c1ea96731f4a335c3e687970bce171c61d8475091e121c246907b1dfe420c37d908698a7088c11783d507ae59cc1e88c3d08ea123c7cf8c9b1dad31466288223045e3e9a628d03d042e4212626c3d107aa0f5cb398c3d08ea121c2468c4d0446085c815903718ee40fa626cc4d045e41ec8418c77210d31367d48f9f18ee3e8a622c03701b252ca61fceef05623f6a61ecc3d1f32088c8064c3d845e085c8374c3b987608bc10b90729877406c1118f9a8eb315ac3ac4ae984463aaa427c84f15d209f413d8a0695d327ac1438ae8987313345134465874e0f1c09984b908ca15d261acc311f2a088c7f64c31845e417a614cfe701ce3b7a612c65900993086131807d04b52bce2be80d915e5304e01b807301221d9c3b692270fa20904604c553075d3016a82920f265649149834c03a2ba18e48b54c01a03a18e48184bfd847208ac8184a79888e29e25fdd23d24892fe683f901c97e302fc13b4be98d660e225f3c28b29892f1e0fc85c322d52e7e2fc874b26192c7e34b9558955b42bc15a8f2295372c7c8084a9789c657c23acc2490c45117602783a30fa61d6422e92b8943328649834a9384264ab402d8700951b165c3404a858cb2138c2374a63856e0b241668f26931b263415a82c7225d26367a882af1e6d05e60a8834f02f12336b059244908b003c01f936e90770a241458a0a8f6b2ac455c8aac8ee702b40cf46fb89c6313220fc56b08dd0e1e3e187e90892183405b938b016e11243e187c10ee220fc071969f011a178420f4177870e2a5c5fe8387152e05dc37d93bb17f11bee0bb8387152e0a241b38a6e886314d49d84387a78205da12fc367275905de0bb8a6f04be0a1c4e1425f84be4dac520425f953605dc537838704be02fc380823f199e4dec53181590f5e1eeca414177870e05dc4e18a9b1526097c05f8701047e07c49bd8a63069a0294520832b8a1605640a887b501e61e1c0468b9e82ef2a6c1c38a930e76079c9cf8a630d620cac40c881b0f5e49a441c84311482142c1a78151267205dc15c86da85af0a4416b432ba73e0e1c549825f06562904218c64d08610cae0f38a9b0e76142c960928701b22a5c41185e128b50b5e40e88190f521ebc196832b035a08fc16b820504e50e1e3f589c304be0a2c54b87512d59097e12f8a930fd6270c1c3861b08630a2c54b43879386189453d861b152e1124218825f15260e1c9ab8a6e88632a6c33e9406870f1bec1a1825f1526186c54b862514f61c6c30387471076270c146844903ca02dc5e383870ee602343e187c10bc21dc43dc87e9107e039464b84310c7e01941da83eb0b661e6c520841f07ce147428884d515362a3499b8a849077097c3f58a928ee70a3422488448df7186c54b825f15261bec53787eb13860a343b947eb817e58c23b9c77315361fac52086fb14de186c54b83550c4a29ec22490ca8fd7097cadf8a928ee7097c549851d0e461c6cb0346fb84be4a44549425f8c362a5c3128a7b0e46181c29c8745088a2f9c37d8a9b119a097c27c850b287a29040ae936328e20fac4e180b708621fac3f2877310764f1431e808d0daa067c5f481ed14dd233637d8a9b17ce186c54b862514f6111429c871b06862fa453783591b8e298c3c08a4084bf2f9c30d8a970c4a29ec22287450e36181c46693330a86178440f88250ede1f144c6825f14dd263637d8a9b17ce186c54b8723269a4b741a48a412c6e298a12fc6fb15362f9c30d8a970c4a29ec222871b1b8e4a1452089c31806097c9e248cd83ba07a4520930b14dd1bee5f3861b152e189453d84450c0e2fec37d88cd0bc24ccc0f381e913864eec53748cd97e229045fd94368df72fec5f88a410e461c6c46788cd09f21bf437d85930c3e263427d8a8c97f72fc45208be70a720d0c1b48be914dd2fc60ee8be70c362a5c3128a7b088a1d145f88543104a1f145fd8a6f06a24d325fdc61b152e189453d844503ba1d145f88543103649a49cf929914c52f9e5f38bfb15352f9e6008a410c362a5c3128a7b088a2f9caf64c03847e09143db8a629803186c54b871b1b8e2fe25fdc61b152e2fec5fec28b13852fee30d8a9719522fe61448a6e97eb05441944be99526189453d861b152e11143038ccf268a21145fa8a930bc22fa25fac50715352fc63028be98e461c6c27c86fd06d614245204be7a73e29bc1448287152e) (q (ReplayFast.packedGroup 6 0x14340bc937306f21dfc2f187af0fca1e54336815926c2325c2cf81fa985f142c1d283a9075610740468179126a2f044aa8357185d32d628a8c7c9953110c4a7895b0c1a225422480b7074a0e9c14592cf196a258c39c8ca9198203943b8884328de18fa65cc34f28f932d696788951952256c221894f089202dc65a8cb912ad33060ef88bc997314741d283ab1cce39c423d8e74996b0a2c5c7895503ce03943b7881f09f64a1a5c7c3a907561afc5c74caf8a3231f2221c625088532b649a86af17822552221c3a70752032c2214ca9912a01a445e4ca3815a1082646c619087531f60ae941298f30a34b204c658e3e4c2a630c5e1083131361d283a9083530d6012801502420682092d07d247a04140924c318cc211a2614c3492c49304e808915b05823d7a601cc0305922632601cc031de60acc76e4c0385620b2c7ef4bc7ad4a11425cfc1e303d229b25cdcfff04463e5a5abd6b508dd2c667bb848323a12ba60438402955f30c4a898c3495372a6c10b8ae895373acc1178e9a94533f4c54d404d809a3132300c4d302560c0ca2445f380f255d20bbc357274103761e386972b9d013606e83d507ae01641d381ff294a16bc0269505241e49fc9758177173e28a430085f32c1233c4348832318ce2abc983862526561ccc129874d0dce479c5cd8b5718052abe58c924094530f5ca828177173e0164026806f007e4bac06e85af24fe483ca5283d524f64a345148bc729862aba5e3c74f0de21b7c3c982e50e6609b412c4a298e9e0b7c1b3839282ef05dc2fe80dc82ef28a402692eb01ba0f541eb817714322f1c2d781ff074e2e6ca61866516492f561458289136d2f1e2c9949c9737320ca7c8c6695a33e1c77582b71e6105de51483d514320134975950524f64e7c91e867d02ee2e6c56894f706ca34b433a91909737013497583d7298528a606e95052656094c065862526f219f4a82935501ba10fc20583c100b20134037801107aa0f44975846b007e06841eb8a2924f605dc55791e716ae300c93994c296af300416182bb232128a61918c67145220eca0c8cc316ae0c3caed4b258c0617d42ba4a29aba6319214cca2f050e2d320bbc3d72a0a4c6c1ea927b02ee53dc1458a2882ef0f5ca8283d525d605dc08b8298963355f43224ad181ba17f45574a29945205da557d4f7009a4bac1ea83d70ba30a64171c117023228fa14ccf83045e3baa04cc4e709da106a026c0590b5e49fca5281ff01ba0f441ea83d7074e033c0369505241e02fc04c80a9249a569407981f3009a009c9e882470e4e1c8c30d8625011628646128aaf0c0a13ac14c94f70ba10a6650c84eb03fe16bc612920f05320bd4177940f2be10a6650c950504ca13ac14c82e315a2457c8ec9273057244e2568c639213e3b5460991b285c7286427582e30c72122c8d742e3892a45448d29273057244c214cc2991d2e3d546098f04853318e474c8f0718263d72026d5050152569492181ff0b5e483c06e83d515a2286421f8299009a1a4432d832305dd0a661ea8ad114321094907924101ba541458c934704a601b405f80a901e607cc92183a700b207fca5285af24fe026406783d107ae0a641718323197e300c7fd82c323210b8e630811f2ce90a661ea920f15a20374a828b1900da02fc9bc80a901e607ccad2924d24860e9c02c81ff294a16bc93f8099023e0b8c0ff810b05be0a642f885752ba618041448cc32a1257841858f4095a30374a828b19268e094c03680bf26f2007c0549243074e01640ff94a50b5e49fc907809907a20f541eb80e702122b4421f8c250bfa3194a6195d295a307fc06e9505241e0b8c1ea93070d2e2b4258cd50503fe037417183d50e4e18949838ad18c06119204cc15703d607540798099242517468d7822f17aa3baa275c4e30a490b8e2e885d5268d037602c83a718fa31e406e806d185213ac06e8bc7189a16bc93982e315a2042c054924c95a331345e385af00b249fc63c80dd017e0df408181f106452abe0138b9b023913ae63c80dd26d6047a06ec05900de32a406e83d727fa2f1c0208c4d1f1649cc15a9146894f57942538aaf06aa2c92253c34715a1037663c8bc707a2016462685af05c64b0c93f82e501ba01bc0078011007e0df49cf826304ba0d941c5838d04d65a1c39981d502d213ac21140dd87aa0f5c3248ca901ba016463c83d11632129c51383d70c92281c62685af178e4b0c17a83d107aa01640378ca3001e00fc50d841d084609741e09241165b17742718402894f01641eb83d507a22f1c63c86491952037458c82f5076a01941438b45088e2cb41e09355166e320c97784a69633192464682870fea2d34037803f0846098c12e84f90a3e0d0c11f8245156a5914a008b18991b19243fa8a2f00de320c01f842304c6097427c851f068608fc12289d713f6044ca0040dd991a03744e04ca38e9201940378c83007e04b42648ca304c532a65e383d707a20f54626927325d62fe46549021195744ec15a8f72995308bc773848f2009328e1a18fd499271b04afc4c8d83c2078c0ef8a2724f6281a628cb1f17fb04249204bc787aa2f1c1e08c4d1432483c92281092a0a31f45fe923c985358ec0134bfd80b20e9c122825d007e57f25e3cc4d260e2f1c21f9504978f16bc1eb83d518522ff43248fe9045e2f1a614d3072a0a) (ReplayFast.packedGroup 6 0x7600e817905ae07ec46f83ab07520cac5e0895502a6258c35783b712ae1cec1ab81dd0b3d0cae19583b78fd60072195c01d02f20b5c0fd893512c6237c221894f074a0ea44ab8781088a256c2fe963883f7110c0128015074e0eac0f8939f02360edc197929107220bd40fd88e111e222c447a88ef11da11141bc867103c6305ca2888e483f707c41cb871b268e08fc2b8855f0cf64a449cf832b03f626944d09519118d0cae1ab834b129907ee9cf81fb129a25249d088b683f707c405f832b03f626b21dbc015004a046c2b8939f0546110c1d283a7076e25d44788949119e0dc40a881d7022213dc497829105f604ac795842f1e5113de22189750ae2157c33d83a5074e0eac60b8987061604b46908a29085f14bc2b8855f0cf60ea41d596b91efe3dac23a842f27fd0ede2b8855f0cf60d0c00a802502360e941d596b903f622c496d8117061e5ac4779822d19fd07eeb5c85710abe19ec9cf83a7075607ec4a688b70e6e0464268830f03ae4f9c67d8c17127907ee2b88025273e0a8c0fd83b70f2223421dbc15103ae044479b8291076e24ca0fdc15106e215c4012939f0546110c13283a707520eac60b8d2103f60c3c0eb81111ed6312427b897913162a2421795a689ef075c0a883b78d621cdc2cf41fb874a28a41d38d210ae2157c2b6839b0ace0ea41d588d1117e230428681190cae59541db86831efe3dac329858b03f50de646e88f51702236216bc605003a0b561d283a92c7105e69b5801d8bc605e41bc85772d62007416a84f709f2110c1d483ab0a3e4e7c637928d1b8e0bd438b871b190e1e142218d13134e26844a48b21250e0d3416b4d13970222dc4a3893912861124a774c6586b63192685ca631319007627b96b10ae20b5401282a1003a159c1098015004a159c45892cf023601a4719926329f931c60ef806918e1340e39f8d028aef0de42f1857702f1340e05b84490c1a0a2c2dd92cc8aef13dc27c85771a0622c46858c6e9a1f0b941094d0b88864e7c9c8864d118e079c6778d0f1a1624b2687c62903ce33bc943881b1072342c499891d125e1ac41a692a69a170bd42b8855f0ada159c1d383ab182e2304468962b119d340e2bb928d116115de2bb8d03251a23c2681c57709ee4a3418780692d6233feabb88ee8aef15c4012939f054613dc00a812119fd0de62f1817909ee15c4012801502d615dc9cf83790546046c67fc5710abe4b3c33d96b686f34e7c27b84f9259e22dc0a888d1069e1ac40ec816b0ae200942af80150546046c467867b0e6e19c4a7e837901aa33765568fcc918b23145e088b691030e941d4841c8aef178cb5885e30e9e0d9c1cb81bb17620bd49cf81790a3a13dc0ec84f9088615c42af856d0ace0e9c1d58cdd011a145c678852919de15dc67f88c5119622dc5f786b90e8a18349438371110133fe08984cf2ab533c60ec896f1286231c29780b706e2054466d878d8f1a4f3266ec5e306ce18141314cdb874e0eac095812d111b24a460b89809103230440c84bd0d0a1e522bbc3a7075624e44b7896b117e2fbc08984cf12ce55bc60b892289ef15dc452929106865ac445487551b8e4e7c1b38885112222bc0a884f70e72167c0eb88808aef15dcb5888a88aef22ac3a284f90aee22140ee8443113211142a188210c1a14bc1d383ab273e22441b884f710521a2c3448783911a305c44e44f787520eac35686b10d7222bc450874f06ce568427b45778886226429784f907520eac3c1888d06e622ac3a0868b0aee22a4306844519b220643ca86ad190e22843578523115d15de3a9928d24164c2c2bb88ae8f0722ac1d383ab182e227434484c70e82110c44c830d0f0622a422285bb29da14f23c1c30d074e0eac60b889d098e4a349d788af068622040f1959082f3178c0bc87828aef0d0c446857711213366a6888808f071e0c4558571004a157c1d28015075619fc0908e3e8f071e0ca3488a48f07142427d888518fa22820bcc5e30f0605e2667cccf13421d144d34ccf8e7e1d044ce4c35970224a23c8cb8111690da60f6836925651e164d5894d12f226644d688d11266183439f837102aa14bc05b86b903be53823c1c0ad06ca30d20bcc5e308863134046939f0f0651a4678878502f2333c66c8791074a0eac96788d100d239b266cc5710abe1a02667c5710abe18141b3867f0dfd1e4666c89a482f3333cb5881788f0b336c1288cdc82f307643c28179128624e44a3828b0f211e160ec878524d21dbc40d92c112de267405b828b01c533ee48e88b71292570c4a64cf1874a0ea420c85fd19de2674224896e99df111c22589728f07110c4708c4d074a0ea43c1841899d3236460b88e48f0702342f085fd28d223bc476828b0f0533761d483ab282613bc0e287230e01336e1d483ab282613bc0dc8717072d336627f899899ab1cfc2dd887099a70ea41d58cee99a31d3c1ae95a1256d333e66785050a16263a667c8ed09fa23a2664c50d0a0e23b2662c3a5075232a630284188e6b0e9c1d5868b0d12247c60b89528bc732a41d283a90bc632a42fe87349983023420e47358e6a0e941d48c2f815a107239ac4f90886253c44a8ca92786255c22381e711be3b249e0873512c6150c40d9269185d19b61d283a90bc717f420c459f823219dcab54159869e054435883710e72183422480b70a5e)))) (q (q (ReplayFast.packedGroup 6 0xdd400e890c9893263c5e089429833098c12e8359049d3026306860f17d325bc221890c96432c844a9c4c312a52c8659083a7097e0eac25b83a507c656949674bcb899a233a590c5710abe15b42b38a89918213444c34955851a0a144aa496386aa50ac9e3944492c315c42af856d0ace2304267851f1301256e29188ec92af147c4784955803a24124a9c4c5119d253e26084c5118d24d62b8855f0ada159c4c0891f899e230247fc985065e227246fc60f12e522f610d82171c4922564a48bc11329220611682171c2121ce357873d0db520f641e822b043e3e8241ecfc50432413a3edc42727461f6c621478d82b60ce236ec2c9058e3e1a04ac0950dba0dac2b8855f0d02009400a8781824213fa36ec571004a157c00a81230dba1a0427f46dd874a02541d486dd0de21bcc20c46dd802a009409184fe812b02541d286dd22f6335c3e687970f020ea48bf83a522f615c42af86810d9a48c4302918e8f03009400a9191059a04847a646dd812a1b743c082c9055e0b1c3c68cd70f9a1e5c41e82c7059215c4012855f002a048c3408f86907b009400a83a90d9a048c7c38f690dde48c47c24781874a0ea43c0879d8152106a3c6c3a5002a44cc0038f588f034b3cb1e4765804a005409147358896497a36ec0950ca60b241638571004a157c00a85230d0204847c34653874a0ea432940958eca1e047fd83a720260ea480c83a52012009400a87351d5201d404a87670eda48a43e883af0aa601d436e409592fe0254775816b02351cd639a8fb30eca1e047fd83a920320e9480485710abe095481985c7073a1b34369867b20691e061d29009004a005401b803b1d5230647754765804a0e9400a83ab258e32240918195205d1cd61d583a920320e942b880250e6a1e6494f832505463f641938ffb258e40bc6448025002a482239ac3a92032173c03b83a720261d9436ec3f1084e4072359c03700ea02443b3876d24521f4460483f08c8f0adc88745ebaa02085c70d45e38c1e18344ba8443122916762f38833105513fe1d283ab20d646c427bcf8709064782219c5b30c8d0d8e4998c1713150cae291841884d32abcb3f426784d2255c29482670656258c00e88ff06ea0e941d483b7129e02e41b184f708ba237c0ee8605086610744a9808d0bc61e3445e445d971e00841d28523014e2cf2219c4f70866206422e44f78656258c0108267076e2e3c4aa826912ae0e9427c84ff09ee2cf222ec26912ae22f4264812d06c60cac4b18b8f12aa06ac2a0443384ce0edc1b1801d11fe253c05c826912ae14a41ba87810ec10d8e1958963171e2554133814f02a6055446f89350a460d8ca3843b7874e0ea4af5426984ce0cac9c4896284cf0cac4b183a5075232a4133808d0dba256c44a801d11fe13e4134878b12ad099e195896304ce255c28e8c4c84d30cac28e896284cf1b744ad8895003a23fc22e84f90f160cac4b182670a2e2552133c895003a1b748fc895b076e079c47f860f09f24ccc2199287065653142bc8bd710321e74134859d04ce1724405896310e60e6c291914d11be1acc40b445d8dba256c195896319a659ec4aa85e109f61cd2219c895076e079c36e895b0e8a007447f860f23f202d4195896310e60e6c27c9333250e53142198819103e15e42cd879d0fca202c3b7826726c2039403985cf005645342f585230a2e20bc46f895508ba2fa236ec32b12c60e941d485f9083a225419589630dba14744ab83b70a46237c0ec84f9003a23fc05a808d04fa038c3b7881f10be258236ec32b12c610be2fc842e8aef12fcb3a43b78896111c4ad81fb129d0cae1db88df015a0cac2f0888089ef029c46f432b8dba255c1db88df123e31f44aa84fd065613dc39d85290aee007447f8375107a20a43ca88210f72216c2a1853d0dae069423b84de907b1b744ab83b711be247c63e895509fa0cac39d85770d0a20f429e881b107224ba48fc6dd12ae1cec2bb84f9123e24be33b86d6923f13e419584f70dba255c39d85290aee007447f837510c6216c41087950a7a1a1441ec4bf098255fc4a9432b8656256c36e8957076e237c1d283a903f6253c22388950f23029c2fe841c86571b744ab879109f21cd4195801d11fe183c39d83b711be15dc28c8955123e18f49998ca5108620f40d287b910724eda48fc629003a57ea3c8c6dd12ae0edc46f8c7d12aa13f439a83b711be0e941d48bca86570e9c1d4844506551cd600e88ff0c1e18a444a91f903ce112c99946dd876e237c341c3a50752147c329c0ad083510be1d283a908310ede2bb801d11fe0dd41d283a912c21cd439b84f7085e255c329834f0d061e5442d83b703b2225405496390836178427c86dc876f194c4b087370aee13dc00e88ff06ea1cd421789570d061c540a883b70f1e178c4a98781825a22f2341c52b0a5e255464f894e8ca7194c0eb88bc8ca715dc1d583a9126a2f044aa815312c21cdc39a801d11fe0dd427b852b0e2a0edc3c785e32b1e254a2f1c3a70756305c48f812b117915de1d483ab0d6232b2217c4f712c21cdc39a801d11fe0dd41d483ab0a520774285842f0a8220644108829290232b227bc01d11fe0e9c1d486070c2610ec4a7442f89a622f21dbc01d11fe0e9c1d480b501722254195d5eb129d0b5e0a8834f0d62167a0fdc3a7075232320bcc0a904b1) (ReplayFast.packedGroup 6 0x206c9349298851b111430688790d9a148c4a7853f051a1084450453f82f6583c40f883f03d20e6c99e863f0b6a14fa31ec44502f62064978960f129e23a204bcccf06e208f41d383ab0a561ae404b888d181220a4403863d1252305c4c0845928ba231a31ec52b199e302411e888d0f2a1dd40bd862f118e0c0c09595c08c5f256c662442f88b2555204bcccf047a05ec21785e3076e18f4306860f120247c427d801d12460c048d38a11103a18bc04b463d999e10bc2f1863d088a0edc35c852b06e208f40bd84fb0a7a206440d879524d2117452d81dd253118f61db8371047a05ec8f889230d16518422e88e08bc71ae42958371047a0e9c1d483ab23e222743c1868b0bc61e5440c8cd9088a267c44c45e38c1a183c44c8443111110be0aa86b906e2079c2258bef047a05ec2a288191016112c0f3852b0d9a13ec5e184df08b610bc4aa88750bc61a2c3ca860d0c1e259c22189048bc705ec2a2881f107e2064225839b0bc61e5431e94c50d0e171c29fc5b9229910be0bd8545104a20640f383a7075610bc2f187950d0a12f4093878f016a02dc29f45e38c1a183c29fc92308862a22217c17b0a8a20640f3868b0f2a1834307842f003a0c04233442f874e0ea41d5899f12010e26306861312210a0e1d383ab0d121a2c4b0423d850626841d283a90712269c667853f132a13ec3b2881f107e1c0c11e89150bc622ac3c5842f2851178e3818765103e20fc1c489a70bc60a0c66787910efe18f23c8c23d122a0e2413f89a6847b0a0c3b28389199e269c2f18703103e20fc00e823d051218f211ec28313420e244d385e30a7e26543b2881f0ede20943e28703003a110c4ba823d11561dfe2f082d4847b07a427d828d2c8602dca62823d01c91c0e1c489a70506268422587028ecb0a0c4d0853f132a13ec1c48ccf134e05ec2a2853d0e0722ac22283b712e914fe29f8caf11e114fe14189a1171e26b41d583a9178225241c48ccf02f60e940ee834f02a24f5c935842f8bc233021c4c28313420ea41d5838917822e3c4a489ad0d621cec217851911e207741a781510b3d10be14189a107122e3c4d6873b07560ea45e0894902f60e9463e88f103ba0d3c63093d6871307ec4ba8283134205ec01083a50752265427d8389085e26b439d86af167a10642f0853f10c6208497895b311e2029c455453f8506268439d892e885f10bc1c4c9950ae2157c3c885230cfe23c40a982831342077427d81fb12ea05ec3b2811912ae1dfc934880b10364bc429f87030712205c467c427119d255e2fc83a5075233040ba4791850626542b8855f0cf226b42928957074a0ea43c8495787560a0c4d081fb12ea22ac22389570cee47424abc1fb12ea0a0c4d08bb7103620e422386af0e7613ec1d283a912ae064c20e85e1125d255e0fd8975074a0e9c1d48957090a120c8cd4957874a1fae7bb84811ea90a0e2b8855f050619b428e85110cf226544ab87eb130d255e141939702f6009400a811d09aa13fa467c3a5074e3d8c2408f528fd70a0c9cb88f103f625d422c87eb126a044c4674935874e0ea41d58f671eda109c7b047eb85064e5c3b242838506099c49a89570a2226540a9851d135a1abc6568d1303ae233a141c93512ae076c28e89ad06aa304428889950d5e13e44d383a507521facb1c89150bc20a0c9ca4c11926a255c288899502a614744d686af195a13e44d383a5075222ac0ec8c11083a1784689826706aa0a349ca4d13ad3a167a608c93512ae22ac0ec8511132a054c28e89ad195a13e44d3808d1822099cb4e893512ae14444ca81530a3a26b43578cad0b3d30461aa828d182124d64d383a5075251a41338419083618144d6879d126a02b445588f1051a0d5428690cc88430e941d480a9084133fe1b4826691871d044614cfb85ea1e4a679c74f28c9108630284209913075c0ef888496430e9c1d586891641312676c8f03056e3c225f5c35b0f191f1e1a983090f8d22561d483ab0f2a52043578c48896705ec1d483ab05ea47ec25988cf073231bc4d088f10e76078c1ab850b0222150440d926917d6322444a44b385ea05ec338830f0732231c63788b106ae12cc35886af118933a60968cf299a715c42af856d0ace0e9c1d586890d16230460b88b4911b0e9c1d586890d162232656c7390e6e269a652c52d0a5625f23cec3a507521e725f4c0b7016a2fa2462c3a907562312646c7510c9532261a7930092470e9c1d58923182e259a3c1c3a707561e0a076c1b3015e07c405480ed0722019499d4363874e0eac096812b06c52f2e3a0817b074e0eac352847116431a2c1b14a89874e0eac47c8c171209296e1d383ab0d121a2c674496192fa305c493495382f612cca0b891f83c622c20bdcbcb097e0e9c1d5891f096e06ec0bd957f0e32153446384d11341253e9468266926b0e941d4841904ae106a48fc5710abe15b42b38953151105ee49a891f129e05ea49ac91f02f62c8404684f9097e24d44ab851124f614744ca8267135a054c0ed933706aa4fda49ac91f098605ea48fc4bf074e55fc393871916420e9420b83e10c96296a0bdc93502f65614133417b92c205ec4c5891f0a3a26020bdc8e50ada159c2af857111820784590808d09f21cf40bd4c5598aa123423a91689797133c5e5491f8a7215c42af856d0ace253c48f4c4d86de)) (q (ReplayFast.packedGroup 6 0x157c33c830107520e9c8cd8021047a009400a8511064e0de422c88e9023a0cac4624379874a15c4012855f0ada159c00a88e5023a2304195c1131ebd0c9e1d383a9075612844cf892312f22384ae288be86030a942b8855f0cf2008411e8025002a0e9c1d483ab0cde12144a68bc1133211644c5899f12f2047446742a58ae2157c33c83a507520a94b5c91a0854b15c42af867907520eac18096b9239211ec15285190ae2157c33c83ab07525ae48e4847b054a0c0428f85710abe19e41d496b906020eac8e4847b054a120c7b58193074e46f46b6817b23960e9420e85e1000208f41d383a90756135c60b899f064e1cdc1bc888d131e0cac4b74379847a1cdc1bc88b5124e078cb50932110bd0de611e87370002008434580ed117e2314195c42b26465a82076c68b01d90c9e0bd89a511a224cc3a081e315550c06012801507520eac1808481093204747b343018ae2157c33c8025002a0ea41d591c9090604747b542a5874a0ea41d5919f238e12048e642838e8214f210ac3a507520eac8ce8481238506ae360836125c102d634583010d49025e1d383ab127a305c48e402180421a0c010832b047a06ac33785710abe025c33c832502f600941d28015074e0eac091834d06f2462c60b836d11ca22c408b821528d21444474402186561ac40d5823d004223b4664866f069a254a010c42f016a08f419585710abe025c33c8325004a00842b683a507520eac337850708724b94219801d054a093c8a290a1064e464c0c8841a81db0c0cacd40b589f214641cd8433047a0cac39b86b106e205ec1d383ab0cde10bc2948439003a099c0f683890d0a1a2c14184bd11f205540938cd303c64e742a08343103a20649d687790ec224b405a80ed0bc50e2621c801d0a3213e422d83891212184c307896b03f6264a22dc5290cde1cdc3588371074a0ea43ca885b0dae17846174389887200741d383a90756116c4cf838911be240222dc1550872099c0f684f90d6207ec22d83432759116e3a9866f0e6e05ecb1286db03ce2184431884d10421ee4a73853d26ba0bd42149465113110e635881e9185110be195823d086630d21cdc433065608f40bd839b130222344c7892902cb10bc0b2843887370cac11e843307362e044924433874e0eac60b842182f6135c04a439b994a0cac11e834d23e21a2433787370d62589436d81e703d2216c450801d29020edc484861312d50cae0d58097047a0e9c1d588f50656305c4c58683134a47c46578998865708f41b88097035623d419589330736269465a899908420c9428f93970f3a1e1445744218a562c840bd83a707520eac22181fb123226ac210873f1052201c217899f13150e6e04b8933035623d4195823d16420dc42948741096626640aa84fb068e2064405879526e2137c1cd8979088610ca1cdc45b0b9613ec1a3881d109a21f41cd83a5074e184c3068611085a24644d5801d06022f2c2fe8673090245348cc44b3812e06ac65788f48867108448c434790be078c468432b87520eac35686b9190e26620d5c097047a05ec1958347035626943a081dd0a7d1086309860f05ab25e40fd89aa835708f41b8809706560d1c0a8817b074e0eac21982d50e121cfc3a189ab003a07ec336891912f2144405c89990356262c60b893311a20c0c1b181d702264ffa0d5c17b084206aa219c3a907561ab435c957b13310b5611e8371012e0cac1a38b21074e0ea41d5843312f2110c0fd8c9f123226ac4cf8ca51332183c16a898a886708f404b832b068e2c8421989ab0cda14444cc84b327862462259c52f02a20dc41d383ab0c2602e438a88290f7221644c58c17126623440eb8be4886714bc11e8371012e0cac1a38b2102f60e9c1d5860d0e2a20a43be87b9086622bc3ce8511133221644c58c171266234418183632b8110ce297823d012e0cac59083710c1a05440ec80b725ce10861b188d0868f0ea41d584f90a0614244cc834713490cae286832a868f504c27781b90e2e153a195c34f047a19bc39b86b10db6218c3c38861109a05440bd942b0966334c3524097971e025a16ac86710b10a361d283a90c0a328a04bc09704bf0e941d4851d1951025e0bd8097051a025416a85fb131e08f41d383ab0656099c12f88230376135c39384bc86571d040bd88a103f625acad988250f8a2de216ac5fb05a90a3604b828d064a0e941d485f9083a023420c895b09f207ec0548cf111490a362fc83a507520cac27d823d23e21d040fd85f90d7214ac3a5837102f60e9c1d5828d14b623844728c1711b20d1c00e88d50c261e5440c891f10bd0d1e3a091a7103a2064426879528ae181c219428d89f608f40bd81dd0842230a04bc23d02f60e9c1d483ab199e025c4ce899323e213ec4c28c17125a0a342da853d103a21341a3801d1222184c4cf8972868f1a2c0bd830128d61a941a386692cfa23ba2dac3a707520eac4cf897319de184c454891108ba0074465906d11dd0a361d383ab23e2261460b892d0d161ae429484fb06e205ec1d494610f2a23bc40c885f03ce267c22e88a8812f333c3668371047a05ec1cd809710f2263c1418529051a25ac22183b71212228430781e7089615141428b6510324cf42da85b90f2a1ad435b914c851b14a4141837102f6183431e87950d6a1adc14688e903ba142429fd2f10843) (q (ReplayFast.packedGroup 6 0x484150966709fd008604b8147003a078c11e803b004205ec46e8283171e250427d885f103a1de4a4d8147007608f417a831519fd025e11e801d0e82051c01d802102f6099c9788b8f103a2504402828326320c0c5aa80968507051c010812b025a025a133c23d028e0a0c18a82668507097c133c23d003a1d040a3809502f60e941d383ab25e220744269319276a049c032963d09ae12f4342946f0d51097e01d826706ba33ea00ec147012a00ec11e817b189a336c5c7898f003a22940ef8be904be0c3c076425f812a18bc01d40ed8a5603b200ec0950076051c66d8021128608f40bd92ab11da00743a19588803b025401d8b8f131e00844a192ab11da054c0a3811303ae0edc4b7852b19b631340bd801d04ce24343a7835d03e202e41ca82f527fd051e04a88c7007608f40a385b30b76567c4654147847a051c01d83b708ba22c40ee8095171e07ec669867522dd051e01d81470a460a320a3c03b171e02540a381fb83f613ec28488e883f723b4281898e828f025411e8147118e05ec3a0885f25e2079c4424147804222dc40e884d012a00ec11e817b0ae2157c2b68567074e0eac0a388c70e8223046698c1703f61a9417a95bb06ba1e4a0fdc6750479051e2508095084103b60898146812b097c01dc09501da23d40fd803b0ae2157c33c8025074a0054468811d02261fac49a40ed8506025434189a4812b08f43378737050607ec297803b0ae2157c33c817b074e0ea404a82a501da31344468929118e0c0ca738849238a46fc216889481db025426a80ec854b0e9c1d58c1701da0e9c1d59666850705ec11e803b054a141c14188250f8a207442696b9004215c401283a907561f1c13382d505420c0448e8bc1124e51cc63288d886031a2c17e94e685ab14e41d383ab182e15c42af867902f6009400a84d70f010a96b5c803b004208f40bd83a9075625345e0899909f60a0c40e884d17960c3c468409582f60252142c459042b12a40d6932483f70a9401d85710abe19e4010823d02f60e941d483ab03f646948e891d708f6120c8ec87eb042a1cdc142893912de2f04141896b0a4a206c0c98839083a1784b504285874e0ea41d5899f09ad08561d383a9075625344bc8bc1133e266422c898a83f70a9401d8021047a0e9c1d483ab0cde19cc10a894d12f226945e08443076e07ec21d8999123222bc4d5860709f60a143c581e717ae4cca152c23d074e0ea41d580ed133e0c9c0f7851f065503b601d8021047a009400a83a9075603b4337894d131623445e0868313320474b2588f481db00ec2b8855f0cf200941d28015075646948e8848308f61fac8ec851f023900ee2b8855f0cf208f4152830101da0cbc27c83630076120c1bc8511068e109c19383890e7e1cdc16a4389804208f41d383a9071225ac4be88c52bd63224ac143898ae2157c2b68567074e0ea422c898b12ce239446095eb19120d5cab643478906009400a83a7068d0de6180803b09060d8c19780ed054a15c42af86790042009400a83a707520eac2928bc112860e2449c8427068f04747b1403b86c60cbc07682a50ae2157c33c8021074e0ea41d591c1084e00ec2928bc1128624e40fd95eb06f100ee11e834706020e9c1b185710abe19e41d591c1054a109c076832f064e0eac0128015023a3dfc01d8539047a1cdc1d391c1084e366c27c80210a2210a4357839b09be202c42d96a125061f2c3f7844d0c6e441a214c8e9022623121cdc73700020e9c1d481530d5e23844588a5b11ca10eca2e8607295d0d1e1d383630ae2157c33c83ab23820a9421380ed004208f41d4894d11ea2f044cc8153068d0d8e076823d0cde23d41d583a9004225345e0899902a60c0424c8481004a00541a3811d12690d1e47a8001074e0ea419389791316110caf5843d123222bc057837503b223441b18808865f03b418085710abe19e401283a5002a0eac197834708f604749724347804a00541d591e3092a04747bf432f804a00541d584930902126408e8f7a86570084a11893881db194cb5c851f054a15c42af8679047a05ec1d383a907560cac8f091c1084e135c250899f01d90cae28c851f06020a942b8855f0cf208f4241832b085611641cd432b8a3e13e41d283a70752109c6a78f630326065420e85e10656263c22285fd13250cae214800109ba11641958b21134a1d0497e8346865700040bd83a707561cdcb50886310b620843ca868b111a111c22291a70f06099c19788ff182e24b2180c30106561464b5c85710abe19e41d283ab235a0c0419583a9074e466c2158459047a147c1cdc39b03f603b21cdc23d073603b64bc892312de03b445f439b874e0ea41d583b7133e22741cd898088570e9c1d483ab12d6147c1db81fb133e263c450839b889659e2195c65306030a942b8855f0cf208f41d283a707520eac180832b073610ac33788f52b9a140c8d4919708b2109c4c5899f12f110ae1d283ab236a46b426d88e90a1a57321cdc5710abe19e4010823d074a25344a0866f0a0246d2195c5710abe19e4010823d074a0e9c1d483ab17822f744a689390cde466a180c5710abe19e411e8025074a00541d58301235a19bc47a811d11a2044c7ab43018ae2157c33c8021074a0e9c1d483ab0602466c1958525178224e44a18389876e07ec1bcc8910896251a195c3a50ae2) (ReplayFast.packedGroup 6 0x2fb2210c0011b050ede0008d54875700046b943a98002361a1d3c0011a6d0e960008d7687371cdcab8439583ba4be21c4c34b1b390e1639d93d68707075cac5438185fa48821bcc3032aa10dc617a869c83fb0c540fe436383ae4d3a1aac74125f50d261ab95a8868f1d049e4432f8d22426a196c2312cb90ca62489662864f0d1455c42fb8bf2588a16ad32b24e90b4e211851908050b3e0108f911f7208946fc4279a49a51c2130c09704f609fc4ac41b78e9a4e920bcc0011a0900960bc8024836b02b40b2c1ed277104be2889468804b009400d801300de15842b485c3025d056610d8e28804b080401241558b7618fa097c1ff1c6502be38d81bd24c9025e04b81ff0402498405740d3899a553a057c09701a6506c0578155025e229c223897082ab080c04b947f0e4608040ff8271038a0d04393942f2836004c989926702aa0a2c447888b052222047eb41558406229c4a2892b02aa2322057c097283602bc0ff82010026266c451828b025e4c4c9334155852201a471e412f815e025c0698155025e228a0aac0af012e034c225844912d904be2228896824f144420140d38196189413c40af812e51fc38d879b012e51fc0ff820104e206f438d854f012e506ca3f81ff282208049308271015e06f4393942f0406071439183410e36181c27c9233097e4d9428884d5036e0b3c093808d082e096c1a180d3131224ec43b88e302b2260a069c09728fe07fc100926104e21c9ca178203038a1c8c1a0860701a624fc13088da81a714bc04b947f03fe08049308271015e1c9ca17860706e2055447989a91262265c0ec8151089206d4346812f0d72034c31a92e682ab025ca3f8727285e07fc100926102aa21ec473899102b307640ac415590b205940aa881111ae1e24a3c42cf915a222c447889f02ca226a0dbc9771242259449b816512d1049e09381b711ae236c473816511e506de0db893f04c3246c4a2894b06e61a3439c958e836f0804aee85e104b20d0c0da892b132205944d441b583b206dc0da8996836f05441b881d90a5e1ac439c8cb910c6216c3f481b70f2a129464b41658d1a0592093c9891276238c4c1897b0d5e0d3c39c815103b2167a04bc201024e025c0124241822201a40a44097812e245c1a4824111a60b5447d8151024e17f41a182fb11fa076caee808d0152221c14383810f861e1c1b18172812f0904366891711a60bec1b6839b012e241a120c12704824e5c4854241824e090405685fd04c10906120836b0a0e245a120c37911f60e241a1836b122e1ac417d88fd0e7a0e0c3de88390cee1b6a093c327065e049cb3e88d2824f0d8c17d88fd06a2076c487874706920e143e0883f0f761ebc3df87a1065e0b5447d81510d9a049caea832d059e0b4c19486ad0e1a17342c4803500e60d1c120890b0f32489c3b5882f296632042258c7885ab080c10083612569049e17d88fd06a2076c487874706920e143e18787065e080c0ff9303052213e447b82d512161d341a3872105e6049c0dd854d116612fcac442d5840607fc58f890305f623f41a881db121e1d1c1a483850f7e1de416a88b2868f0bec47e835103b6243c3a38349070a1f0c3c3930309f20cbc193874d29bd0cbe19382fb11fa245c19788d306aa0e0c3e187bb0f0e1ebc1cd8907012e23ec1b69339072a043415c834687370bec47e81530a0a258c459439585f623f41aa81db02a205cc046961c86930bec47e830711650cbe05683950f7a20e448b837911f61ac417d88fd0692243c3a395dd0bc20cbc36c43958706245a1c4c0ad2c390c9e193846087070bec47e944511650de6101820106be1e32193c90f0706234c19383610de223ec0a882fb11fa0de43a388b307120234aee438985f623f40ed811102e649a43de944287070dac193437985f623f4101820106864ad41a288fa85f70bec48b8367064f0804302825a85f70e2447b838306f20c9c47d85730406158436682fb11a60d941488681225d0bee1ca838911ee0bec4594395871223dc1c18379064e144c47d438987060e244898395122e1cdc1bc832711f61ac417a820303fe2c7c48186891166132ca73884b10721b642f0812d2a060d94aee88d3011a4cfa1cac8b303fe0e0c1bc85730036004c1b38179110e01bc0348e1527aa39921c4c20303fe06c617682eb0e3206c21bcc37907070c9c47d834b069a0e0c48b4179840205e21bcc379065e245a1bcc37907074a34469437991660cbc48b816b0046004c088811b06f20d9c770437984060d9c5314363822222ca197c67112250c9e101820117d6234c2b9856106b24ad419c8917037207140e48357064e0cbc340834784062634801432f86ee004c327432ba0ce400c10d8e64864f234c1ab82030046004c459811b0222298c770409782ce025a16ac4c919d10a9624a848322cd0a362c5857d1f910a0e78d8bd91e39099e8808f17059a3f0a12fc1bd038a1014204819a847b41ac435857709ed07ee39e94a9070505ee90090d2828f140c28685091709025e10182010d920d0204acbd5190500ee70f8df7056e3842012c5fd04b500865b98b70803b1cec2a04015847a051c0108015062a097a00ac3ab075200845e08097028e00740f1823d0e8202540bd801514b607ec8fe885e802b008401d9433012a05ec2b880250abe00541d383ab0cfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ecc0028c8f01fa047c0c98be2873f03bc25181cf18f64b1423c8c7e805b14c404780a50e0a00b45d48b9d174a0b1c32d8b9701fa523c5c993d5000900b6077839f0a6208a401640ef81de14c42c7808f27664b146764531811e14c464a8cf71a1a0b1c62580fd191e2f442988c95045a337a298c5310a6a1aec29b84d71a1114de23b85368d7714dc164877305920b2c605808f18b6155e07e94da8a6f073c63d8da10592341a0e7c4572922525c0e941c1838214dc67e81cf19f20b2462f41cf8aae073c12e81c118be023c670853719fa0b3460d80fd014a523c382455783820294382853719fa317c16685571835073e0e0853719fa317c1668c1b011e33841988a950aca1ca40e7941d05e203f43968cbd045a2e9c02080570c464da229bc1c10a6e0e7c016821d18bd14de2c781c1011e4ecc670408f811e0abc96280ef18fd128e0528705176600145e68bda844f26fc4dd84c71385023e14780a50e0a0724112929b011d089605294eb0e0907262988535258a32fc68441c18ec207041cf8227005907060e492c503821d720e4c7610b1e0bd405287050e621c940e7871d03921ca43b58c232b320bbc178865b299a1aec9f1857483830294382876129220bd40e785350e5214dc0e082250eea1d9415d876b1846341c17884a3260e34023b2c761292207041128775058214d429b8781260e30cc2518c26844b089c1128219073e31ec5ce84a307ae31b20e0c30506160bd438e85350382499453347618efe1d843b280fd191d1dd663d84a3175d1d963bf876101fa02943828765192a0afc6318195024601243ba4765858608c45e847618ec21d9467b4781981e0b04627477f8efe32541628c0a8eff0b041618c4a8eeb525c63d8c950ee71204634476b85ea029438292051846305462d82a718c51d961618c5a8ec30ab41548c948ebb31fc1608c368237010408d47598ac64da2299cca104362efa1b5c0d70f3d074e2998535011e512c3a48c3281df14c429a8cbe814b0294077847f08e6074c1b583d9023e30da1b5c0ef08fe029408f8bb283a703bc23d847317fd03be3ac9491014a03bc68e849503a503be3ac9491014a03bc0e9c11f186503be3ac80a506d6524462383db177635d40778bf30812356c21383cd1a7903be0e98531038214cc046816f01ae03bc4ea84fb13a51d6638e872509f2537c05285310a66051c3ac84fb0a022b3a3acc5330a62051c565850715910dae1b585030a6214cc29b8abd0a122d6a1b5c5310a6614dc55f84fb1579029605284f903820724056819a814b1d841b594970eb2140405285310a6a1d743b284d71b191d9629a853116f6130c5c54759814a1d841b585330a622e1433b85310a6a14cc8fa867d09ae36ca052c7610a66141c27d8759014a0dac1b28b428eb314d4299836b16e902963b0836b098213ec2838761068614cc05293ab060e2a3a052c1d3014a1d623b0c4f9038207243b9475d8a6214d42998b7b08b22e123acc4fb0a6614dc3ac844717911d662838a248b27164c33f47499b420b3463d408f811e1d74625408f811e3272386c4cd25e11b5e3a593d2850b218c3dc8861100a0a1234ece89059a3cd22b8c00f252d158601f93d8857313342678a50826754146ec40238d3a04cc25b40138ac2006c009806f0dae1c342b882030046004c10d82b88daf006c009806f0ac20094101802303fe1b5c1b28749023634a406d887f1106088411681111dad1b5e36b80968e93158401282030046004ca7e836502351cee1668f248e2b1afca8545b5a14e440415b8fc28ae3080c0ff857085733f347db82b90b691c3610187028e1343147dc82b721451c0e6fc94271c4915c682285711f211b6ea4f92290fed1b667918f0b056e3b6a36bc6d704f6224a36bc27d012d01860308d4c8d87185c0cd46bb840a4afc2d4802c8d73400c15c8fd08d6f032401346b583ce5892053c0a727e91ab637986592a5a4ada354c44b03ce4c7a34ec4b51bb21a3c150409d813a03ba346c04919311a1e261868909f61164a27885e802b00545924685802a1d62073c01501cd1a0e00a87b28cf3005436143f5802a0fd20b0c01502c119b600a930482af00540ab4653802a4e1231ec0152d1d17c600a85f08c3b005430e4635802a3602317c015226d189600a8d6a8c4700549e840bd802a02f230fc0150c3d185e00a93e08c230054437460f802a185a303c0150c4517e600a926e8bc7005435d45cd802a484a2e5c0152429009e00a80268aeb00542ba408ba49a022a2dcce8f1d5915de36885e88acf008c00985670aee16d60908eda8aef15841018577043a162685582b7223115de2b081ff040641142b8c2b720a9159e08685610406159c68c821d0adb2eb47db45618ae6158433f4569856a42aa2b3c20303fe159c7d482b520ad159e10181ff059a3e4a2afc511108d15361e08b3c85a70b4c20e453f89e62cf21c2c1dd07090e0e267838286f31d041bc45138b061f6a27fc3431805119e10b8b7283d307a4233432d865a38720fec74303f901f603e91ea865f15cc19744f78cc22d82277cba11731137e35f957289bb162c58644c983d21fe2259c531141912963a496848003000461644618002333222ec0011a2d116e0008bb4888700046bf4433800235ea217c00119d510b60008cb08857000463944298002) (ReplayFast.packedGroup 6 0x248ead295950c9524862fe937d26520c7c1ef83d710ea569448fc4bb123b32fc41e491b809a0f8248ccd2d1e9a3fec15a912a922f1cdc33886a28537092c14d833c864f0c9c58e45df8c1e177a042c085049d22b697288ad25fe1daa48ac0a92c3d197e0df924d0cbd244e1169036886310c4298456d821a15b23fcc0211f7237f41108f9488cf418c7fc821b1cb505667dd81592091087e30d966880430084233822d0456384a10cc7f9043e0862488c77f0421243648690bc921f087477a47eb8b8215d2317c4d70a4a118c60b45eb8bd659220abc7eb1ff1029e926806b03d6055c053862f0a324b44b3383e0907b20f4404490d9c9e242e1168fe892131d0433a95970e19241e38e93d4920b1c8c37e476183ae1d82481d5f1044a11ba480c499090a45e21fac72107e904ee1bd813a91ff08141078555978a155247ecb1f2a0a305a099c133163d23ee84690cb2092431c03b90c891f3083414a802682af00940cf81a10082055a27ac3c7079213d247bd39709ad18be01284110c5d23d6236823c91e70b3488c44c189825152182c30b060a0c3453748f18c36479210ccfc3209a086485c48ef90d238aa476c4fb159523a6b5393a289d3100c2748422905b2f1c94145cfa3a632fa03bc5cf00ee109ca648d5688a3109c621882d08a1239ea9a8a6a91cb3eec86782351c51238e7dd90d3059a3c3a387c5cf0e1d21aea88886b05863dda452c8a105dd197e32f88a491c3072c2f6827691bf01346ec932891bb14449ba48db883a108c46cc511299d235e0f693588bbf177c2ba48d59bb232fa232d14908ca198a469ca4d15e22bf2468c2211df5233e411832291971d0439b8b889193045c08c8a32918f161c2c595ef208123161ee841c91872ff492248c18b4e5af21fac5df07e90d063628340917f1c842ef88a08d931b24a8348b797f64902150d4b9054122d645085309167016c109489b802e226a458d5151fe1008e8aa8022915f12543b548ad8ed6126497246579452402c3b582b50cad226e006889a886310c434985748f2b2b443ca957920690fc61f884cf098a2cd235ac1e70d6a1c2c6e14303960e0c0c5a348ab83c626da454c6792b69229e27194ce8207040c95844eb89d61072452c7250215228e4518495092e456a451d157093245ca450c6950d2215d2113cde3044d13d633c816182c213d22edc5db0a61028e05180268ddb51a426b46e58dca1bb42984303860629aa44fc08101990e164eb89fb144e0e1451746f9804a1d2c31e86f8913b16b4687489b803219b20c6c583178e20aa0c1c18d0306075244cc4a109ad225e76f82cb1fe122568a782cd1e710a6e14d85748fd71fac8c34893845e08b473048918dce1c72447cafb09a6293a446cff7084e3fd2445c1f101e5222616f94a2910f0b1480148858e9619f2430c0fd004d15b6430856c9107014caa948818b2e527243fc117023226ba43ec2c1058a3f3243dc6790f8513ce0b084f2837f06fc0e880f290f3022412e487785820b1481a48758e321c9c325486f82d20752435c2c1058a409217fcb2f05fe2c3a433c9e904f62812430c2cd1559211e83082172189205e3cb87d68b97172c25b4811806a3242404d0bd1fd2085c82e47f99fca42e410b905a8fef18d4325421f843e08ac7ce47eb859a3d2a3f4c2cd23211f6e32f82a08f87176c20147c18daa17a23dec27d050e2b923d9cfc51e361e7e15a90a88f3b48f49a9944a8f330b1c1648f228f2b2b4416682b522851e463c882c105523cb23c8cf3d056a44823c7d01f02de3a9a3c6cea11fd605bc76f478b858e3c323c4c0f3249a042c05e47878cee133428391e88d73342c35c8ee08f0b0fd48e945d5a5ae175420e4163849a058c9cd413d827a08b41178e8a8f070cc491e47818a1a4a9a3bfc05f00b607523bac445137d1dce084866518390dae018836a8ed71dac3b98f7f09263d5a3b9c47b08fa3d7a3b5cf5b1f111d9606592bc8ec313449c0460189a61d04a9992390c011d7604281d4833316ec18b86a6828307b40ad835b033104f67e69119046a38da09dc697027254346288027017a058c0ea406180c204ec0a0813d1dbd04ee6fe813f1bb9018609d8e04800b00140304749800a4f622b0c0050ac11b0e00286c28e670014b5d45f3800a17ca398c00516ad06a600281a88e5b00145894729800a345203cc00500f11c9600296b48e3b0014b514705800a372a32fc0050cbd1af60029440820700140814617800a185a35dc00527b5197600292f684df0014137464f800a1af22aac005257d14de002904a8a6b00143274533800a48ba298c0050e65075600281d489830bd469c8d412ca5128e13d827d14010fc653584c114cd0e7e002817d0c9d08962b2865d26d20bca0e9c55507e1073e31892468393015c9b341c187c6169c2e140ef8aba170a052c5650cfd023e1b08524805b0d941914005a58a03bc01680a50e0a0014a7581d2800b00b4052870529d60014077847708f2312a002c1cf005a070404780a50e0a33b463f81c9186e065407e948f02462fdc00680051bae14ca0e7c02d011e029438281cf044a33b461b80fd032a046a112c1cf01de08940e9847718950896112802c839f072407781cf08f21d220e4c0ef1b660b3463f40ef805a029494d8704805b023c0528705005a03bc1cf81c9058e)) (q (ReplayFast.packedGroup 6 0x4bb42d2843b0c0a284c6ec84bb063e072c4b58971111e20f2509c0ef286225da4f1d6270545269e4d383dd008601bc02b89e324f62836191826893c7269c4e9c04300de015c1ee89adace61d961ee88d5129901de03b8749043b08743b29054935732fcb3949a7934e10724d4d62720f9269e00789a707c2322c2c680ef0cfe4c224d3c05900de010498489a5a91a106a4d0cf17059a440214dc70f04a60a6a4cec30d121d266e10e8ef5056a41124ccca1904d123ce4798f1e932f32fcb2c437186e2285236cc56d0db100e601e8038932b2e6c117821720c9264ea7b82892a1122d61bd88b493231c9c34d4983a9ee0a2c13f94fe92d300f44b445d58ac6156c2ea475f91b209722dec4d7248a2a5c60b4513a1863adc85990b92182144c85a80372506160c318859b0f961f34474882d0ebe1e5c29c84250b7a073caf4908b0bba533c044842305a6145c27c8983142255324c7c09509a2319a4acc04300ae2564037498da18642e4860863129ed262e5618aba931310141e541f983f24bb440449878846310405d88dc930b430c85c86312181260e51f8b8714d90fc61f8828913032604b238a90930313145bb4039806a00e474a47ed8fda52c24bec0bd111525ee92880508fdb1fb4a6748a7883a229c21140ef8aca03ba4bcd0b31e1a120c85d469b8ae2254c336884e8d332f64141849122290dc61b8869b21821a64862438593ae0e141a789fa92eb25d413f828b13dd25de958823c913732fc44d4975945e09f458049739582275c2238acc92e325c413f828b13d925c657f827d1459223e447827f0516278c4f489dd2a5e26c24b7c27f0516278c22289e8911f30e413e888e92db1874220496b8c3e09da4b4c0371d39259e0a1862292cb1c9cb4395a505e1258e28885470d9615524b0cb1f09ad256e134875b12b35694a42886d017e310465f4275a90e015ca4280bf04e9255e450865292ab4904af8813280ef439482890fd212201dc878495380224b2a4a7d5050b5e0b5246ac3d111a91e2e3c582c7055e3cca3c5d12d056a3d3a2b4cf1f0ad23f2207ac0f5243e527a35dc78b02fe1aea34ac28704fa253a2f8c8cf0026194c34886950be251d24a7caeb15ca132c524494d863e09a24a5d58109ad073e2bc81ce850b1404142494583c22512112c665044902d63a180b4813b02ec04e48cb806e2bca342c55b0d09181e4a3860682c71cfc46540c38186058a386c7410e1925262249342922b24540094947a836004a2aac2050aa903b60eb80ec8803075c20047f383ae1fca2cfc3570b3d2516261968092870a24571439b8ce20e6a06ec0dd1bb125062be8af8927f0d34a0a493b8d2e543248ecfed1fc63f94750878d15e5243e7868fb9059a4312478d0f5255e4ea484a400f8bfa003a44dd0e1211e43e48768077209d211603a80371aa51e2e08d80fb0d751d96166890f1e3d1c3e7dc8eb7216642d485c908b216e01cc387420ba48a082cabe4551858e0b247a3429ba1621e2c7dc415f82be0a6a007c649119e004c00786d711e218549e083d707be21d43b2803f00de005c02a91d30aa2096c1b383230fea24722a8c8cf002619242e086d70c1e18549e088752d160944a5a92e10cb60bcc03e8cd106422c2c0dc88090aa232fa3b2c25d04c60d8442292972bcd144e75b90b9216642d48618513216d1d267df8fc11f223f0c03b8faa8bbf233c00985de839b094420e400f91360c7c00787530c920f7c93d876503920f5c43a92650376247a0e1cfb91e1a0ad4851400f913619243b281c907ba0f5c1ef8875119e004c1908b0b001e00fc03780170032474c40481c32d9a1444235867d18a9070e32483df07ae1d940e4889b06422c2c40488cf0026003c01f887500de005c2e74127997e42f2007c64911361d941ee83df04ba003c3a896cd246e192c30a841d0112049a007c64907be07241908b0b101232fc32483dd07ae0f7c43a88cf097612d40e181bb039607343a492bd001e10745968422913719243b281c907ba0f7c2e085bf10ea233c009837b11361d4c41186150c1e57cc49d825b04ba56741c5803f0ac201bc0e2839f0032535483e957d047924f610b8efd059a420249dc61506f6233c49d93ad04c606e403e8297296924ee1ac838b108a02143a4489b8eca0c8c324837b03920f742e085bf10ea233c17682f1038606ec2b0874904ba589c42285d58ad617523b2c64907ba0f5c467861b288e1d9444d806f007e098c12e82450492003c169836c9273437c7de82cd1e2124de435947a908f211c7f844e989d21072467d37d0bfa57641ee80a9119e51dc3a89237191a310405d96390a2235c2449c8931bfe08ec7ff4923845a39ca490c2ef2b321732467c0a9119d229645281ff05d5022e01380bd0115233eaec85fd12425694491887505e623c446782ee926b0974b13824e915f11fc45791ac924702a44914933845638ba498ce4b045a3f92491c923172217f449095a501e221d432482f111e2072436b932f26d658a2491c5fd12420b7c91a83230ea607c4942835912460972497c3d5143124b6189831114a124ae189831114f5239e4738311062e2d1a494c22f22c11d6e3ad916a8ca75664329430394260c0a493c361049d0cfe7f090b1045a390a14dc02505360cfa082c10503a9248605489212bb1249664888372491) (q (ReplayFast.packedGroup 6 0x18e43ba81171e89058e1cc8c6f176225cc0b18775144e0d24517416381b23b2c1178ea0817b07cc1ed841d12a607cc1ed800f01160f7c03b816309aa51a4645929125360c7c288851f08d6137416f80bd1a31058e00781f301160f7c03b895307b601340b1843b2876479421d871b087a06f41cb83590e4e072c18f82f320fa13720b1c3db19160c7c25f89a5142a137416f8d1909fe28a431c822f0b72181420d80d91282058c27c87752306289a05ec639045e0b8c7344077817a07cc1ed807721fa3ae486a90eb006e01d42be83af0fa21db414d844f9f860b046458f1680ef022c05e82f503e60f6c03b857b08360ee694d94eb06fb21f476d82c31e4509d61cc800f044b0c3450a40af887a02bc21d40bd83e60f6c05e90fd1d72435487590b90afa00dc1d780750fa21db414d820b863e3f0cb3781d1a5d60b7c78b82b5214d02f60f983db083a01dc04580cf03e60f6c1ea820b017a14e4a349291291a53ac1299279127225a41d787c90f9648a43f788f1089e07442138f13059a3efa105c57b04a61c3a05ec1f300ee0f6c045831f017a106ca7580a6817b0c7c045807703e60f6c20d948d111601b42b380bd07b6033c1ea893912d2135c60b81090ada1d92053d2432b4a0f5426b8c17044a222c0368025014e4eec31780bc83a33f041668f1480ef07cc1ed8077083902fe1658fcc80ef254c0f98c8b00ee0f6c20d84d50a2252343ad407783e60f6c20d8c8b07aa022c00784d7291a128405f843d087650ec0de871b23ca01dc1cb40bfa4f2285412689390b6e25a41d787c90cea1f4c87492af077101de1298076811707cc1ef81f307b6022c0e880bf01e708e41159020817f022c00781d1009a02fc067823904564054755901b201a109c35940bf86160252045c73103e60f6c0e8804d03e612fc0078065064624a4045810d0416322c08f95eb03d603cc20d80bf09f2148c25293e88417047c28f841a81170c8c00781d104c201340f9808b09aa082cad2806d2bd6310405f80bd0c0a106c288867d0a8e2d7c23495ad0cbd082e04a8c67022e1814b01408b801e07cc0e88323041601b403595a5249a06fc20d8aaf0116521496182750b5618143ab85370c46091439986cb09ca042a045c32303e6135c036806b001e0744130804d0d2e305c92288cd0c0a57c4084875722da2594045420b809a254c427837d0c0a1d5c33e8aaf041614dc39187db145234641178ff109323b7a105c6030bea213c26b820b182d204615982c91fad05260a481e3262d12962528943173e150440e88250ef21f140a48a99290629b226ecc3d18762a6c26e8845274507460f983df03a21cc66b381f287df49dc23686d883a307cc1ed81d0849b23cc7e441d186460c148598fb91d6e42dc4b4807519ae1f443b681d1049a0a6e0678090849b0c8c1828fb9216642e466b87c924521f4c75b90b700ea32ec0f9895307aa42d438784271aae0fbc82384d925d65a1c126874d0e6225e2126c323060a42e485990c11f72335c3e487d3216a166c85b842711320ee20e8c3050646074406790b31f723adc85b896900ea20420e8c32303e6004c2b8895307aa223c126843d087650ec0e281bd039607445a9861716160a6a447c1f312a61354645867d083614443adc46b24ed0936191800f0cfa322c1268fc322020b0c85c424d8646267450a41f3911e06fc92695a50eb607cc62094632c9e49ec32e80bb017e1c643a6894d049a2314026832307c2010c131836d11f22aba126c88f0eb6518c38c95a5129a013425d874d0796593c007824d07ba03bca18851108d2047c11e494d929a23144a6888f0eb649ec19194630e9a1c6462080bf017649340df81f30cba593cad289a7008658a413488f983fe521447c82ee934f10744a6c75b111e518c3a6964f001e09341ee80ef28622532126c88f0eb60f2c208875b24f60c8c1268268931f09141b646479f8a191c854494d823e4c22408d3ed19ad1d967888e911e2a0a34a2f475b90220f743ad87652ce524be1ee892e8ecb1d6c3b288108eb7223c3ad804d102225641ee800f076224bc9219369290a159433f95eb18d60b7c5fc898f180218e44a6498f931e404c80c9035084e19d45b4498f845e25368f682b722811b9637293ba925f0c8c635486d9bb221b2494c9291fc92046007888f0eb6013440883e100da24bc0778a212b4a107497a85a50c0a50c44a6897d131e0c7c41e498fad7a519c07e88f4929b5694191880905e22c2a497c3e12b4a253420e4811801e24bc976858d08391d6e40883dd135a223c40883dd076225644c7924326d252142b2867f221e442c7e282330eb60b7c15b90a8931f442c7e28323046642f24acc8d512b1204644780cf131e3f1486c8ebb21da335c9f58810931f1074007892f07ae223cad2894da5ea5af465f492f911e0934b3983e1141a490c02c806d197e07c44a6813b8276230e1018b1e849b0f8402b81ff111e483ca8285af00da490c21f8be1064624bc4618645004e022c126923c911f003c4d3888f07ba274c93d809518ce0c8c187898f0eb5274e4e9888e9427010c03780570ec9223e4d3804d001e0f84447927b1916025420e87f501de319ca1894f88eeb27043ba89b892d710f421d943b037a072caca488f934e01341f089530026003c03280ef083a163497a86251916) (ReplayFast.packedGroup 6 0x265a093c3e1011e029c1e0927b00da049c65f944c824f0f841e0927b024d029e047927b06ee01b400780a7249a56942bd946503e2222c38c87170cba02ec0f58a2107ae03bc25d813b01ce13720f5c08f014e01b492183e12a0a09a2053c06d001e029c645856d037f03bc9ea40a7811e49ec007895300da01dc1f0826906e24bac2b7408f84ee06fcad2924d014e34440f5934b00ee164c2b3804d28760fdc211825d04c6023ca58456784ee029c06095a50e0e4d2c03685668b2709dc053800f0b2601341308bab07c203bc312459380ee01b41828592814f0c142d7804d07c216dc13b806d001e29d40fc89870b5e09dcad28cbf009a029c25b45b78b5e01341f0800f04ee01b403b858d2b4a4bd497685a311822fc44048b7d08160f2a2c9d0bd0b2642ca2d7c27700da01dc18290bd21663adc01b859321864a0c3e8876d21663adc01b80cf2966422c4538475217516aea59908a8b27102c2c94547860a243c4d481c284ef003c13b82f3084a01b42a383d72876072418290b31f7242d4823897b19ad151e0368277001e0bcc1f08059078201bc02085470acf0c1409342778ae201dc00785670b56213c13b842304ba1774a67824505a6145cb144277801e213c03b858d081616bc2a4854b0e3606f497682768b5f003c04a806d0616163400792ed132620222d5c56700da003c645830501de4f544874593890e42fa2b3c95300da01dc00783e100b2013403780410ace15be4cc8423150a15b61be890e8acf0dc42a3c7f5060a19f448743718026266413485af184a0dc229bc25d0bba3062179c04d2876213a14dc40704b907ce1ac94b08213175c2ed40bd92ea0d5c4ca406d86460ddc03b831f017a01340f9924d2b4a01b40f8888b1a2202ec084825f28d24a443aa94eb0abe1f0c2018d710a6215ac2b782e1297e1e2212fc077009a01b41bb95a5249a07c46888109111602ec921800f04be28841ef83dd01de29d40e4897d080632fc9ea829b023e03f428c942505e50a6e47a879484f340d424c8eea84bf01dc026806d06ee569492681f11a22042426b888b009a01dc00783e111aa101c20291d504be047c1b2827884bf097c2e841f3817a07cc1ee829a89ef11ac11e429b809a0c7c00783df1bb2254c645829a89cb0d940b2429b81de4ac49ea823c83e702f4026832300ee0a6ca1d81f328d24a441ac94b109c907ce05e829b06460c7c03b804d28760fdc1fc89530ae2004c27b8c190c06228426b813903e513de026943b0ae201dc1f0804300de014c22085d7080e306214dc32300ee0a6ca3488d909cb102c12e429b86460c7c05e800f05360f6c4a98571191e2854026807709ae04e434b84bd083e13b427184230c0a19f427282df24222a6c0a080d910fe19d478044e58cea139220fc41f0805139668c8a29045e16e4779903b02de232a14dc04d07c2284c02192d50d5502f618f832306ee003c05e8a2107be0f5c1ee80ef24f6376414d924d2b4a01ac036924303e2222c4be81c91a2202ec09d80e701fa0bcc38c8721072e1376a75853e85370f7c18f8dd90646003c1ef8c8b053512960bf86c2853749ec077813b997e4f54b2c40bd864602f409d81f58182222a09dc13b07aa02f4a1d832300ee15c40fa946907f2102c60c41f592a602f409d83d5063e01dc1fb84d702721a5c0f940bd82760f541ed831f06460ddc03b829b28d24a443aa81f52a864a6ca7580bd2b4a01b444580bb0816144446e87c31ae215ac2b7853108d20b843c440bd864651a494894eb00ee254c05e92768693135c084c88b0176490cad28697097a04244be81ff11850a6e03b829b064604ec18f84d7111602ec921806d2b4a0f5434b84bd06920426231810908061d6458f43498ace25f214dc13b07aa0f6c18f8077001e254c64784d7142a04e434b84bd05362a1432c859308450a6e86d8675152e337209dc32324f60c7c09d829b00ee04ec191927b00b20f0421a888b00de010465f84a482770c8c93d831f00ee04ec1f0804311aa101cb39805700de490c44593690176158c60c413ba4f60c7c02c834900da490c0f89505027626aa1a4c059063e01dc007895300de01041a484a5ace63f1478d92730f3d0d2650a8013197e0f1c92094f70b7615a4126865b184a278a14dc3e12876010c46a967300ae47945d5806e844b0f7498441f3a876240c25e40bd89c611aa057c6312219029e453825c811703cc4944077817a022c057924303e60f7c03b80a728d241dca028224814f02f40f983df00ee41dc0f983db083a181405340bd815e022c05e94650e320e6444580bb03e60f7c03b804d248601b403595a5155e23e4a4288cd09ad089628e896326d102f604580af03e201b403595a5249a07cc1ed83df00ee0ddc11284d528d2151c948831f253653ac05e4225815e022c0f983db083a106c11286f5277508960f983db07be01dc053867d09b9029e0f983db0836107404580af248601b41ef8077009a07fca4280a712f902f626e81ff113a4a3c16f897d0a6213dc08540a78c5e0d9405340af83e60f6c05780bd083a106c645948d10d502f605781f307be01dc49480af03e60f6c1ef966f25d61074302831f0cfa56f2057c00f03e6022c1ef8077009a02f417a8399015e089205ec1f301160f7c03b804d017a02bc007839907be12fc64581630516)))) (q (q (ReplayFast.packedGroup 6 0xa2035c039005201ac03b8405079643e41ee89592cdd01ae1ee804300de015cb3740418052101c03b4029805201b444580bb2486023c0e84029801e01b4020808f0ae200a403b804d02c6108c64583df14ea100c2718263253608f2014c0410072022c020804d0ae2023c036803900ee003c0b181f520ee254c6478c770ae2015c0378029075e1f343cb813b2042408c9fe8ee729321714035408f808201b401c808f05ea029c92180f303920862053c08f05ea01dc020806d0072003c009857112a6102c05380e707be31bc115901d1dce04fc3c789af051628fa053c041014e023e03b804100da00e408d80cf2486102c047915112520f7c0e48126811f01dc205808f00da490c0e483df019e010401c80770402049e093901f090e4072093c03d19ae1f4410b876d1d6241d404994b302e2410c0f99062811f01b403b8041007207d4205924d06ee07c432e9243019e023c8108ea7203e15f401b83af0fa21db404994b302e23ec40f98ff8811f0ddc83b948526d2479444e808f0ab21594372867a823701b401c895303d63f94637811b1e7a0b348b28791024e58ba0f5c1eb03f2003c2c692ed008200e4100d005042e41a20fcc00f00da163497683df12a6010401c8c8f03f23b9c247901c83f3085c77c82cd058e41e48318367262107ae020803903ea01dc01c804112a6323c20581ea83eb468c117900483d707ac09dc13b063d07ae7738495203d04ee83b822f05be32aa020c06d007204ec921804121723f0c10c8233039243f2020c041027601b444580bb2486074629b8076808304ec03680cf0072435475c803700ee3f0c205858b21f607441ea83af0fa21db40f5804100ee07d444580bb2d2e157c1a4831e83d7217475c41d1807201dc20590fb21aa121c87c413b807204ec22790b88083010478b413b807204ec1ef820a827700e4007813b191606fc133413b9f860f84b3781d1241d01b6182806c814f00e4079406d814e0f7c09d80a700da013401c8077001e0c8c763915122c64574b4187c90432108c91381c911be0994a1d921d213223641f8413b814e003c01c858d06464bb410c40a780da00e41918928811f59bc11791db05be0adc89d406d860a00e419190b8807300e40368077014e04ec0474163a87614da053c03900ee023c053934b080e1d7c1ed83ca814f023c01c8077014e490c4458407017614da053c03907b600e4053808f07ba01b44ad88d5125d029e053808f007201b403b813b860a490c2bd81f30535029e047803907ba01b403b800f080e0f6c4c4898d2179023e01c806d07ba010c028c06f00ae09a201cc08f07be00e402880a7111602ec92180770a6e222c05d806d28ca1c5c2bd81f52486569492680770ba6102c29f83590c0648f4452813a814f029c0288039009a01b41cc800f02c650ec186897082c70c2c11c822b0eea036475540a78072029c0fa806d00a20134a1d857100ee14dc20581ea814f01b401c8399014e490c028825f0277521455740a7801e01b401c8051011e12fc03b81eb0816481c0b1405180da00e4053808f03ea0f54028943b0ae201dc29b80130ae2254c20580e706fa19f4093c6f10f25039e1bb811b03da12949524051a87607d421290b31d6e430485a80370afa0ebc3e487d300a2411c9759369290a47942ac8563088206f40e59265114a1d3c62b890e814f01b401c80a701ce15ec09383b90845049e0478039014e039c44580bb00da519438b807719e649341cc840b2d2e14fc26b867d08c6323c1be40e780da09d2053c03900da01dc8598eb7218200dc2be83af0fa21db405380cf248615ec0f982f2814f01b485990c10afa3adc01b83af0f9a1e5c03b800f0ae2254c6478f0d014e430c318924721161774035c2d305c500e6036812703f2013401c943b175647945574039860a01b413b812700d601b40fc800f04c249340678077007214e462080bb08164e249a0867d0e2e228c29f80e704023d147498f3b0afe18e4474403980ee01b40fc804d024e5694926808f081600e426b8c8f003e03fc5a8853e8073033c10080390afe08bc8ac8ecb22e23d1409d83ae84033fb47508fe30f1a232a0fcc305024e033c04784bf00da01dc007806521660a344b483af0fa21db417981f907aa144a0fcc089040242cc06781f9081642fc03580e708f642ea179c5ab1d6d07e678690b321823adc20590bf02de2502093c08f00da0f540938425001e0bcca1d8953060a42cc75b90c1216a00dc2be83af0f921f443e9876d101e0144004904725d64da478685470aca07e44bf90b083f34a744874127860a003c093806d03f209de12e82630846229ca75929b16bd07e66338305012a1814645960483d72abc02b92eb00de00a448e822f0afe456476591711e8a0ebc06c813b82de2c42053c40b2166029c786412780da0c14859895300ee322c2a38f0d0816029e24a90be811f049c053804d011e01b403b800f027607d4a1d857112a60fdc5d88c6f0a6e046c077931125ea1694aa084f68277049c053804d011e49ec036813b2b4a490ca3281c90e32247a09dc00f011e49ec09380a700da285418681f9197e06fc46f8675108d049e48d80a780da023c05381f5024e0f5ca1d857100ee14dc00780ef03ea0f5c4a98571002649ec1bb92f50c4a11040e281bd03960e4430b88c1253a) (ReplayFast.packedGroup 6 0xad4712453f83de147ca114537823e015a299d10308fe435a289c2df297501ae158806b1f6d13fe0348a4c89ef54ec7e190fd046a38b2271d5d9002513767e39111046a38c2193c7b515620c9a222c445089627fa25dc449165512de3ba8a7708922a42205c587081512d604d8671142912be06286b6894f11144e7437d86fa44a20c5c18b030207521cfc4d7163e0e7c60b44a5868a0fa2237ce1f059237da1ebc4d707ae1492227c70525e90a6e255829a88631afc618440b80e60daa1f8c44916610f5e30184af078e22a400a4345a5ea169c1f140e981d20d4c1a28b2286774894af8833b06721984a9643d58b7618ea1e5cacf0a022b221cfc39f2be10ee60d092a915290e7e912923c872738341598dfa872357c46d6923c86fb204489e42cb92e627542248abe82af1c84393872b0861039e0ab80e7204a0b2c773428d92562cbc18b828c85e30bc42f3437b9f1a46ac7be84811eb90dc69988d790ae90d2606a923e810302043ae434191b6097219ac3350c950cf66f784991d050cde74880d71e2d0cd691b8d7085f34aecb0d89cc85e71b5474342f190660eba175c1e703ba26ba170c8490d410b3e72b82cd1bc90a6e3928468851b24ac532427784ee0b0c1568dfa84ef39041548e0c84eb447c7f182b722b509c61a08251067909a611582371c05099e00f862282d300640b441f98aaa24420b1c1f9224104ee8ff813b02c6434a0fad6a90041074648681d1121a08dc0fa40c9888203249b342619f8638b411890b880430b3c3fc80211f69097e9519621217108f638285748473164497642258b522a4a0b4c01702d21dfa10ec13525590866a8283e2841701a40ef8d0284030a3c92241f9a2ca0adc7f241f59c5e08c47e241f1a482483c25a84b70b5a405a0e8c9331c0906c6507820d2a0a083c09b96bc832f39443688e54831f0ab47db4185912a3f820b1c2c31f7504fe08082a2827747fc858406d86160c3403641278c3a10ea082c1470a0e23b2075cc491f5a0ad41669096808351b402040998272305c0ea809908dd03a658b834d1691039e1649612817b594480340af88ee1244774409b827e026c515844916cd026e222844b142d01be03784c3098a29ba037cb3909a2299a02cd0271dd6121481a405789fe1ae2026c78b1ffd00fe0c7818503a900a609390c0801f00a40548c8b009a003c014808d07ba065a007c029001e02a4009400f807e013400781be807f00a401f805901d601bc02b81872475015e014805901d6254c026800f01de0f7c1ee8977015e00a401f80eb00de015c4a9804d001e03bc53a809b07ae0f7c8e985cb0f0a1c64393846f0b1a1a6c336927b12e2260c38a893d12ea19bc81a40598052026c01f8059017a14cc1cf8616817b00a40548029007e02bc02c804d001e03bc04d83d707be0f7405e8103047902f66ec91d30e320c7c93280e68137026c2b840af809a0f7c11240858eea112c53c4059838a03a42b04055a1f202bc885404d809a02a4014404d809a0f6c09d927b005200fc03780571359014639388be809b00a4054804d063e00a401f8050809b00a40548059005200fc2b8806f00ae01540b1804d0ca61c641c9404d80520164026801312a600fc037805502c602b41f081d1001e4a4402b837b04b602141c7810505c206c49cf8297066e14c405e92930a2e07ae5ae84d6817b19f400985990c3a59bc05e896f12e5041602a8029007e041403741d1a522015c12a86030bea2284a6a81b1052e00542d8871b0e4658520d8c94b0545058e014803f0ae2254c037805700b201541ac81b1001e01340b183e0836306c4a10865282c700a401f806f00aa0d9402b805304a209c41ac8571002617344a9804d06f60e34021963f03a204bc0b141d1854656b43944163805200fc037805712c10156191805480b300a4054837b005200fc009857112a601bc2e680570276016417586530e321c9c1c983590e5104fe5178b89088e2daa082c0572522258202cc13b027e00a401f806f12a602b491d800f00b2096c042838f020a0b840b141c79e2e432c1638fc282c7096c02b837b2cda058c9cf8297066e14c40e8840d2b9219f40e341d180ae220caeb867f038f093410e80bf817e3b6a0b1d07d247a49da082c13b005200fc0379291015a48ec02b8b1f02090216014803f00de254c2b8837b0ac20e5c38c871b29aa19b419a82a30ad6021202cc05700b2004c3028255081e180c2fa88fb0e92228416382c929aa58bc791413f827600a401f806f00a6004c2b885cd12a60dec128838b06ca0d642b086bb0086003c1c6805700a609c402c83e1027e0a8c0e385650ad658fc313413f80ae016458f8569027e1034376413f93361d2209dc029007e01bc02b8a0c820b32fc26b87b28203040408241278c62430a08dc41908822ba202ac029007e01bc02b80550ae20bc42f8899081e722b43b58497115d039e04a830518ce045caff40cf894e1ed41ab883a817709744c78262814f3c4423d8f18811f4d4c91e4077859a3f12036c2f914bd01ae163803880870ddc1c5835910dd01066ca836c80730ad4852402980ee010443c8043008201dc047802907b6003c01c802900d6010cad28077080a0f2c1e883dd20ee21b41f88bf8808701ac014804307ba00e4037805720ed01ae036806a811f490c29b406d87b6)) (q (ReplayFast.packedGroup 6 0x18ec02546579f6e22f482243d787ae499a329c153266917de3a58ec8809713541e085f7009611020d7c6890d5e1164a2e8803100a203441381af264918ee1e0871b0e4e1354a53441b87ee106ca0583c3076219e231cc00f01e118be38d8904819b19bcacb954e80a7014c0664627a156389411a8fb68217071408542e585ca083a312ce9d1ba208d475e462386ca098a310c41508261bfa30bc4152cad0a862ac855d0541181e38594e6895b461426b4103895a040a26dc4db0db5180e2c0857922310f5e1eb8e188bf34c242fac413050517c662e968c84db09b44b343f380ea0fca2f3cb5d2489176e27384188baf1a748a59041056a3e3a2e9c8c7237517468ab82a51e8502962ac80a4872b14241ca45cd82ae12f21c9c393055e0b24720456f9cf6380c15b8e3c809b1e2c61f804c811f15bc04744c99c123a2a208c4c9082116e626485b903be2812085c1cb021612ba125c24b04b5172e0e482188b8b18f4b4845b989921044535459591de21a470082171c2d008e6ec802289770abc78544b59bc212d471b437b86f653ec22584ba8b271094226441183ce22aa203d32d116609ca1f3cce5146d0d1652c8a6484d311fc8a9426186ca047a00ac00f0029095e130823384d224c200ac2330b1a00542fe857a8467003c12b408b811643f47e182332171095e00a84c081bb09f4575408f92263a1200ac01506460d941918015000a17f42db808f023e1044b4483d924f60d641e784070b2a003c12b82530bc20c7c2c9929501ba0d1444d408f802a00b400a85b70cfa00142088323023e003c18f808f07ce38cc007927302c9023ea348407001e0f3404781648b6f0d9c19145b19cf63b4c06a9100800b17f400240158c0a00520afc01f02be093a00ac67d002916be0078e328b5b1cdc0cf40158bfa00522d5c4a313c9169e06a8e968a9b08bc11d8ddc828f09ac44f40f9828e03e2253c185152a449a17fc4a705fd1296a1c818484e31b141384465862a25121aec35d183d0fd64a386848797003caec4391840621821c2c7450e690dde39b86ce8383157423241a18e4e0fd20cfc4cb2a6104ce0128682820b133448440f9820a0f2a00ac00f002a180c07c8415038103e630181a101f2005493d819f0bea0c7c08f854d197e015c0998391248103e60d08605001e0c8c08f80f883430e141d98015001e180c1bb81a1064615ea1c2c015001e12921bbc41103810d164c189751a660d141c2827f138e331c4f441a186ee07b490181a90341129e18a95e2878b0f141dc42cb92e60b2c2258973094e0b2a2ccce071c1a124c7004551a54a067e08f818481f70f041f240158aa2104420a83cd002a51a419180fb0309005620384110026135c00a8185063e015c047c08f09ad03e618280f881f7536c08f80fb03de067a07cc25f10fe0be479c4015a9b61a3407c8663002a12f22b8c0f9097915463018005001e15ea205d0b31d6e422c71390c5081642e2237c46f20a90bae0f182ea857f0acc7db42098aca1a4409a4143828608243938652830b06142b882bf110e3b8215fc2bf057a3bca0c2c1850aa2225a0abc71902ad164e97680ef0c0d15fe00784c08af713049768020838307041f4433b848a0cea2b8c2c105760b0c7a8410182020a72099c0dd1bb22224099454d8a9a1b74ab18eea8ac710ec21e871b06ad153e23e8489231102be057902d08f23bca074c0e90896568a1e1c3c30c4210ea2a6cf4d0fd23fea271cde1096b0b346fc44b181b603646e78dcd059a376a141c6990506443c24b910888df3bd41668f90853320ec14c44679f0247a424291de888b03fc2e540399e1e00e47dd40158d260052002c00f00090ee6257844086f70dec503407780ee3c6a025c1bd24650016aec83b90bea004c002860500961634191875506b251a4288831f25ea168c36588b48773012c9488322873f2e342248b6c871f3f3482a821b1c6d0d5e0de854e8133130c4dd404b8096095c12a8005252a4bd42d3809907c5012eaec804a868b270413f89b08657234cafa856314a102661cf831e809700141a2860525ea2e0c2d280ef0b1a168c94a83d3064616cc25f837705ea0c7c26b8c17163e57c4231923d06b245b41c780990096357c1dc404b8026047c02584af088a285404d84b50d4e0cac429835710420b2c4b98545094d1116233926707ae56e423743d78442085c7014345868a00121e3d4b112d50dee2228a0480bb017406641eb9c660b7c0b2413d827a40fc6718e0c800b0c8c002929104a638cc1f483e509aa253a002c323000a0d9c271836504a60f941f4831f1c660b7c4a784ab023e19f41eb8656830301a468141659dca1b62002d5d9000a02b430284f7023e060204fd27711a237b2002c16507d20f940028605004a0c8c1bb8181283e07b404f84d70792012c2fc418187d20f9433e84d7078212ac50a809b096a06041ab918a830325cc2dd837a811f305c04781ea82cb0014302867d01cd0016191800504b2106c04483e5030205942a6418189ae0fa20b2c165023d0016302802506460ddc1f283e9023e371c0f68181077e1c6438b80050cfa135c25584b1078e0f040c58015019a199c9cf941d05be38ca2b3c28b0acd15be11d822f1c0d159e13e8aa48ac7131c2698a4a8ac31d04352455f851609f457d4281a3ee130c14045479bc2) (q (ReplayFast.packedGroup 6 0x196494e843300e211ec1d58487074a009400082bd0cb2329c1d3842902f205c42158071085214bc296858b19ae35243e48009179d048e03883ad26bd0096038819b00e2117c1e88421004a110c21683a7057a048c1d580710cb20eb425594bf083910b62148071006e139a012c2bd02460eac214807107a210842c18659006e163ca4e86cd0dc21ba43798705004a05e42ba816d0c86199c21685dd076d0f4615e812307561964a4483d088bf123c1d243d180e2066e24a84328247120c03840c18a2a05740f7819a80e301c4214845d0002048c060843302de0af42cb852f0a5614b429483b307a22afc4758ac9158e0fdc27a8bdc87a310cc15e859708ce527423f83aa81830004297852907a2030408c8abe8183101415e859708be4d441e080c10876267c00986590c39117e000852d0a522b1c0898a8087a314ac296851107a2012c562811314fd0f46297852b02322af2091c16b0002048c1d283d108660f6c22d845f10261f4c39886ce88bf0af429585290a1e1b3423f846087a30af420285190a460f34440851f0a5e14ac296852916b6267c5b7412380020af4091843308f20eac29188808247122c0004071885201c407bc45d07a20f3c22d8443046a10aa038c3a7057a14ac294845d08fa110ca5087d90fae1d8c40a87df00e20edc202843301ee05ac28786cd0cf903de024852b0a5a1ae40038123075610bc07b845e88fb0f641ee83a508b61cc43ec87d7102a1f7c03883b7080a10cc23e816b0d7211cc1d5447d857a14ac294850f08e61b34230c88107550ea63ef8d9e857b11f41d48429057a11841d5863308ba126460380008c6711f4214841305791186240841308b90af621982bd08420ea4368858108fa10a4249848908ba0e941ec844308120edc3f0863308c111f61d482bd08421d64219842b08fa0b34000447d88fa0eac249845d0eb612241d2475b87b2326c221823508b51d661d482bd084211f41d5842b0eb61d641db475b8a5e1d6a3acc2b70eb111f6240845d0eba0edc23e840508651d76240845d0a5e310c3ee87d508ee0e941ec8443079a52841d3475b8b022f4a273c75b2505040e27381028eaf08bc23042bd8eae0af23add25129411d6654b842e8eaf0ea420b841508ba124c219440f881e0eda399c28704fa2b9a398c52f0a5a5b120cec7310cf9013e03a804e82b7056c1ad819c8e5f1cbcaaf846a89e70f4c06483df0041118e2d985ae804f009c23184f28e6306fc3a5873088cf1d3428e87330a3a1d341d8854926ae567c19183db0af50ca623383292cc21a921abc35712d91d26166911a8e7722c439d86a5056a1a0a39dc2b70e751cd64179227243a427471082351f5d1cce1ec854888cf0ca423386a508fa3de2277c111057506a627781a8847b13bc11e410189de0402227c4ef089d0a6e277829a831713bc0c5473189de241a0c1c4ef030507e627781f8827f13bc09f416989de05a201fc4ef007d042627781088e5b13bc3bf45f389de17ca395c4ef0e5901e627780788e3b13bc38e470589de1c12327c4ef0c9d14d627785348a6313bc29841d589de0752081c4ef020518e624a86388e530b0c35247259db63c7c11a8de0810313bc040824e85670ac41594721848a096a19cc35f06711c3e18a95448e17555c6f846c586720c9a320c48d091e1a92064c6192876032215dc2bb001e379a0afc0250aea093c362815e85770aec770463989261a9215ec63900290aee1168f0e854f0aec15382bd1db90f9e01a85850c850e8618794f48673091419c81c50c810d160f6831880170e8403a800a85ff0bfc1a28a7a84ab0954b0883e68e0f0f2c42740f181e2197237ac68b0ac10016002826285e3172417846ed8cb2329a10ec5a9043912be257843c8dcb3afc06b90fe85670acc35240d581aa036c76841f183e2253a36ec3730d1650fa36dc4c70d3d1b3e1e683a68d5716c406b80db1d810de6480918a820f041c355827f13d20de44ee46ab93e60de451341078abe09f4145810686531aac194849708fe4782365caed04fa282a1e2c63705e1041e56a94d1103a213426987410f561a2c5de810682ab1cfc0aa41c18ad6070200dc01b07890ef62b983bc8d77141c35d46c38ea248da2dcc5b9082314e4208414780b6051a04ec00f0139046e0e2811a870b079c1c2404386ca010a0e0c57303810f1600683c484830c2c120406b868601aa1dec5650779139628c80ad09c9177e28e969284b315d41fe85de81e3098c07882588d77078c267801c8b43168435146b98092486212ac1d703b2076c4db40f1801e095407846b78a4e0e42359c263124e0972355c32908cd1a960078df51de608b4791469d85521a0a1dec68f1151074e0e281bd0335013e91487d3009e109c0e983bc8d37072c17788b289df003c277469987960052349c2b51d691a4605682d28d0b492403a94948aab395c15b8e3885cb1c8438c855505c9194e844821b208119069df88568a0704b40eb85030ca6044c32046838d06003c7204683a15e08b47ef459d8b061672178c58305e119ee3a98322817f238c3cc80be8cdb233c00a466780ea48c441b93a68cc354a4a8288cc8cbf534426995968cbb0054131410382060752321d493106e32022f7cc39145915662ae8559185508f63a5858f0dbe17bc3218891047918ee31882f08097) (ReplayFast.packedGroup 6 0x96c0c8825c8a5f0f3c767452d806200f46fc42bf857e4802210c4c50841050e0068142869300ac1a441c18d1e07021e3c747078d14ae0f0870e8037006400d43bd8aba0ef217dc46705f5096648a825883d707ac26040e98d9a03a20d7c501035d14a62be863a8a0713142814295852a49b2203c61b080d0c0e3de85aa85ff0bdc17f8302855b0ab41628edc8a4b12dca6e44538ea6114a287c0ad01e113f6326832289eb48ec25b86b6891f072c247836a89db0b141618ef089cf0ed464b8a7c83cb07940ef8a6c860f29041838ab68977195c15b838e84cf171ca56418f8e12099c0c78fcc896f1a640228049095f12bc13141f583ea3502257d4eb0845113e21185bd08390db62df87ea864f099c0b141d5abd6004c257402f889e00bc700802b1d49021e01080871baa19b472a81d504a2390c6fe832726ce003400c82c702420daa193c021010e37543368e5503aa09445dc8e431bfa094c2d488cf0026186c124824500121d2c19342538592395a0eace211c8a160c3149247106a1f3c66b8dfc810f021c2fe93ee810f233c046865d004202341298cc1010e1d4c76481f2810f094c02f80890bba021c9568935114a163c0bc40878c36091436b836c8107020c04381d4890f1c6cafb448586b6482c147871e887b0ad46f04127aa0a59a4220410b824e10f432c865b021511fe1658113010911f615d911d05820aac7e8447b8cb6080c340431b841e511c18d43eda86a047a0e3c00f09ed01ae0358fc3038e268478b83ed253646e2035cfc308c24404035804921aa124c87d94eb0592432a035cc9900d511e62ac92ec80d701ac7e189a100d6440487b847900d6155c2da44798902435222ec00f04ad01ae87b84611e2e120c23f90d521f6165c94d93b300d6432a1f6c5971f860ad49d990a6870b047c661836a85cf3f2c15b90ac854b19f422e4275870a1512029c0130c3e014a134c3ed0fad072e0e5800f1c9d072e48590bc8353018c9b34085810a12da0cec0192d5106262e882a504d105e62aa8dfc80bf06242d4805f04260b9c2f681cb037606740d484611fe2012413a912729d6124c0bc419d8b52017c10982e726ce17b439d819d0c3606fa0c4c5a900be084c17385ed001e0624230836b03860ad41168e3888c310b408f41898b52003c02f821305ce17b4384822d0aa905fe0bf818903a9117e1668e1e878f1d0c39e8b8c865f0b1c16486a484cf0b0c34e41f189a228520d0c1a123a50746a1d83c680c7018c09fc00f03a1018e93887530ea21c6430d88cf00c60f3c09f83b303e2005c13341f1801e004c8e98460827f49c403183cf0ea21c6430d88cf0026366402385ce80c7003c93887530ea21c64467802107c6483c03181f1048e0914135845f015a02ac0fb8921065e04fa22fc00f004207c4938875107c6483c3a988cf08be1186113830504bd117e12288b683e349c400780210b520f8c46787170cda004c0f88c050b82199412c95f082d305a4109444d8e26491a1b5c44d001e3792178c03d05e101ce039858b06d51136786822d1dbd0fb62e387f10fbe1e5c22683ed09fa17920adc1ed02b5117633b86a4819b1334066445b9246407215fc2c9057d114e3369236889f00dc018803d1b9d110e22182cf86660b3a221cdfd1b0a3772219c2951bba085c6ef442f8a9a1c2a17fc44705fd10b6a1a867c88570bd446b83048853473c8eb84851edd10860969546882f1ccc433440f81fa33d21e8c0490cb6001c2918a8c876f1a9434182ab0e750cde98e852481ab03543724335866e036c2d3433385821ca2174c4ed0bb50a8eaf886ac81bb0a1c06e4295845a088476b42738e42213a029c61d00a5093e00f8295049d080e1e586f10262014462941318cb6165c33f412587f2049a053ca41061228da04bca1506120dea028c361286a196c151836704a20a7c09880190666080c05385970812119c02883a50c3a025c0fb85f2814f196c151836704a2007c3798125053e48f4a6686eb08320cd41db83a505d209cc42780a6876f196c151825106ce1bcc20c8125003e0a7c09880190e4e35c499583b68777233c009860e812f099404b861e876f0c8c05293fa847b1b7c373823d089d000600086dc875700042d041af800206ba1bbc00106ed034600080d08753000441343a7800220a21d2c6eb0dc614c201cc03900d612ec76d42bd87222482137c26f03f1082636c82df0ad9066e3968212814f14cc053910282f345cc7f582b7224905c630d82092cd20082091c5bb020903de007802080e30b7c47f40258d361c0410e40098b1e1c742ba4001804a0e9c07b8071074a10ac004800109060eac255846d056a10ba004c071074a002415e86ed179a0eac23d843280e301c4247845d00e20024209848b086501c60008a23001100960bc8071004a002422e83a50842048c1db840d02e105e603880250012105c22e83a502e3121c21941238a5e14b42c18d9f08a648a41dd87c92a2d01c6012845d00e20f7c22194a10fa61f2466b842a80e3009422e845b00621cc43eb87d30fbe1f24004852f0a560ebc2a9858307da103c2104025801201c41ee8443004a5282038c00908b61cc4012c41508121f5c21083a9076d002615e8009085e196c21593d50eae110a004c009057a4a6c0bc82af085500260918421086601c415e847b0756))))) (q (q (q (ReplayFast.packedGroup 6 0x16a410782df06f9040603185ca81974df40d1845c807f032c128803f001e17f431481011cf2388c178808a820301ac116803e8197032c01fd37d0bfa022c1d68101007e0de45ca841d039a52c4198832302c5040604585fd2046003c1288fb10b9218a42ce8e028197003c065937d06f2040473d40cba6fa1174007803f056e0f5c95682df020238f201fc03f01530eb4045403f8bfa17dc9be861b0bfa511cb45887504ba108c259824704c60e941e9806311c202a4065803f066d02a6054838c874b17f4054825d048e511ca1d838d8d2202ea1bcc37900d6068c11943798bfa098c1ee94e2868b1a64211433d8b2e11ea19cc6b10f010ac672384271c910a9e23e82a706d60b1c1588fce85a7175416941f383460082063c1a30b5d030e9c783390186031c0f9941e81a304441a580d0815f1a2c1d34059815e016218ec379057509e60078279063a08b4984431d867a39bc6f484911cd5081618e8205042e086c0078e2a840b0c7410b821b040a0d1219ec64106790d160079327071d0c76007831d040a21a4007831d04423f34007831d040a126414a4327a62a0daa13cc3a504f2402218ec3271c010c6e33792a08477133c18e4239a86a2ada0ffc6d1011d074611d9458823b047490c857109ad06a62d481a90b85071e21a835f03a1022e216845b038e0f741a283d701161a340e381a30b221a640ff85a904720c6c16f86352d5a0e34191434585ca116a080c22d00d5001e07e82df000e18441a28100811701ac04583dd0465116e216806b001e13dc12b81a308b608b42358dea88b701ac27b825707b2116c77381a309224092235c2cd1cf507ce25b8390839b07cc0e6442d80d64014007822d1ccd100e4a487e7250d0f46a87898485db121c17643c58a92152c38c95ca874b1904771849120210db69ad8872863b141c33b95610d750c3e3038780860f091436442e5944603c2156c56d24b6063a053c0a7061e0c1a04cc099138509c653984c314f508f626284d1143906ee3a086a325e6150a0d1c009034606ac216858f2766047c48c41a3835600242c793d50cfa068c32c87f52c0232fc18e84b903764a2a0dfc031078906ae19183670cf9062625b853482e32854165808502220c3c1b5411b83120daa064c83f013b18340d54025816e18349159360801306fc34c85bf07be027400993d50ad6196c0128171110a0022012c23d07a6046c06493d50cb60f640128419084609441c187ec82374f542b5865b07a60f6401283df047a106421182ad07ee074430c811b04e10ab612882ad0fd908f694d807c804b0274009858f07a619f411e802526ae1d3428e8419084601fc1b692630b4603bc53a85a5074a0b921b6c09d002608f41ef88750c9e0db4325865b064605c2012c09d002608f401285a510ea498a012c09d002608f41ef81bf0e96193c1b68ec90cb2196c012831f11fa135a1abc27d13990bbe427806a85cb06dc3a68357080500962b2802102e221d4012409d8cfa4e241e9858f0cfe4f3c26b85730cb2198c2e681bb01390ab6010926104a20b920d5c73f0c7d04ce72586991caa06ac1e783d31c8a04cc0e58dd5006e5a0c3e8876d1c4e097c31b8c45105a388421288a708ea39320d5c1ab1c8a0f640e582ad1ca20bbc1b5868d08e63932177c1ab1c8a0ab472883d90916072a156c1ab1c8a391c34c8e551c9610142098e491baa01d42138c430fc61db4156929b1c850ab62098dd512fe0dac112c3d11c720abc6fe41ab8d32395472583ad02663754b4187cd0f2e389c33e8637196504ce05680870b1e15ea054c5d504b9025e302809726ce0064956950506460724a1a82250e9606ac38a88cd08d648ec2b68443045a02f204bd367001a4ab4a82832303fe16a409985e3055a185c054874b109e025a156c60526ce005c359825d0bb21b5c11c4225a5da04ce09985b7094d04ce099855d094e0ab454a84f300be16442c694eb18ea4b8c21182ef04a20892156c4f306d604cc2c882ad247a39fa279c4a706ce0c12253c133286a157425385590a6d04ce1e5858d2c6a1574a82936706c2003495682630b5204cc1ae81ab109e0c8c04b41338d820d8409944dd8856017a243c05f05dd0fd627c8c92802b0f2c00a862287733b6c11a8f1e866b1c7433f408f811e1372152c6cd0549093e03584b5066a035c35582cd1d39083608f8de0824f083402d8126812f1c6c05086050e3224840098097087650ec1dc83f901fa093c12d82030ad9025e38c874b0e9a02843a7943500d60b2c1bd8921012e0d448588203000e15b21dbc1ed015a4aa21cbcde11c4a0ad46fc424b8cee1ac41a6939c837313cc33d923680fb19b412d8c2104c60e0c467801306460c7c3a98397104606e4af3824b00f90b9633e8249919e004c2fd874b0b7e1be412d82e50c36092400442e5876e17ec467801304c618f43a582e500e20fd429843b78bf6098c37c85c10b7e1d2c1db86d727660fd62438322876f233c00983f50c3600221c1d6b106450c9e6ee84991c1907061d981c12511028e65f81ca813b04dcad2809d0145058e0b1832729950ab639d83b705860ab214bc44b070606cc354424b852e092c1b643a9909a0ea211dd665047608bc705432196160c840e54445803e1112263c4c7271a4bcc36d4207840e2782299c3650a1d040635e81008323) (ReplayFast.packedGroup 6 0x60e2ec87370ce205f413f85a30d62054420085a682fb169435881510a861cdc10e41698bb21cdc145827d0ace076416b8adc82ab036401f41478cee0a6208ec13d03fe074200cc29d053e00646734109821210d4144854e82130a1c1458b368207115413e8a48813f064408f407ba6fa005e03d83d907be00842df809f0206084c00b85fd041e511c10f88b3033a017c26a83d30b82006c43a8407097a04241b8841f0832060c4534109841e22cc0fb819b05d24de40b4410387b20f7c01084d507a617f42e085bf003649142f38c172afa19942e686150c961d4c1fe825906e210640a381f70205027e03d83df004213541e985fd0b8216fc00d809f248a305cabe86150c961d4c182409f807e17f4107944705fd020e0d880f680f7003c03180798362008200dd37d0036114c191401b8b8201e430c801b001e06a401040798bfa06e49be40438b8216fc03c83230ea601f4b5686152afa0eec91b968b10ea0e2ca23831f00120f641e9809f163e04e41de866303f2020c0e2807b0085027e26b812f0be501e600483d90646511c3a985c107be016cb4585f700e2027a02dc11d06460f7c010815500b621d403c405b87b205541ef802107a616fc47b84d502fa016c084842282ab0f7c01085bf02aa1d4491d8ec9042105560aa83df00420f4c2df923b02fb0f64227821282ab0f7c01085bf008a055438c871b247608441098d99057905561ef80211d9248ec9b3411d87b20554211815528d20f4c056804510ea04720aaca2329d603c203cc0450b52061c0be84dd033601e439682bc821313740c54083883a042404185d509d209ba076c30d0b760554388891681730e04295958509e6154c095852b070216742898373099e17bc22e85fd2d6215cc361855d01724e44a34837d0a2203b415445ef90aa1a2c33a921a8a57167442a84f30a26133c1bc84cd0e8258321c0c553099e13cc19b83430a561efc26881e10e860e022cec4cf06861f142ce83370a56154a2cec77d0f5a13cc28984cf0aa604aca9f859d0ec20df22cec35b05221672289c2fd099d0f2e8f9851283870f2c0e142ef87960bba23fc3cb08fd11161e585ee82e30f2c0b8435787960d5a02ec3cb00b90bfe1e582fe8027004c22241c180260702103c3cb040d042e009810a824b004c09240538796014a0f8c3cb03e1068600981a08bef004c3fb4273879609ca20bc3cb082d17ce1e5872e804f004c0134255879609522f1c3cb0d95041e1e5810685330f2c14c441b8026106a2dcc3cb0b7110461e5841086f70f2c1bd4161802605820a3c3cb028d0c0e1e58302810b0f2c04241578026055a067c3cb019d0a061e5828085d70f2c175437180260dc217bc3cb05ed0be61e582f881330f2c04c409b8796026a165c3cb059517761e589748bb7004c4ab45d9879625c22eac01310f517461e5887e89470f2c25145cf8796319a04ac3cb0129173600986788b8b0f2ca9345c38796531a2dec01323a516d61e589f48b57004c2f141f7879607da2d3c3cb138116961e589de8b470f2c4fd45a1879627e22cec3cb13f916361e589b48b170f2c4f3457d8796271a2bac3cb13b915ce1e589ee8ae30f2c4f04565879627a22aec3cb142d15661e589b88aab0f2c4ff455387962712113c3cb044d153e1e58a1a8a9b0f2c513454b8796281a2a4c3cb13c9150e1e589b08a6f0f2c4f64535879626fa298c3cb137514a61e589b289ef0f2c4e144f3879627da267c3cb146113161e589f089730f2c4e644b38796275a253c3cb1395122e1e589ae890f0f2c4e444818796276223ec3cb13a911ae1e58a2c88bb0f2c517445b879627aa22ac3cb136d10d61e58a00874f0f2c50243a5879628221c6c3cb13a10e0e1e589ce86fb0f2c4ed4379879628aa1a4c3cb143d0cde1e58a0a85530f2c5124249879626f211ec3cb1405004e1e58012843b19bc2004219a4463f020fac2ad0275028e26b80a2813308f404c41c39382044c4eb41358ca63a3204bcdff03ea025c72c81c31c86068c73281350926397a09ac0f103ea025c72c81c31c86068c73282cd057601140c984812432397204bc1350bc2098c0fa84131cbe086473281a31c86025c16082ba84330b3415d83d90d1a153a0fac163045e38a20e1c22b1c5104d634c8e62807b00f429440979bfe012415494dd1c7501b6036937c80a304d4028809700db0d9c1248bb080a3003c09a805100da068c00484130432008204bc1352782025c19180f6826f0e3c25a82cd052904d6ad8805080db00240d1806280a31d2c2fe8ec90bfa1d2c46780130b8a1bf492b833700a250d49be85bf0b82002443a864b0fea087409a83bb107a1964004811f197e12e409b806d001e07d40e1433783464df2178c31120e109a62028e48848f445c88c86d1222108de2028fc6839b091c9de8413039a3fec11b81631ff218c47fe82690a7611543f7883108123fdc2e394991f7509a60078dff1ff2036c7dd4237879e08dc7fe84131ff2003c6ff8ea3080a3fdc44683491f7508de0e68ffb001e37fc244900303463f8411b8fba839b003c6ff81cd1d463fe420a8413081240047fe83cd07b2058c31885791fee3fd4446825784d230320e6c1cd048f1a6480041cd811a4ef20b1c00f1ffe398411690ce81972c6424084991ed900fe00780cb007e4df412b83d70706)) (q (ReplayFast.packedGroup 6 0x38e40cd836b056a37f20cdc19b29d6025a0cdc0371c8a0894043c087006e391402494dd020d062e5eb83cf0561021e043836b006e391434c8e551cae16046ea8033080a3924713825f0c6e2492043c0370826391201bc0370d32395201bc0371ca2124c72b803d8026130201bc037075a021c01e8dfd1cae0b2404b925b020d021e1d68087004100de1d6836b006e39141b5818b092a39420c5cdfd2a3600f6009840d1c92171c7298e451bfa00f47254037821a375472280370b0612642418495091e395c7268e510cb20ebc3e487d32452062c25084ab1c8e448c0438e12831711a4a5f84d907e63922043c5e11c4e016c131825d04d609142608dfd0026017c72b82cd06d605fc04380ef152a041a0c3c7370d12108408182852d42200431582e0830707cc2ca85eb091a0e3a0bcc2e313023c6a0b9c667278905a63a084c682bf0e7c267415589fe15920a8c34f0671052608b823a826700fc1774013834604ca008c0110025050e28a81b481ef156c07b412b801e3a32093c69909d504961a186c4803f007c0af412191262392083c27702f1040e39b81ae81ef15ac09240dda5024252057c373015d03461998c13058a3b8a05ac4b70241020e0e68ff280f3061425284b702860e4202dc0b526fa020c13f80790e0e4a4413e84450a9a02d400788930b5e176402d82f5063e0b7c06884b32b260d2c2ee8cd10b45034602d80b50b5e0c7c16f8079001e224c041827d04fe1c1ca1a8c650bba0d342d140b580b6034403c87072522176405a85b305ea020c13f827d0a9a041425940d180b601e403e40b580f2143a02dc08304fa0344383808304f60e9405a805b08aa037400b88f681bb10ac0e584d30caa105a02dc08304f603441ab83a50e0e02d422a85c500b6072c26580170945016e38385fd00b6044c1b540d1810609fc05a85b300f24a445dc8c6f01ee15342ec82eb0b4e0c5c06640b580f2037405a85d917720e9205ac0b5010601e413f80d125222ee4637854d096605dc2d340b581ba01e407b8707016a0cda07bcbb90f26177206ec37f01a34df4383408380f2020c06e8537020e2ee42b8831301a22ee42b885fd04c601442b98353067e3f840e4821720b1037606e85af010601e403e80f681bb020c03c80d10392040c06e8107024e025c1868dfd0266094a093c0db007d041e03c808300fa0342081c07d177103469be8082816b17f40288262810701e438392910106157c2b2408380f21c1c94885d901060a2c5278069016a041c56a84470c022bbc0938462816b01e400780830516293c03480970bb2134c18b87410e0e02d42ee94350ace1a64088834b02920fd456e40b580f2003c041828b149e01a404b85d909a60c5c0f3870702ee19c41a6856715ba31bc6e383b70e3e13e416f869f08c6565a041c5d908b6150c2dd831703c6020ca1a80cd0bb9020e2ec845b0a860c5c2dd81050af901e60b480790c9a50d41af808304f609f42f185a1074a2e0426280b50646198205ac08304f605a403c864d04fa0e94a1a85e306be168435883750946040c0c1861300361552041c079286a05a43268343272e105c041828701ba178c18686b4810705a403c864d06be4e5c20b94350ae215cc2d284390a6d01e60b48343016a0a1c13e807900da01441b08a9f01ba2b6c0a8951f035101e605a827d050e05a403c8a9f15522a9c1ac86710e6e0c345198a9d00d2077c0cf8aa12aba092c5514079816a09f4143834300f22bac581835914a22b7c18580d102a204ac0968ad715ea24ec25f82410eee49a41b14079816a076413e816906860c34041835900f2294c5708111071203440a88ad9025a2bdc49d84bf04821ddc934815502e501e61ac827d0686061c25f807924f60caa03cc00f06b224ec18f8078830f1cdc186818710a6218c187418783b209f43bd824102fb0b5c5234083868602d414385e30646020c181868902fa214c3bd86950315020e13e8287030e2b4c338830d141e491404184bf051e1e8c42986a7045e0b420c3c30d0d16061c041885329ce245c25f81b108c5020e3bd818b097e020a0c5c27d050e090452441878d161cdc186827d050e0c0c0be88490f4a0b741118871149105f6186869529cd02d60c3818b0a6e0c340cd85730ce21cdc0be83590ae256dc3df87a9109a0c8c0ce85750d1602d448b84bf0446118c16e81b10605067629b830d0ae619c42b881db0e6e56dc3df83230f42150c08893e713460804181417d8ae60d0c0be419b82d201b41b0819b064614dc2b886610a9207f42a1419b8a6e0c3403685710e8656dc3dd87af06c2169402885fd068615d4148819c831709ec0c8818b06b20d8419b418b82d209ec0c8819b061a061c2fe8343031602e403680510b421314103829105b21e9c3d8819da6da2fd20c5c16904f606440c5819c83530bec20b419d88aa01b42a9418b830e0444185816904f606440cd85fd0686192443a818b0bc60674021927b06aa0de20cec36b09ea0bb20c5c06d0315066e1d2806d099d064608f85d10549062e1918384830f05a41a1857d090209ec1ab806d06b2122c1be84a70ce21ac40c3939d08f9061e2be827b06ae01b41be8481094e1ac424583750bfa1b0c1c18613030655741c641838e6e1a2426583a9074105a61a1870706ca0d9c1ac85dd02d2060c2be827f0965) (q (ReplayFast.packedGroup 6 0x15ea0e3c01706f503a600b80e882bf005c0af4085802e0212067c017019d071600b82808137005c04d41bf802e0b2a0dcc017158506d600b85ce8363005c1714095802e02520d7c01714e906a600b85c2833f005ca78419d802e4bb20cdc0170b4d065e00b8a4e8317005c2a7417b802e152a0b7c017096505b600b8ab482b3005c5844157802e2d2a09ec017168904de00b8a828203005c52e40ff802e28fa07bc017167d03be00b846a81bb005c22e40d5802e116a065c017151502d600b8a6c813f005c59b4093802e2a62048c0171699022600b8b7e810f005c5c640758b2e1a641318e9d08f61a4a039c087011201cc7e4803d049901ce043841300e638dc6fc8e31007a125c6f04073810e01ac34c801b00e6104c2048603079a04f404880751f7e438c01e84971e2502467e090ef007a125c78a40758c62171c60688170bc901ce0438413081201ac34c801b0c06091c3188075079a01cc33b92af21ea095c88a408987b6021a00fc1d501ee50ec1e1801e810f104c511828281070b34036407d8d3218c400d407b89223b6a03ace370da238c2039d0e90da2438a036c019001e04f200cc56d0db200641ef838f00a3005c23c4019a61201b41ee8fcd0d32014403580191d82104c1ec828280333f3405f86d91c6e04dc1048019064a0cc406e406d8db215b403685f500c71a64031406d87b604f2031c5af2c4e017e16f8018809f17240df4045802e262a021c42d095a032a01fc0170b9e19d43528119005f005c0178ab5050e12ca017c28b051212e2003c0070d320f6425740078d32001c1ec8bcd0831001e0228251005e0f6434c8009081a001c01f80432082403c2499038808708b409582c9012d00fe004840d0dfe0f6401f8043045a025c16482f28087005c31b83d9001217a422e883501b61f3c04b8cd70592010a01fc0170c6e1bfc2e9804f106a1f3c01f8e010106036c22e404f8bd2013c2bb87c12005013e7fe86d32075001e01783d9001210b400390250926407a003c4b7001208cc11683d70bda15bc2d48006808b1a6404f4043845a39ba01fc82b0b3100be0178699003601ac1e983d9001200fc128803d1bf23f347de8fbf1f5600c494185c90f9252b491486d11f8e103410c403f805e1a641ec8009007a006c6fc8fcd1f7a02d4018839d0b8e3f0420684931f8d00be34c801b00d60f64015802f1bf23ef474e80d725061f443b694e9012500f60078699144600aa01bc2bf02f60abc341402b806e00ac15b82c9098216bc0908627081e097201bc01707b200ac16482c30cd200dc0c7813b08160cc40778a94806f0f6421194eb297a0afc6eb81588057006c2c2802b08c238dc01b90df00d620ac3e8876d29d232da01bce3707b208d488c402b9d820024312401b8036003c71a401b803601940e8401b80360f4c873802b21ba00c4004911b0b0e0ebc3e4806b007e3f2c118821b20a600dc02f8ebf00e60b24027909321a243cc044811f02fe071c1694037807e0114a6e82e6803700ac01f801b1446108a00dd10d0056437401f80370036107201bcbcd007d00ae1e790e700d600dc20984051d7e0354879802b009e01d43b38090806f00fc1ec910d0092444c01b964f2432010a01bc01700d600fc1ec910d00c600dc01e8489223500de2c880ff079e0f6402481d507ee0fe429780372915018e886804388e6441201fc03f00c6445c7e580431e41018e007966480a33c8401f804383461d2201fcfcb1e420b04861401b891a11d488d86fb2209005e9be801700da19f400b800f2d62016c0ab80510bfa006c18f804300fa49ec08f8359127632fc69985d11e35006e00b96af0c2a5ac402d815700a217f460c85270ad9005e1918017060a01ec2fe805100364f0c00788db00b6008408080090815005e03183d9079e005cb668405060a00fc00d8051006a072c04c806901ae3b0c762842704e1018e1ec8063007e006c04381cb197e06c41ee802082af00fc00d939709fa4df4326808700f5020e04190110da6403a09fc33309da4102083c79d0f29040608083e881cb0e4c04b40b381660392028c0ad020e17f49be805100865ac402d81a3023e17e2083c32300a102d67e58fbb0da63f32051c67505661a0a043c5c511ce111c146407b802e028a028c07b00a219f4043804529ba063a043c0510cfa15b403dc05b26fa018c03d93c300b501ee03d84d680f301e4893403d807a00240d1813e807b07c40424011802202d201bc1570b7900d6007801280670b341b540139c9613046fe80371c8a004c2c88035010e0b3c024810701fa0cc454a941d0ad600cc04494b104da176a019c013007a375401b8e450d3200cc72b81971caa16040c58e48807b00d41288086806b00cc72880371c8a1a6472a8e211bfa161401a8dd5007a0dac2048e490982004c72b868d032e136c726403d807a043422140358d3239546fe85851c4200cc728803502da0dac0b783e7089a065c3188e570026394a0b6c0371c8a00cc728816d07b2004c0e584891cad05b66fe80371c8a1a6472a8e210b92394c0e7882f0e6a0cb491382650d1a54141218e4d1c8e0c941d1859b174619441498a951c71021e01e8e57012e0b246fe4033806e391434c8e55010e104c0098dd51ca615e4318819b06d600cc0ce809702da1a14134419d806e3914043859708f6) (ReplayFast.packedGroup 6 0x133429c84d70cea19f4062841110be20943e287c7016a112c8eb405d8aa611542e28c850a61001e33a80170cfa1a9408f8539099a03b400384d70a621394124948b2a45001e00b80ed0aa6031433a867d0d4a047c2668741000e14a42da8b810d161bd4a79858d1092069c3d2848505b5001e08f81ed077e04e4003853d127e20742c687fd0d7a127422b8c17273e0f0402e400782721a5c29c80852cee585c007868d000e12b2076c0c5099a14e433a81e710be20743fe884d093a026c22b80ed020203cc042958d002e03b404986750cfa1a9429c84d701e253ac3c340f38cea031400b867d0d4a047c8ec8193001e16c2078c0ed03ce031400b867d0cea03c409b40ed8cea133406281e710be2074426809b089603cc49f80ed014b295413a80a481db0314079844b0cea13340f3885f103a1ff424e8457103e20fc42680170cfa14e434c91d709ae305c1e991dd01d903ce2258675099a03140f3885f103a1ff424e8457109a026c40c87e5002e19f4352811f14c247640ca80cf150e03c60b482f50aa1033e34b8139182e585c27340c58cea005c33e86a5023e133428385530126029c2998a70814f0c240f440178166133400b84f909f650d424580ff147a1afcae48a37014e07a200bc675099a02cc00b87410a7a207c3b7881d0ffa127c0629435075a1b3429c86990916047c07f8f6f1ee23dd400480f1019e3e2c7b281731471031635294e523b1005e062801707da1a92062d43505d5005e29c8085099a1d043fd83ad019e0fb400b8f80816713343a085390cea05ac08c81dd0a121c3408f86a50ff6206c33e83ad24d202cc04280c51f02033e26b800f001203ea062c0f103ba1a6428b841d011a05d40a982490896032a059c67d023205ac08f82a50d323dc47ba800f01e237ac1338f64814b4e7c522409b85fa1bd2047c6890986539a044c10f0ed1019e03380b280ff1164400880b042901f6318862d06ed019608f8055806201f402a86750d4a0a2c2e8405580fa332c152828b099d00c63fa84d50a42047c233851d0d32108c02a87f526ae1d3412880650012029400783e505aa0794182803080cb1bdc21880f280ab177c3a684670a3a0d143fa852126ae047c9b281bd00aa17fc20c81b70dfa18bc03f87c308820a6c19183050235015605285ab2c0d00f633a80ee80730e940ab84d900562d1c2258039169e00f455b850b00aa09940328b1b0f6e08fc07a84032859019602a8039169e00f455b8307023213d4152405582ae2bac1d2802b168e00f490b8ab6807b057401c8b4f074a055c0158b470a32141c01e840307d613c422b814914dd00f628c8b2f24a61c8c056841a807308e40158b47074a055c22587450072053c0b395df02320e5201cc15700562d1c1d284df24b20fac5978509080500ae0da8157074a327c597844900d5007e032803480370eb404583d900360f6c062401b807a10541ec841307b60ec400d80390e9e045c310401b803602b4023803d0762102420a825b079a007c0df83d9038e00ac310846106a20f6c067402b803602b420483cd07b60f6420980548037104ca34846707b200f4204841507b60f3426a8563011e006c015808911ca1b5418290be811f105401e80ad011e119c209946908c2026a067c5f1012e0aec06d81c28137073c067802f09de0252047c41307b201cc056946908ce00f420a81cf019e00bc0e681470a1a464a01ec3d9015a1024209811d07b6026c21f84c10b6e00f4047409b8136016c039411d87b61054209809b00e6119ca34811d0399026e1ed800903561302044c0890135045e317833481130744044410b87be001a07cc425031903760e5802914220f641ef8009000e18e485940c5805615fa044c15f013602240498553089229f204dc09107e20cda044c1e1062a3164232834901120e1c5ac4087822e024a01cca230d3202b401c867d00fb06c435282a50cea021a02ac08f01f22f7401ec1bf0a1a026a01cce77045a4ff2018c02b2166004c01890c10a7201ac00d8029250608a43e583e5208e1fbc2c9953880571a6400d806b0056015401e8df91f7a3f2429692830c621f3411487971f2249cc01c8669057e0594a7585771f8d00e69398fbd1f9a118476d8039253612547e3403d80fa00f402a85af046a49cc2a3407d807a3c7c16381630ad2093403ac2030cf901561f2802b8d32006c03583cd00561184098805500ea01f406b8461018a08d42b440c5811a118434c801b1f7e11447e084052ace19f4a1a816e80fb18c42b440758056118403e80751d2101f6015813100aa11841dc806b00560ecc2cb83cd08c21024085867d286a119c0ed405588c20e5a015c69900e601546fc8e370056138a02ac69900e601ac1e68055007a3a747e48fcd01ae01f433b83ed01b9015603980551d3a3b041668e9080ab006c03580d700a63b6c7e48fcd1f7e01f42288fc1092e08da029c2350499005e078805307da005a029d35107820fec06283e107c610ec32c858f00a5005e02a80f1087e1bcc32d805b054e068c00b405581e210fc02d93d5002f1bbc28e8523197e015400b40f18de610340784055a3aa015200bc01702f1042600b810883cb005c38341c3802e070a0edc01708fd05c600b817083ab005c0f241d1802e0f1a0e7c01704e5051e00b8146839b005c14c41c9802e)))) (q (q (ReplayFast.packedGroup 6 0x60008c9f00961094042800b074a021400084250096327c0058a6f004e021400084250096327c00580691682021400084250096327c00586af0a0211642818ab703de147c0078e7d015a522c0e9872a804f021400084250096327c59c800b8e7216ec337806f004e0a2c015895114ce2ccc0ef8069062e06643578501029a214c4258115021e1dec3b887b91072052cb5081b3035a04a406f800b09c100ae33785bb0e721a2466a86a114d22124280807e804f01bc21a823d0136001a012c32300690006000800f09aa12fc0428025004e2c9c59c820b14cd009e0138b2f00562d0453784490d5e14040348e750a06147c55b402785161ce42dd8cd50d1219bc53286a1089200ca012c00109aa021439c8555086a0e9400385c50c1a1a24337812d02061fcc11e804109710006018964f0002009401781b4804b00040128b270aaa2cbc66a8a64804b01ac000964f010a1ce422484b9004a00ac11e86af02a609542cf40258a1a10d439c85bb0d12130c33786a110a61ee499b823d0a224422000d64f010a1ce4000802b16820e9455b86af03b201f2000c0850e720004012954b0e2e144434c808b1bb204e41e4808d07fe0ff401381c10156108a012c23d004a2ca2046c6990a22552c20c871707660582045d64f010a1ce40458025098a023425c402585160092046c0850e72571400380950049022e0468ab28003593c04280011566022c046cb052b8a2992045c001010a593c559850502a6490422b93251016216c26c895502a20c6c58a83430675000604286af09b2593c39c80310c1a022c02d828b0002202c3dc885b015e131492095f1024a0c6a045c60d010a593c39c80250002202c42d803105f20c6a000d64f0972021435785bb0e7258cc22b9241098a0bdc1b9868b000211dc1d540258b761a64b278449016e022c04e8025075a210c1f5841d0ee2023412a80e2810b00c45a7803114e202140258092813719bc0c3404582f602440ab81d50cde0112049c091066e082c5984087897205b40c08ab2808b05ec02280b50122027c03485ac805f051c39f8255051600bc08480950b8a56aa042ca71066e335459d40418a2a00c434c80ad0f36108c96480c10e2e1a34020407d82a6167a02ec1190549010e0ec81d7000d00ce0648850803b04fc7f7803322ed005e05e832f0639001e00b80070322154a003c031000e13da00bc4f7002e001e0038534802f4e4404a80310aa611541a9801d0cee005c12485010b8a07ea00bc031002e154a00ec0310aa61ac42c686af049200741ad8142802f13dc00b801d0b1a2e042948d79015a030454a8644802f00742c686b1002e11541b7819b0e7214c427b866f0d12010c1248c9f0ab2171430683a9011d010e280836d10b100761af80c30a7e06a400b84550a6a141c96c84cd09ed005e1a98454800f19d42668007002e007402e845708da021403e8087026e151440e884d0085021e33a8017003a017422b800708da021403e81e70d120d1c6e1844b286a024a03ec07d0a61021615594350cfa1a0a03ec689099a15844298807095250d40d38dc30aa5017600e84cd0e8201f404281e700ba15142a0851b09f6032a042c0170a6201f400e853909ae001c08684cd0e8219d404d938d10a6201c3438249286a19f428c832880fb007429c801709ae001c34c84cd0cea207440c884d01460214298868908e20bd4a1a85c50cfa154c04391ef1b5e01f2051c01d0a72005c26b8007099a19d409b8471013750d433e8876810b007429c801709ae001c08684cd089650d4042408789ae04341b480858cfa10a200ec017016619d424582eb01fe28ec225830d28a1005e05984cd0cea007400b848b01fe151440e8819109a1f9404d8a350d2e04e460b83b5192e585c51c4017a86a005a00ec017286a005c00380b3099a19d424580ff0a8a029c40e8cc3109a026c51a801d247a491417a80438b761a9a00ec69919260d7428b82a2802f001c05984cd002e007402e88250f8a028c91e8043148603fc3e38cc3273e09d45194043802e028caf8923d000e0434021851902b5010e0218675099a001c33e8017003a017440e80a32be21ff422b80850936141c0788086810b14e4042810d0c7214648ec40438782029402140a38cea133400e805d103a213433e8007021a1a0c05182ab0189010e33a84cd003a017440e884d0136010c00b867d000e0434af885e701460bd4062c6b50d4e16ec043401d802e19f4003810d016613342a9848b003a206c41288390f8a1f1c22a80c5019e14e4042893f0b1a0d6c07340cf8166029424540c5833657c412480a3063500762a985070166122c0cd801708ae19f4003810d099a1d0429c801d0a7a069404280a52be20924051932526b60c6a052c519086d005e33e8007021a02cc26687410a7219d400b804305fa1bd4429882100ba154c2458507170253cc29e858d0b7202140ad8141078210344cf405d899a079c2a280d30125010e26685290202298422580a7127e029452b4017982e490400783c1079a0f4c0428042800f133433a8017018a001c208885f103a206441287fd109a1f943e2849d0136115c02e80cf0aa61f1c22a40cf819e1f1c52b80b50d2e04e460b83b5192e585c53240cf8126033c530405d800e005c266805d01da024c078c0a714e103b600b800700ba) (ReplayFast.packedGroup 6 0x1c1308322800f006c0d1800700ae068c00180510019001e00d802b07a60c8c1b3836506b2068c0018699004a00ec003800b04a200ba005c4230016049cb338010804b0d9401f8024805f006c00181a30d3200f401d8031005e014421981db07ad00bea7e85d7145234a402780ea8057006c0d1800304f1006e0158533023e15fc015853300350046008805d0171006e017801b001e0c7c2d7842f05be332c0d885bb0099006e01583670cfa003c00d403f802a01b2017c02f004a332c2dd81b0807b00b4012849900d900060008311012900de0da84d10129005633a8cca801700dc06d80d90029001e00580068077099402d4005800a0c9a01bc00529a500ce002806080634cac003402f800a3f22016c0051f7900a60028fc4804b001476d4023800a3f1a010c0051f71005e0028fcc802b00146e74013800a3fc2006c005040a492a002c699000a00340094005801a001400784c1004200940c7400d800a003c00a800d08c2005c11680e4802f00342308015000a00da00ac005001e0034230801500b608b410b822f007613242f68a2304ba09ac0bf811e802b0034511800d08c200140078703046a005c01185ed04ba06bc191801507160d64040826b0311008e002800f0975003601481a3004608b4117800c804700a40d18005001e008c3138235087900a6002800f0db208b46974023800a1b640d18568802f00142c4400d800a003ca904005800a000c00784c1001a001400180230052005c039402980b64e7c02f85ae804700140018062802f04c4002400d800a003409880050006155c00b400d800a0cf400280030afe00142ab800d005a00fa006c0050006003c02984b4800b003c011800d000a11840d18121058e10bc3924005801a008c002800f065e02fc1168096800b03f45ef8004802f003c1978120801b003401186991842096c122802700f10036011800f0052016c0068017034602fc01a8182802f00a401185af001b1dcc16f82a12766005c07e94dd001a0f2a014c02300b6009c09d40238a4a008a013c00f00421304012c58f0339008e03a8023004a0b7c02f83590631004e0078012804b009414a822d0105009600784b5042e117c2194023801e110c116856c802708b41158012802302e424084871702129a003c0230022009c0188359004a00bc0038029015a05042928c64800f0044948800702a9009600886990e9e33445d8835d0d8201c40634007804a00f42858041000e29442258671006500c60088027007a010c0178031286a0d9c0aa80291192047c15d834b02462b7a021c01100b61b3402180292722055433e82b90cee01b401a910e808700f439c804302fa0106021801100d2044429b886502ee162c0978154807b03540348196805f15cc0348a52805315f40348a32804f0c2c1868a508047009c007805b0045009e2998010804b079c0f1800680472324106401180020044012869900b624b409982b906460372008c0010022016c2b2800f00462932008c011004b035402d8001001e065c011c32305e100461918001125a003c01186990266016c014802503ea002400840258062097c00385370afa21042b940238d3200040568025125a0c8c00183d08033072c01a836a8023000c2e580208007000c2c883dd0391000e0548591079e0f640d180031446011c34c83dd08261024050801100460684128805680230ca42368107004e1b6406d809880070064024801907ba0f3c1ec81a30b220674001802f03460f641e794dd00220264323402f80061a642f58011044e00c493d964f0176071200cc3dd079e0f640d18591033a000c34c8019008253f401780230c6e03bc0c5803d09863a0a020c699008204d4116903309223bc2020c637008200f43528683056a08847d440418d3209741318783045a016200cc1a307b20f7400c84b508de010403b4003808a000c02580d71d3a086c757404b809253743814003808a036c06c852500050116258824e8083086c03d4035806a00e65118015023d00d6191810b0afd00be0958df3059a382a012c51f0845002e005800f004a00ae0078323098100960189291073251a433e94eb003707ac18f400b8d32002c1ec83d328760d02005c0310cfa288c005929106460612005c0310cfa002c00d84d50eaa1e6c08f805507dd002e01880ad0cfa019433e832305590006000802b004a00bc01a800b0b760c5c33a865e801700bc012803503c60004a849537103e1dbc40e8779036a00e44ae895f074a019c5a0806918e213ec07081b301620a5c0058144806b009401780012a1229bc00388b9012a22ec2a285bb103e2d8c74f883f0c12182c335866f0ce645341ea40338b762f9c38881ba804b055c0bd81b9004a02d2017c001005e05ec09e8157006605b4266870d103a1de412080b4806700bc0ab8001027a05ec0f384cd286a0244aa7881d109a141c0e3830d07360c0404780e902b2027c36383c10646179a017c02f08960e942dd8033020a12e4a1a833708220332019c02f08960c341d2402f800200ae1d388e714d600960348024804f1e74a7e400b822a0222000c00102f602d403481d5001600c40cf809101ee1abc0ab80450cde134426a83212c9e49040b6845702261ffa005c511000205ec05a8069001e07540ab8c9f00620244268804509aa593c740850d010d)) (q (ReplayFast.packedGroup 2 0x600480010012001c002810d006e0062004c01b000e002c004858f253611ec0148021004601ac29d8b0b078a239a005c0050036000c01a800a800b003400d8007000a00240198094800b006c001800d000e110c49b80db0b8a0012006c007060a0082003c00f000d002e014802d091a005a003c00705ca) (q (ReplayFast.packedGroup 1 0x1c00d80010ada0e6463780030d32110c00e80d1126e05c406d863701f10016003800118de0dac00a80128003001c0008305003d000600082e50009) (ReplayFast.packedGroup 0 0xf0002001c0134001800600e40004003800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33211 : (runProg 6 (evenMask 217) (s33211,get4 s33211 0) p33211).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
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
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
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
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h42 h76 h82 h86 h88 h90 h100 h102 h104 h106 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33211 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R Z7246 u82 82),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4853,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1917,Z6095,Z1917,Z1917⟩,⟨(R u86 Z2797 86),(R Z6754 u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3976 u76 76),Z7391,(R u65 Z232 65)⟩,⟨Z1190,(R Z5043 u76 76),Z1190,Z1190⟩,⟨(R u42 Z2144 42),(R Z6218 u82 82),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6874,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z446 65),Z4340,(R (R Z7551 u88 88) u104 104),(R u65 Z446 65)⟩,⟨Z1401,Z5507,Z1401,Z1401⟩,⟨(R u42 Z2354 42),Z6500,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3229,Z7067,Z3229,Z3229⟩⟩,⟨⟨Z704,Z4680,(R Z7713 u104 104),Z704⟩,⟨Z1627,Z5863,Z1627,Z1627⟩,⟨(R u49 Z2546 49),(R Z6644 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3452,Z7163,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,(R (R Z7275 u82 82) u104 104),(R u65 Z30 65)⟩,⟨(R u20 Z976 20),Z4894,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u102 Z1975 102),Z6131,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2849 127),Z6781,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4032,Z7485,(R u102 (R u86 Z283 86) 102)⟩,⟨(R Z1285 u90 90),Z5096,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2189,Z6276,Z2189,Z2189⟩,⟨Z3092,(R Z6905 u82 82),Z3092,Z3092⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4438,(R Z7571 u104 104),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5700 u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2390,Z6552,Z2390,Z2390⟩,⟨(R u127 Z3253 127),(R Z7093 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z722,(R Z4716 u124 124),Z7747,Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5974 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),Z6672,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3566,(R Z7183 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R Z7292 u82 82),(R u65 Z63 65)⟩,⟨(R Z1046 u22 22),(R (R Z4919 u76 76) u124 124),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2028 u104 104),Z6160,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2885,Z6817,Z2885,Z2885⟩⟩,⟨⟨(R u79 Z335 79),(R Z4098 u76 76),(R Z7509 u88 88),(R u79 Z335 79)⟩,⟨(R u26 Z1302 26),Z5169,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u42 Z2243 42),(R Z6363 u88 88),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u127 Z3154 127),(R Z6958 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z585,Z4496,Z7624,Z585⟩,⟨Z1499,(R Z5745 u124 124),Z1499,Z1499⟩,⟨Z2477,Z6584,Z2477,Z2477⟩,⟨(R u63 Z3270 63),Z7113,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4748 u76 76),Z7786,(R u79 Z746 79)⟩,⟨(R u100 Z1796 100),Z6015,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2685 100),Z6703,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3617,(R (R Z7207 u82 82) u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3876,Z7342,(R u65 Z129 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4990 u76 76),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2121,(R Z6190 u82 82),Z2121,Z2121⟩,⟨(R u113 Z2955 113),Z6836,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z376,Z4160,(R Z7534 u88 88),Z376⟩,⟨Z1371,Z5453,Z1371,Z1371⟩,⟨Z2319,Z6404,Z2319,Z2319⟩,⟨Z3209,(R Z7042 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z657 79),(R Z4548 u124 124),(R Z7670 u104 104),(R u79 Z657 79)⟩,⟨(R u86 Z1535 86),Z5831,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2529 113),Z6615,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3321,Z7139,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z764 15),Z4802,Z7836,(R u15 Z764 15)⟩,⟨(R (R u100 Z1865 100) u104 104),Z6050,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2753,(R Z6734 u88 88),Z2753,Z2753⟩,⟨Z3668,(R Z7227 u82 82),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3724,(R Z7252 u82 82),(R u1 Z8 1)⟩,⟨Z960,(R Z4857 u124 124),Z960,Z960⟩,⟨(R u102 Z1957 102),(R Z6103 u82 82),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2808 63),(R Z6761 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3992,Z7397,(R u65 Z239 65)⟩,⟨(R u20 Z1200 20),(R Z5047 u76 76),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u42 Z2148 42),(R Z6223 u82 82),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u63 Z3024 63),Z6881,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4352,(R Z7557 u88 88),(R u65 Z452 65)⟩,⟨(R u26 Z1407 26),Z5605,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u42 Z2361 42),Z6516,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3235 63),Z7081,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z709,Z4690,Z7718,Z709⟩,⟨Z1631,Z5870,Z1631,Z1631⟩,⟨(R u49 Z2550 49),(R Z6652 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3458,Z7169,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3774,(R Z7279 u82 82),Z35⟩,⟨(R u20 Z980 20),(R Z4899 u124 124),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1980,Z6139,Z1980,Z1980⟩,⟨Z2859,(R Z6795 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4040,(R Z7496 u88 88),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u26 Z1290 26),Z5101,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2212,Z6292,Z2212,Z2212⟩,⟨Z3096,(R Z6912 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z517 15),Z4456,(R Z7581 u104 104),(R u15 Z517 15)⟩,⟨Z1468,Z5727,Z1468,Z1468⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6560,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3258 127),Z7097,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4726,Z7755,(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5988,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2624 113),Z6680,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3575,(R Z7187 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R Z7309 u88 88),(R u65 Z70 65)⟩,⟨(R u86 Z1053 86),(R Z4955 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2040,Z6167,Z2040,Z2040⟩,⟨(R (R Z2908 u88 88) u104 104),Z6821,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4110 u76 76),(R Z7514 u88 88),(R u79 Z344 79)⟩,⟨(R u26 Z1306 26),Z5183,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2249,(R Z6371 u88 88),Z2249,Z2249⟩,⟨(R u127 Z3166 127),Z6977,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z589,(R Z4508 u124 124),Z7631,Z589⟩,⟨Z1504,Z5749,Z1504,Z1504⟩,⟨(R Z2501 u104 104),Z6592,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3274 63),Z7118,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4755,Z7807,(R u79 Z750 79)⟩,⟨(R u100 Z1800 100),Z6020,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2707 49),Z6711,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3632,(R (R Z7212 u82 82) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3881,(R Z7355 u104 104),(R u20 Z158 20)⟩,⟨Z1154,(R Z5007 u76 76),Z1154,Z1154⟩,⟨(R Z2130 u106 106),(R Z6196 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2965,Z6842,Z2965,Z2965⟩⟩,⟨⟨Z380,Z4172,(R Z7538 u88 88),Z380⟩,⟨Z1382,Z5461,Z1382,Z1382⟩,⟨Z2330,Z6411,Z2330,Z2330⟩,⟨Z3215,(R Z7047 u82 82),Z3215,Z3215⟩⟩,⟨⟨Z669,Z4630,Z7677,Z669⟩,⟨Z1542,(R Z5835 u124 124),Z1542,Z1542⟩,⟨(R u113 Z2533 113),Z6623,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3375,Z7147,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z768 15),Z4809,Z7845,(R u15 Z768 15)⟩,⟨(R (R u100 Z1870 100) u104 104),Z6071,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6738,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3686,(R Z7233 u82 82),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,(R Z7256 u82 82),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),Z4879,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1967 102),Z6110,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2823 63),Z6766,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4004,(R Z7408 u88 88),(R (R Z270 u22 22) u38 38)⟩,⟨(R u26 Z1236 26),(R Z5051 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u42 Z2152 42),(R Z6230 u82 82),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u127 Z3057 127),(R Z6887 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u26 Z471 26),Z4360,(R Z7561 u88 88),(R u26 Z471 26)⟩,⟨(R u20 Z1411 20),Z5643,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u102 Z2376 102),Z6536,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3241 63),(R Z7085 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z714,Z4698,Z7726,Z714⟩,⟨(R Z1653 u88 88),Z5955,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2570 113),Z6660,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3464,(R (R Z7174 u82 82) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3811,(R Z7284 u82 82),(R u1 Z39 1)⟩,⟨(R u20 Z984 20),(R Z4903 u124 124),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2001,Z6146,Z2001,Z2001⟩,⟨Z2871,(R Z6802 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z302 15),(R Z4052 u76 76),(R Z7501 u88 88),(R u15 Z302 15)⟩,⟨(R u26 Z1294 26),Z5137,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2224,(R Z6323 u104 104),Z2224,Z2224⟩,⟨(R u63 Z3128 63),(R Z6925 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4466,(R Z7590 u104 104),(R u79 Z550 79)⟩,⟨Z1478,Z5731,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6567,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3262 127),Z7102,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4736 u76 76),Z7762,(R u15 Z734 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5999,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2645,Z6687,Z2645,Z2645⟩,⟨Z3591,(R (R Z7195 u82 82) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3862,(R Z7317 u88 88),(R u1 Z104 1)⟩,⟨(R u86 Z1110 86),(R (R Z4964 u76 76) u124 124),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6176 u82 82),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2912,Z6825,Z2912,Z2912⟩⟩,⟨⟨Z356,(R Z4120 u76 76),(R Z7520 u88 88),Z356⟩,⟨(R u26 Z1310 26),Z5191,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u42 Z2258 42),(R Z6379 u88 88),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3194,(R Z7020 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z621 15),Z4529,(R Z7645 u104 104),(R u15 Z621 15)⟩,⟨(R u26 Z1512 26),Z5823,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R Z2505 u104 104),Z6599,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3298 127),Z7127,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4762,(R Z7822 u104 104),(R u79 Z754 79)⟩,⟨(R u100 Z1848 100),Z6028,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2727 113),(R Z6717 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3641,(R Z7216 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z194,Z3886,Z7361,Z194⟩,⟨(R Z1176 u88 88),(R Z5011 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2135,(R Z6204 u82 82),Z2135,Z2135⟩,⟨(R u26 Z2978 26),(R Z6863 u104 104),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4184 u124 124),(R Z7543 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨Z1392,Z5495,Z1392,Z1392⟩,⟨Z2343,Z6436,Z2343,Z2343⟩,⟨Z3221,(R Z7051 u82 82),Z3221,Z3221⟩⟩,⟨⟨Z691,Z4638,Z7682,Z691⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5854,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2537 113),Z6628,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3397,(R Z7154 u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z792 79),Z4827,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1894 u38 38),Z6079,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u86 Z2783 86),Z6745,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3691,(R Z7237 u82 82),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R Z7267 u82 82),(R u65 Z25 65)⟩,⟨(R u20 Z972 20),Z4890,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6120,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z2840 127),(R Z6772 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z275,Z4020,(R Z7427 u104 104),Z275⟩,⟨Z1277,(R Z5055 u76 76),Z1277,Z1277⟩,⟨(R u42 Z2156 42),Z6242,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3085,Z6898,Z3085,Z3085⟩⟩,⟨⟨(R u42 (R u26 Z478 26) 42),Z4368,(R Z7565 u88 88),(R u42 (R u26 Z478 26) 42)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5660,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u102 Z2383 102),(R Z6544 u104 104),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3249 127),(R Z7089 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z718,Z4708,Z7739,Z718⟩,⟨(R Z1657 u88 88),(R Z5962 u82 82),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2593 u82 82),Z6668,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3524,(R Z7178 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R Z7288 u82 82),(R u1 Z43 1)⟩,⟨(R u20 Z988 20),(R Z4913 u76 76),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z2022,Z6154,Z2022,Z2022⟩,⟨Z2878,Z6806,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z320 15),(R Z4077 u76 76),(R (R Z7505 u88 88) u104 104),(R u15 Z320 15)⟩,⟨(R u26 Z1298 26),Z5147,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2238,(R Z6352 u88 88),Z2238,Z2238⟩,⟨(R u63 Z3140 63),(R (R Z6952 u88 88) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4484,(R Z7614 u104 104),(R u79 Z557 79)⟩,⟨Z1494,(R Z5741 u124 124),Z1494,Z1494⟩,⟨Z2454,(R Z6576 u104 104),Z2454,Z2454⟩,⟨(R u63 Z3266 63),Z7107,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4743 u76 76),Z7767,(R u79 Z742 79)⟩,⟨(R Z1786 u36 36),Z6007,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2658,Z6695,Z2658,Z2658⟩,⟨Z3613,(R (R Z7203 u82 82) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,Z7332,(R u65 Z118 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4983 u76 76),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u42 Z2084 42),(R Z6182 u82 82),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u113 Z2946 113),Z6829,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z369,Z4140,(R Z7526 u88 88),Z369⟩,⟨Z1363,Z5442,Z1363,Z1363⟩,⟨Z2295,(R Z6391 u88 88),Z2295,Z2295⟩,⟨Z3199,(R Z7038 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z646 79),Z4542,Z7649,(R u79 Z646 79)⟩,⟨(R u86 Z1528 86),Z5827,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2525 113),Z6607,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3317,Z7132,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z760 15),(R Z4766 u124 124),(R Z7829 u104 104),(R u15 Z760 15)⟩,⟨(R u100 Z1858 100),(R Z6035 u82 82),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2739 113),Z6726,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3647,(R Z7222 u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3954,(R Z7382 u104 104),(R u65 Z221 65)⟩,⟨Z1181,(R Z5033 u76 76),Z1181,Z1181⟩,⟨(R u42 Z2140 42),(R Z6211 u82 82),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z6867 u104 104),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4320,(R (R Z7547 u88 88) u104 104),(R u65 Z434 65)⟩,⟨(R u26 (R u20 Z1396 20) 26),Z5499,(R u26 (R u20 Z1396 20) 26),(R u26 (R u20 Z1396 20) 26)⟩,⟨Z2348,Z6452,Z2348,Z2348⟩,⟨Z3225,(R Z7061 u104 104),Z3225,Z3225⟩⟩,⟨⟨Z695,Z4648,Z7691,Z695⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5858 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2542 49),(R Z6636 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3434,Z7158,Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4838,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1900 102),Z6087,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2793 102),(R (R Z6750 u82 82) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3707,(R (R Z7241 u82 82) u104 104),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3718,(R Z7247 u82 82),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4854,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,Z6099,Z1923,Z1923⟩,⟨(R u102 (R u86 Z2798 86) 102),(R (R Z6757 u82 82) u104 104),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3978,Z7392,(R u65 Z233 65)⟩,⟨Z1191,(R Z5044 u76 76),Z1191,Z1191⟩,⟨(R u42 Z2145 42),(R Z6219 u82 82),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),Z6877,(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4346,(R Z7553 u88 88),(R u65 Z447 65)⟩,⟨Z1404,(R Z5508 u124 124),Z1404,Z1404⟩,⟨(R u42 Z2355 42),Z6503,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3232 63),Z7069,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z706,Z4682,(R Z7715 u104 104),Z706⟩,⟨Z1628,(R Z5864 u124 124),Z1628,Z1628⟩,⟨(R u49 Z2547 49),(R Z6647 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3454,Z7164,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R (R Z7276 u82 82) u104 104),(R u65 Z31 65)⟩,⟨(R u20 Z977 20),Z4895,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6132,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z2850 127),(R Z6786 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 Z286 102),Z4034,(R Z7489 u88 88),(R u102 Z286 102)⟩,⟨(R Z1286 u90 90),Z5098,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2191,Z6280,Z2191,Z2191⟩,⟨Z3093,(R Z6906 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4440,Z7573,(R (R Z510 u90 90) u106 106)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),Z5704,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u102 Z2394 102),Z6555,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3254 127),(R Z7094 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z723,Z4718,(R Z7751 u104 104),Z723⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5976 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),Z6675,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3569,(R Z7184 u82 82),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3831,(R Z7300 u104 104),(R u65 Z65 65)⟩,⟨(R Z1048 u22 22),(R Z4920 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2029,Z6162,Z2029,Z2029⟩,⟨Z2886,Z6818,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z340 79),(R Z4100 u76 76),(R Z7510 u88 88),(R u79 Z340 79)⟩,⟨(R u26 Z1303 26),(R Z5170 u124 124),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u42 Z2245 42),(R Z6364 u88 88),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u127 Z3162 127),Z6973,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z586,Z4500,Z7626,Z586⟩,⟨Z1500,Z5746,Z1500,Z1500⟩,⟨Z2478,Z6587,Z2478,Z2478⟩,⟨(R u63 Z3271 63),Z7114,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4749 u76 76) u124 124),(R Z7797 u104 104),(R u79 Z747 79)⟩,⟨(R u100 Z1797 100),Z6016,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2695 u84 84) u124 124),Z6704,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3618,(R (R (R Z7208 u82 82) u88 88) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R Z7346 u104 104),(R u65 Z130 65)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R Z5000 u76 76) u124 124),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2122,(R Z6192 u82 82),Z2122,Z2122⟩,⟨(R u113 Z2956 113),Z6837,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z377,Z4166,(R Z7535 u88 88),Z377⟩,⟨Z1375,Z5456,Z1375,Z1375⟩,⟨Z2326,Z6406,Z2326,Z2326⟩,⟨Z3210,(R Z7043 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z658 79),Z4552,(R Z7671 u104 104),(R u79 Z658 79)⟩,⟨Z1536,Z5832,Z1536,Z1536⟩,⟨(R u113 Z2530 113),Z6616,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,Z7144,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z765 15),Z4805,Z7839,(R u15 Z765 15)⟩,⟨(R (R u100 Z1866 100) u104 104),Z6052,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2764,Z6735,Z2764,Z2764⟩,⟨Z3670,(R Z7228 u82 82),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R Z7253 u82 82),(R u1 Z18 1)⟩,⟨Z961,Z4858,Z961,Z961⟩,⟨(R u102 Z1958 102),(R Z6104 u82 82),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2811 63),(R Z6762 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z244,Z3998,(R Z7399 u88 88),Z244⟩,⟨(R u20 Z1201 20),(R Z5048 u76 76),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u42 Z2149 42),(R Z6224 u82 82),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u63 Z3025 63),Z6882,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z455,Z4354,(R Z7558 u88 88),Z455⟩,⟨(R u26 (R u20 Z1408 20) 26),(R Z5606 u124 124),(R u26 (R u20 Z1408 20) 26),(R u26 (R u20 Z1408 20) 26)⟩,⟨Z2364,Z6524,Z2364,Z2364⟩,⟨(R u63 Z3237 63),(R Z7082 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z710,Z4692,Z7722,Z710⟩,⟨Z1644,(R Z5871 u124 124),Z1644,Z1644⟩,⟨(R u49 Z2551 49),Z6655,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3460,Z7170,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3794,(R Z7280 u82 82),(R u1 Z36 1)⟩,⟨(R u20 Z981 20),Z4900,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1983,Z6140,Z1983,Z1983⟩,⟨Z2860,(R Z6796 u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4044 u124 124),(R Z7498 u88 88),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u26 Z1291 26),(R Z5125 u124 124),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2217,(R Z6295 u88 88),Z2217,Z2217⟩,⟨Z3097,(R Z6914 u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z518 15),Z4458,Z7583,(R u15 Z518 15)⟩,⟨Z1469,Z5728,Z1469,Z1469⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6563,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),Z7098,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4728,Z7756,(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5991,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),Z6683,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3578,(R (R Z7188 u82 82) u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3859,(R Z7310 u88 88),(R Z87 u82 82)⟩,⟨(R u86 Z1058 86),(R Z4960 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2050,Z6168,Z2050,Z2050⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6822 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4112 u76 76),(R (R Z7515 u88 88) u104 104),(R u79 Z346 79)⟩,⟨(R u26 Z1307 26),Z5186,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2252,(R Z6372 u88 88),Z2252,Z2252⟩,⟨Z3175,Z6979,Z3175,Z3175⟩⟩,⟨⟨Z590,Z4510,Z7632,Z590⟩,⟨(R u26 Z1506 26),(R Z5750 u124 124),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2502 u104 104),Z6595,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3292 127),(R Z7121 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4756,Z7811,(R u79 Z751 79)⟩,⟨Z1817,Z6023,Z1817,Z1817⟩,⟨(R u49 Z2712 49),Z6712,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3633,(R (R Z7213 u82 82) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3882,Z7356,(R u100 Z174 100)⟩,⟨Z1167,(R Z5008 u76 76),Z1167,Z1167⟩,⟨(R Z2131 u106 106),(R Z6199 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u42 Z2968 42),Z6843,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨Z390,Z4174,(R (R Z7539 u88 88) u104 104),Z390⟩,⟨Z1388,(R Z5462 u124 124),Z1388,Z1388⟩,⟨Z2331,(R Z6423 u104 104),Z2331,Z2331⟩,⟨Z3216,(R Z7048 u82 82),Z3216,Z3216⟩⟩,⟨⟨Z671,Z4632,Z7679,Z671⟩,⟨(R u86 Z1546 86),Z5836,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2534 113),Z6624,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3378,Z7151,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z786 79),Z4810,Z7846,(R u79 Z786 79)⟩,⟨Z1871,Z6072,Z1871,Z1871⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6741 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3688,(R Z7234 u82 82),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3742,(R Z7260 u82 82),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),Z4880,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1968 102),(R Z6115 u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2826 63),Z6767,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4006,(R Z7409 u88 88),(R (R Z271 u22 22) u38 38)⟩,⟨(R u26 Z1242 26),(R (R Z5052 u76 76) u124 124),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u42 Z2153 42),(R Z6231 u82 82),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3061 127),Z6889,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4362 u124 124),(R Z7562 u88 88),(R u42 Z472 42)⟩,⟨(R u20 Z1412 20),(R Z5648 u124 124),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2377,Z6539,Z2377,Z2377⟩,⟨(R u63 Z3242 63),(R Z7086 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z715,Z4700,Z7729,Z715⟩,⟨(R Z1654 u88 88),Z5956,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2572 113),Z6663,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3465,(R Z7175 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3813,(R Z7285 u82 82),(R u1 Z40 1)⟩,⟨(R u20 Z985 20),(R Z4906 u76 76),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2002,Z6148,Z2002,Z2002⟩,⟨Z2872,(R Z6803 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u15 Z305 15),(R Z4062 u76 76),(R Z7502 u88 88),(R u15 Z305 15)⟩,⟨(R u26 Z1295 26),Z5140,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2230,Z6334,Z2230,Z2230⟩,⟨(R u63 Z3136 63),Z6929,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4468,Z7592,(R u79 Z551 79)⟩,⟨Z1479,Z5738,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6568,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3263 127),Z7104,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4738 u76 76),Z7763,(R u15 Z735 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6000,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨Z2647,Z6688,Z2647,Z2647⟩,⟨Z3593,(R Z7197 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3863,(R Z7318 u88 88),(R u65 Z115 65)⟩,⟨(R u86 Z1111 86),(R Z4965 u76 76),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R Z2055 u36 36),(R (R Z6178 u82 82) u88 88),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u49 Z2932 49),Z6826,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z359,Z4130,(R Z7521 u88 88),Z359⟩,⟨(R u26 Z1311 26),Z5432,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2261,(R Z6383 u88 88),Z2261,Z2261⟩,⟨Z3195,(R Z7021 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z622 15),Z4532,Z7646,(R u15 Z622 15)⟩,⟨(R u26 Z1513 26),Z5824,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2510 49),Z6600,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3299 127),Z7128,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4763,(R Z7824 u104 104),(R u79 Z755 79)⟩,⟨(R u100 Z1852 100),Z6030,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2732 113),Z6718,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3642,(R Z7217 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3930,Z7374,(R u1 Z200 1)⟩,⟨(R Z1177 u88 88),(R Z5030 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u42 Z2137 42),(R (R Z6207 u82 82) u104 104),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u42 Z2979 42),(R Z6864 u104 104),(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4186,(R Z7544 u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨Z1393,Z5496,Z1393,Z1393⟩,⟨Z2344,Z6440,Z2344,Z2344⟩,⟨Z3222,(R Z7052 u82 82),Z3222,Z3222⟩⟩,⟨⟨Z692,Z4640,Z7684,Z692⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5855 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2538 113),(R Z6631 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3399,(R Z7155 u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z793 79),Z4835,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1896 u38 38),Z6080,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u86 Z2788 86),Z6746,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3694,(R Z7238 u82 82),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,(R Z7269 u82 82),(R u65 Z26 65)⟩,⟨(R u20 Z973 20),Z4891,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6124,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z2841 127),Z6774,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u86 Z276 86),Z4026,Z7429,(R u86 Z276 86)⟩,⟨Z1280,(R (R Z5056 u76 76) u124 124),Z1280,Z1280⟩,⟨(R u42 Z2157 42),Z6246,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨Z3086,(R Z6901 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4422,(R Z7566 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z5661 u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2384,Z6547,Z2384,Z2384⟩,⟨(R u127 Z3250 127),(R Z7090 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z719,Z4710,Z7740,Z719⟩,⟨Z1659,(R Z5963 u82 82),Z1659,Z1659⟩,⟨(R u49 Z2597 49),Z6669,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3525,(R Z7180 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,(R Z7289 u82 82),(R u1 Z44 1)⟩,⟨(R u20 Z989 20),(R Z4915 u76 76),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z2024 u104 104),Z6155,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2882,Z6807,Z2882,Z2882⟩⟩,⟨⟨(R u79 Z328 79),(R Z4079 u76 76),(R Z7506 u88 88),(R u79 Z328 79)⟩,⟨(R u26 Z1299 26),Z5166,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2240,(R Z6354 u88 88),Z2240,Z2240⟩,⟨(R u127 Z3151 127),(R Z6954 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z579,Z4490,(R Z7615 u104 104),Z579⟩,⟨Z1495,Z5742,Z1495,Z1495⟩,⟨Z2465,Z6579,Z2465,Z2465⟩,⟨(R u63 Z3267 63),Z7108,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4745 u76 76),Z7768,(R u79 Z743 79)⟩,⟨(R Z1787 u36 36),Z6008,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u20 Z2665 20),Z6696,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3614,(R (R Z7204 u82 82) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,(R Z7336 u104 104),(R u65 Z126 65)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z4987 u76 76),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R u42 Z2089 42),(R Z6184 u82 82),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u113 Z2947 113),(R Z6832 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z372,Z4142,(R Z7527 u88 88),Z372⟩,⟨Z1364,Z5443,Z1364,Z1364⟩,⟨Z2300,(R Z6395 u88 88),Z2300,Z2300⟩,⟨Z3200,(R (R Z7039 u82 82) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z647 79),Z4544,Z7651,(R u79 Z647 79)⟩,⟨Z1529,Z5828,Z1529,Z1529⟩,⟨(R u113 Z2526 113),Z6608,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3318,Z7133,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z761 15),Z4767,(R Z7831 u104 104),(R u15 Z761 15)⟩,⟨(R u100 Z1859 100),(R Z6036 u82 82),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2743 113),Z6730,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3661,(R Z7224 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3955,Z7385,(R u65 Z225 65)⟩,⟨(R u20 Z1187 20),(R (R Z5034 u76 76) u124 124),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u42 Z2141 42),(R Z6212 u82 82),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z6868 u104 104),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u65 Z437 65),Z4322,(R (R Z7548 u88 88) u104 104),(R u65 Z437 65)⟩,⟨(R u26 Z1397 26),Z5503,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u42 Z2349 42),Z6480,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3226,Z7062,Z3226,Z3226⟩⟩,⟨⟨Z697,Z4674,Z7692,Z697⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5859,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2543 49),(R Z6639 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3437,Z7159,Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4846,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1901 102),Z6088,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u86 Z2794 86),(R Z6751 u82 82),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3708,(R Z7243 u82 82),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3719,(R (R Z7250 u82 82) u104 104),(R u1 Z6 1)⟩,⟨Z917,Z4855,Z917,Z917⟩,⟨(R u102 Z1955 102),Z6100,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6759 u82 82),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3980,Z7395,(R u65 Z237 65)⟩,⟨Z1192,(R (R Z5045 u76 76) u124 124),Z1192,Z1192⟩,⟨(R u42 Z2146 42),(R Z6220 u82 82),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3018,Z6878,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z449 65),Z4348,(R Z7555 u88 88),(R u65 Z449 65)⟩,⟨(R u26 (R u20 Z1405 20) 26),Z5600,(R u26 (R u20 Z1405 20) 26),(R u26 (R u20 Z1405 20) 26)⟩,⟨Z2358,(R Z6507 u104 104),Z2358,Z2358⟩,⟨(R u63 Z3233 63),(R Z7075 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z707,Z4684,(R Z7716 u104 104),Z707⟩,⟨Z1629,Z5865,Z1629,Z1629⟩,⟨(R u49 Z2548 49),(R Z6648 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3455,Z7165,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3764,(R (R Z7277 u82 82) u104 104),(R u65 Z32 65)⟩,⟨(R u20 Z978 20),Z4897,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1977,Z6135,Z1977,Z1977⟩,⟨(R u127 Z2852 127),(R Z6793 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u86 Z287 86),Z4036,(R Z7490 u88 88),(R u86 Z287 86)⟩,⟨Z1287,Z5099,Z1287,Z1287⟩,⟨Z2209,Z6284,Z2209,Z2209⟩,⟨Z3094,(R Z6907 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4448,Z7574,(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1447,Z5706,Z1447,Z1447⟩,⟨(R Z2397 u106 106),Z6556,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3255 127),Z7095,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4720,(R Z7753 u104 104),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5980,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2622 113),Z6676,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3572,(R Z7185 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3832,(R Z7307 u88 88),(R u65 Z66 65)⟩,⟨(R u86 Z1051 86),(R Z4953 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2038,Z6163,Z2038,Z2038⟩,⟨(R Z2906 u104 104),Z6819,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4104 u76 76),(R Z7511 u88 88),(R u79 Z341 79)⟩,⟨(R u26 Z1304 26),Z5178,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u42 Z2246 42),(R Z6367 u88 88),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u127 Z3163 127),Z6974,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z587,Z4502,Z7629,Z587⟩,⟨(R u26 Z1501 26),Z5747,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2479,Z6588,Z2479,Z2479⟩,⟨(R u63 Z3272 63),Z7115,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4750 u76 76),(R Z7802 u104 104),(R u79 Z748 79)⟩,⟨(R u100 Z1798 100),Z6018,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2700,Z6707,Z2700,Z2700⟩,⟨Z3619,(R (R Z7210 u82 82) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z141,Z3879,Z7350,Z141⟩,⟨Z1129,(R Z5004 u76 76),Z1129,Z1129⟩,⟨Z2125,(R Z6194 u82 82),Z2125,Z2125⟩,⟨(R u113 Z2958 113),Z6838,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z378,Z4168,(R Z7536 u88 88),Z378⟩,⟨Z1376,Z5458,Z1376,Z1376⟩,⟨Z2327,Z6408,Z2327,Z2327⟩,⟨Z3212,(R Z7044 u82 82),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z659 79),Z4626,(R Z7672 u104 104),(R u79 Z659 79)⟩,⟨(R u86 Z1540 86),(R Z5833 u124 124),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2531 113),Z6619,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3326,(R Z7145 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z766 15),Z4807,Z7841,(R u15 Z766 15)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6063,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R Z2774 u38 38),Z6736,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3680,(R (R Z7231 u82 82) u104 104),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R Z7254 u82 82),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),Z4877,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1959 102),Z6106,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2814 63),(R Z6763 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z247,Z4000,(R Z7400 u88 88),Z247⟩,⟨Z1202,(R (R Z5049 u76 76) u124 124),Z1202,Z1202⟩,⟨(R u42 Z2150 42),(R Z6227 u82 82),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u63 Z3037 63),Z6883,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z459,Z4356,(R Z7559 u88 88),Z459⟩,⟨(R u26 (R u20 Z1409 20) 26),Z5628,(R u26 (R u20 Z1409 20) 26),(R u26 (R u20 Z1409 20) 26)⟩,⟨(R u42 Z2367 42),Z6532,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3238 63),(R Z7083 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z712,Z4694,Z7724,Z712⟩,⟨Z1645,(R Z5872 u124 124),Z1645,Z1645⟩,⟨(R u113 Z2568 113),Z6656,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3462,Z7171,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3799,(R Z7282 u82 82),(R u1 Z37 1)⟩,⟨(R u20 Z982 20),(R Z4901 u124 124),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1989,(R Z6143 u104 104),Z1989,Z1989⟩,⟨Z2862,(R (R Z6799 u88 88) u104 104),Z2862,Z2862⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4046,(R Z7499 u88 88),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u26 Z1292 26),Z5127,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2219,Z6307,Z2219,Z2219⟩,⟨Z3124,(R Z6916 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z519 15),Z4460,Z7585,(R u15 Z519 15)⟩,⟨Z1470,Z5729,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6564,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),(R Z7100 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4732 u124 124),Z7758,(R u15 Z731 15)⟩,⟨Z1712,Z5995,Z1712,Z1712⟩,⟨(R u113 Z2635 113),Z6684,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3579,(R Z7189 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z88,Z3860,(R (R Z7313 u88 88) u104 104),Z88⟩,⟨Z1063,(R Z4962 u76 76),Z1063,Z1063⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6170 u82 82),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6823,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z349,(R (R Z4114 u76 76) u124 124),(R Z7518 u88 88),Z349⟩,⟨(R u26 Z1308 26),Z5187,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u42 Z2254 42),(R (R Z6375 u88 88) u104 104),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3177,Z6987,Z3177,Z3177⟩⟩,⟨⟨Z591,Z4512,Z7638,Z591⟩,⟨(R u26 Z1507 26),Z5751,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2503,Z6596,Z2503,Z2503⟩,⟨(R u127 Z3293 127),Z7123,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4757,Z7814,(R u79 Z752 79)⟩,⟨(R u100 Z1846 100),Z6024,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2718 49),Z6713,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3635,(R (R Z7214 u82 82) u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3883,Z7357,(R u100 Z180 100)⟩,⟨Z1168,(R Z5009 u76 76),Z1168,Z1168⟩,⟨(R Z2133 u106 106),(R Z6200 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u42 Z2971 42),Z6844,(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R Z400 u88 88),Z4176,(R Z7541 u88 88),(R Z400 u88 88)⟩,⟨Z1389,Z5463,Z1389,Z1389⟩,⟨Z2339,Z6432,Z2339,Z2339⟩,⟨Z3218,(R Z7049 u82 82),Z3218,Z3218⟩⟩,⟨⟨Z688,Z4634,Z7680,Z688⟩,⟨(R Z1549 u90 90),(R Z5837 u124 124),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2535 113),Z6625,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3380,(R Z7152 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z787 79),(R Z4811 u124 124),Z7847,(R u79 Z787 79)⟩,⟨(R Z1892 u38 38),(R Z6075 u104 104),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6742,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3689,(R Z7235 u82 82),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3746,(R Z7262 u82 82),(R u65 Z23 65)⟩,⟨Z969,(R Z4881 u124 124),Z969,Z969⟩,⟨(R u102 Z1969 102),(R Z6116 u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2834 127),Z6768,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4008,(R Z7410 u88 88),(R (R Z272 u22 22) u38 38)⟩,⟨Z1273,(R Z5053 u76 76),Z1273,Z1273⟩,⟨(R u42 Z2154 42),(R Z6232 u82 82),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3062 127),Z6891,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u42 Z474 42),(R Z4364 u124 124),(R Z7563 u88 88),(R u42 Z474 42)⟩,⟨Z1413,Z5655,Z1413,Z1413⟩,⟨Z2378,Z6540,Z2378,Z2378⟩,⟨(R u63 Z3247 63),(R Z7087 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z716,(R Z4704 u124 124),Z7730,Z716⟩,⟨Z1655,Z5959,Z1655,Z1655⟩,⟨(R u113 Z2573 113),Z6664,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3467,(R Z7176 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3816,(R Z7286 u82 82),(R u1 Z41 1)⟩,⟨(R u20 Z986 20),(R Z4908 u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2016,Z6151,Z2016,Z2016⟩,⟨Z2874,(R Z6804 u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u15 Z308 15),(R Z4072 u76 76),(R Z7503 u88 88),(R u15 Z308 15)⟩,⟨(R u26 Z1296 26),Z5145,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2236,Z6336,Z2236,Z2236⟩,⟨(R u63 Z3137 63),(R Z6946 u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4472,Z7596,(R u79 Z555 79)⟩,⟨Z1490,Z5739,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6571,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3264,Z7105,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z737 15),(R Z4739 u76 76),Z7765,(R u15 Z737 15)⟩,⟨Z1765,(R Z6003 u104 104),Z1765,Z1765⟩,⟨Z2652,Z6691,Z2652,Z2652⟩,⟨Z3595,(R Z7201 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3864,(R Z7319 u88 88),(R u65 Z116 65)⟩,⟨(R u86 Z1112 86),(R Z4979 u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z6179 u82 82) u88 88),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u113 Z2940 113),Z6827,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z365,Z4132,(R (R Z7524 u88 88) u104 104),Z365⟩,⟨Z1341,Z5440,Z1341,Z1341⟩,⟨(R u100 Z2273 100),(R Z6388 u88 88),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3197,Z7031,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z634 15),Z4536,Z7647,(R u15 Z634 15)⟩,⟨Z1516,Z5825,Z1516,Z1516⟩,⟨(R u49 Z2514 49),(R Z6603 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3300 127),(R Z7130 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4764,(R Z7825 u104 104),(R u79 Z757 79)⟩,⟨(R u100 Z1853 100),Z6031,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2733 113),Z6719,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3644,(R Z7218 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3950,(R Z7379 u104 104),(R u1 Z201 1)⟩,⟨(R Z1179 u88 88),(R Z5031 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u42 Z2138 42),(R (R Z6208 u82 82) u104 104),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u42 (R u26 Z2981 26) 42),(R Z6865 u104 104),(R u42 (R u26 Z2981 26) 42),(R u42 (R u26 Z2981 26) 42)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4188,(R Z7545 u88 88),(R (R Z405 u88 88) u104 104)⟩,⟨Z1394,(R Z5497 u124 124),Z1394,Z1394⟩,⟨Z2345,Z6446,Z2345,Z2345⟩,⟨Z3223,(R Z7054 u88 88),Z3223,Z3223⟩⟩,⟨⟨Z693,(R Z4644 u124 124),Z7685,Z693⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5856,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),(R Z6632 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3432,(R Z7156 u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z794 79),(R Z4836 u124 124),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1897,Z6083,Z1897,Z1897⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6747,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3696,(R Z7239 u82 82),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3760,(R (R Z7273 u82 82) u104 104),(R u65 Z27 65)⟩,⟨(R u20 Z974 20),(R Z4892 u124 124),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6126,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z2846 127),Z6776,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 Z277 102),Z4028,Z7431,(R u102 Z277 102)⟩,⟨(R Z1282 u90 90),Z5090,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u42 Z2159 42),Z6256,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z3087,(R (R Z6903 u82 82) u88 88),Z3087,Z3087⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4424,Z7567,(R (R Z507 u76 76) u106 106)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z5662,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u102 Z2388 102),Z6548,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3251 127),(R Z7091 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z720,Z4712,(R Z7741 u104 104),Z720⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5964 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),Z6670,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3536,(R (R Z7181 u82 82) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3827,(R Z7290 u82 82),(R u1 Z45 1)⟩,⟨(R u20 Z990 20),(R Z4916 u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z2025 u104 104),Z6156,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2883,(R Z6811 u104 104),Z2883,Z2883⟩⟩,⟨⟨(R u79 Z331 79),(R Z4080 u76 76),(R Z7507 u88 88),(R u79 Z331 79)⟩,⟨(R u26 Z1300 26),Z5167,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2241,(R Z6356 u88 88),Z2241,Z2241⟩,⟨(R u127 Z3152 127),(R Z6956 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z580,Z4492,(R Z7617 u104 104),Z580⟩,⟨Z1496,Z5743,Z1496,Z1496⟩,⟨Z2475,Z6580,Z2475,Z2475⟩,⟨(R u63 Z3268 63),(R Z7111 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4746 u76 76),Z7775,(R u79 Z744 79)⟩,⟨(R Z1788 u36 36),Z6011,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2668 u36 36),Z6699,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3615,(R (R Z7205 u82 82) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,Z7338,(R u65 Z127 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z4988 u76 76),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2099,(R Z6186 u82 82),Z2099,Z2099⟩,⟨(R u113 Z2952 113),Z6833,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z373,Z4144,(R Z7529 u88 88),Z373⟩,⟨Z1366,Z5451,Z1366,Z1366⟩,⟨Z2312,(R Z6399 u88 88),Z2312,Z2312⟩,⟨Z3201,(R Z7040 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z648 79),(R Z4545 u124 124),(R Z7668 u104 104),(R u79 Z648 79)⟩,⟨Z1530,Z5829,Z1530,Z1530⟩,⟨(R u113 Z2527 113),Z6611,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3319,Z7134,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z762 15),Z4800,(R Z7832 u104 104),(R u15 Z762 15)⟩,⟨(R u100 Z1860 100),(R Z6047 u88 88),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2745 113),(R Z6731 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3663,(R Z7225 u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3970,Z7387,(R u65 Z226 65)⟩,⟨(R u20 Z1188 20),(R Z5035 u76 76),(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨(R u42 Z2142 42),(R Z6215 u82 82),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),Z6870,(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4326,(R (R Z7549 u88 88) u104 104),(R u65 Z440 65)⟩,⟨(R u26 Z1398 26),(R Z5504 u124 124),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2351,Z6492,Z2351,Z2351⟩,⟨Z3227,Z7063,Z3227,Z3227⟩⟩,⟨⟨Z702,Z4676,Z7696,Z702⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5860 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2544 49),(R Z6640 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3439,Z7160,Z3439,Z3439⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4848,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1905 102),Z6091,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 (R u86 Z2795 86) 102),(R Z6752 u82 82),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,⟨Z3710,(R Z7244 u82 82),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3722,(R Z7251 u82 82),(R u1 Z7 1)⟩,⟨(R u20 Z922 20),Z4856,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u102 Z1956 102),(R Z6102 u82 82),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2806,(R Z6760 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z238 65),Z3990,Z7396,(R u65 Z238 65)⟩,⟨(R u20 Z1199 20),(R Z5046 u76 76),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u42 Z2147 42),(R Z6222 u82 82),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u63 Z3023 63),Z6880,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4350,(R Z7556 u88 88),(R u65 Z450 65)⟩,⟨(R u26 Z1406 26),Z5604,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u42 Z2360 42),Z6512,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3234 63),Z7079,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z708,(R Z4688 u124 124),(R Z7717 u104 104),Z708⟩,⟨Z1630,(R Z5869 u124 124),Z1630,Z1630⟩,⟨(R u49 Z2549 49),(R Z6651 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,Z7166,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3765,(R Z7278 u82 82),(R u65 Z34 65)⟩,⟨(R u20 Z979 20),Z4898,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1978,Z6136,Z1978,Z1978⟩,⟨Z2855,(R Z6794 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u102 Z288 102),Z4038,(R (R Z7494 u88 88) u104 104),(R u102 Z288 102)⟩,⟨(R u26 Z1289 26),(R Z5100 u124 124),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2211,Z6290,Z2211,Z2211⟩,⟨Z3095,(R (R Z6910 u82 82) u104 104),Z3095,Z3095⟩⟩,⟨⟨Z512,Z4452,Z7577,Z512⟩,⟨Z1452,Z5726,Z1452,Z1452⟩,⟨Z2401,Z6559,Z2401,Z2401⟩,⟨(R u127 Z3257 127),Z7096,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4724 u124 124),Z7754,(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5984,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2623 113),Z6679,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3574,(R Z7186 u82 82),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R Z7308 u88 88),(R u65 Z68 65)⟩,⟨(R u86 Z1052 86),(R Z4954 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2039,Z6166,Z2039,Z2039⟩,⟨(R Z2907 u88 88),Z6820,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4108 u76 76),(R Z7513 u88 88),(R u79 Z343 79)⟩,⟨(R u26 Z1305 26),Z5179,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2248,(R Z6368 u88 88),Z2248,Z2248⟩,⟨(R u127 Z3164 127),(R Z6975 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z588,Z4504,Z7630,Z588⟩,⟨Z1503,(R Z5748 u124 124),Z1503,Z1503⟩,⟨Z2492,Z6591,Z2492,Z2492⟩,⟨(R u63 Z3273 63),Z7117,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4753,Z7804,(R u79 Z749 79)⟩,⟨(R u100 Z1799 100),Z6019,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2706 49),Z6708,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3620,(R (R Z7211 u82 82) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3880,Z7352,(R u20 Z147 20)⟩,⟨Z1153,(R Z5006 u76 76),Z1153,Z1153⟩,⟨Z2128,(R Z6195 u82 82),Z2128,Z2128⟩,⟨Z2961,(R Z6841 u104 104),Z2961,Z2961⟩⟩,⟨⟨Z379,Z4170,(R Z7537 u88 88),Z379⟩,⟨Z1381,Z5460,Z1381,Z1381⟩,⟨Z2328,Z6410,Z2328,Z2328⟩,⟨Z3214,(R (R Z7046 u82 82) u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z660 79),Z4628,Z7674,(R u79 Z660 79)⟩,⟨(R u86 Z1541 86),Z5834,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2532 113),Z6620,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3372,Z7146,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z767 15),Z4808,Z7843,(R u15 Z767 15)⟩,⟨(R (R u100 Z1869 100) u104 104),Z6067,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6737,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3684,(R Z7232 u82 82),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R Z7255 u82 82),(R u65 Z20 65)⟩,⟨(R Z965 u84 84),Z4878,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u102 Z1960 102),Z6108,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2815 63),(R Z6765 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z269 u38 38),Z4002,(R Z7406 u88 88),(R Z269 u38 38)⟩,⟨Z1235,(R Z5050 u76 76),Z1235,Z1235⟩,⟨(R u42 Z2151 42),(R Z6228 u82 82),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u127 Z3056 127),(R Z6884 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u42 Z463 42),Z4358,(R Z7560 u88 88),(R u42 Z463 42)⟩,⟨(R u26 Z1410 26),(R Z5630 u124 124),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R Z2372 u38 38),Z6535,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3239 63),(R Z7084 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z713,Z4696,Z7725,Z713⟩,⟨Z1651,Z5943,Z1651,Z1651⟩,⟨(R u113 Z2569 113),Z6659,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3463,Z7172,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3810,(R Z7283 u82 82),(R u1 Z38 1)⟩,⟨(R u20 Z983 20),Z4902,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1990,(R Z6144 u104 104),Z1990,Z1990⟩,⟨Z2866,(R Z6801 u88 88),Z2866,Z2866⟩⟩,⟨⟨Z300,Z4048,(R Z7500 u88 88),Z300⟩,⟨(R u26 Z1293 26),Z5135,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2223,Z6311,Z2223,Z2223⟩,⟨(R u63 Z3127 63),(R Z6918 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4464 u124 124),Z7587,(R u15 Z531 15)⟩,⟨Z1471,(R Z5730 u124 124),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6566,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),Z7101,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z733 15),(R Z4733 u76 76),Z7760,(R u15 Z733 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5996,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2636 113),Z6685,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3589,(R Z7190 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R Z7315 u88 88),(R u1 Z92 1)⟩,⟨Z1075,(R Z4963 u76 76),Z1075,Z1075⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6172 u82 82),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R Z2911 u88 88) u104 104),Z6824,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z353,(R (R Z4116 u76 76) u124 124),(R Z7519 u88 88),Z353⟩,⟨(R u26 Z1309 26),Z5189,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u42 Z2255 42),(R (R Z6376 u88 88) u104 104),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3182,(R Z7017 u104 104),Z3182,Z3182⟩⟩,⟨⟨Z618,Z4524,Z7642,Z618⟩,⟨Z1510,(R Z5752 u124 124),Z1510,Z1510⟩,⟨(R Z2504 u104 104),Z6597,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3294 127),Z7125,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4760,(R Z7818 u104 104),(R u79 Z753 79)⟩,⟨(R u100 Z1847 100),Z6027,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2719 49),(R Z6714 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3639,(R Z7215 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3885,Z7359,(R (R Z188 u76 76) u84 84)⟩,⟨Z1174,(R (R Z5010 u76 76) u124 124),Z1174,Z1174⟩,⟨(R Z2134 u106 106),(R Z6203 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u42 Z2977 42),Z6847,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R Z401 u104 104),Z4180,(R Z7542 u88 88),(R Z401 u104 104)⟩,⟨Z1390,Z5485,Z1390,Z1390⟩,⟨Z2342,Z6434,Z2342,Z2342⟩,⟨Z3220,(R Z7050 u82 82),Z3220,Z3220⟩⟩,⟨⟨Z689,Z4636,Z7681,Z689⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5853,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2536 113),Z6627,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3395,(R Z7153 u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z788 79),Z4812,Z7848,(R u79 Z788 79)⟩,⟨(R Z1893 u38 38),(R Z6076 u104 104),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2781,Z6743,Z2781,Z2781⟩,⟨Z3690,(R Z7236 u82 82),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R Z7264 u82 82),(R u65 Z24 65)⟩,⟨(R u20 Z971 20),Z4882,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u102 Z1970 102),Z6118,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2837 127),Z6769,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4018,Z7422,(R (R Z273 u22 22) u38 38)⟩,⟨Z1274,(R (R Z5054 u76 76) u124 124),Z1274,Z1274⟩,⟨(R u42 Z2155 42),(R Z6240 u88 88),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3063 127),(R Z6894 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u42 (R u26 Z475 26) 42),Z4366,(R Z7564 u88 88),(R u42 (R u26 Z475 26) 42)⟩,⟨(R u20 Z1414 20),Z5659,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u102 Z2382 102),(R Z6543 u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3248 127),(R (R Z7088 u88 88) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z717,Z4706,Z7737,Z717⟩,⟨(R Z1656 u88 88),Z5960,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2575 113),Z6667,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3517,(R Z7177 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3817,(R Z7287 u82 82),(R u1 Z42 1)⟩,⟨(R u20 Z987 20),(R Z4910 u76 76),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z2019,Z6152,Z2019,Z2019⟩,⟨Z2875,(R Z6805 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u15 Z309 15),(R Z4076 u76 76),(R Z7504 u88 88),(R u15 Z309 15)⟩,⟨(R u26 Z1297 26),(R Z5146 u124 124),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2237,Z6346,Z2237,Z2237⟩,⟨(R u63 Z3139 63),(R Z6947 u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4482,Z7604,(R u79 Z556 79)⟩,⟨Z1491,Z5740,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6575 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3265 63),Z7106,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4740 u76 76),Z7766,(R u15 Z741 15)⟩,⟨Z1782,(R Z6004 u104 104),Z1782,Z1782⟩,⟨(R u20 Z2656 20),Z6692,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3596,(R (R Z7202 u82 82) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,Z7331,(R u65 Z117 65)⟩,⟨(R u86 Z1122 86),(R Z4980 u76 76),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2083,(R (R Z6180 u82 82) u88 88),Z2083,Z2083⟩,⟨(R u113 Z2943 113),Z6828,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z366,Z4138,(R Z7525 u88 88),Z366⟩,⟨Z1362,(R Z5441 u124 124),Z1362,Z1362⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6390 u88 88),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3198,(R Z7037 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z645 79),Z4540,Z7648,(R u79 Z645 79)⟩,⟨(R u26 Z1519 26),(R Z5826 u124 124),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2524 49),(R Z6604 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3316 u124 124),Z7131,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u15 Z759 15),Z4765,(R Z7826 u104 104),(R u15 Z759 15)⟩,⟨(R u100 Z1854 100),(R Z6034 u82 82),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2738 113),Z6721,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3645,(R (R Z7220 u82 82) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3951,(R Z7380 u104 104),(R u1 Z213 1)⟩,⟨(R Z1180 u88 88),(R Z5032 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u42 Z2139 42),(R Z6210 u82 82),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u42 (R u26 Z2984 26) 42),(R Z6866 u104 104),(R u42 (R u26 Z2984 26) 42),(R u42 (R u26 Z2984 26) 42)⟩⟩,⟨⟨Z406,Z4318,(R (R Z7546 u88 88) u104 104),Z406⟩,⟨(R u26 Z1395 26),Z5498,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2347,Z6448,Z2347,Z2347⟩,⟨Z3224,Z7058,Z3224,Z3224⟩⟩,⟨⟨Z694,Z4646,Z7687,Z694⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5857,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2541,(R Z6635 u104 104),Z2541,Z2541⟩,⟨Z3433,(R Z7157 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R Z810 u76 76),Z4837,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u102 Z1899 102),Z6084,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u86 Z2792 86),(R Z6748 u82 82),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3703,(R Z7240 u82 82),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3761,(R (R Z7274 u82 82) u104 104),(R u65 Z28 65)⟩,⟨(R u20 Z975 20),Z4893,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6130,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2847 127),Z6778,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u86 Z281 86),Z4030,Z7483,(R u86 Z281 86)⟩,⟨(R Z1283 u90 90),Z5091,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u42 Z2162 42),Z6272,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨Z3091,(R Z6904 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4428,Z7568,(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),Z5693,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u102 Z2389 102),Z6551,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3252 127),(R Z7092 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z721,(R Z4714 u124 124),Z7744,Z721⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5968,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2608 49),Z6671,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3563,(R Z7182 u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,(R Z7291 u82 82),(R u65 Z62 65)⟩,⟨Z1023,(R Z4918 u76 76),Z1023,Z1023⟩,⟨(R Z2027 u104 104),Z6159,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2884,Z6815,Z2884,Z2884⟩⟩,⟨⟨(R u79 Z334 79),(R Z4092 u76 76),(R Z7508 u88 88),(R u79 Z334 79)⟩,⟨(R u26 Z1301 26),Z5168,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2242,(R Z6360 u88 88),Z2242,Z2242⟩,⟨(R u127 Z3153 127),(R Z6957 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z581,Z4494,Z7622,Z581⟩,⟨Z1497,Z5744,Z1497,Z1497⟩,⟨Z2476,Z6583,Z2476,Z2476⟩,⟨(R u63 Z3269 63),Z7112,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4747 u76 76),(R Z7781 u104 104),(R u79 Z745 79)⟩,⟨(R Z1789 u36 36),Z6012,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2679 100),Z6700,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3616,(R (R Z7206 u82 82) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,Z7340,(R u65 Z128 65)⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R Z4989 u76 76) u124 124),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2109,(R Z6188 u82 82),Z2109,Z2109⟩,⟨(R u113 Z2953 113),Z6835,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z374,Z4148,(R Z7530 u88 88),Z374⟩,⟨Z1369,(R Z5452 u124 124),Z1369,Z1369⟩,⟨Z2318,(R Z6400 u88 88),Z2318,Z2318⟩,⟨Z3208,(R Z7041 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z656 79),(R Z4547 u124 124),(R Z7669 u104 104),(R u79 Z656 79)⟩,⟨(R u86 Z1534 86),(R Z5830 u124 124),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2528 113),Z6612,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3320,Z7136,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z763 15),Z4801,Z7833,(R u15 Z763 15)⟩,⟨(R u100 Z1864 100),(R Z6048 u88 88),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2750,Z6732,Z2750,Z2750⟩,⟨Z3665,(R Z7226 u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3974 u76 76),Z7389,(R u65 Z227 65)⟩,⟨(R u20 Z1189 20),(R Z5042 u76 76),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u42 Z2143 42),(R Z6216 u82 82),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),Z6873,(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4328,(R (R Z7550 u88 88) u104 104),(R u65 Z441 65)⟩,⟨Z1400,(R Z5506 u124 124),Z1400,Z1400⟩,⟨Z2352,Z6495,Z2352,Z2352⟩,⟨Z3228,Z7065,Z3228,Z3228⟩⟩,⟨⟨Z703,Z4678,Z7707,Z703⟩,⟨Z1606,Z5861,Z1606,Z1606⟩,⟨(R u49 Z2545 49),(R Z6643 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3451,Z7162,Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4851,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1906 102),Z6092,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2796 102),(R Z6753 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3715,(R Z7245 u82 82),Z3715,Z3715⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33211 ok33211)
