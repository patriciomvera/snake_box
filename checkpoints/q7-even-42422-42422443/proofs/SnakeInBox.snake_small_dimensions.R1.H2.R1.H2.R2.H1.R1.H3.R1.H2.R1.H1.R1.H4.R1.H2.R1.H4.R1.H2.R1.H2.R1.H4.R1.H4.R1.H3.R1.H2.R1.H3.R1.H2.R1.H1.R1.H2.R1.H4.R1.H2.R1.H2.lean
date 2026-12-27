import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s25396 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 702640712344371216) (lf 90117) (lf 90117)) (node (lf 11142328850567594852390) (lf 963869282075836468) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 761941) (lf 1044940126843371540) (lf 761941) (lf 761941)) (node (lf 136905775456441) (lf 909808493555843092) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 42332338626565) (lf 6715398554930970476572) (lf 42332338626565) (lf 42332338626565)) (node (lf 101717107957927) (lf 9298140900131284402234) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555767837) (lf 990893079467360312) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023615) (lf 1044932977333436466) (lf 2023615) (lf 2023615))) (node (node (lf 98966516703364) (lf 819754091852234792) (lf 98966516703364) (lf 98966516703364)) (node (lf 11658900734477227950108) (lf 1117010363385823308) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 15503777959) (lf 134148204101727) (lf 15503777959) (lf 15503777959)) (lf 3490079)) (node (node (lf 86441664369572614215221262) (lf 837765193840148526) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 58829979639883) (lf 990866691188293640) (lf 58829979639883) (lf 58829979639883)) (node (lf 2105585) (lf 91263491948556) (lf 2105585) (lf 2105585)) (lf 3244381))) (node (node (node (lf 73733) (lf 9297942718657935556624) (lf 73733) (lf 73733)) (node (lf 1466419) (lf 7896044233139708969014) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 1004411579695415334) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599027) (lf 828753594659717158) (lf 16980599027) (lf 16980599027))) (node (node (lf 11745222791) (lf 819740899725983772) (lf 11745222791) (lf 11745222791)) (node (lf 35737953558569) (lf 927847081992372288) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826911) (lf 7248535612) (lf 1826911) (lf 1826911)) (node (lf 17249050817) (lf 1098979471933669432) (lf 17249050817) (lf 17249050817))) (node (node (lf 3825393673) (lf 864793387331960872) (lf 3825393673) (lf 3825393673)) (node (lf 17248559289) (lf 1080977167783559246) (lf 17248559289) (lf 17248559289)) (node (lf 136905372803273) (lf 666607518889443336) (lf 136905372803273) (lf 136905372803273)) (lf 3522863)) (node (node (lf 270365) (lf 927837186387722286) (lf 270365) (lf 270365)) (node (lf 5167996941) (lf 6375686156) (lf 5167996941) (lf 5167996941)) (node (lf 16846315699) (lf 101159096745996) (lf 16846315699) (lf 16846315699)) (lf 3211625))) (node (node (node (lf 11208302727) (lf 9150449830861283524624) (lf 11208302727) (lf 11208302727)) (node (lf 1089973376620331187) (lf 1116992771199696950) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 794697) (lf 122609103093802) (lf 794697) (lf 794697)) (node (lf 68726792364093) (lf 97860561813546) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1543675923) (lf 9298023790048298139676) (lf 1543675923) (lf 1543675923)) (node (lf 106115288719541) (lf 9150666030031676768320) (lf 106115288719541) (lf 106115288719541)) (node (lf 1925349) (lf 1099000917913403462) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 1044956067077619804) (lf 3211529) (lf 3211529))) (node (node (lf 10537361547) (lf 109957605818408) (lf 10537361547) (lf 10537361547)) (node (lf 12027736550504451858438) (lf 1135043453861691476) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 68727060930637) (lf 7305739390291907379208) (lf 68727060930637) (lf 68727060930637)) (lf 3473729)) (node (node (lf 417827) (lf 6863008549512073887796) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 120959097602060) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135043461982863588) (lf 1044946171204288524) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3309941))) (node (node (node (lf 79174032212100) (lf 9150548910053085855760) (lf 79174032212100) (lf 79174032212100)) (node (lf 101716973740181) (lf 864793388674187322) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956933029675162) (lf 1004418177570586674) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007727) (lf 1098989367538040874) (lf 1007727) (lf 1007727))) (node (node (lf 7748434236364146507923) (lf 85768350105628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001260109979) (lf 981894676372734024) (lf 138001260109979) (lf 138001260109979)) (node (lf 2007269) (lf 1098993770618060882) (lf 2007269) (lf 2007269)) (lf 3293461)) (node (node (lf 51131384569869) (lf 1135024762163740712) (lf 51131384569869) (lf 51131384569869)) (node (lf 7047028807) (lf 1004384089891045384) (lf 7047028807) (lf 7047028807)) (node (lf 16040911023) (lf 945830695786921992) (lf 16040911023) (lf 16040911023)) (lf 3162443)) (node (node (lf 1035927981531652230) (lf 7896071253637961613364) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12470512451469814947858) (lf 1004400583371014164) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16712130743) (lf 81367887331348) (lf 16712130743) (lf 16712130743)) (lf 105557411561507)))) (node (node (node (node (lf 155659) (lf 837748699420753936) (lf 155659) (lf 155659)) (node (lf 16040452263) (lf 1116991671688134708) (lf 16040452263) (lf 16040452263)) (node (lf 696341) (lf 81371108990996) (lf 696341) (lf 696341)) (node (lf 141303956185273) (lf 891794097328144404) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 9887797112474035109892) (lf 8855220867485170778140) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 135802102669479) (lf 9298276008120105762874) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718556749) (lf 1098983324787834936) (lf 68725718556749) (lf 68725718556749)) (node (lf 8658067577) (lf 945857082320977976) (lf 8658067577) (lf 8658067577))) (node (node (lf 450583) (lf 98961684070440) (lf 450583) (lf 450583)) (node (lf 516143) (lf 136347495694412) (lf 516143) (lf 516143)) (node (lf 62129454227497) (lf 74769609359368) (lf 62129454227497) (lf 62129454227497)) (lf 3227943)) (node (node (lf 1564833) (lf 864786791067549742) (lf 1564833) (lf 1564833)) (node (lf 12175328519691929477130) (lf 74774039224328) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 7852679251) (lf 4026875916) (lf 7852679251) (lf 7852679251)) (lf 3408225))) (node (node (node (lf 10000343173) (lf 810727104206766096) (lf 10000343173) (lf 10000343173)) (node (lf 63225610002451) (lf 7379562420672666271798) (lf 63225610002451) (lf 63225610002451)) (node (lf 6510272597) (lf 1004423674323501094) (lf 6510272597) (lf 6510272597)) (node (lf 16846315739) (lf 9002812839971183280166) (lf 16846315739) (lf 16846315739))) (node (node (lf 1187857) (lf 7084387479601361141788) (lf 1187857) (lf 1187857)) (node (lf 66524279136297) (lf 963875879145603136) (lf 66524279136297) (lf 66524279136297)) (node (lf 778319) (lf 134155384815676) (lf 778319) (lf 778319)) (node (lf 1157563659344281792) (lf 1044956066809086012) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 3825377289) (lf 900825483422728232) (lf 3825377289) (lf 3825377289)) (node (lf 1728707) (lf 117654187327572) (lf 1728707) (lf 1728707)) (node (lf 1117024664621465800) (lf 8117315064743311228936) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3326259)) (node (node (lf 270353) (lf 963865983540953134) (lf 270353) (lf 270353)) (node (lf 6241755149) (lf 122607492284428) (lf 6241755149) (lf 6241755149)) (node (lf 68727329415253) (lf 990893079265738764) (lf 68727329415253) (lf 68727329415253)) (lf 3244397))) (node (node (node (lf 11208417415) (lf 9150485859658302554128) (lf 11208417415) (lf 11208417415)) (node (lf 1482805) (lf 1080963973643927606) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 12818677802) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 1098976173398310954) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3422773267) (lf 8043681221830785957916) (lf 3422773267) (lf 3422773267)) (node (lf 105565532897460) (lf 109957605851208) (lf 105565532897460) (lf 105565532897460)) (node (lf 1990891) (lf 1044946177043005514) (lf 1990891) (lf 1990891)) (lf 3293453)) (node (node (lf 14698111123) (lf 6443073576) (lf 14698111123) (lf 14698111123)) (node (lf 127008023060679) (lf 1135024762163822678) (lf 127008023060679) (lf 127008023060679)) (node (lf 13429788193594314358860) (lf 8560117987306438590472) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3178821)) (node (node (lf 1368103) (lf 8043600170231632674868) (lf 1368103) (lf 1368103)) (node (lf 16107815112) (lf 127550328922124) (lf 16107815112) (lf 16107815112)) (node (lf 1135041812513980596) (lf 120953527566348) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 3187075))) (node (node (node (lf 109960827576454) (lf 1134986279256850448) (lf 109960827576454) (lf 109960827576454)) (node (lf 134702322573461) (lf 900822185156345914) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332555817045) (lf 97863783407666) (lf 53332555817045) (lf 53332555817045)) (node (lf 115457138689183988937637950) (lf 828760191998033970) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3557007381) (lf 963856088607408156) (lf 3557007381) (lf 3557007381)) (node (lf 137451705688218) (lf 113255335444556) (lf 137451705688218) (lf 137451705688218)) (node (lf 7047274535) (lf 120959097733212) (lf 7047274535) (lf 7047274535)) (lf 3473689)) (node (node (lf 121506572230805) (lf 138546787385384) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729259986953) (lf 1004400582565707784) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856946281) (lf 9003056017858387312648) (lf 62129856946281) (lf 62129856946281)) (lf 3408207)) (node (node (lf 57728185999369) (lf 9298023803242437673012) (lf 57728185999369) (lf 57728185999369)) (node (lf 133605092909203) (lf 105013293056020) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781943) (lf 801722101559345172) (lf 16577781943) (lf 16577781943)) (lf 5637767203)))) (node (node (node (node (lf 1204357) (lf 1116971880478474256) (lf 1204357) (lf 1204357)) (node (lf 1433745) (lf 9150566944242804670516) (lf 1433745) (lf 1433745)) (node (lf 7852433429) (lf 105014500868134) (lf 7852433429) (lf 7852433429)) (node (lf 1121531563521933496) (lf 8560235087493820203028) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5301739535) (lf 810733699934355484) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651925158) (lf 9150485886046581620800) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105181121531399715726983244) (lf 111057050353724) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8658034801) (lf 1098979471933276216) (lf 8658034801) (lf 8658034801))) (node (node (lf 5838921751) (lf 837769590141796392) (lf 5838921751) (lf 5838921751)) (node (lf 1564847) (lf 963883575726997582) (lf 1564847) (lf 1564847)) (node (lf 66527500509225) (lf 909801896485683208) (lf 66527500509225) (lf 66527500509225)) (lf 3195179)) (node (node (lf 1564827) (lf 864786792409727022) (lf 1564827) (lf 1564827)) (node (lf 129207314768011) (lf 1099000913752653832) (lf 129207314768011) (lf 129207314768011)) (node (lf 7718199347) (lf 828760191729549324) (lf 7718199347) (lf 7718199347)) (lf 3514795))) (node (node (node (lf 1543577607) (lf 9150404794865009737744) (lf 1543577607) (lf 1543577607)) (node (lf 92487031301390908245950482) (lf 8855301946572114755638) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 712777) (lf 1098983323579875366) (lf 712777) (lf 712777)) (node (lf 16846119099) (lf 990883183661121574) (lf 16846119099) (lf 16846119099))) (node (node (lf 1224988445433233416) (lf 9150422815860589019164) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 66524816023605) (lf 1116998268757901376) (lf 66524816023605) (lf 66524816023605)) (node (lf 12987084341976450695200) (lf 1004418178912763974) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3227907) (lf 1099005860212703292) (lf 3227907) (lf 3227907))) (node (node (lf 10330428900450144256008) (lf 963875879145439272) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 1459221259950292996) (lf 119853210615892) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 7315742763) (lf 74770817564680) (lf 7315742763) (lf 7315742763)) (lf 3359035)) (node (node (lf 6509830161) (lf 1116988373153251374) (lf 6509830161) (lf 6509830161)) (node (lf 12322920488879339946054) (lf 12818284556) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 112434676557187076642734132) (lf 108856349261836) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 3375473))) (node (node (node (lf 1122313) (lf 79171280273424) (lf 1122313) (lf 1122313)) (node (lf 33538661834773) (lf 9150548930943806783542) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733439179) (lf 134155384815658) (lf 121510733439179) (lf 121510733439179)) (node (lf 140754468946164) (lf 101162317971498) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10403094675) (lf 85768350040092) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261812) (lf 981894675970031688) (lf 136352328261812) (lf 136352328261812)) (node (lf 7315726437) (lf 1098989372571549770) (lf 7315726437) (lf 7315726437)) (lf 3440913)) (node (node (lf 1286173) (lf 1135020364117164072) (lf 1286173) (lf 1286173)) (node (lf 127008023044231) (lf 1135026961187078234) (lf 127008023044231) (lf 127008023044231)) (node (lf 7584211023) (lf 945830694041911304) (lf 7584211023) (lf 7584211023)) (lf 3293509)) (node (node (lf 88859811120682653817520134) (lf 837768492375031860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131955221397648) (lf 14966161420) (lf 131955221397648) (lf 131955221397648)) (node (lf 8121147447) (lf 134148204101644) (lf 8121147447) (lf 8121147447)) (lf 3416479))) (node (node (node (lf 5033271307) (lf 819740897712603164) (lf 5033271307) (lf 5033271307)) (node (lf 16443154581) (lf 1135009369000869946) (lf 16443154581) (lf 16443154581)) (node (lf 51133398294605) (lf 105015708975160) (lf 51133398294605) (lf 51133398294605)) (node (lf 2105567) (lf 1044932977064640562) (lf 2105567) (lf 2105567))) (node (node (lf 83418980840616371454885892) (lf 1116978477548699676) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33539064504349) (lf 117653516222540) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040927463) (lf 1099000919389798492) (lf 16040927463) (lf 16040927463)) (lf 3440925)) (node (node (lf 120957017759898) (lf 7896017207143898185774) (lf 120957017759898) (lf 120957017759898)) (node (lf 7047028745) (lf 105012487749640) (lf 7047028745) (lf 7047028745)) (node (lf 1657386792662171752) (lf 828743699054886924) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3162451)) (node (node (lf 32438747488267) (lf 9298059832039456702516) (lf 32438747488267) (lf 32438747488267)) (node (lf 1089990970752647314) (lf 1004411578487455764) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528440393833) (lf 828743699323617300) (lf 66528440393833) (lf 66528440393833)) (lf 136352529055828)))) (node (node (node (node (lf 873778601320824964) (lf 783705505637187600) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1581201) (lf 9150666023434607001652) (lf 1581201) (lf 1581201)) (node (lf 135804116164807) (lf 860288695038050342) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615731) (lf 9003001981259928535060) (lf 8389615731) (lf 8389615731))) (node (node (lf 9731956871) (lf 9150395794262824747036) (lf 9731956871) (lf 9731956871)) (node (lf 1515577) (lf 981890277923455040) (lf 1515577) (lf 1515577)) (node (lf 138553297944732) (lf 122610311200828) (lf 138553297944732) (lf 138553297944732)) (node (lf 8657969217) (lf 990893080339775544) (lf 8657969217) (lf 8657969217))) (node (node (lf 14429642887) (lf 100061195714600) (lf 14429642887) (lf 14429642887)) (node (lf 96718788228421268288241696) (lf 8043744299713359953998) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136905372803303) (lf 1098953083653816328) (lf 136905372803303) (lf 136905372803303)) (lf 3326251)) (node (node (lf 1826967) (lf 900815589428756526) (lf 1826967) (lf 1826967)) (node (lf 1053962173196812426) (lf 105014500835340) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16443662515) (lf 945853783786012684) (lf 16443662515) (lf 16443662515)) (lf 3228003))) (node (node (node (lf 2617434119) (lf 9297996761853464100880) (lf 2617434119) (lf 2617434119)) (node (lf 133602945179827) (lf 900819987475267638) (lf 133602945179827) (lf 133602945179827)) (node (lf 794709) (lf 105015708942378) (lf 794709) (lf 794709)) (node (lf 70926889558125) (lf 9002956955159259398182) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1187983) (lf 864776895999770652) (lf 1187983) (lf 1187983)) (node (lf 4362543145) (lf 9150566950839874437184) (lf 4362543145) (lf 4362543145)) (node (lf 942183) (lf 108858899685446) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 1044946171472969802) (lf 3318163) (lf 3318163))) (node (node (lf 3959644179) (lf 1116998268757737512) (lf 3959644179) (lf 3959644179)) (node (lf 47834057990151) (lf 136347495694420) (lf 47834057990151) (lf 47834057990151)) (node (lf 137454927306954) (lf 801715504489578504) (lf 137454927306954) (lf 137454927306954)) (lf 3350935)) (node (node (lf 12953329809) (lf 9150548926545760272430) (lf 12953329809) (lf 12953329809)) (node (lf 16040714443) (lf 122608834625548) (lf 16040714443) (lf 16040714443)) (node (lf 139104933028069) (lf 7248248844) (lf 139104933028069) (lf 139104933028069)) (lf 3506545))) (node (node (node (lf 4899086345) (lf 79171280338960) (lf 4899086345) (lf 4899086345)) (node (lf 64325524332597) (lf 9150666024534118629430) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003407855819) (lf 891817741525762098) (lf 138003407855819) (lf 138003407855819)) (node (lf 140754468896988) (lf 127550328635434) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 14161207443) (lf 927827291588378652) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 1135017065582329928) (lf 32439015923739) (lf 32439015923739)) (node (lf 893029) (lf 1044950569250971730) (lf 893029) (lf 893029)) (lf 3391763)) (node (node (lf 33537319477261) (lf 131948912214056) (lf 33537319477261) (lf 33537319477261)) (node (lf 8486466154191170060422) (lf 9298276037806919712880) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194343) (lf 1098953083654209544) (lf 16175194343) (lf 16175194343)) (lf 3227975)) (node (node (lf 100067236438150) (lf 7379562419573154644020) (lf 100067236438150) (lf 100067236438150)) (node (lf 50033618214931) (lf 860278798225293332) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986667575) (lf 7748380189865518874644) (lf 7986667575) (lf 7986667575)) (lf 3383707))) (node (node (node (lf 111061010333835) (lf 85767007567900) (lf 111061010333835) (lf 111061010333835)) (node (lf 65424633258023) (lf 1135009369000935482) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398229021) (lf 909832140437930040) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056415) (lf 9002902918560800620594) (lf 2056415) (lf 2056415))) (node (node (lf 85771907383428) (lf 864786790262095912) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723839311925) (lf 136347495596108) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040911047) (lf 1099005865245966440) (lf 16040911047) (lf 16040911047)) (lf 3359007)) (node (node (lf 778273) (lf 819750795330633774) (lf 778273) (lf 778273)) (node (lf 15638012041) (lf 1004411577682149384) (lf 15638012041) (lf 15638012041)) (node (lf 16175194345) (lf 990873288056143884) (lf 16175194345) (lf 16175194345)) (lf 3359067)) (node (node (lf 10994736874783047434250) (lf 1135006070465986612) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6241820755) (lf 1004418175557320724) (lf 6241820755) (lf 6241820755)) (node (lf 8121032761) (lf 8560117993903508357140) (lf 8121032761) (lf 8121032761)) (lf 6641530507245635469328))))) (node (node (node (node (node (lf 155653) (lf 702640713149677584) (lf 155653) (lf 155653)) (node (lf 11142328850567594852366) (lf 981883680853753908) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7852499029) (lf 1044957719029415956) (lf 7852499029) (lf 7852499029)) (node (lf 141303956283625) (lf 1044916484390223892) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 42333143965709) (lf 7084333436405832597532) (lf 42333143965709) (lf 42333143965709)) (node (lf 101717107957911) (lf 1080966172667281466) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057741) (lf 1004423675531460664) (lf 68725987057741) (lf 68725987057741)) (node (lf 1958111) (lf 9003056040948131495986) (lf 1958111) (lf 1958111))) (node (node (lf 1237015) (lf 864790088797028392) (lf 1237015) (lf 1237015)) (node (lf 532543) (lf 119853210615884) (lf 532543) (lf 532543)) (node (lf 9076870068535266164902) (lf 134155384815724) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522847)) (node (node (lf 1319067) (lf 837765194645454894) (lf 1319067) (lf 1319067)) (node (lf 12175328519692063703115) (lf 1004423672310235144) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1990771) (lf 1044926379994693644) (lf 1990771) (lf 1990771)) (lf 3277149))) (node (node (node (lf 1409392645) (lf 7084360451406527102992) (lf 1409392645) (lf 1409392645)) (node (lf 32439284441139) (lf 837769592691966006) (lf 32439284441139) (lf 32439284441139)) (node (lf 1108007568553951382) (lf 1004413778718703654) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599019) (lf 91263491981350) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892706439) (lf 819740900531290140) (lf 13892706439) (lf 13892706439)) (node (lf 4362543159) (lf 927847082797678656) (lf 4362543159) (lf 4362543159)) (node (lf 794719) (lf 14966161468) (lf 794719) (lf 794719)) (node (lf 17249018097) (lf 1044943972181000252) (lf 17249018097) (lf 17249018097))) (node (node (lf 188425) (lf 102259682132008) (lf 188425) (lf 188425)) (node (lf 1153027620231119008) (lf 1117005965339394126) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9150666052579048063176) (lf 9002677715489687502856) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3162419)) (node (node (lf 2214830097) (lf 927837187193028654) (lf 2214830097) (lf 2214830097)) (node (lf 51132458688525) (lf 14965620748) (lf 51132458688525) (lf 51132458688525)) (node (lf 16309182643) (lf 891813885987192844) (lf 16309182643) (lf 16309182643)) (lf 3309929))) (node (node (node (lf 13355786375) (lf 9298023783451228373008) (lf 13355786375) (lf 13355786375)) (node (lf 1089971177462849682) (lf 963870381587464246) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 991329) (lf 122609640030250) (lf 991329) (lf 991329)) (node (lf 114852675792889672658419804) (lf 909824986230177834) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3422724115) (lf 900805692481929244) (lf 3422724115) (lf 3422724115)) (node (lf 136901614297269) (lf 9298276011418640646208) (lf 136901614297269) (lf 136901614297269)) (node (lf 1990885) (lf 945866978798223434) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 1099005860212736104) (lf 3293449) (lf 3293449))) (node (node (lf 12550643867) (lf 1117002666804314152) (lf 12550643867) (lf 12550643867)) (node (lf 12027736550504854511622) (lf 981902372954128470) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 13429734148749317144652) (lf 7453313342881852227592) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3506497)) (node (node (lf 1482885) (lf 7084369478396991160372) (lf 1482885) (lf 1482885)) (node (lf 16174932169) (lf 120952655151116) (lf 16174932169) (lf 16174932169)) (node (lf 9298276040563618513076) (lf 111057922768908) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3252619))) (node (node (node (lf 900799099506311300) (lf 981863890047156240) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 134702591025331) (lf 864793389479493690) (lf 134702591025331) (lf 134702591025331)) (node (lf 9224371956933029609626) (lf 1004423675128807474) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007711) (lf 120953527566378) (lf 1007711) (lf 1007711))) (node (node (lf 1220629) (lf 1080949679992766492) (lf 1220629) (lf 1220629)) (node (lf 104466155454618) (lf 1080973869248675912) (lf 104466155454618) (lf 104466155454618)) (node (lf 1892455) (lf 1099000918718709842) (lf 1892455) (lf 1892455)) (lf 3326229)) (node (node (lf 85837127537679366701088780) (lf 119853210615848) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4899528713) (lf 1004393985495842824) (lf 4899528713) (lf 4899528713)) (node (lf 16040714415) (lf 8560280116893024223240) (lf 16040714415) (lf 16040714415)) (lf 3244363)) (node (node (lf 31338833174537) (lf 864790090944610356) (lf 31338833174537) (lf 31338833174537)) (node (lf 12470512453668838203410) (lf 860288693830090772) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16577880279) (lf 81371108556820) (lf 16577880279) (lf 16577880279)) (lf 6442778659)))) (node (node (node (node (lf 9518673074317735018500) (lf 864770297587630096) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 16040452239) (lf 1135006070466052148) (lf 16040452239) (lf 16040452239)) (node (lf 7852433429) (lf 122605479493652) (lf 7852433429) (lf 7852433429)) (node (lf 1153058410315284712) (lf 9002902902068126203924) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 9887797112474236461060) (lf 6862999529118679597084) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 100617327796375) (lf 900825483691229248) (lf 100617327796375) (lf 100617327796375)) (node (lf 51132995575837) (lf 1099000916973879352) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658067569) (lf 990893079265771576) (lf 8658067569) (lf 8658067569))) (node (node (lf 712727) (lf 963869282075574312) (lf 712727) (lf 712727)) (node (lf 1581247) (lf 138546787385420) (lf 1581247) (lf 1581247)) (node (lf 66528037642313) (lf 801715503818178568) (lf 66528037642313) (lf 66528037642313)) (lf 3326247)) (node (node (lf 1826977) (lf 7600923345159537033262) (lf 1826977) (lf 1826977)) (node (lf 129207314800843) (lf 122604674187272) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679219) (lf 111055640805388) (lf 7852679219) (lf 7852679219)) (lf 3440993))) (node (node (node (lf 1122437) (lf 9150395787665754980368) (lf 1122437) (lf 1122437)) (node (lf 63225878437907) (lf 864791189114060854) (lf 63225878437907) (lf 63225878437907)) (node (lf 712789) (lf 1044940128051331110) (lf 712789) (lf 712789)) (node (lf 16846315707) (lf 828753594928267302) (lf 16846315707) (lf 16846315707))) (node (node (lf 9346855575561) (lf 837755297698627612) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639543) (lf 981890277923520576) (lf 8120639543) (lf 8120639543)) (node (lf 1827035) (lf 909835982755938374) (lf 1827035) (lf 1827035)) (node (lf 3162371) (lf 120953527566396) (lf 3162371) (lf 3162371))) (node (node (lf 172041) (lf 105558217064488) (lf 172041) (lf 172041)) (node (lf 5704884297) (lf 1080981565829988436) (lf 5704884297) (lf 5704884297)) (node (lf 1117024664621449416) (lf 747672312182259720) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3359031)) (node (node (lf 532513) (lf 981880382318870574) (lf 532513) (lf 532513)) (node (lf 7315496973) (lf 105015708942348) (lf 7315496973) (lf 7315496973)) (node (lf 112434676557187077582389332) (lf 1044936275599491084) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3309933))) (node (node (node (lf 13355901063) (lf 9298059812248247402512) (lf 13355901063) (lf 13355901063)) (node (lf 33538930286643) (lf 1116992771199762486) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398278219) (lf 14966161450) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245789) (lf 101159096746026) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5570453523) (lf 900805693824106524) (lf 5570453523) (lf 5570453523)) (node (lf 1116998273120780468) (lf 1135017065582264392) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1990851) (lf 1044946171204460618) (lf 1990851) (lf 1990851)) (lf 3326221)) (node (node (lf 12550627467) (lf 136347495530536) (lf 12550627467) (lf 12550627467)) (node (lf 118210990497927) (lf 9298276023513268551766) (lf 118210990497927) (lf 118210990497927)) (node (lf 1957999) (lf 828737105475076104) (lf 1957999) (lf 1957999)) (lf 3195205)) (node (node (lf 30239724216359) (lf 819754094670823476) (lf 30239724216359) (lf 30239724216359)) (node (lf 13826064528) (lf 127558314950668) (lf 13826064528) (lf 13826064528)) (node (lf 1135043461982748852) (lf 1098999263142838284) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 3219847))) (node (node (node (lf 109960827576452) (lf 9298275985030361579536) (lf 109960827576452) (lf 109960827576452)) (node (lf 12416622741) (lf 102260219150394) (lf 12416622741) (lf 12416622741)) (node (lf 53332555817037) (lf 122607492759602) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105595) (lf 8560118010396182773810) (lf 2105595) (lf 2105595))) (node (node (lf 5704491029) (lf 981870487116922908) (lf 5704491029) (lf 5704491029)) (node (lf 35738222026805) (lf 981897974504865868) (lf 35738222026805) (lf 35738222026805)) (node (lf 7449927719) (lf 120953527591004) (lf 7449927719) (lf 7449927719)) (lf 3490073)) (node (node (lf 121506840682645) (lf 1117024657037197352) (lf 121506840682645) (lf 121506840682645)) (node (lf 860233) (lf 860288693024784392) (lf 860233) (lf 860233)) (node (lf 70926084186217) (lf 1098953083654602760) (lf 70926084186217) (lf 70926084186217)) (lf 3457359)) (node (node (lf 1333096278779019272) (lf 900818887158333492) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1089990970954113218) (lf 81370236289044) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577650871) (lf 8560090972305744085012) (lf 16577650871) (lf 16577650871)) (lf 117660831105108)))) (node (node (node (node (lf 1138823) (lf 1134986279256391696) (lf 1138823) (lf 1138823)) (node (lf 1974447) (lf 1080962874132398132) (lf 1974447) (lf 1974447)) (node (lf 1761367) (lf 122606686912550) (lf 1761367) (lf 1761367)) (node (lf 1153058410315186360) (lf 945837292856688660) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3154239495) (lf 810733700471226396) (lf 3154239495) (lf 3154239495)) (node (lf 9076653869361651925142) (lf 9298059838636526469184) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766813) (lf 122609103093820) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034785) (lf 891813888537444408) (lf 8658034785) (lf 8658034785))) (node (node (lf 12282159251) (lf 864791188308672552) (lf 12282159251) (lf 12282159251)) (node (lf 1581121) (lf 113256140800078) (lf 1581121) (lf 1581121)) (node (lf 108807751488355205487820872) (lf 990866690986311688) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3244331)) (node (node (lf 1826971) (lf 9150449847353957941294) (lf 1826971) (lf 1826971)) (node (lf 1053962173398212802) (lf 105013292728332) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577896691) (lf 97860561813516) (lf 16577896691) (lf 16577896691)) (lf 3539297))) (node (node (node (lf 2617319431) (lf 9297978747454954586128) (lf 2617319431) (lf 2617319431)) (node (lf 92487031319405306755432466) (lf 9150449851752004452406) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 991319) (lf 1099000915765919782) (lf 991319) (lf 991319)) (node (lf 9298289549712696230074) (lf 1044926379994873894) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1224996691971784716) (lf 9297996768450533867548) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 3825639465) (lf 1135012667535818816) (lf 3825639465) (lf 3825639465)) (node (lf 843877) (lf 990900776048754758) (lf 843877) (lf 843877)) (node (lf 3260675) (lf 134148204101692) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 981890277923356712) (lf 1269787) (lf 1269787)) (node (lf 1459221260487163908) (lf 1080983764853276756) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 7181262891) (lf 74774038790152) (lf 7181262891) (lf 7181262891)) (lf 3506491)) (node (node (lf 6510092321) (lf 1135002771931168814) (lf 6510092321) (lf 6510092321)) (node (lf 12322920488879339945998) (lf 6375833612) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104933028083) (lf 111055640952844) (lf 139104933028083) (lf 139104933028083)) (lf 3408241))) (node (node (node (lf 1140924423) (lf 1116971880478769168) (lf 1140924423) (lf 1140924423)) (node (lf 64325524299827) (lf 1080963973644025910) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003542139091) (lf 860288695843356722) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609606975708) (lf 1098979471933243434) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12013707411) (lf 1116978477548535836) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 109957605916744) (lf 1531963) (lf 1531963)) (node (lf 7852597349) (lf 1099000918181838922) (lf 7852597349) (lf 7852597349)) (lf 3457297)) (node (node (lf 15944730714125) (lf 117653516222504) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486466157489772093634) (lf 1117024657037197408) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584210991) (lf 990866690986704904) (lf 7584210991) (lf 7584210991)) (lf 3342661)) (node (node (lf 100617059360903) (lf 837768493180338228) (lf 100617059360903) (lf 100617059360903)) (node (lf 16107765904) (lf 134153237331980) (lf 16107765904) (lf 16107765904)) (node (lf 7986896983) (lf 6567788569145960087572) (lf 7986896983) (lf 7986896983)) (lf 3506557))) (node (node (node (lf 2885902347) (lf 837755296490520604) (lf 2885902347) (lf 2885902347)) (node (lf 1098979476296319124) (lf 102261024522298) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725718605909) (lf 122607895019576) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105535) (lf 97863783120946) (lf 2105535) (lf 2105535))) (node (node (lf 99516339626131) (lf 1134992876326617116) (lf 99516339626131) (lf 99516339626131)) (node (lf 68723570860085) (lf 119852807913548) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577798375) (lf 127556167499880) (lf 16577798375) (lf 16577798375)) (lf 3473693)) (node (node (lf 120956816408724) (lf 810743596881182766) (lf 120956816408724) (lf 120956816408724)) (node (lf 15638012103) (lf 74773166522376) (lf 15638012103) (lf 15638012103)) (node (lf 1657395039200723052) (lf 81367887151116) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3277139)) (node (node (lf 58827831894059) (lf 98961684267060) (lf 58827831894059) (lf 58827831894059)) (node (lf 8929206034056095482002) (lf 909832138022010900) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121131113) (lf 7305739396888977145876) (lf 8121131113) (lf 8121131113)) (lf 117660831187030)))) (node (node (node (node (lf 1089541) (lf 783705506442493968) (lf 1089541) (lf 1089541)) (node (lf 1974465) (lf 9298276004821570879540) (lf 1974465) (lf 1974465)) (node (lf 118211661586583) (lf 1004403883113906214) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 1044916484659019796) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892722831) (lf 9297969746852769595420) (lf 13892722831) (lf 13892722831)) (node (lf 35737953558581) (lf 105559559340096) (lf 35737953558581) (lf 35737953558581)) (node (lf 138553297944732) (lf 127550328660028) (lf 138553297944732) (lf 138553297944732)) (node (lf 8657838145) (lf 9003002001051137835064) (lf 8657838145) (lf 8657838145))) (node (node (lf 14429905047) (lf 100062001020968) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705601568) (lf 963883576398102606) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136904835915977) (lf 6567707497755597504520) (lf 136904835915977) (lf 136904835915977)) (lf 3359023)) (node (node (lf 1564815) (lf 95663149383726) (lf 1564815) (lf 1564815)) (node (lf 8634058124478159274122) (lf 91265840758796) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880275) (lf 1044932977064558604) (lf 16577880275) (lf 16577880275)) (lf 3309923))) (node (node (node (lf 4765048839) (lf 7379562399781945344016) (lf 4765048839) (lf 4765048839)) (node (lf 102816485367955) (lf 9150485880549023481910) (lf 102816485367955) (lf 102816485367955)) (node (lf 8120868937) (lf 12818284586) (lf 8120868937) (lf 8120868937)) (node (lf 68727329366109) (lf 8560280133385698639910) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1187977) (lf 8043645193033766928412) (lf 1187977) (lf 1187977)) (node (lf 66524816023593) (lf 1080969471202164800) (lf 66524816023593) (lf 66524816023593)) (node (lf 942187) (lf 122608834936902) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 1098989367538319434) (lf 3350935) (lf 3350935))) (node (node (lf 6107127827) (lf 1135012667535654952) (lf 6107127827) (lf 6107127827)) (node (lf 12027736550504854519879) (lf 138546787385428) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 68727060930667) (lf 801715507710803976) (lf 68727060930667) (lf 68727060930667)) (lf 3375425)) (node (node (lf 105563922071696) (lf 1080959575597514798) (lf 105563922071696) (lf 105563922071696)) (node (lf 13893197967) (lf 111057050353676) (lf 13893197967) (lf 13893197967)) (node (lf 139104933028021) (lf 134148203708428) (lf 139104933028021) (lf 139104933028021)) (lf 3539313))) (node (node (node (lf 40134926016521) (lf 1080943082922999824) (lf 40134926016521) (lf 40134926016521)) (node (lf 64325255864341) (lf 9298239977124063477814) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003407855771) (lf 1004411580500721714) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056879) (lf 134148203708458) (lf 1056879) (lf 1056879))) (node (node (lf 12013756563) (lf 9298086840443081441308) (lf 12013756563) (lf 12013756563)) (node (lf 67623924949035) (lf 8043744296414825070664) (lf 67623924949035) (lf 67623924949035)) (node (lf 958565) (lf 1044957723190165586) (lf 958565) (lf 958565)) (lf 3178773)) (node (node (lf 33537050976269) (lf 136347495596072) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466157489704943750) (lf 105012487356424) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943823) (lf 8560181037701221892104) (lf 16040943823) (lf 16040943823)) (lf 3260743)) (node (node (lf 126456052433063) (lf 864790089602433076) (lf 126456052433063) (lf 126456052433063)) (node (lf 63227757748243) (lf 105013292908564) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130803) (lf 747678909252026388) (lf 16712130803) (lf 16712130803)) (lf 3506559))) (node (node (node (lf 15944059559947) (lf 85767544438812) (lf 15944059559947) (lf 15944059559947)) (node (lf 93696104730989123407855638) (lf 963872581281824826) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 945860937456959544) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056383) (lf 909824988512075826) (lf 2056383) (lf 2056383))) (node (node (lf 98966516703378) (lf 95663149137960) (lf 98966516703378) (lf 98966516703378)) (node (lf 68723839311901) (lf 138546787287116) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911015) (lf 1099005860212703327) (lf 16040911015) (lf 16040911015)) (lf 3408159)) (node (node (lf 221199) (lf 819750796135940142) (lf 221199) (lf 221199)) (node (lf 127556839325832) (lf 909801897895477256) (lf 127556839325832) (lf 127556839325832)) (node (lf 1974511) (lf 81371108376588) (lf 1974511) (lf 1974511)) (lf 3391835)) (node (node (lf 10994736881380117200906) (lf 927840484922605620) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7852433491) (lf 990896931314827284) (lf 7852433491) (lf 7852433491)) (node (lf 113643749955258445950943288) (lf 828743702544842772) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 6862891436130552741904))))) (node (node (node (node (node (lf 90119) (lf 9297861653864642740240) (lf 90119) (lf 90119)) (node (lf 11142328850567594819598) (lf 98962489638964) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6241820693) (lf 81371108728852) (lf 6241820693) (lf 6241820693)) (node (lf 141303956283577) (lf 81371108704276) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9887797105876965343236) (lf 783712102706954268) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 135802102669491) (lf 1116994970223116346) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555702301) (lf 105015709368376) (lf 53332555702301) (lf 53332555702301)) (node (lf 1958079) (lf 1098976173398786098) (lf 1958079) (lf 1958079))) (node (node (lf 188435) (lf 900818886352863272) (lf 188435) (lf 188435)) (node (lf 516155) (lf 1135026961187029068) (lf 516155) (lf 516155)) (node (lf 1908841) (lf 666607512983797768) (lf 1908841) (lf 1908841)) (lf 3162407)) (node (node (lf 1319063) (lf 9297996778346138517550) (lf 1319063) (lf 1319063)) (node (lf 12175256455500821782538) (lf 1044940126038065160) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 7986913395) (lf 97859890659340) (lf 7986913395) (lf 7986913395)) (lf 3318163))) (node (node (node (lf 106501) (lf 810727103401459728) (lf 106501) (lf 106501)) (node (lf 63225610018867) (lf 9150422830154240180278) (lf 63225610018867) (lf 63225610018867)) (node (lf 1108007568553853078) (lf 1004418176765280294) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599003) (lf 6789203551122010554406) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892968591) (lf 9150404801462079504412) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023607) (lf 9150512907644345892928) (lf 66524816023607) (lf 66524816023607)) (node (lf 778331) (lf 134153237332028) (lf 778331) (lf 778331)) (node (lf 17249018049) (lf 111057922768956) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214764553) (lf 102261024309288) (lf 2214764553) (lf 2214764553)) (node (lf 1630403) (lf 1135020364117311566) (lf 1630403) (lf 1630403)) (node (lf 1117024664621465828) (lf 6789149491433807593480) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3227955)) (node (node (lf 4362346525) (lf 8855364992568851546158) (lf 4362346525) (lf 4362346525)) (node (lf 59928551710733) (lf 105015306240012) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224480056519836713138) (lf 909828284765110284) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3178861))) (node (node (node (lf 11208351879) (lf 900799095949033488) (lf 11208351879) (lf 11208351879)) (node (lf 1089973376486105234) (lf 981884780365381686) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 991305) (lf 122610311200810) (lf 991305) (lf 991305)) (node (lf 114852675792889672658419772) (lf 945853783786012714) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5570207763) (lf 900805693018800156) (lf 5570207763) (lf 5570207763)) (node (lf 136902151184567) (lf 109956800544840) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925351) (lf 1004418179181199434) (lf 1925351) (lf 1925351)) (lf 3178765)) (node (node (lf 14698127515) (lf 5637767208) (lf 14698127515) (lf 14698127515)) (node (lf 118211393167559) (lf 1080981565830070358) (lf 118211393167559) (lf 118211393167559)) (node (lf 13429788193594314408012) (lf 7748461248061741924360) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3522881)) (node (node (lf 1876149) (lf 819754093865517108) (lf 1876149) (lf 1876149)) (node (lf 13893181585) (lf 122610311200780) (lf 13893181585) (lf 13893181585)) (node (lf 1135043461982863540) (lf 1098989367538040844) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3449251))) (node (node (node (lf 900799099506311300) (lf 1080943082923098128) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12148170901) (lf 9150449853951027707962) (lf 12148170901) (lf 12148170901)) (node (lf 9224371956382669815962) (lf 1044940128856637490) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974959) (lf 127550597431338) (lf 974959) (lf 974959))) (node (node (lf 1946329107) (lf 1116978477548601372) (lf 1946329107) (lf 1946329107)) (node (lf 137451705688242) (lf 1117002666804510792) (lf 137451705688242) (lf 137451705688242)) (node (lf 7986815079) (lf 1044956072647655516) (lf 7986815079) (lf 7986815079)) (lf 3375385)) (node (node (lf 85837127663781805736280084) (lf 131948912312360) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7047028807) (lf 105012487602184) (lf 7047028807) (lf 7047028807)) (node (lf 8855513644349823500462) (lf 990866692060708872) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3293515)) (node (node (lf 57728185999399) (lf 8855301945472603127860) (lf 57728185999399) (lf 57728185999399)) (node (lf 12470512453668972421138) (lf 1004403881905946644) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16577880247) (lf 1098959680723828756) (lf 16577880247) (lf 16577880247)) (lf 98961684070435)))) (node (node (node (node (lf 1106053) (lf 79170474672144) (lf 1106053) (lf 1106053)) (node (lf 1071961176664227982) (lf 963869282746941492) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852499029) (lf 1098983322371915796) (lf 7852499029) (lf 7852499029)) (node (lf 9445854497302812360888) (lf 909808495837659156) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1140973575) (lf 7084360458003596869660) (lf 1140973575) (lf 1140973575)) (node (lf 135801968320663) (lf 900825484228100160) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718556701) (lf 108864469516348) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067553) (lf 1044936275599523896) (lf 8658067553) (lf 8658067553))) (node (node (lf 3691175955) (lf 98962489376808) (lf 3691175955) (lf 3691175955)) (node (lf 1564859) (lf 1117024657037197388) (lf 1564859) (lf 1564859)) (node (lf 66528037642281) (lf 828737101985054728) (lf 66528037642281) (lf 66528037642281)) (lf 3424553)) (node (node (lf 1269911) (lf 864786791604420654) (lf 1269911) (lf 1269911)) (node (lf 120410416439435) (lf 1098983321566609416) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986896947) (lf 7248101388) (lf 7986896947) (lf 7986896947)) (lf 3473761))) (node (node (node (lf 1220741) (lf 9297969740255699828752) (lf 1220741) (lf 1220741)) (node (lf 92484965266054652776169490) (lf 864791189650931766) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8120967255) (lf 105014501408806) (lf 8120967255) (lf 8120967255)) (node (lf 16846250203) (lf 828753598149492774) (lf 16846250203) (lf 16846250203))) (node (node (lf 18143082815497) (lf 837755298235498524) (lf 18143082815497) (lf 18143082815497)) (node (lf 35737953542185) (lf 105559559405632) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827031) (lf 1004413780866187334) (lf 1827031) (lf 1827031)) (node (lf 3187075) (lf 1098999263142838332) (lf 3187075) (lf 3187075))) (node (node (lf 466965) (lf 927847081589604392) (lf 466965) (lf 466965)) (node (lf 1459221260487196744) (lf 1117010363385823316) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 1925227) (lf 9002758780282980319240) (lf 1925227) (lf 1925227)) (lf 3424567)) (node (node (lf 794657) (lf 95663954755630) (lf 794657) (lf 794657)) (node (lf 59929625468941) (lf 101161445556236) (lf 59929625468941) (lf 59929625468941)) (node (lf 112434528969722038816768052) (lf 101162317971468) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3342701))) (node (node (node (lf 13356032135) (lf 79170474967056) (lf 13356032135) (lf 13356032135)) (node (lf 31339638579221) (lf 1135007169977679926) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608357357961242) (lf 134153237332010) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719069) (lf 909828284765110314) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 82814444134824463330082835) (lf 9298059818845317169180) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 136351858475188) (lf 927851480038883400) (lf 136351858475188) (lf 136351858475188)) (node (lf 1089999768121016514) (lf 111057922941002) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3375377)) (node (node (lf 14698373275) (lf 138546787221544) (lf 14698373275) (lf 14698373275)) (node (lf 127008023109831) (lf 1080983764853325914) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211051) (lf 9002839845076273135624) (lf 7584211051) (lf 7584211051)) (lf 3227973)) (node (node (lf 56628003282983) (lf 7084387492795500675124) (lf 56628003282983) (lf 56628003282983)) (node (lf 131955221397648) (lf 12818677772) (lf 131955221397648) (lf 131955221397648)) (node (lf 2023543) (lf 127550597431308) (lf 2023543) (lf 2023543)) (lf 3375485))) (node (node (node (lf 1138699) (lf 783712100156768284) (lf 1138699) (lf 1138699)) (node (lf 16443187381) (lf 102261024456762) (lf 16443187381) (lf 16443187381)) (node (lf 68725987057755) (lf 1098983324385181746) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105591) (lf 9002839868166017318962) (lf 2105591) (lf 2105591))) (node (node (lf 5704687637) (lf 9298140883638609985564) (lf 5704687637) (lf 5704687637)) (node (lf 35738222026781) (lf 113256140750924) (lf 35738222026781) (lf 35738222026781)) (node (lf 7986798631) (lf 122610311331932) (lf 7986798631) (lf 7986798631)) (lf 3375389)) (node (node (lf 87971467575444) (lf 1135043453861691432) (lf 87971467575444) (lf 87971467575444)) (node (lf 598025) (lf 1004403881100640264) (lf 598025) (lf 598025)) (node (lf 13577380161132323242088) (lf 81366679191564) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3490127)) (node (node (lf 1333122668064743462) (lf 900818887963639860) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 981902380672499858) (lf 122605479100436) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9150697582724241866934) (lf 801722104780570644) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 6443139107)))) (node (node (node (node (lf 1204359) (lf 6715398548333900709904) (lf 1204359) (lf 1204359)) (node (lf 12953444497) (lf 1116991671688233012) (lf 12953444497) (lf 12953444497)) (node (lf 5839151175) (lf 860285396503117862) (lf 5839151175) (lf 5839151175)) (node (lf 1153058410180968632) (lf 9002956945263654748180) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5301985295) (lf 810733701276532764) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651826838) (lf 927847081589702720) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16913244378) (lf 122609640030268) (lf 16913244378) (lf 16913244378)) (node (lf 8658034753) (lf 909828287046959160) (lf 8658034753) (lf 8658034753))) (node (node (lf 14429642899) (lf 900819985864507432) (lf 14429642899) (lf 14429642899)) (node (lf 11806208975238779568160) (lf 1080977167783460942) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 108807456308923179341512744) (lf 1044909887320064008) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3260715)) (node (node (lf 1237135) (lf 9298023799943902789678) (lf 1237135) (lf 1237135)) (node (lf 981897982089117834) (lf 81370235961356) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846332147) (lf 891810587452260364) (lf 16846332147) (lf 16846332147)) (lf 3162467))) (node (node (node (lf 4764803079) (lf 7084387473004291375120) (lf 4764803079) (lf 4764803079)) (node (lf 102816619602099) (lf 9298023804341949300790) (lf 102816619602099) (lf 102816619602099)) (node (lf 6510256201) (lf 105015306240042) (lf 6510256201) (lf 6510256201)) (node (lf 2072701) (lf 91266713354278) (lf 2072701) (lf 2072701))) (node (node (lf 1224996691971784712) (lf 7379562406379015110684) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524279119913) (lf 963875879816708160) (lf 66524279119913) (lf 66524279119913)) (node (lf 876645) (lf 1004423676470984774) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 1044943972449714246) (lf 3285391) (lf 3285391))) (node (node (lf 3959660571) (lf 105559559241768) (lf 3959660571) (lf 3959660571)) (node (lf 1459221260487196676) (lf 1117012562409111636) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 16040943819) (lf 1098953083654062088) (lf 16040943819) (lf 16040943819)) (lf 3277117)) (node (node (lf 10805813393) (lf 963865984212058158) (lf 10805813393) (lf 10805813393)) (node (lf 12322920488879339913230) (lf 14965768204) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 136905641320629) (lf 120952453562380) (lf 136905641320629) (lf 136905641320629)) (lf 3457393))) (node (node (node (lf 22541129293831) (lf 1134986279256686608) (lf 22541129293831) (lf 22541129293831)) (node (lf 64324987412501) (lf 1116992771199860790) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003542139083) (lf 1004403883919212594) (lf 138003542139083) (lf 138003542139083)) (node (lf 140754468946140) (lf 111055640952874) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 14161191059) (lf 1134992876326453276) (lf 14161191059) (lf 14161191059)) (node (lf 33539064487979) (lf 1080973869248577608) (lf 33539064487979) (lf 33539064487979)) (node (lf 860261) (lf 1004423677276291154) (lf 860261) (lf 860261)) (lf 3490065)) (node (node (lf 33537051025421) (lf 119852807913512) (lf 33537051025421) (lf 33537051025421)) (node (lf 7896134315035445444742) (lf 1135039055815114848) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449731119) (lf 1044909887320457224) (lf 7449731119) (lf 7449731119)) (lf 3162439)) (node (node (lf 127005875364007) (lf 8855274923874838855732) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033618231379) (lf 134148203995148) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986896951) (lf 6789149498030877360148) (lf 7986896951) (lf 7986896951)) (lf 3539325))) (node (node (node (lf 5033517067) (lf 864776894657396764) (lf 5033517067) (lf 5033517067)) (node (lf 1499191) (lf 1080966172667183162) (lf 1499191) (lf 1499191)) (node (lf 51133398294557) (lf 891817741928415288) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056439) (lf 1098976173398392882) (lf 2056439) (lf 2056439))) (node (node (lf 99516339626117) (lf 9298239962830412316700) (lf 99516339626117) (lf 99516339626117)) (node (lf 68723570860061) (lf 6443139148) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257863) (lf 127550597431391) (lf 15638257863) (lf 15638257863)) (lf 3490077)) (node (node (lf 120957017759892) (lf 9150395804158429397038) (lf 120957017759892) (lf 120957017759892)) (node (lf 13490512009) (lf 122604673794056) (lf 13490512009) (lf 13490512009)) (node (lf 1657395039200723048) (lf 909808493555515404) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3211609)) (node (node (lf 10994520702000933650442) (lf 98962489573428) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 696403) (lf 909808494965243924) (lf 696403) (lf 696403)) (node (lf 66528306077753) (lf 7748461254658811691028) (lf 66528306077753) (lf 66528306077753)) (lf 136352529055840)))) (node (node (node (node (lf 872488965) (lf 8855220860888101011472) (lf 872488965) (lf 872488965)) (node (lf 1974417) (lf 7084387493895012302902) (lf 1974417) (lf 1974417)) (node (lf 135804116066455) (lf 105014501015590) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615675) (lf 9003056024455457079316) (lf 8389615675) (lf 8389615675))) (node (node (lf 11745222795) (lf 6863008536317934354460) (lf 11745222795) (lf 11745222795)) (node (lf 31339772813353) (lf 1116998268757835840) (lf 31339772813353) (lf 31339772813353)) (node (lf 138553297944732) (lf 127556167467068) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050873) (lf 1044936275868319800) (lf 17249050873) (lf 17249050873))) (node (node (lf 963870385950048390) (lf 1116992771199516712) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11806492703664705568800) (lf 9150548944137946316878) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136905372803301) (lf 6789068426640514777096) (lf 136905372803301) (lf 136905372803301)) (lf 3440943)) (node (node (lf 8191210140627507527822) (lf 963865983540887598) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6241755211) (lf 122606686879756) (lf 6241755211) (lf 6241755211)) (node (lf 16577880243) (lf 97863783038988) (lf 16577880243) (lf 16577880243)) (lf 3342691))) (node (node (node (lf 9597689991) (lf 864770298930003984) (lf 9597689991) (lf 9597689991)) (node (lf 133603213615283) (lf 100061195894838) (lf 133603213615283) (lf 133603213615283)) (node (lf 696393) (lf 14965768234) (lf 696393) (lf 696393)) (node (lf 68727329366077) (lf 1044926380263669798) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319057) (lf 864776896805077020) (lf 1319057) (lf 1319057)) (node (lf 8120705081) (lf 1116998268757999680) (lf 8120705081) (lf 8120705081)) (node (lf 13060808272824844976162) (lf 1098987173548294214) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3482023) (lf 9003002015344788996178) (lf 3482023) (lf 3482023))) (node (node (lf 6107389979) (lf 109956800512040) (lf 6107389979) (lf 6107389979)) (node (lf 12027664488512367419398) (lf 1117024657037197396) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 62129722712141) (lf 9002812823478508863496) (lf 62129722712141) (lf 62129722712141)) (lf 3408193)) (node (node (lf 319523) (lf 1116988373153349678) (lf 319523) (lf 319523)) (node (lf 16040714439) (lf 115455096930316) (lf 16040714439) (lf 16040714439)) (node (lf 136905641205941) (lf 1098987168514752524) (lf 136905641205941) (lf 136905641205941)) (lf 3178869))) (node (node (node (lf 4899282953) (lf 1134986279256752144) (lf 4899282953) (lf 4899282953)) (node (lf 64325524299797) (lf 9298276005921082507318) (lf 64325524299797) (lf 64325524299797)) (node (lf 9224371956933029675210) (lf 909832140035276850) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056863) (lf 108858899480618) (lf 1056863) (lf 1056863))) (node (node (lf 14161240211) (lf 963856087936303132) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 963880277863219272) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443580645) (lf 115455969452114) (lf 16443580645) (lf 16443580645)) (lf 3227925)) (node (node (lf 51129237020685) (lf 138546787287080) (lf 51129237020685) (lf 51129237020685)) (node (lf 1646665) (lf 74773166129160) (lf 1646665) (lf 1646665)) (node (lf 16040943791) (lf 891787500258377736) (lf 16040943791) (lf 16040943791)) (lf 3293511)) (node (node (lf 126455515504774) (lf 7600923348458071916596) (lf 126455515504774) (lf 126455515504774)) (node (lf 12470512453668972429395) (lf 122605478952980) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 16712130791) (lf 9002758786880050085908) (lf 16712130791) (lf 16712130791)) (lf 3539327))) (node (node (node (lf 42332338626571) (lf 85768349745180) (lf 42332338626571) (lf 42332338626571)) (node (lf 93696104730989123407757334) (lf 981886979791339578) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555767885) (lf 1004418177973239864) (lf 53332555767885) (lf 53332555767885)) (node (lf 2023663) (lf 945853785531105330) (lf 2023663) (lf 2023663))) (node (node (lf 98966046916740) (lf 95663954444328) (lf 98966046916740) (lf 98966046916740)) (node (lf 68723570810909) (lf 981902372551442508) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577781959) (lf 1099005867393450088) (lf 16577781959) (lf 16577781959)) (lf 3440927)) (node (node (lf 778267) (lf 9297978763947629002798) (lf 778267) (lf 778267)) (node (lf 1663051) (lf 1004413776705437704) (lf 1663051) (lf 1663051)) (node (lf 17248952553) (lf 1098959680723648524) (lf 17248952553) (lf 17248952553)) (lf 3490139)) (node (node (lf 1433647) (lf 927840485727911988) (lf 1433647) (lf 1433647)) (node (lf 5704933397) (lf 990873288258060308) (lf 5704933397) (lf 5704933397)) (node (lf 136905775554793) (lf 9002839851673342902292) (lf 136905775554793) (lf 136905775554793)) (lf 7084252365015470014480))))) (node (node (node (node (node (lf 155655) (lf 819734300642836496) (lf 155655) (lf 155655)) (node (lf 11745419407) (lf 1080962874132299828) (lf 11745419407) (lf 11745419407)) (node (lf 958549) (lf 105013293449236) (lf 958549) (lf 958549)) (node (lf 136905641238713) (lf 1098959680723976212) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 9887797112474236461066) (lf 783712103512260636) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 101717107859607) (lf 1135009369001033786) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057693) (lf 122607895412792) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445859000902036996286) (lf 909828284765143096) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 188423) (lf 98961147199528) (lf 188423) (lf 188423)) (node (lf 516151) (lf 131948912312396) (lf 516151) (lf 516151)) (node (lf 66528037642343) (lf 747672307484426248) (lf 66528037642343) (lf 66528037642343)) (lf 3211559)) (node (node (lf 1319055) (lf 7379562416274619760686) (lf 1319055) (lf 1319055)) (node (lf 12175328513094859710474) (lf 105012488142856) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 8255348851) (lf 101158828195852) (lf 8255348851) (lf 8255348851)) (lf 3375457))) (node (node (node (lf 172037) (lf 7896017190651223769104) (lf 172037) (lf 172037)) (node (lf 32439284424723) (lf 9297996782744185028662) (lf 32439284424723) (lf 32439284424723)) (node (lf 9076798001593970114710) (lf 990883183862710310) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 801731997163995174) (lf 16980598971) (lf 16980598971))) (node (node (lf 7600842263877932630150) (lf 9297978754052024352796) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825655849) (lf 9298086860234290741312) (lf 3825655849) (lf 3825655849)) (node (lf 778327) (lf 134148203995196) (lf 778327) (lf 778327)) (node (lf 17248952513) (lf 1044950569250865212) (lf 17248952513) (lf 17248952513))) (node (node (lf 270357) (lf 1135009369000722472) (lf 270357) (lf 270357)) (node (lf 1663171) (lf 981902372551442516) (lf 1663171) (lf 1663171)) (node (lf 1080992019110461640) (lf 747672308961034248) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3309875)) (node (node (lf 6509830173) (lf 9150512897748741242926) (lf 6509830173) (lf 6509830173)) (node (lf 7315628109) (lf 97862910623756) (lf 7315628109) (lf 7315628109)) (node (lf 2007157) (lf 945857082320945164) (lf 2007157) (lf 2007157)) (lf 3195245))) (node (node (node (lf 13355835527) (lf 900799096754339856) (lf 13355835527) (lf 13355835527)) (node (lf 1089973376620322962) (lf 100062001266742) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 12691900407449786155080) (lf 127556167467050) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 114852675792889672658288700) (lf 97863783039018) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3422740499) (lf 7896107269240841109532) (lf 3422740499) (lf 3422740499)) (node (lf 136902151184565) (lf 963880277192048712) (lf 136902151184565) (lf 136902151184565)) (node (lf 1990887) (lf 1004423676739420234) (lf 1990887) (lf 1990887)) (lf 3244301)) (node (node (lf 12550627475) (lf 117653516156968) (lf 12550627475) (lf 12550627475)) (node (lf 113812943986823) (lf 1117010363385905238) (lf 113812943986823) (lf 113812943986823)) (node (lf 13429788191944845590604) (lf 8117396129536604045320) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3547567)) (node (node (lf 15302295684) (lf 7896026217641687826484) (lf 15302295684) (lf 15302295684)) (node (lf 16174882961) (lf 127556167467020) (lf 16174882961) (lf 16174882961)) (node (lf 1117027414004498612) (lf 1044956066809085964) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3539321))) (node (node (node (lf 109960357789828) (lf 1116971880478933008) (lf 109960357789828) (lf 109960357789828)) (node (lf 16443154611) (lf 9298023806540972556346) (lf 16443154611) (lf 16443154611)) (node (lf 1810525) (lf 105015306715186) (lf 1810525) (lf 1810525)) (node (lf 909407) (lf 134148204101674) (lf 909407) (lf 909407))) (node (node (lf 1946329093) (lf 1134992876326518812) (lf 1946329093) (lf 1946329093)) (node (lf 1126004372998078618) (lf 1135017065582428232) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047274567) (lf 1044956066809110620) (lf 7047274567) (lf 7047274567)) (lf 3424537)) (node (node (lf 85837127663781805736280076) (lf 136347495694376) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4899528713) (lf 860285394489851912) (lf 4899528713) (lf 4899528713)) (node (lf 1974385) (lf 1044909887589253128) (lf 1974385) (lf 1974385)) (lf 3359055)) (node (node (lf 57727112241161) (lf 9150449850652492824628) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410953375891) (lf 81368088805396) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781975) (lf 6789203541226405904404) (lf 16577781975) (lf 16577781975)) (lf 105558753935395)))) (node (node (node (node (lf 1138821) (lf 79171279978512) (lf 1138821) (lf 1138821)) (node (lf 1581231) (lf 8855401024664405458996) (lf 1581231) (lf 1581231)) (node (lf 6241820693) (lf 1099000914557960212) (lf 6241820693) (lf 6241820693)) (node (lf 1153058410315284664) (lf 8117513229723985657876) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3154255887) (lf 7379508363183486566428) (lf 3154255887) (lf 3154255887)) (node (lf 7010591510958326464662) (lf 900825485033406528) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718491165) (lf 122608834625596) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067521) (lf 101162318004280) (lf 8658067521) (lf 8658067521))) (node (node (lf 5838659603) (lf 1116991671687872552) (lf 5838659603) (lf 5838659603)) (node (lf 1564855) (lf 1135043453861691468) (lf 1564855) (lf 1564855)) (node (lf 62129453998121) (lf 74770817318920) (lf 62129453998121) (lf 62129453998121)) (lf 3162411)) (node (node (lf 1269903) (lf 7896071250339426730030) (lf 1269903) (lf 1269903)) (node (lf 129206509461643) (lf 1098953083654496264) (lf 129206509461643) (lf 129206509461643)) (node (lf 8255332403) (lf 134148203560972) (lf 8255332403) (lf 8255332403)) (lf 3490145))) (node (node (node (lf 1105927) (lf 7084369458605781860368) (lf 1105927) (lf 1105927)) (node (lf 92487031319406406334308386) (lf 864791190456238134) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 794711) (lf 122606687453222) (lf 794711) (lf 794711)) (node (lf 16846250171) (lf 9002839861568947552294) (lf 16846250171) (lf 16846250171))) (node (node (lf 10035172900632860393480) (lf 837755299040804892) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 4362543157) (lf 1080969471202066496) (lf 4362543157) (lf 4362543157)) (node (lf 1827023) (lf 945864779774967878) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 127550597431356) (lf 3219847) (lf 3219847))) (node (node (lf 466953) (lf 105558753935400) (lf 466953) (lf 466953)) (node (lf 1459212463857270788) (lf 1135024762163740756) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 7315742795) (lf 828737101985300488) (lf 7315742795) (lf 7315742795)) (lf 3522871)) (node (node (lf 4362346513) (lf 1080959575597416494) (lf 4362346513) (lf 4362346513)) (node (lf 1695823) (lf 122607894986764) (lf 1695823) (lf 1695823)) (node (lf 112434676543674628493180980) (lf 1098979471933243404) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3285391))) (node (node (node (lf 7305658333200028598407) (lf 963849490866470928) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64325255864371) (lf 963870382258569270) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608357357895706) (lf 134148203995178) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606975708) (lf 1044936275599491114) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10134659219) (lf 85767544733724) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 963880277192114248) (lf 136352328261814) (lf 136352328261814)) (node (lf 1876069) (lf 122609103372362) (lf 1876069) (lf 1876069)) (lf 3408145)) (node (node (lf 8043618171440365453450) (lf 113256140750888) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 118211393151111) (lf 1117012562409160794) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211047) (lf 891787497708158984) (lf 7584211047) (lf 7584211047)) (lf 3260741)) (node (node (lf 56628540203047) (lf 837768491838160948) (lf 56628540203047) (lf 56628540203047)) (node (lf 16107815056) (lf 7248535564) (lf 16107815056) (lf 16107815056)) (node (lf 8121147479) (lf 1099005860212703244) (lf 8121147479) (lf 8121147479)) (lf 3391869))) (node (node (node (lf 2885787659) (lf 810733698323644444) (lf 2885787659) (lf 2885787659)) (node (lf 134702591025301) (lf 1116994970222952506) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332555816989) (lf 1099000916571226162) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105583) (lf 909824986230259762) (lf 2105583) (lf 2105583))) (node (node (lf 46732801187861) (lf 1080949679992864796) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723839311931) (lf 1135020364117164108) (lf 68723839311931) (lf 68723839311931)) (node (lf 6912794663) (lf 1098999268176199772) (lf 6912794663) (lf 6912794663)) (lf 3391773)) (node (node (lf 990879889489084564) (lf 810743596075876398) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 7047028745) (lf 74771019038728) (lf 7047028745) (lf 7047028745)) (node (lf 13577380161132323242088) (lf 801722100888010764) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3539279)) (node (node (lf 10920940896786378440712) (lf 9150485879449511854132) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1089988771729391762) (lf 891794096455729172) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2039929) (lf 9002812830075578630164) (lf 2039929) (lf 2039929)) (lf 13087014996)))) (node (node (node (node (lf 1204363) (lf 7379481334988652527632) (lf 1204363) (lf 1204363)) (node (lf 16174817455) (lf 1135006070466150452) (lf 16174817455) (lf 16174817455)) (node (lf 65426781003799) (lf 1004400584578973734) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056315) (lf 990873289130475540) (lf 2056315) (lf 2056315))) (node (node (lf 9731956875) (lf 8855247889082935050268) (lf 9731956875) (lf 9731956875)) (node (lf 9076653868811560468630) (lf 105558754033728) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832844956) (lf 120952655151164) (lf 14832844956) (lf 14832844956)) (node (lf 8657969249) (lf 9002956965054864048184) (lf 8657969249) (lf 8657969249))) (node (node (lf 12282159239) (lf 100060658843688) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705601592) (lf 1135020364117213262) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 108807751456828358694338600) (lf 74774038544392) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309867)) (node (node (lf 1564823) (lf 900815588623450158) (lf 1564823) (lf 1564823)) (node (lf 1053955576127045770) (lf 122605478772748) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443662547) (lf 909824986230177804) (lf 16443662547) (lf 16443662547)) (lf 3195235))) (node (node (node (lf 4764852231) (lf 837748701165731856) (lf 4764852231) (lf 4764852231)) (node (lf 100617462112403) (lf 900819986669961270) (lf 100617462112403) (lf 100617462112403)) (node (lf 8120967253) (lf 122607492284458) (lf 8120967253) (lf 8120967253)) (node (lf 68727732084845) (lf 1098969576328626214) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1224996691971768328) (lf 864776895462899740) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 8120639541) (lf 981890278326222912) (lf 8120639541) (lf 8120639541)) (node (lf 942181) (lf 1044943978019749958) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 990902975944425546) (lf 3293443) (lf 3293443))) (node (node (lf 6107144219) (lf 1080969471201902632) (lf 6107144219) (lf 6107144219)) (node (lf 1630279) (lf 131948912312404) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 6789203534629336137736) (lf 16846250187) (lf 16846250187)) (lf 3326269)) (node (node (lf 12953329821) (lf 8855401021365870575662) (lf 12953329821) (lf 12953329821)) (node (lf 13893198023) (lf 108858027065356) (lf 13893198023) (lf 13893198023)) (node (lf 139104664576181) (lf 127550328635404) (lf 139104664576181) (lf 139104664576181)) (lf 3482023))) (node (node (node (lf 2751602697) (lf 963849490866536464) (lf 2751602697) (lf 2751602697)) (node (lf 33538930286613) (lf 1135007169977778230) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510733373595) (lf 122607492366386) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105000128732) (lf 120952453562410) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 12013723795) (lf 927827290783072284) (lf 12013723795) (lf 12013723795)) (node (lf 33539064422427) (lf 1117002666804412488) (lf 33539064422427) (lf 33539064422427)) (node (lf 7852630117) (lf 1044950575089516626) (lf 7852630117) (lf 7852630117)) (lf 3522833)) (node (node (lf 18143888187405) (lf 6443139112) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486430125394151096454) (lf 1135043453861691488) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194347) (lf 74774038937608) (lf 16175194347) (lf 16175194347)) (lf 3211591)) (node (node (lf 127005875298439) (lf 9297996781644673400884) (lf 127005875298439) (lf 127005875298439)) (node (lf 63228026216531) (lf 134155384815628) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986798647) (lf 747678906030800916) (lf 7986798647) (lf 7986798647)) (lf 3359103))) (node (node (node (lf 13624369291) (lf 900805692213231644) (lf 13624369291) (lf 13624369291)) (node (lf 31339772796967) (lf 1116994970223018042) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605901) (lf 1004411580903374904) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056431) (lf 891810590002561074) (lf 2056431) (lf 2056431))) (node (node (lf 810733704834072708) (lf 9298275991627431346204) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35738221977629) (lf 131948912214092) (lf 35738221977629) (lf 35738221977629)) (node (lf 15638257831) (lf 127558314983528) (lf 15638257831) (lf 15638257831)) (lf 3522845)) (node (node (lf 270351) (lf 7084369475098456277038) (lf 270351) (lf 270351)) (node (lf 128106595147913) (lf 891817738707189768) (lf 128106595147913) (lf 128106595147913)) (node (lf 1657395039200706664) (lf 945837291111350284) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3277145)) (node (node (lf 10994736881380318601250) (lf 1116991671688069172) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 7852433491) (lf 945860935041040404) (lf 7852433491) (lf 7852433491)) (node (lf 8121131065) (lf 8117396136133673811988) (lf 8121131065) (lf 8121131065)) (lf 702640709391581200)))) (node (node (node (node (lf 1409359877) (lf 9150368766067990708240) (lf 1409359877) (lf 1409359877)) (node (lf 131954281660560) (lf 837769591349788726) (lf 131954281660560) (lf 131954281660560)) (node (lf 1108007568553951430) (lf 122606687060006) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8255135803) (lf 1098959680724369428) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892706443) (lf 7084369465202851627036) (lf 13892706443) (lf 13892706443)) (node (lf 3825655861) (lf 1135012667535753280) (lf 3825655861) (lf 3825655861)) (node (lf 16913244316) (lf 12818677820) (lf 16913244316) (lf 16913244316)) (node (lf 17249050865) (lf 9003056044246666379320) (lf 17249050865) (lf 17249050865))) (node (node (lf 1543675913) (lf 1135007169977434152) (lf 1543675913) (lf 1543675913)) (node (lf 12953526433) (lf 981897974907617358) (lf 12953526433) (lf 12953526433)) (node (lf 136904835899593) (lf 666607515668217864) (lf 136904835899593) (lf 136904835899593)) (lf 3506479)) (node (node (lf 1318945) (lf 95663954690094) (lf 1318945) (lf 1318945)) (node (lf 7315497035) (lf 12818137100) (lf 7315497035) (lf 7315497035)) (node (lf 16846315731) (lf 1098976173398310924) (lf 16846315731) (lf 16846315731)) (lf 3178857))) (node (node (node (lf 10134560903) (lf 864770299735310352) (lf 10134560903) (lf 10134560903)) (node (lf 837769598330101906) (lf 100062001201206) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 991317) (lf 108864469516330) (lf 991317) (lf 991317)) (node (lf 68727329235005) (lf 9003056034351061729318) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1204243) (lf 9150449837458353291292) (lf 1204243) (lf 1204243)) (node (lf 8120639529) (lf 1135012667535917120) (lf 8120639529) (lf 8120639529)) (node (lf 1892581) (lf 1098987168514957382) (lf 1892581) (lf 1892581)) (node (lf 3383707) (lf 9003056058540317540434) (lf 3383707) (lf 3383707))) (node (node (lf 10537361555) (lf 963880277192015912) (lf 10537361555) (lf 10537361555)) (node (lf 12027736546106405347334) (lf 1135039055815114836) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 68727060930661) (lf 828737102253850632) (lf 68727060930661) (lf 68727060930661)) (lf 3440961)) (node (node (lf 352291) (lf 1135002771931267118) (lf 352291) (lf 352291)) (node (lf 13893165199) (lf 122609640030220) (lf 13893165199) (lf 13893165199)) (node (lf 139104664461493) (lf 990902974870536204) (lf 139104664461493) (lf 139104664461493)) (lf 3277173))) (node (node (node (lf 79791760605864921497911300) (lf 963849491537641488) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12416622771) (lf 864793388137316410) (lf 12416622771) (lf 12416622771)) (node (lf 8191345281055680184474) (lf 945860937054306354) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007735) (lf 111057922768938) (lf 1007735) (lf 1007735))) (node (node (lf 14161436819) (lf 981870486714220572) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550600218) (lf 9150548940839411433544) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1908965) (lf 122609640243282) (lf 1908965) (lf 1908965)) (lf 3277077)) (node (node (lf 51131384569877) (lf 117654187327528) (lf 51131384569877) (lf 51131384569877)) (node (lf 598087) (lf 860268901815189512) (lf 598087) (lf 598087)) (node (lf 16040911055) (lf 909801898767892488) (lf 16040911055) (lf 16040911055)) (lf 3342663)) (node (node (lf 126456052375686) (lf 864790090139303988) (lf 126456052375686) (lf 126456052375686)) (node (lf 12470404365078758055954) (lf 860285395295158292) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16712130775) (lf 828743699055067156) (lf 16712130775) (lf 16712130775)) (lf 85768349704220))) (node (node (node (lf 15944059559941) (lf 1134992876326158364) (lf 15944059559941) (lf 15944059559941)) (node (lf 93696104730988573316399126) (lf 9150566947541339553850) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725987057749) (lf 990896933730746424) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023647) (lf 990889781804892210) (lf 2023647) (lf 2023647))) (node (node (lf 810733704834072708) (lf 1135002771930857512) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11658900736126696767540) (lf 117654187327564) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 16577781927) (lf 134153237332076) (lf 16577781927) (lf 16577781927)) (lf 3473695)) (node (node (lf 188431) (lf 7084387489496965791790) (lf 188431) (lf 188431)) (node (lf 50033081294923) (lf 945830694914506760) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974505) (lf 828753594659684364) (lf 1974505) (lf 1974505)) (lf 3178845)) (node (node (lf 25841409253391) (lf 9150512901047276126260) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158293) (lf 1004423673115541524) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554745) (lf 891794094777925652) (lf 136905775554745) (lf 136905775554745)) (lf 702640711807500304))))))
set_option maxRecDepth 524288 in
private def p25396 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb8e18682e287e70ca41f943ed86520fb21acc32506b1109e2568426884b12b42124423895a108a147c30f051d0a4e187829286b70c941ad4357864a0d5a1a9c32506a50d561928354872f0c9c1cb4399864e0e621f8c32907e1107e256841e884312b4210446589561192230c4ab08c1117e255845e88c712ac2314ecd864e3b327dec3251f793e6e1948f9a9ecf13847b34f05895a3c12786c30f1e1903de0148f9f01ed1f163c586e78f8a1b9a7e8c6bf03be13dc1bd4f538a023d4a37dc6fb03013f3e01383329f9b009c0628fcb81e21c241994fc989ba149426385c28e1b1f14386472d8f8a1cb27e3c14302d93f160ec81db001a12fc0e34fc38b5a377619987c18ea21f026eccdd91bb93f0637087c09f7f0104026837a9f7b0134280835a813b028404e8018945328a415c82a3122928a651482a712510fbe19483ee9bb30fec2088dd89f7704d40b246f78e8e1bda7dcc62705c9155e2ac855709993ede15f82bd0556244a7dac4f70a493ece1cf83ab1b893ec670c83fd1d790fbe2d183ee9f5f05040b64fad8d3e194271cc4ad0bce0d242124ddd9bba0ff471c4fab981e0ff467143ef81be0fba424c05710913ea6240848b16113e9e4b3805710cd0b9e18682e69f4b00ac02080608e331ce438c4a3394660ae4151891c946724e41538a329f4703541f84fa1805203e47cfc01500c13e76123801902960ba27cdc4ab095a0faa7ccc4ff09f61a1a118c1c104613ca619480d507dd29be31382e691a72a7446982ed14dd3bee29881bf1e311e8e34f8f2886471a84191471b86520fba361c7a30f0a1b0a033c02900cd1aee27b81da8b1b3bec38d44ed811e081213cc4ed0b1a09e425e81d10d761e72174c30d05d13e5e186862705d13e560a181709f0b3e147c84f9389aa145a2b0c5610aba13327c8c1bf00de07ea7c7c37b077a0d6a7c6c44515b93e2e219842f08622b926e4c12f025635c26dfcdbf1f160e7c6e44f8b873a36fa7c4c36f1f0f13541994dbf9b860e9c6df4f859de21b127c1c02d01ed3e0633a866b0c253dfe34586469dd314cc7748f789efb00947bb4f7b861a16542cc82e49ef306fc03a81fa9eef136419a4f758756136429881bf00de00940fd870f06691d463c287509ee713842e146e18f0a1b827b8c57d0af21a1a389c2bf0b591c263a986e38e721b8a369c3a70752345a319c4c5098e18ca35fc5010d7d04ce33d86770cea075414b8195041904360d886970946154c184808f05a61e1c3c687d90f6e1be438d87d70da61ed47b78205016602d42b9857509d200cc037801d0a6213440fd87170e261e143e186b70f321c2400584bd03a204342ea81810cd204cc30b82e89edf154c184808f04053db63e787d10f653dae34783189ed3128c34b84b09ecf09c47ac41f7837e162c16a822f0e4a07da7b2c4d70c7a151a7b1c7230db53d867a2869d0d0d3d7e19284af095a0d6a304c6010c121a1a7aec07503f11c8e3e487229eb709ac7acc02d038d3d5e06f83f284f70c1c13d46c18d821d2a796c3031e593d5601083309ea7013410481dc9ea30a0435f4f4f828a05041ca4f35895a3b6400c813f03393cc618186971e623cd439d8f4d8fb21c6a0b1c4a30962058c7a5c7891e931f443774f478aea3bec3b34f458c4618842664f438a6a15927a0c30b06453cfe26e86070a493cf60bd80b29e77189424986549e7304dc2274f378aa615d279ac55303960812799c4a303663cb425887430f1f1e443c74f31860e0a847964f2f8d4a18842d986509e5b06cc18e4f2b8c3e04f416e4f298aae1a1a0bac5a301be090a0b9c173030605d278cc4bd1e32151a793c2550822030c0784f2585720a9c5154f2389de00ec1a046c18f961b0230ac6270d0d184630a866d0c213c860a880f69e3f18ec1d685469e3b1ab43a44f1b897a3c663d287c90f293c5e29785429e2b14c42a14f1380563c4605d80609e1f0cc42a38f098e9a1ea63e187a88e1f3c2438746b58d6a1efc2d74f0d8bd6046c1494f0b817601923b0c7611e131f243a44f0789b6009c20883349e0b17ac08d84228dbf191c05a87cf0fa21b3a080c7af0dbd03ee2fe86030d0d01ae080801101f501a6035800d00d13c0e27b8f01850e152602481de8a8b152425a85449dff034407b4ef38c5e0b92068c0d1019e0672382c5171de61c1232cc4af0ac60f0232bc6570cd61962385c2691da51aee35d870a8ebb1e143ae4efd8cd215d43eb8efb8fb21ec277cc7c90ec11d5627081c68d5b1ab43aa4ef781a603f277ac7551de71f243cf4ef18f921c3a3b9c6b50ee51e86273833e8d5f1abc3d04eef81aa03e2776c01701f11d5e35787569dd70dcc2934ee9870e1ae635c87168e0f1f2c38347658afe149a35cc6b90ec93b9e3e487048e4b1c94772c7c30e253b8e27485169dc306b4251805709623b7e05b8edd8f1a3b6e3db86d29db3045408c80189daf045c08980189dab023c05a46bf809a077a18dc30306351af62a98697094a023c0d884b10f0e1e3435f86bd0ef21b4c3da844f01660e942b945cb81a6090a2e2c5cb09861712769c0d31da316641214ecf830a06340b84b01961210bc5804ecd828205141cc4e9587420eac74a4ecb830e063c0b84db59b6a36e41d48eaa9b6b0eac1d38db49d9319cc338804500920672763c3f50802383a762c1b30631) (q (ReplayFast.packedGroup 6 0x41ce30d8648821b40fc0865061a0c205923b5c76b0f1941c61118f2aa0df088c16e5069822241a2836c0d3047d41ae08d8424a0d3129c18285d904461cbe13d872f0cd1419e048808f134d3f663468fd8a0cb176413d5063822217647934feb9fd602d253fc61d0c3629fa7efc0b51fbe0592830c6f50e6540868108164a0bf1f5432346ef890e1bba82ec6af0f2940d637087169fe702147f3c6cb0ea5002e0fd803300161c5a7aec5171e3f1abc3a54a199e7a018250ac4c10992171a4fbc4dd0b8d27be8018f2c93cf06a44bac0570169243e18d81670dea1d0a44cc4e10b8d1af62a08f1e878f1af444c83c713de3fcc50a4899942a06b44fb8a19142a1a5c35e903513ce25d444c81b51eba12c43e787870f1a3d343d7890f0d7927fe09f8141003125d681a89e70d2e1af424284b10f9e1e1c3c68f4d0f5e243e1088975121e154c7f38f3703ca27bc10283c5012a27fa81ac2190d793d76233846b1eb940760a281709dc3165c7944a1183920a523b4c77b0ed12826287805b1fc120ae0a18f968d7b1af44158a1503623b8410d821313ce243c4ba869b011e27dc50884b10f9e1e1c3c68f4d1db602d402d81e313de13b41e1901c8d7b285450c8697206a083c48789e713ee0ae450487ce8c3f04f430f86bca0b719b433a8654a0b3151c3d6c6cb0f5940d64ba8a1514321a5c41581b1121e40fc81a8f78a0af40fc7bc50558c4e195250dc0d501f92846241846b1436284434f8f3aa0a7178c343505186fe413e2aa83b28b3b1674343504d8aaa080a825c0250111412631782e89ebb3d740b8504785720c7278fc08f0aa63c7a822c13505da059a80bc2fb202d3b86415889913ee020c0d18a15090a3b8450c821b13ce1a6c258878d04264112770c083090a1a5c770890ea08b25d476d808f0165410e33e820ca083121c34684b0a07f1e343d78edb0f0e3d340478553207b3cdc27681e7016940ee34790398636192481bc79d0e7940d650489f6a06706cc7ea47a78d5e1e9a818c17b204940be7a686cca05b187c1bf844ea0573b5c14a5029812a0ed2813c63108c93ff62a88ffca04b0c6c80180b2a0471eec2b950219e921bea3eac6f70fa9407e0b38fdf016540762aa89fea03701040ee4fd99fb212c280cc4f703b9405e347831aa02b051423150138aa20eca808c13708f6403e30d844ea01b05343188462a01703ac0b245778cfa10922b8c5770cb615c2804c1a5200f1a6418d50058c9219842b950038daa1d0a504c47d1411400634d831a9fff00ac0e34fd58d363f527fec09107653fee3d785749e97059c7a584b09ff3189423147bb8e8a1eea7fbc6ab0e913fd60158f6a8dd71bac3a14ff3886a28227f8c5510ae93fbe2588fed8f1e1ee27f5c7670d993fa605d80689fcf08741088a1912ea3f962878f369fc715541024fe1816a3ba42ba4fdf9db61bca7eec7730e9d3f6e30d844c9fb319243ce87889faf3de476e80b49fab0c6c7dbc7430f1e12c27c4c7510dfd1c0638c87009efb00b47b5c4df038d3d760a28a109e7b00f401f819c9e7300fc1474f339e7a059a76fcedf1ef13c9e0c087989e3f02cc2b98ee98dae1eea76ac01300c13b1626d8fc294670d1421247918c361e423eec09101691f6e06f85a304891f66006801501fd1f5e32384d70c910436186810c8d7b11ac35e4279837a09e20b1c1a702c507de12981f68fa3135c78f47cf86063cca3e5c3ab1ef91f260108f888f47188c3d147c380ea3ba2276c30909d90b9618882e48f7f3edc51947b786063daa3dac5331eb91e462528f388f0b009c793422d838208b218ec3030639080e184820283f706fc0fd41f9837e07e23bec1af1da912c625184b084fb0c1c13e41d1837a0742102c309040909fe183827e84030c2410041f5837e07d2119c1c1046508be0e0822e8e8f0c0c762431986060c6218bc303062d0c561818314889f129422743b389520eca37cc7470df11d163a387448e5f1d1c39747218e8e1c8236bc7470dad06063c881808deb1e4437a476d8f221db239cc7910ef91b563c886d48dd71e4437547378e721cda365c7390d951ca639c872880171e1400546c98f0a1b223d7c7b70f691dae3db876a819b1f44066479d8fa21f3a3bdc7d10ef51e5e3ec87968d6f1f6435b47798fb21de23b3c7d90ecd1cc63ec87308e571f64395479b8f5e1efa3c1c7af0f051dde3d787768e6b1ebc39a47818f861e023b1c7c30ec51b1e3e186c68eeb1f2c3ba47038f921c0a355c7c90d551dc63e487708cd31f7433447998fb619a23cbc7d70cd112f63cc84bc8f2b1e5c25e47038f2a12f2380c79d09791bfe3cd84bc83031c040c046fd8dfe060237cc70303011b6637e81808d6f1be40c040cd8db20332005c6b700151ace359800a8d631ac400546ab8d56002a377c1a7094612c43c487d10dde04d40b287cf0c3a191c3c387d90e62095416ec30505b90b7e18282de889b129422643b189520ec21dac4a907693b1e2048ec69f730c347dc432386160c8a537c30d14dd3e8e1948fa29ea314047a84f7983623da2796c69b1e593d3e2998f78864f0c9c7a74f578b463d5a795c3051e553bce1868ef2841b0c4410643c1895e0f0222ec4ab08b90e6e193839a872b0c9c1ca4393864e0e4a148c30f05210a561878294852f0c3c14b43eb86520faa7e9c30d05c9) (ReplayFast.packedGroup 6 0x131c271822716d62d9c3ab8f5b21b62d7c5c680270e51089e188830f03b613140ec801309c6131c00a802f21a23f140f8822921ba429c0f087570042089c380872907b612ec2c8879518ea30e463d8c7105aa1d743af87191f222eaa3cac311061e076c0ec84e3098e005401781e121b632f46268ca519c20b543ae875f0e323e445e9475d86821bfe209871a87b70704188830f03b613140ec80131f8a0924271802f03c20f6c19987490d5a1c8c38186ff21b630346268ca50186226a37fcc7518720cfc29983af072e31e21edc1c106220c3c0ed81d909c6131c00a802f03c20f6c63a8c3917c6103c1fe8c7f18f61c6c1f88451082631e41a085330eba1bfa1edc1c106220c3c0ed81d909c6131c00a90db181a3134652840f07fa0b546778ce107b60fc42288cd08e531c040e08249061e0c2c2c58729059e17bc7e18411081a0fec5f48bfb17ee0fc42288bf317b60b541ed47298b4e09ca380c1c1049209ac7b38c7518723224638858b05aa0f6c63c839707320ebc3d0875f0d5a1ca43a482330666032c2068c7b08a231fa1edc5330e023d3a113c02103c2429c114875706220c3c0ed84c503b2004c27184c7097e005401790d103e2437462c8c53186a3d6c86d81bf17be31b420883330e921ab419f8341075e104c1cb8c5d0a6601d438186ab07b6317a0f8c22921ba429c0f08673061e1a04188830b053207640ed8fc521a200bc27181f116ce04a43df879517bd07c63ab8b5b03d233240f4802103820a641868673061e1a04188830b02520aac15187bf1f2623e4490860d0f3e089c13886ab03e22f6a664c299061a19cc18786810616244448987bf0c1a16ec0948271123e0bbc5f44cb783d21d2c35782ab1f252d6e5b28b5b004a2e1c5b883ab21662dde38783308f2b3d9c306475786c20dbc5bb422999e6437462381bf03c232dc8538b8506c600d4010830f062214c40ec81db21a2004c26284e318ca08a4664839707320ebc19f86ad0eae1d243ca83310b220e9c66b845119c9437626a84d919e5436e187831104da3f1286cc4330681435e06586aaa1ab0a8452545ad8f3616b285cd0b91201434e00a80fca16b0c3c18590b4a1a30c34187831103b2005412384c703b5287e037808484570ebc3d042298a620704186830f073e01d419887490e061aac1158229143d417682e8516a19f14c438140dd9602037457f50cd861e0c2c3df50cb84920b22580c41308662c02864c4c5072d2f66269825517b1219e3b9875a90bf10cc221885e90c321842178866a18f12a404a818097b3162c5ec4c5f8e36317a0f0c30f0622140402681e0a18b0c3c18886baa18714843054c31882a2cb2616c4e70675307603a85330711306617682fb14f130560b7815d11c13046228849497b317cc20585ac9733165c2e049c181be168c12348a78f6215d2389c58b01860a9c11887230f7a1c4a44ed0c317b22e644e0867b061a19cc0c48191185a30740b68c1102b6229c44e8c1904da097c6188651182a18f416a88b2914f307461689c10cf60c34339830b11520b5460a82671862194431e88c0913b30744e0867b061a19cc44e82a110e60b541778c15218a21fa44ecc1d138219ec1868673061e227416a82ef182a229c862c2670ca1430e4e0867b061a19cc187830b04e209ac1328c311832305460e8c2d0ca2304431e82d5144e249c1508a6693af0bb44eb50bf80de0222859c2d5216314c47c8489b85aa08ca445c88d11160bbc44d50af86d2139c01a83409857164406583e0938342cc186830f2156305461590b11382307416a8c10985742ac60a90c321660c3c1858c3118562f6485f8411218a270c2c582310e461ef42d682bd215d43168558255182930ae618830d061e0c2c836802d185630540e3824f09be306485ad0b50595430e26c8c2ca1670c3c18582c9216543062c585aca17f0c3418780bf018608fc60a50b3a1660c2c85c8c18a17b242415089dea177165c7d150b9854e0a8c48150b7861e0c2c1644c2b98620c3c185802d038e137c61590b5078e0b2c2fa8c18a16b19cc187868106160b2430650b3a1563054187830b216230c412790aea16342ac60a830f06163d9c5ec824d215f0b2460c50ad80561d52855c30d061e090411f84c3215300440e350a7861e0c44852c04103b1428e2a98572a1430c1430e8796a13f1cac39d50258d3206bc812509d8e8a19a284dc3e9084d16762d0859c8c93187432450998106068c0b3504f812a413a04cc14d0c62118204bc0970132006284bd0030639425609a90938c3a0b72848c5e9052d423e346846d096104462ec811104f94236243895c9697110c2178b4aa1173b5c00c8237052542262a88572a10f352c0958dfaa10b11ec23a8b3a9f1b10cc21f8b289f173e2c7c68b4695bf110456f4ff18a1a3fc2841c11b084d2b7e217844315bd420609f816c9d6f36fc1d083ab1d6d03762218b0081b3037406c819c8f8b1f14098507f888210e456b507d86f214a283dc483090a11f4473431983560be434782af063141e60a182e8a0cb04448324f5d9eba0cc2800c1b320011af60a18a6e8a57068c34580830d7914a629484bf0a5540f62a9808f0dda1bcc7a68edb0f5e40f2799c1a30daa1bd4799505783461a5c2409056a0ef3b7405946d98db21b9c098507580660742820c1a72081))) (q (q (ReplayFast.packedGroup 6 0x42fc2a187030c160c141698a7f026a0bd40d185690ad613940b286f70cd1333e25d836b09a20094649c3ab1e1e18d48794c238a6201bc1d58025184516ae2d5863d1879320e58084d11906324c62290a718860fe43e5874f0f36337c2c48cce99bf3d9c6284ccf8c7616aa662c36b1eb9324e58090a7198a337c29884d1004a0eac6498ccf0b063bec67183f90b223dd463782d301a609941224efb89c209c487585c899bf2c0427484e71ece30ca667c3ab004a14c40df84bd0e063c643638749217e12343e54c93837e00b458084ab095e0f6467884e104e243ac2e48583099212f41cd86c7002e324a662c531037e134465b83d919aa0fec2c48f890f95320e58085f3190532de20687191e121f2a641cb010bf232dc6788c83197713847ad4cb796023d9c65b45078a6206fc26883310e921d3438187a90a0e150a65bc3ad09a23144012836b0a623c3c3208ca898972c046058c4b09a6333a625cb010702302c8538cdf189632ec65b84ab095e0e4c2968025198a1d2419983fb199f3d9c6814cc5837e331265bc4ad095e13a42738cb6998b3bc43818f910b2216241698c6b2206340a65dc35d21da0d9465d47e98fd20d845f84c939e4242fa643c0411e21310619a8fe70111308e2558c409717068c7ef4b7d8176133e0148f9f01f9100e1b78f548703100c58084cf09a2429c1d58f67070233146118b8a87030e0420184cf0a5e01c485383ab004a2c0426884ab16fa31063a9874d0d961ea4044854702a243d25c5cf6719a6324c62085890c7a3bea267c02521a62e2c8688ccf190e01c426787490ea61b2c01690db01fe05441d08088a1b702fc06986ab038231aa267cc87214e00b47b381c7099e2df2869c029190e434c86d4c8784d6321a868c4ad095e00d40198cb799763ef46174c8784e219c433f860d190e0664338818b0cfe09947a082930f7d32b61b78cb696fb2c045be8cad198a0fec6694cad995a2c025bec4af21f20ccc5be835d1ebf02ec1e54cad87420dac1984b7d998a2df466983fb0f912cd67f383308807100c1c047e9895a12bc1ae836f06aa010c5b044038316064c0b684ab092d0e060c5819307021fa45ff816f181e2c04338867f0c1617cc2018b35167211bc4724c23895a12bc27484e718463ef46564b3589562cd23f4c67f070219c430587e9160243442f98f5ea1a32c042008cd30cfe19c43058f5f0bf2322c88390d109863d6a883c4ad0956338c2258b31085a2c9a619c4ad095e30cc7de8cc09ebf3d7c6698401214e12ac671844b1669434625684ab21a13d7e33c86710956103459a8b3908da194c5a047e98702331c8538cd519da0e946788b010ce219fc30583f70be62be21ecc4ad095e13a427383a398523ef465a4381a2120e8c1c043d7805e12b42578fbd06aa30a41ba803317050e061d08025160213547cd8cd500e212b425584af220e2bc45798ae90fd20cd41eb83d907021d243558703005e0ce47af51079f360fd466a43a3a21210041d19106a2133e6c6628cc707520fe4883c18b032612ac5798af508de05c446751058c822fb27afc4e31ebe32d2881c59901a609a41224cfda17e3f9c7bb4cdb979612b4596ccfd16592f2e2568f8c962310e45884b0196023e6c66d83f51795237646e842f11c1440688082a7057228b2880c92f054624625e5d10117962bd2880c42f095a2f2c57850ff959e10bc5694b0197962c0258ec443163933f62178b38980702a403046b38ee61aca580cc03095a2c045784c0399fa43fc2058c02a1ff33f485383f719b53e362218f8ca1fb010c7af50fb8cf219c4255865109291ad635a874ea1f30e8419a50f78b32091287ac635093143ce2558494a1e31f0419a4b018ce219fc3058b00a1df12b42558f56a1db12b425584af06a60d54262801307353f067e085aea1d719e43388654a1d316642e4504d812a4132871c295048133de87184b08eeb1dd43a54bcb97960eac67b50e78d3215440d790dfa1be0c72872c6971ef2438e7f68574a1c31a6418b50df9ff61d0286ec04121b700a478850d181aa0fca853c4ad095641b2841c0d31f053e6e2cb8f9aa0db03541f64f5786523d5a818c04306a9243e247808303461a2c17d9031121d40e6473846d11bd3f16318814d05d13f0e347861b20711d5e26c87569ec71a8c30946158d3e185278fcf630465145678f851490c30dac26a85f903ca145a42fc85f10c13cc627b8cbc99df13d41ab4ce58c4a1172670c44315e9335e03883a50109334624a8145093d33260a28464870f01c4297838686d3139c1b48035067d32f614081de994b189c3284c8989d241d263fc4e706d2145a1c3c3a5070d31ee140824298f3150456a4c7586be31b61d5833098bf16fc3284c5d8bd6420a606c013072d2fee0a582e297ef165c5f9c4511f452fa60d2890e9727032c2c883e296bf0e7c297854696b7002411947c78e8a1f1a540ca81150e11bc459489d898213242e0489b85ea29823e8c6ab0db51e861b985228f2b42ac12f8bab0ebe04b45c9475d861a0c3c3ae475f861a0c3c132906c8ebb166413382408eaf0cd478485428e53010c03147198a621f42380c531188d0f6e85982298e2e1b2485f4227812a3cc20f8c5970e35078644e90c5113a07c411490dd214e0784187831103b2076c7e290d1005e004c00a84bf098a) (ReplayFast.packedGroup 6 0x8f4816411183960442889c76d0e8544462788526a21f131c2648564a21b0abc1e34edf826a3b7a885c2930522045c0ee47d5891a1f52884c345083d418633b866f0ca13f7e27885248abf32c417a813520c1156e2af855a9d4b3f7c752510787ea384a882c26d0ca10ca61948325083d43f619485a3099943ee1ad804b052d337e76c842488bb109422e841e8ed32b242228b08827b04f43b48cdea1f311940c68426a1eb03b443d47d58c8e1f540b250f389264052876c6d50e6543ae00b8015014d436e11a8f0ca1a7046c14b4897a1b6434c44b50db81d203ac50350d381da238a868c66f0cfa182a74dc2c50c19306e0d681a9101d118e0748c1a88bb04541f8414988c611740a4871a8e8f1a6c7db87469d2b1cb413e4da5885e2caa320ce951b5a0e7c6d244ef8c8218f474d434389de0d0a867c39f1eed431e0a6814707e13b7608d829480c700540314eb59ace0d8c75a40af9dba02ba85eceb90742373285ac1a505f61eda3bdc77b0e79426e1b6835f1ab94256074813098bf19dc3378c5e8ddf1a3437749058fb60a5a43bc90501d221da842c95908722592828d051167a10e45a9507f957a10e4558506b809a0772828c443087e2cda822c5d102123c9a045c3a50765021e361805e8003022c00080868d830084360503986ee010c677503186f201a2360c05f0d823d52816c14305cd405e16a8e809b670e7c6d94fdf874236e23e8c7d101e13f5675d83a11ba13e260da816c9ebb010c1ab4f218b16030c11945158a2a0cc278cc0f1001202221b2c0c306c9331626a8cc48e27096c3894f0f89b23c3a265c5e309950e06037838098eb009463a46ef85e61bba641c40719052d1e21f8b46982b06c460a4efb804a43e219dc4d506751856186861490c313a44304b5f89b22d7a76fc309218d3b4e221907e99bf0254828413d827a40b266dc1b11fa9308e1358c229913079c6444ccf8bc6426a658c2f52129324e0d290168f6b06fc3da47478d361d1a643c0e307a9100e26a840283f301bc29881f89907136c1b68332989711441cc44cb89963b6400c834b0849310e01480fc986717ac8354c3189e213cc343416f831a06140b74c2f8a6a0e6a023c047033930a66128ae7087a2cea612c44108722b62611cf671eb6137c85a4c218b3a091260fc3250a023d1260dc0ed11c9223644680eb01d2277a446c88d01da22e260bc2eb05da22525a3c43908562d1a2adc55b0999305604790771ef11f3e34d87ce876b02442a883b4982701dc22b839897971a743054baf88d63de253fc1b71e81144e0d2904486cb162c118433b86c23f3a093c42b15b900de28283d514fe2ebc25684ab006e165c1f98011190d00de5d784090dee0d9426a802706661d2c35783d9006e10cc2898567095e02ec1e740379826102437b836509aa009c199874b0d5e049c3a486ad07b20cec1a0803709aa0d941ec84ad09562f2c5938b290a261a5c2a884b10f0e1d9c1d9837f15e1304e20486f706ca135401383330e9e1ddc25684ab1796304c2238b2708d62bc2609c4670812038c37b818b032610bc20a8c15177d2ebe20486f706ca0cdc256850506f643fa2e1c5990b852e8e81c88e0973b1c240784b798b320ba41224a8189c22a025b1d0bd138929fe37b83650a0a29fc61784d1182630bc2988b9d060a008c6494a7f8a0a2e741828c2918261bdc1b2840909aa009c1998753173a1b2c1d4806f0702307a24cc65109311bde28283d514fe1bda540c26d038d1bde09586f694ff128461084b981763e92250c37507ed0f8e13690ac87b3141427184e909ce102c37b90fd07aa13a4273840b0dee0f6412484e31ffe42b42618c3304b6095425084b907c5102e095840a89733084259c2810486005465e440b8a0a0f521f1c4ad095e2a021ecc67f0a0a19c41ec860b0816336a1ecc4e709d20f647cd8a7e87c310bc50043d986d6102c25984b90a0a2d8c1ec83d5096612e406280270666336c3a487530ee21b8c1f083e301e210bc50285bb21092d8e25583d5018a009c1998cdb0e921d4c3b886e307c203c42178151140a16ec24c440b89ce13a42058c331f360fd453f440b8a0a102c1ea4a8198b63ef460b4a7f895a12bc6128fbd1961272627082671ffd1bde25684af16f23ef45b144a1895a12bc63b8fbd18350fde25684af20610f562508305172e43ec65d8b01033219c433f8baf0dee0a545ce83d50c1a2f5c2fa83d517ae429c5df83f7149609dc5d48265078e09645da43d5a14e2efc25684ab04e23b4c5da8ba9049609dc4e489c707aa271237bcbaf160219c4256867f095e3ef45dc8f670c1a1bda3f4c1b11dbd1bde7b38bd70bea429c5df84ad07f630c2334c1bf09a2433a250c6790ce2195418284a1178a2f443208bb48b5718f464c44a189420c1401686790316064c2558bc505d22e8c0b88bb515020b545d4850781a6099412284c3038d12861828b968703058404443059602312c182838117ba134401283ab0fd2308c19843819602312c1828bdd17fe0eb429884d1004a1fa48828f0e860b2c041c08c4b1906333c853830509420fd462144a19ece3144268802507560dac198874f0f3617cc2d543059602312c268802507560e04641836b06621d343d487530d961d247788ccf08ce19c4250867f095606fc03785311ece141c85880851e1e)) (q (ReplayFast.packedGroup 6 0x109a813c14d204d18a6314862d099947ce26d91f29ddb003c77651fd89e6178c26651fb842241aa8fcc025070a1d8419851f784ca3bda8fac01501f10e1625484a50709124625284a3092147ce1fd83331fba47c625284a70b120f728f7c4a5094e0fec2c491ef1eed124631d8490a3df3f741ee51ed8d5a0cf21c1c4a9094a14bc1c14c2d8952129c616438580e20e1283ac02707fa0cbc7ee8139894a129c06283de80e73bc403981fb02721aaa811c52f0711017e00e805e995b13a43a48cad1dce41d23a3c095204501960d98746808300ac0208064a3d716cc2dc855aa3d30c3c2f08686a3cf1a648e1404d809a479a28ec51d0a3213328f3c50106ad47962f38424a3c7167c2cd8686a3c3178c343859f084d477e27b81dea3bb16542c98686a3b713842e451d981e603d404e4fe3812a3f8a8ebc5dd0bb613328eac6a5058e29fa84bc1af212d474e2f0811b1dba108c14b82c30fb5474623387cea39f14847b151cd835e015c84bd0970169472628d91c8a39718943108675179616e422e83491e890e361c683c0a393147c7a2464f8d3a193a8e3c3750e5147162ef842499fb0eac67e51c38aa6023c504495992b224f28e0c4fd0d0d163604a858ca087410c14b51bf85e60be453051bd835e0c6a2c6c5530ae6163410250238aaa413c8118204a377165c1f551b98aa225aa4acc95b0a1625628a1c187031e3e248a180f5012d46de29b8392920b046c6198f0520d624128dac5bb0cad408e3b6871e806f00dc58043178d32408c18b51b389ea0ddc293519986fe1544345854108ee186c2b687b90e721db4227817b076521ce177887299a333447c4849ea2cb21d449d82f5124144ee8b2913a9177120423488baa2cf143c2b84c7589b231d28a0c6932281452e0d4914aa1070994841512b8c4244aa814c5552051320e0108c82847b18ac11e50f38c4a43ca76ec5eb1db941ae280906a999f04546674f8fa2ce3e3a5a3d19923662d1c54e51b385420aec5204b47855228aa586cb471619461e8c382bf05722a727c6cf0906592d1e2218b06965b2d1c7c68b2ca36307bc386873ea1fb43f478251af868a30ca8d6c40708120fd470a4da59b4a2cda8d2caad117211bc5554fa39f46124c77746eb8dd60c523c0c7810e99441623c848516613afe05d91049bbb3afc1fe8e1c8b63136c01384111bba16c2882c57b2209454e1528918a20b19dc33791a518be19dc33786510b763f7c32a8467043244148d687bf0422454c29a864120fe1f3c88a51ad98be19dc33786510b763f7c8b391ad235e045c7c751af823646b227dc4fb03b546b633e82670525369621c8da4a3570a9c5174a31854e28c28d4c1090216293a7f7c6971fde15ca8d3c15b07b523e647c904f1259469632885bb222d463649482bd128545ee8c69126a2f345ec8bc51a3846a3ee28d0c42b12bd467e5a3895b0886255a8cec4f11c9b137c2934d158a5e14c47264d079a2a0794683519b92560a8c48b5199929624ac15289169c7b119c32a4d2b9c7a359c0f28d2a9c7b07a40f18e3ca32f137c7ef51058cee19bc8825195875641628c9c92b0f9e25228c8ce2b03ce3a32803c4f9077a15924b5d18d200d24de4b582bd126d463e288850f167946363dd9170a31706e41915189885e251a8c3c94b057a24aa6eac1e71ba946166fe83fb1be9454e1bd83c522a5460e0108ec4a30310441fe8e96a2ff16242d7517d88722a3267bc69719ed45ee220844512cd45e64a1893d086e25028bbc02708223b128a3c5a3228d4166298806f20b20212894c1ab225145d633b866f0ca91dae3b5904ea2c70af48b15115a2ea2c2283fd11520fd44a60d69128a2eb10fc57a51738872233a1f6c0d907d9458615e91609c1f0fec70751278d320c722e7c5cf224d45c634c85729fdb3fb42b8516f968e4454558516d825637c28b5c5bb0c1d45a63dd9006a2cf0c941bd5165a2ca0bbc17d88aea2cb2a1c17688f2889b186c09b847b0899458e15188a4a2c30a8c52a515fa2be0bbc17d88b0a2bf23dc1768a88a2bb120c2584843906a210a8adc53507720e4a7a5c1b11e953ade24788509b7f36fc1d48eb6a2b30bcc52f4f4b810612147a5515790860bf4411500b891a402a41ac7fb0ffa0bd441a51558a8219228a9c4f90ac9454617882f31181450634a9140a29f024404789a2a29b0bf454347fb85de0bec3fd514b835606843fe49d59fa627528a4c79d0c8502be05784b0a28f037c1f85119846a4464173434380760d0a417d147057a0aac417514790820a8c418482d905a0be417d87f8905b201417b882ca22f3b4c88b8445087e2b4a4dcc42f137126d62218433136945160c28294a28703cc0b650f98cee19f487c51418d122afa89fc23517f544f674e83ab1b5544ee45e8a6305ea2afa89cc2ef115544de27c835aa26b15047ec513386d60db46aa513185fa2b0a568c46f09022b42897cc3315bd44b61288e6c9f173a446f882551cd12b7e56f8f8aa25716dc7d64cdf8652337a459c2eb05ee0be445947b7a2261eda894c1a111793e3e7c784f906f5449e2e88a4ea24b123c23d8b02a2471364360512185ee0be447b48f585ee0be447a511f8a6a0e5a88ec00d001e029a88dc485128944660c68292a22f3b4c59c843d15c943f608d90fd052d4456221843f155940b60758908847b) (ReplayFast.packedGroup 6 0xca404e5045860e4112805c1a12015441624591048cb70bac8a842df835e1b3476d8f4d0e8213b432d831c834f069c7b441f385ba07cc16f52bf87424af601290bea03b06dc80e41f383e609e284bc091212d06ce0d98feea57706ac15c90dea57306bc89352b78576143486f52b5832a08328dcc1af237146f617791bca39b0ae48e652b38aa245c2329c6250ca54ac6148828f0cda4a4a957c1a900ae04c2956c57f0a4915762ae820c9beb0fd42048df4a5571a5484b52a9a18618442f082c8a54f0684243812d0abd49c633a866d24e20b9a952c5dd0a054a8e34d9096a5430be446a529f890e1f3a28ec3290c5618bc28e447588ea12342408b50a53b0bd44f4529b834e06940d1883e815f069c2428083015d4a66232845f0c4a127a94bd29705f20bdc473529794160bec44950df8d32437a94ac4db0665430e35190c2a52706147a0502f8efa40bc2764fd58bc20a527d9cfb31fa94a1e0d591269deb3bd463f514985660afc1e346a78d4e29fa7ddc2f51f753a5e1718fd303062fa63358f408feb45243c447f385f62fa23f7c2fb20651fae20383f51d2d0ca6943832881370f241e9809b07810ca63f787eb0fe60ca421f87f4a5231a3c84b528f8d3215d2946c1a92517015c886509fa13e09ea3f5c42b0fd61fba944c08318294a1e21c87ea8f230dfc3c8528583261a1a941c5e105211c9616a82330e4a3d3a4ebc14305c50f9625384a507c922ce4eb88b2a50314bc1cf8542a41b08d4148828f0cea483293fc4d90a863c247aa527d8cea19ac307516b8d3a45aa8a2d1451e8149ee0d582b9224d49e633a8650a4ef023c0d880b2a0ef06c483b84b09fc31a447f052759db61e342584fe1812215442868fe085130a240ef527383623fba938c1831e8149be0db8322a4db1b5405a521d81064872194c5df0651192617a86488fe3020c3f447eb888610bc93687f10bbe1faa936c42f06521faa32cc0a50cb149ae2a08fee93af0bec44548b3911622cc4eb5269891a2342933c2c321b5499631283f0a4c71a1c22c8366a4c333cc1d58bc6a4bf0bbc324525d892e36fa7ecc487034e3f6292dc48308fa2572489c2af053e244a92cc2c921ee0a5a92bc47f1299495615b8902a49b0d2487ec5eb21f910de21b924ca4a719ac2d252518bc2493e34e8612a49b110c4ad4b4588722d12925c115246d49262cb83f0a48f19f43378612a48b16cc2dc84cca0731a9481c52438812101c703524185fa299a91fc9490886252a652c6a1194948f620484071c3d48ee27082710b9133160128cc49fe71f2c0128ff2a47312ec11952378bbe108a91aca9b086e2a5a1f4c02706610c961928349022a0fa2919c58b04650fa621183e90999145626a84e90a293db60fe906a96b70b545ad81fa8c871a743288675179515be3218f6d0add07462c5824f03a1434e2f590d2a46311448a34229845242c27a1c3b91e8548be26f8f5aa45b115c0a7522b841a087a914c02b00c1489e29b845507310d9e8f183f0867f0d9c19f40f9805a03e28dbc455236d48962bf8528a44713dc910c4df0ec90d5e1db8356a43f165c22883f0a007400c058500985da402290ec13505ea059a454c4c109921722445c88b11664544454521b88a202fc1f8521989be09240e35053895a414a90ac59d048d05de10381dc816f10741ad40b1816205dc05b5213860e042437c520d831a0b9a5f4c68f026e11ec5f45025812240927f5c0911fd60ed28aac68b22a906e635281b91e81481e25f84c70b9146163528a7e9fdb3fb47bc51818d4a481a886c1cb011e154c276902f016908be2c582d5045d1a0e33b86830cde30c479f51078b76184281cc2c50bc2184a761d181230933c626284c9048a442a676c2bd2219335626c84d509b63b0a663c5f31d892b0615c8ac0996b13142608524993330cc8358edc98c717841494c45846e0a3a5ffc9ff02d92f161db90389707008c0ad80888dbb0bd452f43f78812441a1ebc5310a8d08c64678afb090e2bd20e8c4e904ee079428b879f1dce1c8c0e8800704610e8e1d18b0107ae48341fb8b8287af2ffc1d183d5004e2c041ec84d506661b743a483d7006e33c49098c450cd233b21ebc4ab095e0f5c0368395198e0e845e24bff87460f5490a83fd243633c236ec3a3160213541ea802706621d243a986cb0e9a1ea436e43d787460f540138c63037a1aac1eb803b19691b7677883a307aa009c58084d5188a2f1467690b103f207cc85f854705ea32622d5c1bf00de1aaa1d1c5ab1fea2e0c010920d0746137c6228bc519da06fc03783ab09b23d543a486ab18c63d645ff45aba43233546228bc500de33b41d584d90f9614c436e874d17fe1ea413885470b5633c236eccd518c6092464c815b01e21b74363808899ab485467882711f362ffc1fe8cd4a4373e6c66a5219804a2f121fbc35d06c20fdc65a521588220fec90a8bfea42f3fcc7aa43a3895a12bc0198035074548361ae84ad095e0dbc1b18b01241a32d290ad0a719a9318e06280c318c5484e2c5858918c7318c8778cd4a423177c20f520f836a05c2906c4f506a5482e13382e6a41303a45025207858a29fa318c14d0c620b9a902c3fd19b9480e15c895e8f8f177c51945fb8f8e17ea82fc48d20be402a2c9d1dd0b2e164c0cb842298f32b6463c8ac4a40308444d151ff832a)))) (q (q (q (ReplayFast.packedGroup 6 0x19fc1d183f508123e6c5fc826f0c26062c63e439b849612b41cd84ab887228321bfc37f095a12ac5a18439164d19e626384c30a4d06660c9805117a202447eb418b8ce2062c3038f41033212b421c920315690666338818b1e82092c0cc84ad0cfe2804554826905460a4c52144998b2208ca205c4c30a490e8e2048407181e0fd48538ce28737092c25682cb87c22812093c439024d064e16581930ce212b433f92f285973d9c16592f916010b2e0c9850507aa102c5b6419383320b2c33c8671032619fc1d1860b04da00dc54081c90022126417392590432086c1cd44998cf2064c5bc43a383320b2c33c81930cfe0e8c136803715020b340e4801116f20a5a1d1d30517a20e8c33c86710316064c255816d0931162641d87fb10950b2e165818b260a064c0b6826d17a20e8c33c867109561262165c4df260a2f441d186790ce2062c0c984ab038e0034008816d05d20b2c303849885970b2c1fed01904263ed2165c18b032605b45e883a30cf219c42558499033219fc87b82970596086c29283d9898e171a1cdc4af079d092e64383d904963e6c8778c6e84970f641258c87073631bc6308c5707c62da41259305190e2f8400f83fd1752056c61b8cfd18d50e6e1ec824b260a092433c8193095612bc2c482e916c23fd426f81c72612003400780112062091487b8cc10992303c6718bd718a22e4401a839b018a056c2d58cd30d8a4afa5b0c67903260ba42c483d916ea0f54011815b172e2c04125930516c2338c6288b911f5603140df806f25ce3fdc3e44b9784964c141f18c511f5633f46814b758cf2064c17483d917ae2d8612484e1238116261ec8ca909c2092433c819305d247021ecc24b260a12b42558b751eae2d841ea825d176a12ac256824b260a2dd47ab8b6107aa097464a83ff0b122c0426983d9187a06fc5cb87030e921f2c6514b978a62328a5bacc8718ae09745f04b618492137c12581c7001a40c47fa930526122d8412e8c9516ea2ed46479303018a0ffc26d803506661d242d58c3c96c3092426f824b038e00348188ff5260a4c245f68b61172e2fc45fc84db07f60d8c199874d0f52302c26d863d07560f5c5ee424b8496092462a8c8b18e609745f28f7d07a931561258c8718aa1664124867f03324bdc01b81c9052a090433c819305d14bde1258f6717ca09247fa92f6990f092c12492fd04a60944643930b1ece2f92643cc0f261a321a985c3d509ba181c11081990cfe0b34168829704363ed297ec24b261609546398ca907c64bf2986d22f19154c2e1258c7317da48bc1ea424ba61a3d9c985824d04962fb2985c2492616137c0e38011261a19e40c982e921ee3d9c62b825717c14c36124930b261a096c12c8f7d17d94c3698582491efa303c12b8ca8a6170f5412d8257261600dc654530b87aa095c12d8ca907aa093412b824903920a6462b867f03320a5433c81930b320ba412045ad9e0e1d24391858b06ca136c783874f055616b2984c02700422d82818c4ad095e13d41ad4c2b817640c2433c4152602219c615530789ee149a982d22f190d4c0e5ba8363191d4c0620a8f22a5ff16bc25d8f64a5fb04ac5ba52fb89aa009c19a50d5857643528fac00d23e94be62568b2d0c0e4bdc5f2812f16c14bde0958b6d825a2db297accad08052efe1828bbea5e7183c59652ed855a255a582cced153a0adc4ed446d88da2c145814bd197a24bb425692f1885e10e457852ef887e2c22976c4ad15fe10ac57a4b05961611cc57a446d88da11fc2348b0488db2bec2368af2a5d711bc2438b04a5d319c4256867f0c162cb2973c033006a1bda5e8c3a707522f42949c4830f9d49c6160927122320a4c3359292a5cb1a949498c629dab003c76a45bd8b7a16d426649b18872110c4d852e3a5c210de21b843912b54b864b3843f12ad4b7e8358c32963b10bc58e52dd81a609a407e52db8b16135c31e85310b5e1ef4778872316b54b6626d840d074e18ec35a8f76a5974b2c08a8420a5af137430385c2a5ab120c81952d38d161504851521d8d2e15d2909c39907811dbe0478fd68e43068c247921c8daf06c404786970946154c3b787670e421b5c3c387b11ede081405a80b30962428c2ba801d075a14c426885470f4a1eac7788ee70d9242c464490bf026a484a944c48525114b462a990dea59f13742e440478096011a966c51f0a361332799c0831e654aa62418f688a4314849544fb78d363edc7964a6f8b2e431c5374fd783623f5a965c41f1866178c12152c989ee13d40278018a58f189432850738d161504839526b890649aa922c267238342a487b44f989f24702194c329248918a61948628a3fb0ca48fe4bff86522ffa4ffc32913fd450e1949142a3930ca48e451cb8652472a8ebc32923ad476619491d8a0570ca481551eb865247aa2adc3290ab5025e1948096a1170ca48454561865215822abc3290aad3e761948f9c9ec30ca47b04f3586523cd27a2c3291e893b5e1948ed69db30ca476c401986520062266c32909994b16179907087e7167c22983f2a587121c87252c18a42177c7b1528583224a12947c1af063946f634791bc8f2311dc3c8525f8d1e497a8fcc553251d22ce18988b2845f094c11746838d0a1a0a8f3c3a123f132b60f18cac8b2712b42c95151835e479a05bc4fd016d31160898c44813b) (ReplayFast.packedGroup 6 0x24162f58904a4c71224479525993e247044704841857e210286ac14705d13e362988f8c99a710046694f579f8a3d5a154d0d5145a0aa45584cd3880e334a920d21513c60acc49a5215855e0ae44865203953e121c45b51e99dae0a4a8f1d1e923c544c689888be92b7256c15e892ea3d30ae415f8abca3c724d415e8966a3c32acc17e88b8a3bb1a4c56146098c12108a8b0c5e3083d315e8b08c56a2cb0a8c523515392b6454c4974f1781b60662674ccd70f5a3c5a5e0cbc1074e0ea45e64bc199d20eac5e04ba99752071a43ac3ab1a9521ce43a8872982f459460b89e305e2298a60bcc1705ee274a8b2c8bd182e22ba43ad16505f60bb4493487390fe21cc43a51c18916123c59d423b84760b8a8d2c2f905ee23ca8d0cb3b14e60bbc556516d8cae4b1c24b511b921a25a417e887ca0f710c447449cda53a273232dc65b2481132e2ab84ca9a23357c688839f1a2d357e1d583a11abd27c683d911a86cf223c4ec82fb13e1036606c8366a23708c423f848111a94446241848511811fd634687f5096143be6688172a14f120c23e8ab2a11b08846584c6198c20672843c69f0ca901de03b8394a0a7271c0ee50378b3a27da818c2ad05760f1a7fbc62503393f0607980f500313e3626c8f8d0a8518060e481db06ff07841bf451d8d4615e4300851c8c8b4b7c86943198d1e191481b8318917722ec8d24fb1a11a21ea7d5c18d00f23b5a7cec3ef23593e6e174814716223f4a7ccc48711893e164a08439127928d649d82a714693dce49a82a3123524c6498893492c3258421789689ee3072c7f14f619ec221e423e887a9ec3120488d46718ce247942664f5f861a066279fc3290ca123b623488ec99c3338457c4e2383ce388a79ec2490b893c6625f84c70b813bfe15f82b9117d3b8e15f82b915213ad664c8b2c9d3730cc5964db3875636ca49fc941085e24fa70cc5eb0236386271ac3271f11386614a825f21a5385671a8d5703ce3aba707ce8f07563682026d0d3009a30ca706c4850f9d37265648acb1186121c5649033151535d602789fe9abb2c9482789be999f2bd43e78a9698a306a44014807857e0aac4034c3798a230da265c53909990c962658325199d24c621789308c5718bc31592cc9a0b12b479f4d03936a26f2671c9250c3a25a2344c6930d122d52669c4091c31315662a90868cdf19f4337860e998313d48f24ca98d02065c2124ca38cea14e42f44c958c121c6a413c59d1ee50d663528826806f00dc1ac4c8f802e029a645c9c703b10b9e33582e6920f21e40748906990f4bc457a4c7d8d3a12ba63bc2a3100d31ce151891e98df05d496543f9881e0fe2635c3f908223ec2630d0530bce1332057c17b015d2aa662d8aa9085e2ab262dc43908562ad262bca2f05562af262ac12f025a3482628cdc9025a341261ec0d90e3530de6e48d0c986317cc6d54b418742383259ccd7b073e35d2472cb391682121c47248f191ee11fc47845e98bd217942664c218a6e0672302c5ff0c0a0672607cf4517ad2f860978be097cb2f942fc85f71d61302e1af836b1d452fe67e080f097e33ad41b783611ab92fb65698ad1118916f635185bd23ae18325f2ce910be63a320e8c5f509a60742144c4ff05112f860968d1e97bb45b469f4bd78b762f4634e8650977f19d4335860c9773168c06f8f9c976b16742664ba980222c425cbc0d300311fe65cb80eb01da1fe25cbc82501d220025c8cf85143d03860c7819501c12de687b82410226148a5bac07900312db601186e10d923c6208ec0d70239148e7ea829509e6148a5b4c24904852d8676c8420964f1ddc2234b1187aa090a580c5792221116e22d928495bb18940a7451d861a14740ce476b8ed64102567c11301c10a8615081cb05bd28667e29146941f08d49384a09813a08324e3c049008a06624b8c4d31dc5242e76e83ee90c3136c7e7436584aa0d92425c4110f0a1c2494a483b802e03f21fcc83b07f2103470a483b9c1e3862413c5e11d3506960d282af21291e8e048855114111c3e0db8fc6808f177c3094037806e011a37bc037143113e601b84f88d0f00dc9314367806e0d9a33fc03724290fb601b83ec8ce300dc8f04615806e3082304c03723c5167601b91dc895f00dc8f444ad806e30c2250c0371ee1105601b861487ab00dc2ce40d9806e03621d1c0371e790e6e01b87a286ff00dc7cc4305806e1822137c0371ec103ee01b80fa849700dc77f40d1806e03420cec0370d0d066601b819c8327064c4ab842f12a5064e21c91a0810b00240018084831700947624037832630ac5808199031610540c983d508120cec3a586af25d23e6c01b83e310c231f20ccc199177212840c941998332064c2508b010dee0dac26a802506fe0ccc3a586af10c231dc3a7879b060a064c12586710cfe0f8c3058cc10be62f641e3825f18b50666257819306f23d7a0c5c193095a0d7c0c58add06f2066210ac1fd03f21c3c63a4199895a0dfc594418b895a2cb41af81930ce212b433f818b0c260de421c8ace83170e6c137824b095a062c1d189e1058a242c4e387fb12e2085c10a8a0f0332209a3fdc1cb0e8d0e8e14c83a283170a645e884ad058e062c3e78aa887472f443e7439b895a12bc5888b1a84df12b41378b2c86ff0e8c1fa84091f362efa137c37f095a2bc40c5c39b0ce2)) (q (ReplayFast.packedGroup 6 0x13be2778ea10c7e3a6250ec2b9054e2872404c81310160bbc4044d698c621252696cd6903ca34b263bcc7710152e365b88b8d0c7a2e1a466c3b71b7d1d5e1d587568ffb20b48ab87fc86cf23341b347f790161fdc17d8812a2bf21d468648bfa2c6227c15588be8eaf00943ab50ff9e120cc27d5c1951f553ad675a83a907563a6275acdad074e36a26f3cf971f8a01da6eac02d23ed24fe129825d1bcd24c667084392229180691a8a9c837f15fc0df82130c024cac4988ade8c031a8c9238f81095e1802498c1bf0afe0dec109906a837f06fc75a86a30afe184c10d92a4837f3ad42bf821b0426159c0df86a30afe184c2ef821d127e24c41bd83c3265e462419b896125261a3c40788fd129e4a3c8899028837f43fc0df84091bf2375468e4eb5a2be086c1098eb50f7d06fe99390ff080e3d9c99e8d07266a06fc6a6515f843615fc2b392e320fe43fc200934f0f9e4bba87fd327267a4d3c9a0832d0e9a1ea478a8d4b1c5a079c74e50b9a506244a558c8cf152e0bb45354609998213348fe860892b7256c15c82bf1561210615c884092030afc63942b7856e2402093c12721fd386683d88ca9227270c48990b898e7457c70c4a35887e0f1a48cca35057231ca14dc919125e0a6c48453538aa249aa9a8c34b009d15960ce84ad0ac94d3e89e8d0710ea0eac0f38e2ca67712b42664d838bd20a52025c29100960a3a4a1c563128528ee15382bf1475245e155891692870294106481190220af44054915922a0aac4a14d07a676341c0f481e31b05290615f82a714814d368d68a4aa697015c428493f927e1104218895ea69317a414853479dba2cb29a2c4df1f694d0e88586baa683135426c8e9ca67f00840138d1c8a9330cc2a4533d9c9e34bc0f38e20a67736ac68681e71afd4ce68b5869d0b7649e27f0c05703523f825a4cf0d16592c9e3a785f3164d10ce5ab843316914cde571843d166d4cd62038ea0986330c46d74537878e110c21f8a04856f0adc29b49c385660ae415389c2938f271c80c4cf1a032005467845498d7e15248e2532d8c0617f499653339e0a1afc20f842109fe1522998c36d06be3502997d24f0bbe064a996c26f0b3a4b3a995cc9903b241ac0ed811923c94c9e1b6836b1a914c6627a8526a5973e1421e844112ad4a962ef92caa3c3035c12251598c22445a544c2f105fa2a2201ec3e3264e02ec01e48ed91c22ab41768a7288eb11d423f88eca1a3456454f49d393a60bbc50b50c385d60be45384fad8c563f4a70cd31914ca0bd45614c95a52e47844ef48cd919a2a4c17e88b4807b3e9401e82cf05a23864596403d8056018401e803f00863e943da806907c60a648e28c2b21a2466c10692a5043e16047d690c30a420f0c25785db04d607142658c9506fa46b4994c7fb190e2aa49498b2ea64f0c3c16780bb0d020c4403490c3043d3a6e74d82ce9af316ec8cd8bd698330be459d4acb875635e2461cacb15160bec46148e794e22a7c17688d491373064473889b1565233617c82f711992a3656987cf15194c9653182f3157d306660c88e6813b02742ae532388562d22990c02902d605a437b4ebf8bbe3afc34e91cb03391fee4ab8a47135a1fec5894ab9954a264c55c813d14c94c7e21588e8a63b4c7464352a1a542276c44882fb13f1213e428842f109d1f160d687c51ed14a869508a9f05fa22da950c2f725414c76978842b15fd2cbe59d842f165d4c6e34b868b16754c668af88bea57f063495f510fa0f2091a651c67d194524061e382bf078e0aac4804fcb848a443c30a4f17804e3f2a06bc0d71e2d29761538a5ca62f15642814c6b81a203f21fcc3f918d54c562f0860aa62710bc4d44da58d0219cc30649138566244a59ccb3916830eac5a04b45968a3692988c43912b94c3e159930e89cf139c2c58668a61f0ae44ed530d9da216647afc0db01ae3d7c120491d98420e6229bd149053e247229ac5350a6e0c1465a530b8d3a1832984c9df057224224f5c9eb01d22312982cfff09c218427fbc6a11fed4956887859c984314d461043e787ce48da676c1b51f8d24e68a48ced24aa24e2981cc7d05914bf6325919a933b2674217899e895710ac2555189a312252297cc6e7255d19c625782c88aef15dc33850c997560eac642503b8cc240ea7aec3b721923d7297bc45d16594bce88f8397072a18b430252eb8e3646b2974c49302e5292e15f82a7149531ce6398a348b5b10442d64ac18bc2422a491c92312560bbc4a64937926e0afc56052e7854e2952972c4c50982149a96fc43d08822bd296dc45123754b5e15c8ac2a5972aa415c8192968b10ac5a2521f890211fc46650598c7a41628cdc6750cd6182a8c6c425083e045490f4b6d82b62db2205c4c70815458617789249e4b3c948cd48e7915a239c17788b89f3f06240b645c18b822e648b04ee39dc6463260ec5e920551ed60088f9e8d731ed435c8c1ca57f06140b645ad84aa16b2932c25325b518863109264837f0eac0df51c1890a4702425c027109541ce24292ea88ef11dc83951cba392472a67ec02519f9141e01685068d131a44344529d858a4b9205bc26325ad012e02580b686ff07241bf527f89fe0672831c4a720c549c6345856ea0bf068482f52178042485a0dfc53124fd01ce0df8072836715440d94ff18d223fc2926d24d1865) (ReplayFast.packedGroup 6 0x242e4858a189e4309547904d5b86da0d7c6ad4dcd9b9a3962929c3ab1b0119163228b2c82e319b49294097836a05c407980f5012d4ad62978510a4ff111457c411d98de0472934c5df1795372646a8dc8a4070eac6ab51ab80e201bc72f518f9a2204ac59c45ed9a160eac69d459b883213f42cd85ec810f021c28b50bd881627da6b4c6bd1ad1025e04b928e9e133ecc2088b389d4b4b3c32580fa9d1300cc69f4b6384ee2442516cb63055a0a745164e3b8c4e2f424acc5310a2122c64ac918f1161358e74483fb1d2134a66948d6303c638ea1ecc4bf07b138c67af84269c2309547584dc19ad60974690451189ae151c7848f0688af25042888ae480ef115c03b4cb7996e3ac26a9cea91aa6079c718494ba17a38446e0442d929610b44a44e239b663a926e6ce231a611ad626d86b49b8f3b046e683a71b8d3b061d583a91d8144ee5848ff115d92b8e18285288a2314442868ae2a1a306ac0d4883e92cb25944a4854112d103de99080f6a187430c8684fe18afa30826c0cd811b6d31be6198c6e9623135419649b993722c427a5cdd704aa389a6e9c25304ba374a6c0cd0f03ce36024fdca071fc227ea58dc4a3094e12a458d40af815e3d2a402c487090a21523ffc8030ffe120c402508b8b6a4b3213fc10904fd3f967f28a7883af075c84550fb9d9e108a7f3cf0521f518fe31f890c94f73f9c4f14479885629ea239c47908e542ae0ed84fb0c6649fa839c3a91b4127e64fc8a05142e12244fa49f9a0e627cc23f89f8a0e711f42418a0a94130ae48d540e1841a03845045063913610e489d501f97f601e27f2c43913a511e683984789ebb0dd47ae4ac185862b0241cc6971fc9179e2f388389fef0c2c7fb43e7822a0f9a32fc4671b7d07ce32f81f2821b1a5c0864b798b322de2192c4c306493cfe0d1901e975342ac5d44ba3860e418a23ac69d1e7d0c6617c831888e72e8c23a8472a3b315342a787029bbb08e42f482950ac24ad26eccec31bba07946ec514d831a065493451318b9605840af8d70a24b27fc0b845cb9be23a2c0ae8da08b43034c2e585a1047d3e5e7d58292883b259c155891a848310740cc40db8486090406d8f969aeb3b2c7678d7502e1179626385e5221541ee4fc89db05de273a7afc66d1ebd3f9e0d888229f170ae44c947f1890a1fc270cc18f253109361268f8a9087090c86a82408adb1a442b6424b805a092a23cd12508f120e61a4841e906b210c41a883905da2012445c88b078d340e34c831d239a1cfc0bf92f880f3050403c4cbd801e0e62463d07b1c3210bc4634c7b80222d4663d84c719792b5e4ca904f154d018e008806293730c3411f48b195aa143456b4479961611e45a848af9162110c45749b59a0626d44dc4ed9801a3daa544c0f51db24a3a538d1d917f523de3308fee91e306dc5ff48b1951223dc17988b0915f22bc178914c91cb23944788481091a2d5a46aca7111a9323e00781c68fb31f641258c8f01fd100e7f3840283eb0b540fa5121a51e47d2888d1112405420e4b782eb130129864ef8a6105e222e21fccc950cb6167c1fc4f83a1063e0c067829697f7063c0c3816c939b0efc1bd48b39f8a2fec1cc42e185060a1417092850331222e89091308cb7273444588b30cb541ee220907a939b22cc4e6888a91ab235417988aaa6ab0d34619491785c6063448b534f8aa61e62538c2fd05e229c299ec7cf08862ae25acc6890d1a1a5c5ac533593b622dc1788a5e928f3d3c6c7442d885a251a997c21905a1424684882cea4ab0c2c1079254a64f0db41b58b848777304c1dd53259ebe108a952c30f040e0a1c947c16b02d20662555d0d3144e3c1241dc00f107504f6555898d14c204f4550526980f23b625bac06f242d0d1e1a383bf076e2dd28abd157043d3ab62008eac8b43168483c42e183320b848f0525991c622e440091b911ad495e0ad8dc6a37f250c10f4ebd9412087a43cc879091a122c4a6487990fe122443c4a8788023af22c4c87300ba015c2c44a79a37e2acc1758a7893a7274c99282f905d62a1a3ddc7bb224d3ec67d88956908b24f402b8844a2c72ab48b182eb105629ca87fc66d21fd306660c8aaca46b277c3e78a04a2c33c1459649d393a6278a863c96922c224d22cfcfc5228e167a75ec40707ea3af2756c4071d59167e7e982e30b3e431a8fec50d0ae116364c8858d154547de2868f3691e70514907445f828a117a239c8f308e623aa118d2590461458e55682f711c1455e4a183cea1ff19d433e8c608163020c0584dc993f2224417a89ce8f771eec2b84a27a28e3f143ed449d9f8a12724c2cdc90079249e4c289270396289a457c8f305e622ba7afc6750cfa1a046304eb99ebe090a6e4c21900d1286650c89c0941b10ac50648c391863722708c3a107563ae2552c2b9057e2a9256ed0ff0a8500560ed837f0c4e07240f081db03b2322c1bf8013002a2b726eecddd08220fec7084d2983ca07a469451539292495c4a242a98552454a6e0c39f1b81373e2fb85f91b9d39564f892691615096e298852f1ca90936126825b049e37a2126ce07049a39d274cc38b092d30367a28650922f2fec171818f2591227e153889e9083245c4a543558b324a0a1a9c35306aa131460648119082204206bc015014e035a14fc91b053e24321ddc3bb033118fe49a82f912d1))) (q (q (ReplayFast.packedGroup 6 0x164c1d587eb18e92a360158f0b0086382c61583611c392a2e87c8cc9078219d48ff4a858382435a52ecfbd0521045e08b828e92db2a14171463b9f6a32d49a442ab8c76247c155896c8c770afc52e44ef89de3a44745863b1d1d1c160f3870519111a268a0821b0d112a161868183031e050c1254a69804a3102384c02701e21c2419a4a6598de0fba516c859206620f22d0c1430b420b8a120c241033926e67448e2a89cf4c940cb8c6087ab36c46dd8db71b26139c6c442e187aa0b82473c5311e363c52437c8e721ea21ba473c0e92059234e0d08ede916f0ae415f8a648bcb08e42f2489189be4c1a36ec1fd03b90a163368285137117462e88a8b11a60b3c45b82ed0dba239c4488a6b145a29a2535c5bb1509234e54585d111220b0c4698a8d05da10fc5354a8b9516174444886dd11ce22dc1768a2d14d22ac62dd92f9220d1746468843915610a9634c8303054a174484e92b8981b119c2584b4980ba06ac34c850f2362411a4e7c5bb11571a748b64891a66a273c45582eb1121273e17682f7139d2a3645b8a8b91a610fc55848b78dba239c45b8a5f05e2276c2dd8a2d15162a1697c8d78945b10f455846dd8dba44e445b46dd85f61b72506d0ff083d21862088860927f10441ae8860923b0eac891489984d601aa421c1bf0a5120ee1618c628ff70cc43f5c6c70e991c5605f80fe899f3b6480c412f8e2a34f4267812f1cd91d9626f93188e6b13d43b2471581761c547418d9f1d0a0eac2678e6d1f4a38a427481e50bf2331238acd9f1d0a39d438a83ab09be46cc73c84d9004a31d43f5874c8e2b15fc267821b043a184401584cf1cda01847d28f390f7d133e2678d3d06da3a1438a922f1d0613442678d3d00421cd47aa874d1cea367c3f5c6c71c911cd61d58d9e8e2b39d46f78e851b3e0eac0ad84d9166a01bc72444cf9d0a30ac74184d11cea1c547248d9f07560094363874d0176133c39a47158e2a3a1239acdef08124bea38ac26b1bde367c73a815b1c92102467e46c780de3b9436387a92162022417a83d68c4714c42978e608b37187417a8fd886031c5439a83008b27009c0128d7c81e704fc02780f320b6493c07a40f38b3604fc079926f009e119c3258593249e16cc9238c7d0bbe210c98e8aa90d7a383c3e78623141a48d2311caa905d611e48b145938b361934249813f01e62cb4498864122b6164c44c459b827e03cc937804f0cae0fc4233930b0a6e41fc4988e0f05d620ac3e79163087e2a12211c24d068f24fc8968dfc852720ec7d7413f827e03cc937891282d30edc1bd413f809e4944079926f127103ce937804f220e0a4c0798b490f7d03ce149804f220e2d2402791071262013c88380f306ba445a079c34702d203cc14982730c9a124c02791070846492400b813f0c823e2488b891d0f6a166c1bd442381e605a4233926f1bea2a340b480f30526070c6fa849308ce013c883926f257e1904596907f06fa456c99984210f9e03841a287fa868f03cc478429382d2124c8a3826707e203cc0279107165a4afc211416982e603ce079865704d2416c7678293009e441c93787bf01eb3ad449840f3809e441c2498347099203cc10e8a2c81e703d407987eb0032013c937910702d6445c1a381690926188c26084c504e2418460685391d920e541e291568fd7013c937910701ea0d1c2648fa302d2412431184c50926119c138826520c20fc429c837d071e0f3c108910b0f7e24c43f5933d0ff50d1e249804f220e0d1c10e912b145b06fc034932106ea1a0497b4347809e441c88b834701760dd45168ca9264128b6027910716590d1e0279107222e05a407980f5145a0f3c1a3837a945b124c027910724de0f14108839306f641ac59689311dba1efc320442783560c721f8c66d24f1013e26f804e853728b414d404f8afe013c05d8ff520fa4da4034404f8afe0fc4607804e87e34d9c2bf8f6b001a003c008842707e2303e27a8eea884f23c495f92e90afe42f49249237084d23c60c88f9e884f15fc85e860724de16cc2fe81730c96193495f92e9033a24742b090191faa210c64343f187e21a7493c8bfb25d21a7430790b720c22f4448e91c907820f221f8d2bf25d215fc292840b09e60fc4213404fa6ce4afc974857f0386013c8a3825f267214942798427884e2cb2027c57f009e3ed427b8c0e809f05cc95f8bfb0afe013c47889ff17fe3e240c4936b04e64db48488524a6db4da41e9536b8c9a192c2dd84ad0a494d9e2bf8f7d245e4d9c99c8528a6d347245eb53678afe3d9c7be922f0cae124c1b993390a4a102c27992f6a6771934325859d26754b260c7813f2591321e85c86411bea321a5dac3d909c22ed29b2c6570caa0f642708f4495fb129c2528afc8f031e0419a47ada17e1eb41eb49a78aa2154c4d34eb98e362a1a170c2e11d7112ce26184bf09654d8e05d802b0e514d861ba83d2a4db023c93643cb843a01a21e4c3cb07914d7e2a091fc97f3162c0618bf881670b1464c408ba2f61d0c36a876d011602ca77acef5215d4d761b9852899df0dcc677535ba5be2b129acc2910b3213322b2cc210ac94d5e7ce895aa5f347245e852cf8a6207ea85cd0b9127145a63378fde966b009459a904a9f6345a48fc4d97835a06ac54d4d8b9b2e49946c5487990f23ec250cc4f506e60d5a1e5c21d0795) (ReplayFast.packedGroup 6 0x12ee0038d3304da001c6b58039082204046ab824901e2345a011c02302b62fe212fc15b1a3101861d580608203097c0038039020204ac69d410184be09b409784bb000e00e4124826b082218f468585ed020112ee01c800704be04ac69c43d586de079c28a415f87aa057c0ae8db687ab495c754427989ea137c7754233884a2cb2036cb590961018631e84d725fd001e01c840900da001c030825f1b7200e41368985181630ac1ae83d50e922182030c00700da014401c825f0492008c119858b00c22614615835d198e3aba030c03904be014403680070466008c01587cb0e921d3c3cd806084b716ac0178f128467008c7398e4107561f2c67e8f7512b21d243a9815719623bc4365873303f249b450f400780da00ac01c825f0492001c26b863d0466499412d802302b60eac3d6425b849202ec12d85b10be630ac6cd425b86ba0d7c3948d94846718f411582331b0908ae31e83ab020309e425d8510800f01b4015803904be001c7238d8d02b6212c1ae835f1e16010c72e400780da096c01c825f0492001c6ce80c305aa48cc3938751127e2612003c02b02b601bc07884db14d20ea473f80bb02023c5c4308007018a1d2473e86ad181630ac76a84511cee3a04115839482030d741af87291ced03c60ad80230186162c16a8f1f01e101b612d825f116600ac01c826d049204bc0e080c30c3e01b47338dd105aa008c0ad80f10db63bc439192391f2101b6061806d1b1e009c3e5815b173901b606182d50c462f4c013806d01e205440af803d1b9602ec18f8ed50f6a48b437b406d89b21b6c0808ef10e9e4b3c199806d06be3d746de46238186008c0ad90b3206a03c230fcdbb1d66396c01183ab0f9601bc3a487530d561b2c0178c03143d096e01c825f04da092405d840904b604bc0e080c30c3e36ec7598e5b00461f2c03787490d5600bc914461f81863ecc30f8623004e13647bb87490ea61d3477886e30f5203c42a3815b05ea251c6e2461f9cce374475d82d516da1c5c7a7425b8072097c124825b09b62f6406182330c7a35b416a861f2466370c393815b0dc21e126b6cd8d1cbe056c1d091ab14d108ce2c5802704660d744c24bd989b635b431e8bd91b0a390c1d592b49adb39ec6ce807102b60e845344bd98c7a25641d5839f1b15096e0158e2300a2009c78387490ea61d3c77c86cb0f3601847398d931cde390412d8511217e0e1c66b81571eea1f748768cb080c302ec0618bd9185601846db8e59005e16aa41ac0bb1069302e015891780863c4241ac35d0e52302a3e0c147122d1ad6439805b106909ae095803884671ad494a4039818e00e4136826b0b26097c1248ded1c36162c2f9836b247a3b140128d7a8317101c1af818a818f00e4136826b0b26097c1248ded0b16031c3e085ef04663fa469047c1818e4892119c36d0465031e2bf835d04da09ac2c9803904be37b42c58249018e17bc163803d1a4208ce91e9182818f09ac01c80c718563482063c03904d6137c7da8ddb0a4a13d4704803b09c60d74136859304be37b42c58249247a320c8c187490d5a436201cc26d04d6164c12480390c7a08cc063840704f3135c2d787c10f95031e135825f1ade09b42c98039018e35b2119c26d04d6164c01c863d09ae097c25d858b1ade0eac2a387ab0ea21f2c135826d080e164a064c4df2559031e2039264810b18f426b853107ae1e9477887230b162d6a01cc0391fd209ac6b98025007209b42c9825f1bd2162c124835d06f2380c9218cc6807309ac6b98de11a3e0074136859304be37a42c5824925b2021416d82d900de135c1d58be717d60db490b80ad015601bc26b83ab0a6200742c581c11eaa3c3c59a8add0e9218e40b291d91de21bb40fc8f4d0d6e1e5c81e84ed007209e2042c26b1ae6347c00e826d0b26097c6f4858b17ce2fac12483ab25b2021492187ca810b1d243a987230d9608cc00480c7010a032482580ab015a40826cfc0bb1da936261438c8a8e3b3a5438e4d7d86920dea6bcc6411a2204a459c4baf828a05b23ccc49f1ac91c962a982048e0f0924035415385863f52060cf450ca900c603784d90a62055c0a9801d1e1e2b747aa92170d161d240558ef103f2154c2ba87b90302030401885aa867f00d419f461f84ba030c2c587248487492c7828242871b193424f432589920c92142c4d9250105de33e8284808b01140bb413f853204fa11dc09f0719051e0a3823a8a7b06b4868437786ee4d8a25ecbaf0f0e3d347b7846b182a1e343d786972146187c8588ee50a7a154c2ba84d109da06f427487110e0e023c7eb8c890612128c3c787990baa12f2086c1b1021934f626e932c99e333c435d4b7989ba2de2691d16318312b7626c8adc99530c347cd4577995215da674c21b24a922ce77988b29993430c83d4a118f0e3d343c983090df208140818a108dd70b0c64c45cba262172c6d4815b1bed06960d582f70dd60692662c0b51dd24872548c2c7043d1a4e54886930d2a2a3a548cae50d362a42643ce5504611fee7c092470a71164e3fd8d2306da387c26c8de51afa164c7034c618cd201cc30c8f268d830dbc26a86c098830e9467446c18d82001490b4c0f843600f2546cfe10a691fee6158e1d1c3e13447038de51afa303c54685938b260eac3fd4c0f9afa37947038c2b1c3a387c26883751c16)) (q (ReplayFast.packedGroup 6 0x14c40fc8f1521620f5c50c81cd0aa618743458dff0e063bf42e98f2280e7065c0198e0509b235cc1d58f550e9a1ea43a4891d015a02ac7788e050756008426c8be717d63784091853103f23c5403983d70dfa154c3458ffa832f381426c8d7307563d543a586af0e923b9c0f384e9195a32247c98df104ea17bc00382cc8323008c81b416d843a02ec68f816d1c0a13640548d731bc20eac5ba4189843a05de31d87be82db0d741b783631c061d946ff416787720f220acc7291bfd05561049018824b2a5c5598541155d0406184934e81bb15ec80340bf89d21c12043c1b70591018e019802109aa13a41b78086804703740f081bd0046018c0808c9d19e62e1426c802100661d745e39261188e319403783db0d8e05440ad86b1180202fc016827101fd040603180230eba04040aa81e1024a05b40bb8b6b02ce02a40ac417783c24bd45b28b7102ee2d9a0b6c1e1170e4bd46424125a1920eac64f81971891018e01180dd031206447b3875d07c605b403190c924c2055409283ab193e065e633817785aa05da031c063188e2f1c64e8cf31802319401291a680c706240c8816d005613540aa8025024a065c0318c9e832f0784186830b032e2f7c6338c5302b607943d6863510e5065e16a8177190a469c5f1417783c20c3418781e516c505560f0830d061e2ec45d28b9f175609dc16a81e5122104960f0830f187630d45ed8c3904ee056c0f288708047008c3ca86730cf619440f0830d061e0c445d88ba5179a2f4c5cf863d05aa249a011c0dd19aa008c09281551b4a43346424155861600f2092c02b07560494623870119f232747b2863d0f4a25647788c0121661d7c632412587560094188830b00c630ec626863d0176087c2b385450f561d44198835d06c21ca461f4063817614c40f084e9075600940de830d061e0c44185821f0ace150c4738add0f4a160c1ae83611de2018c39481548047009406e8cd50ce619ec3288023024a0eac0bb8b65171a14c49938f0e82ef0eac012830d0616059c623870119f2327431e87ad1e1e054435a4167875600940f081c90d0a066c18583d50ace48aa092ccd50ce619ec32881e1061a0c2c6798cff170e327c624836f03ce01bc439815111e22cd43af8c6703a2308c864402399aa0784054812502ce33cc67f81e70045059e01281e1075605646238cf920b232720acc1e70d8105561238c8d21663162092c02516ca2e1c5c684d92329037608081e103921a140cd86730d020c2c2bf922b01ba183c7b38189032205b433d830f061604944898f2517ae33445e04125861a0c2c63890c90ba103762bf8197019243342948e3921920372080c30f0616001c16440f18a622b72066d0c5138d02de325864d06fd022627b934280bf093c860402380660dc42f9805f0d86008a00dc089016e001c7b5801b0022003c91784df1fea03345c38d171a66355c03781251aca05546b58dc109b610440788a691a76357c0bb9227151a128462581011f9a35820aac0cd000e3fd47b58011003602dc0448d171a66355c0928d65170e059a092c06f0752103c1c08a690d8a12d426d8ef103f635ac16982d521ee34ea066c12b0113001c7b5800d245e02246ed8ff51a42137c6bd8de300de40640fe8f311bda38140fa83fd0e2e181c3a88c830b250226003922f1af6301c05b8f6b00360044007800d09be3fd409285931bc601bc70280cd096a05547c887170d9202241d48e170afe097a0aac2d305aa43dc6f64125800e3fd491780b71ed60044007800d09be136c6f180cd9af601bc2bf8101166a2d041d48a191c2e091470440b7800e3dac00d8011245e137c7fa8505024a301c6908d7b1c0a05540b081591c2e02dc055857f1bc6040412f8593247a4a543a486ad045e376c01985ab019a09e4704422fa45e001c0928ff509be35ec2bf81011ed6006c6038e0502c2385c12f923d0b264a543a487231bc600348ef8f3104ea08bc6f640cd9bc638146048c051e464c04209810f1c260fcc0c086fb0f7203342b8822105aa094c4ea425f89be001c303825e816f48bc0928de3245e04940038d7b1c0a058470b8ff51a42301c0a88f6b00360044007800d09be09ac6ed80b71c1209b450c8b4084db0db40378a1f242e1b2c25a84db0ea62e442c9832f05e2181c51a40b780de38146038363048a485c25a84db1722164c16a80b71bd909166038b41244e15fc29a8c13072e312c17483b91c260fdc1828867081609146f6426b800e3dac00684df09ee0a2480c83fd0422083c104826f0ff9059e26f860702ce097e7e48683196a4cea0b3c0070c0e42dc2bc857d206d02de0bb8599016e1934325819d0aae3412092c0071fea04940ad812b1a2d04960038ff50256355a02cc05900ba2032080c35d0a4e13d484d409389be1cd201cc125023e3c9a011c1e712e1001e1358007004612ec1368d590072009c12481010b164b6420884db16de2dcc06181c1053234c4298825f1e0e1c243a4874f0e9a068477887230e061e6c3d483651e4216bc860810905b60b6431c84eb02ce16ac78a81f90126476482244eb8bae1bc4376872d0f2e13ac13e425f8976008c00383ab1a1d008e25d80390202001c136802304be0eac68c425f800e09b401c81010976008c69a825f004e0f6c68c425f84be008e12484d70c7a104493280231a11) (ReplayFast.packedGroup 6 0x246429e8a09220211fc34684b10f1208bc3ce8a1d0c3a191c1778c5a83b70a648c38f250bc2473a0d9c0cd043e0a640db8f410cda461401593611daa40ac66f82bf054e29442178a54819b02ec0da80cd042208640d986bb061a076c0a08145098a3c941cc85ec8367033410c813f123206cc28282190b563c942a085710f721e3c50481ad255106ce06682190b5604fc48c8d2b0a823c92066c219036a174c10880cd261e133c2f681b3038e12fc2608ecd094106ce10881b5001a00b40ee8173257e38d426283ba819b174c108813f036a087414c81c5036603347da818d18c6099487741b3836a450c2e98211027e18548c386050c3e0a2c11a8265033205cc0a284670366359c0948e1a8367087449b850d0a1e3b8c1e28aa5157206cc8f1461f93ae22dc30f81e91aae34ec16a8d328c3f3abc80b8e648c2b0a6409f86110c133d9c87745ed9a2207a44a545d3836a08742e9829909be17b449c8cb50c76070c1328faf1839174e09f82991a5618147ea85ed032a174a302c21d126e461c2a082bf25ad17b67ea9283257e175e1328f588ba706d414c84c3038a138485c9149177e41e41cd45b185722a4a2d7c2b9113d16ae10e82b9146106460c885c48a2b29e44ef89d105de282a288d2b922260ed21d8c36b1ab5090e1218515076216bc2d589ad04860a6455885108b5716ac12145af87621a94121829914fe26cc1d8888511f60acc153896f12f2283c4c089ad254e088494e45ab92de0acc47d4515931a0ae447d4243935a090c288c441132d090e4cd8243131a14444428515135a0ec4121898d0d4a0e1c2d589b31e7626ac235926f058a25e4084881911f6015c7eb87c5085e024407189a913424afc3e345ab935a0e1c40c81a907621a3424184b10f161e343738edb11f6015c21787dd016a26a44d0817f0b3b1f1c2b2c13101c64afa288c387103226b4121898d0aca14440584565870e206424281a91db61e347b48515843626ba121c9ad0882265c1d8842f1352090c4d9869d2396474432a424384864b544cd4243870e20641d885150e861e3c2b2896f21060bdc17c88851366050c34e86bd0c4e03cc8248bd11e7641544d68599228e11d41878467048615647bc8b448acb26b42b289af0a2a1d0c3c78387103206a41d88f7908ce46d42ce4565870e20642b289ad0882265c1e189a10122473447d45658d3626b228acf2d1359144602b88fa876326c44d6438784220e1c4cb844113590e1e10883b1135a144418983870592159415c85150f9e41cc4cd43b184220ec48358c33262626b21d8c3870a2208741088565057226bc94387430eda26b43e7842f08ce26a48d790d31866241478289a1066e451c2a883b106fa40321c3c211135a144410e82110aca0ae44d792870e861e3c0d583870b3b26cc954899a870f08444d882110882265c1c393128b0748244704565842223ea2a1c44115a914d60cd88ce8a2b14444b79083055e0bdc3e7888508ce06d47ca4511843208444c6450395662ab40d6926b152d04562ef856314660d1432c811505b648420c8d0bd0d3e064227fc57f0c0e14a2060d05b0a06030216ecf2b05ba04d446f402380463622120c023048113e60118c6a89d7008c5da44bb80464cea25ac023141912ce0118564812f008c04b42e180460b82125c023049512b60118ea481ef008c07b44a18046414a20bc02315c5103e01190aa87ef008c54443f3804644821f6c023251d0f6e01187d88777008c1dd43d5804618221d1c0231a790e6e01191e08713008c990438780463afa1c0c02318790da60118fca86a7008c610432f80464bca06cc02301b100de01180368623008c413430f80461812186c02319150c2e01186f6860b008c27c42db80461a1a144c0230cfd0a1601183ec84f3008c30a42778046167213ac023095909be01184a084db008c1d1426b80460e6a12fc0230609093e011826e848f008c79a40fb804603ea068c02301a10676011819c8333008c0cc4245824e10f42188b28845f050c90540d78442169c071810e802f008c7e5801701ad08ae178807283ff0f1c48489fb1049036e06d8fb8811706bc2a8809101164ae20ebc4ff03ad07ee48c82f5143a21ca0fac25104a6164a0f0c5a7021d07462db85bf0999073663191de833703a407589f281e300940784197876e0d4a0b6c4070812164a0acc25d0455048e00384b3038d043e0038272818f0d7c1b68d4e81574d2c4a4407380e6347c0b68fa500e6347c61580731a3e00ac0b68e0301560d741b081588157380c6b9816d00e6347c01591c71bfe381426c80ab004a0cc43a687a90ea61b2c3a486ad1bae13a45f38beb00760d046f08ef1004a13a426c85311e2a07e495e8a1f0cd216ac1eb85690ad607fc0d185d3021e3182055ce05075635ca039c36d1c0a13646b983ab1eaa1d343d487530d961d2477c86ad00422f9c5f580731c0214bc038838719ae0a145af8389166a02442a880ad0d1611ec09b861b02ca1bb437987670ef21adc3cb87af076a3f6c20b90af0ae901ce70284d91ae60eac7aa874d0f521d4c36587490d5a3bc4010837d00e6375c6f081f91e2a287c1eb81fd011e154c3a3868b20d608146ff8f4d06d2229a039ce0509b235cc1d58f550e9a1ea43a486ad1de22f9c5f581bd032e380c03981e31be2031c7b58de1001a))))) (q (q (q (ReplayFast.packedGroup 6 0x127c5458345087a2b2219ad027094629b401085a70cc605f40bc865d19ca117c5858197832e2342199c4a5094600bc0698b0284d312942518b31045f2b841958b0281a7000c04cc3a107563332017c09906ae12a42518aed076e0ee404c83570c0a0084251802f2176116411d89310bbe03ec66f802902d20ec4564402f876e02641ab8605094a128c20f9211084219d40c68461005e2cc204cc02117ee000c25384a3045e09a41db802117ee0264001918d242219b433a80d3075624c2069c3b9004212942518cdd01a613741fa84e707162cc2134c02117ee026458d8269094612a45899211087e2c8a134c0030952128c1e48aed06e60eac069419785ea1f52069c003004a33746348cf5066a0fd47ee80d28133000c01084a709461c2c134910301322fdc77b800f032e0edc62e822f95fe2ca41d583f519b9065e03b9049072d0266010870b2206065c25284a706660cec04c8343045e2b6a19dc33b00410cce199835f86ae12a42518aec86670084385859922060ccc8d78f2886af000c1d583a919d50cce25284a7094602641a183b706bd065e0cb8021220609a42cc870b25ba00340078029066617841ab85c90c4e1a7463e835307720e5a1abc02109ba33d41b78b8886670d74134859913ee0f641ab8bf0832f0d74010819700060eac199435f98ba2d0a1a1c4a9094a129c7828b1886670084881870b06660cee2cc870b1e5217ac08d83c9076e1092199c4a9094a026457e8aeb045f0edc62e419786ba09a42cc870b17ee3bdc014822f07623c140cb422f93ee059c256416b800a47b2030c08310c500be21f8b4e8007000c5db816b17860db41998bbd045e00bc5ca8021094a129c251806106e60dd45e48b5d0f921d243a787710eee2e4c2238ba70bde4584385416b845e000c5db802f172a008425484a3005a09c403580fd02d603441df8b12866700bc5ca802104e200bc5ca802d143508be0018bb7005e2e5401084a9094610041fa8bc3177a3b842cb841b17e62eec117806b179e0cec1f6422f805e2e541388020800700bc5ca802106861d643b1800308020fd45e18bbd0b2e2fcc5dd822f179d000e1a186ad0e921d6c3b9835f005e2e5401084a5094e00b41388a1b177a0f741ef84b700060cca1a1c02f172a0d0c1c18b9b21ba2d721b6c36b06da2f241bb8b5c86770e7c1df8aec866b164406583e481a70dac7c3406189522b14566839d076e2eea017c409004e04ac5ae802f176e01845e7406789420cea030c4d900c20d741bc833309422f22030c4a300830d7c569402f8952128c5e780d300822eea010c5d3005e019c010833480830edc589402f805e136c1c2806700c22f3c5e18b5d074e1034248877f0f061ab477c874f045e0cb45dd835d00822e6c1a18bb7098a2f145e44385870a018429e438580ce00840178407066b00bc26d8061179e2f0c1d38781092104e61db83c880cf01840178067172a009c2088139179204ac6158b5c81a708bc3b090ce80cf01840338bbd00c22ecc01783fb23e21dc43de87730e9e01845e784d70c7a45fc124825904a62eb45d3922f01a62f243e48c4316b9019e030833500ce2eea19ac06117661294251845124622e842cf8ba705aa29f2033c061179e128c1cf85d315e9018601785e50b56135c2e98025075647bc1c280610c2a330a030c5d3005e16ac26b83ab070a179403083350c3e2fd456284d7070a0db41af8b7b00ce32aa19ac02509ae0eac19a874f0f0617cc3bb87490d5a2ff425384a3098a339c917861919022e042fb836d088d018601785ab0bca174c030461f894a188a030c02509ae0eac19a874f0f0617cc3a486ad094a018430f862388a22bca30fc4c519ce18640958b808c330ddc05d804119660d0c6134061804a135c1d58335070a1d343d4874f0f3618640308c908c33097464846158952129c5788ac515d20edc908927e8c0b129c2518afe868712a425383428b57179401784db004a101c2d5838519ea333430a860519711856017840706be4a543a486ad07063fa45c4460589522f141db8b8906da2b322f9c3ad09210e261c48fa08bcb00bc01285ab005e101c2f2802506ba00bc94a87490d5a17cc1d58cf519720de41c18b888be7128c57a45e58bca0d7401784db23ce009425484a506e6174c94a86050e9e33d46658783075612441db85f319cd18160178025027117ce2288aea8bcb0d74017802523e633741cc87490d5a179465783730b5633622f2c35d185a0e0c66c837916fd174e203802e8b57101c09c453d81762d72262c4a7094617cc1b584470eea2c42033c04300cd04e625384a302710e161d083850ec23bea250cf1d185904e61b58b27252900be0178d00812704e406286b2805f00bc5ea802507321d341d584d9189e1b1c653402f805e0d740498cfb09420dbc5c744a186ba4d8c017ccbf005e12841b08cfa894332fc0178c2b06c62e3a1ddc025073100be1dd8b8f005e1ab43a48c7517a900be01584a9094e0cf4616802f19f60de478543bb97aa12a42538035067a1ab43a4801d0733136463643838952129c01a8363067908be1cf8382844b1c7427641dd844a186439741b3985603340d982990d4e07743df89390bca483414c87bf1dba1ed491481171392141c975895a83bb04fc14c86a7019a01a48e786111f024b042f085a71386) (q (ReplayFast.packedGroup 6 0x66c03940898bc208d49069119042202247c04399818609443e842cb826a41ba146c3ad052d0a2e92387be84b3328c7cb4257825a01ca053c0d50b2e029a0fdcfd51225077e035833101ff03fc4f5419180d62234198415584b2095c2c940cf83f616bc439404982aa033c0248f0309ee077c145827309ee01240ef811b032212ac16541558092477c024815509ba0124146860307f90a3614684f700420d4c7d5827709ba13dc146819d1e8a05c60e191da819f3d9c78180492032084c26f8fb509ee077c146860f11220844067802d00323eac145811b04120dcc1e7823b071e13348368170832313dc02481df051640641248f0304120644211838d84923df20c8c4f7074606421c2c24905990e0e44b837780d601ca1b7c63304e90db634580d286c70a045674361a2a60d7e92d89690912255a1abd30305a10c1613a830506f50c361868145081d0d460d88cc4866335c401283311a3a30ac1ab8df886630094028835106be37e426f857f0a4e13d46f9836306610d7e012835786ae0cc21adceb50b9605cc14b435786de0d8468e8c0b1be50d461ae933f066337ec6f88d711bbe136419883ab0fd50cc626c8331075635c21a7c1cb09da199413e434d8bfa0d4c01043438b1609548bb433d8b960a5a19dcf0d06b613f452e43358d361a348ee433394123dca195c64b0c9a0672152cfa915f10a5e8b988d081ff03ac076888e814f00b427082712476029c07f429385462442134c4f1043a3932131d2110b2e1172117c57f1ec5085e21e927e83bb1ffc4028eb710d1065e8a38a6e830303a417b80728297086413182d104c616e485482630b3216e42ff82c905022aac34e8087030200f487b862705d23f140ce814b0ab630bc0e3800d1f1e44dc1d8819700d6463a0cbcac508562b1a0c0c60705a105f626e82750a4d03661a7834b0791029e2e38087905603cc043864b1ece05ca043c69d1e76021c8dd86070bfe16cc2dc85bb061e47ac2b08557014e087c01e82c9036a02e41e4839b06f63ef41828fe6810f17fc34e8f3b0b6616e42dd817d0592021c8f58557014f08641e740878b661a7479d85ff08ba16ec2dc817d010e0b240ce824f0c96472c1a683510432060414980a701b243ea0c0c21707a105f622e811b120a3c142b09147033a307c14b400380060772080c003020105e60018a108073000c01c4031800600c20b5c0030549034e0018efc8147000c822409f80061b6204cc0032141024e001818080cf000c35b406180061be2020cb9723d100d601a8ae7119612345694035a43e3e6456c402f8c1a2efc2f0910e8043137413b84cc800b137427a87a08007001401084a50946000c1174005894a128c0108b30800712942518005004223ac2548b1f00060f140308b028043010425484a3005e2bb401083c507862144583803508a2128c2538aff09522bb41a28659133e128c2548aed094e2bfc8d78a3f251a252201ac4a709462bfc2548aed068a484488a40218042001402084a7094600bc57f806709522bb41de8099006a2b2457a849f071a4a643128093250902662298419071a0672033c4a9094600bc5768041000a0084033845315ea127c1c6809923d64bba04cc4a31592129c57f819d0127177c0bc4067806a12a4251802f15da129c57f800521f238641e04035894600bc2548aed094e2bfc0208451076e48443b4402f800600d41d5802f1812056c6504035800a12a425188d111b200d440183c5013100d600184a3000a23441d584a911b21f7c25388e9008200bc01280a900fa027c1e980d306ba0d142288c0919ba32e4902809300ce00d467a83791711027e00284a3095223641e1809991960cac47040418132001425183570082234204cc0050006128c1d588d10132027c0ae8c96813f00bc0394099805e000c0ad816117f901060178003181205746754005805e05cc04c84a3000a09a419d802f0006128c1d083ab199a30241db8451197248140204005805e000c25284a3000a2c0c1d58c0908122cc2002c09907860d742338151000600842d386670cc6129c2518493000a034c57f8b0716160d1404f8ccd24e213548f3409f8006009425484a709b20e648f38749166a05ac6554005892602641e1835d08ce05440178003004a12a425383b708a2027c26c83ab07321d243568b35000a0cf45f79075195d027e01780210b4e199c331865d0946302465c920500ce2cdc2b78b3a813300bc00184a9094a128c58f809915da0eac1af8451162648146044099894612a4017800315da0e845fa8409162500be001802f0132008419a85971e520ccc01784a909462bb457a80a3013e3fe4879817d0b2e156c2df806a82fb063c25484a315da0f0420c834508b62b2434e817988762c2204fc4a3066600bc051900d14da2bd407180210b4e198c0be81790cba2c2c0cb8021066a165c05184a309522bb47948333005e405433b8343013e0f021a1c021066a165c79484a909462bb41a2833ba5be2b22051c021066a165c19d923a813f0654051809f077e3f048e285c486770cd41998453094612a457680210b2e3ca4017864d21e60cec0ce85df12610cee2ad8c5f00d50cd6199802f01c60084251860515ea0cd419d864b08ca063425184a915da48dc2108b09068a10ec564433b81c600bc19984a315ea0cd42548aed0c0a) (ReplayFast.packedGroup 6 0x1a941078243042e0e0c4ae80871e762f4402d89550c2e12f21c1c553056b49ac02d4217811e460434b81a900ae4a3481f842f1fae290c2338217203a29348478a448347027c10789572302090c9468a46832f065c4ab8197088224f20cbc09f032e083c8c08243251a28da0cbc3f1263606a48e184b68223200417e8824813f14d482886a5210a027c20a8a070896216c08888e303460acc1018057058a11b45248b3f258e0424312830f212a47ac3748edb0a31027e20a8a07210a13f459e82b50a6a11c408888e3166604dc225885b0346225c1018057059a0e0c1788a75194a083c0cb82430612023c04f810b1e0a2caa27ec11111c62ccc09b8535082a281c842844b10b6068c44b82b30406015c1628a4902120c1c04f808f096f083c12144718222238c20a8a0708e22cfa20ad051166e13f455782c708da2cfc2dd84150a8511b627e8aaf166e4214225885b0222238c0d190410f1a083c76d85390485044659b8543166e14d40888b150896216c0d4908500ae1f743668edb0e621e342218b3d168a11b42588467230a475450382c5096e085c80e8a4914ea2cfc9628b3288db1a3459f853d010e4be2088c535022247542218b3c8223281c225805b10b606a41078243210a023c02b82b3016a1b4476d872d0f1a0f942218b3f167a46042368a4902222caa29cc08f12e914d655784fd889614d223dcbd10cae4be497e444d819a4212225c219155e112c02d84fd0a71112e225844d08f5112e225847b84322aba225c8e300b6383459b420380d6225c19840e78c361a3c0d5813705f611ec10187f30896039c0b2453d810e49a229ad0850572016c29a88e30a732cdc949905106022cfa29ac05b10b6020c42d805705722cdc8018f2c8a33216c3ee8b1489fb2abc226c2b92109112e101844d08963f0a273c08f2521135618f81ba88db1a742ef91cb033a47ac830441597a24be45df40218afa00820d0c1a1035a31421f8c2df07a50c06043804f0c850b7e2bf80870d3a182c04383f0854301ac3fc833084d7150418092ce842f472c20a405b80b62a5c4a281ab01662b1410b8243070e084c4268af70d321e8c2238ae9044f07244a1421781662b1410b843115e2177c02d8a97128a0ae40d5805d02de2bdc10e884d011e1df494882a105be2bec51e81c904d6474a0b7c50f25a1016e10c884d041e090c04780b3158a086c57b89450a1e016c2a9835115e902ce4a28af5035a05bc113884d00ae086c1078af70486110c886842f15f228f40598af0844f08640b7c94508da0acc54b816f043a0e1c1e28af715ea3cb43a1876d15d2089c8148a3d066e30cc978416f928a11b41598af5152e3cb43a186d5035a0924426851900ae119c26a84e715ee108c67092f101c605bc29a44e795ea06b44a2846d05662a5c79687430daa213402b84fc88db25144f9846d0432086c107884d15ee139c121808f00ae2bd42218fd715f24754118446d93e6251454b81ab05722bd479687430daa11b4426805709aa1464233853904620f0c57b842319c24bc4071816f82de1f1a29cd1b519c1146654b81ab128a0ae47db8af488db251454b82b915ea3cb43a1878f0d3606ac4f98ce108da30348da446d999e119c11888f308d913f61e184d489cf2bd42218af909af47544e744d5909a1f74574405980b22112235c6a508d513162f6864082eb05d43ed8edd1ead12ee270826721d10c2e0c78187061512de0db8f9481cf039c3eb8c40895b0e3c1e741cd80920732254c5db0b49004e006801303a640aa1f4ca21085e288a004c3e90ea61b2c0ad8b8300123c5a253c611081d12965f08bdc894730645024123800e048c0068c7a89433b6c058448b891e3cca23ed275016111c617e8382868f177c884427d83d2079c13e424d868e0932118c9f10462321a235d1d70c250d7e15d850d256e0c7433285fa86930d241af846708e2255c235848b12a911c61a4835f08ce11f42388963091718949718415810e193a1a4cf610692122c4ab43499ec221f2167c2af0115080e649877b2021002e276800b040509ae1358627082a156423a4241848202ec10e849f25c641444988dc70a1a23946948d531d6a001c4454261800e0b42120c21d0d5208448778241268e0b44130864484830f140da80bb043a1efc1678931165a02e40168459224a0dec32089ff06923d0c8db824083f707ec49c44618da61182249c43f0485124602b89568913081c8354465879e46bc1e944619a260eac6b2425184a2164c03982531bd509461288e7104ba04ba128c2511c21117e6b18da11d1e33f4725408584a6021222ecb371626439c55644238572108a165c2f10595116e317853888b304649a8406383ce018a011c18d0045111e15c8b48828306340a0434782aa0d1a192c5e3064910ee1248fe4884706ac68141a5855e0692210c4dd097505060a092c8883f0a6485c4097812e3e2220dc90110e510660c281950735103e21b8966881b40ec4b543fd890644d21f2c68d22b909b61368f1087bf050c11a82e283370a5c035819a87bb1a448fb422586c2464a0cdc19b0661072e0e5822487b7102419843d98c3a417a118d1c124c608c21e8c6ff1e450a4e50e829312410f0688e83da804315e401043bf8bba146498b43ad81761ed21d4c06b036a13e213ac4df04ea14921cec29700d6))) (q (q (ReplayFast.packedGroup 6 0x18ac86a8fd304ce3b42070c09d0bfa180c0d280e10a36442c2cc92cd022a05c410f83c5022641240c684cf1fa9044e1b48cf102260a520b8c5fd034a180c8a285fd0c0606946788f410306412208ac5fd034a038404e851b04ce442a070c1a509ba4c1c9418267034a137498385272506180c0be8b790c4e481a04ec5fd034a137404e811501c24c1c1088295041e065491541158ac208241aa40e1813a146c070811509ba1664966856108b6491208ac1a50a36038426e85fd03c2180c1488c6304123eac13b817081c317f430181a509ba0d341a9820926b102760fe8603034a13747b38211041e0274070919d260e149c0be92e5245613d40c7819517f615dc11582e3022a28a40fd85bb019e031a08ac603034a045410b8421041611541b7422b84ce2ea210bc5cb118d082e1b78589089236847438e8f1c960e9435c40e1842202741078f67034a093c11581950416085c28d84dd01f618a430182770bfa06940fd8267038603841f5837304c5093e28d8211013a083c3018209069a3d9c127825516723c9212ac4092201093e0d282168457069426e820d0aba15848458599083e085e198812b0239027603484b9215a00ac3da809d211507862d98561049d06960f08607034a171444e81ca834b078430384dd034a171c0e581ef8afe32d20d2c6070b2e16dc0d241e189fe0dcc3038e9a83a721a4221886a839713745968f5f004207442db84f509e23fdc97b41a5a2c20b32010c4dd1e3222740108524834715447a3901283433ad419e4197a316461a08ed15f023904ee67e8d2e823b04541ae8d4b023a1d3426c8f671a7e3434697933f0d8d04761dd8d0c822b045442186030bfa047402d41159a960e9c1cf8d47022a350a08ec40107b60fd46a38d452176114c137817c822b045409c9330822b137409c8d411a9615fc9838d251a1a0eec3a486ad1e464c0420992db1a89042e75c8a8701aa334a038c10b060201c453980db155a216459d91bd0e861b5409d807114e62cec06d91a1155a21648de873b0e62424c11081150e7e1b9c085809f023a038c0d08ecf1076291c8b28109032d068653991bd0e7a1e742338382823b2ab442c91bd0e761cc484982210e7a1e7430e809f02e6119c0f08f7e822b047406d8aad10b2027c0718114823b281406d8aad10b201c45398b3b2342047404f4197a55e255a08ed1bd0e761cc43a186d50c3a01cc08e8255212604ee0bd89e712ad047608883188217027c42c80db155a23840858a0501d204562118956821723840388a7301b62ab404f88592012042c59d87430dea1c8402d410b81b62ab404f807114e6216447090090e861bd409a88ed0d3a16ec02d909908ce194c882407181b601c408a811d02162cea08ec8e110b22ab404f890f00b5045603880db155a027c0858b3b023a045402d411da4f6255a08ac5410d321cfc3a0872d0f5e4b4c844917113ae090c5898665044208d44a18a47039209fa088c54100b5042e3138bd680e3036c10f8a0501b62ab403882f7094620ac4704071822a027c06d8aad0d32216450282af084e1d0c3b6873b035e0c0c3f685ef0222042c08e845d1626154404591b9204a024484b83b507660ce42688071003a47340338c7f0f3e3be4355813b2045047606d8aad140a0abc08a81110216027c34c8859084e1cfc38686e7128607240e98957255e015c0f780e301d21414470814320f2167c1718f8106c62d42088c111165246bc0d041158222065c59480db155a28141578d2303421f1c08a8345031a046408e82e68343027c06d8aad0d32216421387430eda17bc22e8b132372024484b83b509a2473477a4197948e042404f80db155a1a6442c8a05055e109c39e879d0e7e1cb4832819711c212440d2419784421af459d84a3032e3f14598419788ee016a088cad3013e036c556869910b206bc4ab91510f46090c58989430392111a06dc1a302220b1c06d809f041e255c1218553039645ac3528111058e036c0d18957041e090c04f85530396183c309808f0612015c7a08183032e23840d0931b1676470c569908b209229cc10b8b290dd6443452342178c3a04d40858ba30126291c399908d2539072e2e685e10bbe291c8d482a70395068e08882c701b6065c352809f034612dc2ef8553011e45ac309850521ca0d4402b88788347044406d81970342027c107824311ba0b1c0c9808f0aa61a5c02b903f06a241042829107165d04460cb811111ba065c06d8111034601ac10b80e907c1085e04f8217058a10bc5218953251a12da10bc331085e064c1598a00834701ac0d14111832e01ac06d81110347238450280e903460cc41598956834703a414c82c512ae291c08492af0dca3d34395834f096d044606d819703421a9404f811110f6015c22088c50346090c08a88d701223f5c23389f1239619520d1c6a50346023c2a9805706a2141402341a3858a21ec94588a08223036c04f820f04864a2402d40db832e036c42e81a300d61fe40888072834721640d1842f10ad068e42c809f041e090c2a986a5058e065c40080db10ba121c0d080470a0a33da06dc1a30c4e2f5c0d18197104a203415982a1058a3cbc06d41a3832e200441b84d700d61fe41158824832f0c040cb8859013e083c1218553035a0ad442e4197813e065c10b81a28707455402d42178352) (ReplayFast.packedGroup 6 0x2afc03183c515361504547805d157e22f454d848f0f31018e06680d9157e1a2c00088bd126a039c05d80a90422018c19981151546264404a85510ae616343dc87b10392078c0f28f4d02a6345c0d1904d0206009429983a111a62e42031caa31322025434585ef017602a400381151a9636b42c6806303460e8454d41158a822a6a066c211019a25a406c927b0e821ebc39d8f4d0e861db40009129057202ec4df816f23f22b9c1e28b251aba2c2c7f1837d03ce3442066c001019a21f417d80d9225208744b2800110f21032066c0d9000244a406682b922f61eec2a885530a1e08444d183c51331033606c80012252150415c80cd078a2b240b78211133d033606c80010a8249ec39d8f4d0572039c89480bb052e2bb417d855121be08444cf8f711fc628fc0f380cc81cf036400080e70d16045449a88bd157a143488b83c515462a6c2a891990a82123c55b856d0f661e743248fc514c5045600080d901ce478c894821d224e1d043d7811521be45ec0fd854108ae0f1489d8964822b44a48f191270aa2154c08a8211137904563a087af01ce04548bc87410f5e47f42228541118504561e2894f26be2bb2073d12912d22afc5ab92b70aa2111459283c515cd036610e8abb043a421415c9337043a02a400088ef16aa42d43a187390e7a1e7437a80e7169a0f1458380d91f8a2a0a06cc48f216a1cf43ce87430dea0bec289925f074a084411540cd858634fa04bcd4b0276343203cc91905de0a4a000c001000e098a000c0bb00f2025c0038001019a44cc7c2819301b20dea000c09700f202ec0a880a91d1a34fc6d0800107563a3a000c4030001025e03c80bb02a202a404b80cd0282001c6d08115000a3a4469f80010d961d4c64141418a0a01e410c8211036a388c0a041b5878a025c066804f000a01e40a88327000e117c608920e828308740598d9708722a6c5838fb1133d025e02780790432084404b837306c2080c767849525c6064c375921108a2388c7929192812f087405d80791f0a1d940634079843a01e40da80050a52025c003927d20f1025e10e81b5009e01e404b8ecf04d202e410c8e4d09ea12541e4823b07ee091a04bc21d0176070c04b81411c9909066df805a836b01e4003827122b101e610c807906e647ec120407984de013c05d81c3017208640da8211245e137c13289d700f2091e12380cd0325091e5548245263a4a4c177847914e501e699584591aea091c24a807908a20e4425a426f81760dea065c2d5019509ae05d80a9000e341c43a813900c644f206cc1c3043206d41b991fb01b22ffc120c00704e203cc308824084c703cc877425588720e1a127cb4b086509165978439264508fe21c805a845708743e789bb16422d540d587b7209d08a621c809e842f15442a9920084170afc15e88f8841303a414b42038326471497141fb8a16143c20740cb819612620e5c51d1f5a4c1a0dcc06f04d608a20c7c1510e290566208815882fb015c4a6417787563fca0b8c9c1249608fa09ccd7f075638b208ac641027215fc00283c9075e393427181711a1a368c08a8dae82e30eac43a8e931d4204566418f1d067d038698482b3055e24ba04dc02923ea3c42010c2190042001410d816d01b5008626f922f1eb215fc8c281b9005a001477780db2672127c54340059ece0014070857f0136465c65a8421004103860d2835a800b001404d8939000a099c07040058136008404d84dd0afe14940d2832309e63f7c7fb8219030e32d4002800f0396071a002c09b0afe32d426e8fdf000a484c1e740ed8a82120c7f640e18afe026c0d284dd02ed02765208840813715fc0b880ed0c06026c0d28f410306461410c80e10b4e02740be82a70566294c45189cb0b76422c52b80db20921a2c5118135022905f630181a51e82060c8c282190b4e421414f887d0b76422c4b480db20921a2c4928ce3026a0bd482f409d82e203b4301809b034a3d040c2809d01c21374282852702fa330430b818f210a0a7c48d88fd12be16ec18385530bb20db44b4418f854e28e42188a4e82e3026c10c843901b5044e2a9808f06a103b6301809b034a3d040c28183230a08642fe85a701da16ec06d8113211641240b88373084905c65a28439263e11e499181350d16045617a83d8822713742938cc1022503b60d2860301363d040c2821909ba03b42938cc101b6044e21c824481db146c0d2809b230a0864282806b01b60e8c15082030662152c20290e5019f03ac07688948137027410f81150136180c28d8677069a472408980e102e2033c7924171817606940b8864103f5045604e809b043e069408a8209010e4da40c7819a8413027410f8113013604540b881a50176063c0fdccc903c33d9c252418f8bfa180c0d283c5096619020b8c1a50176047409582710661045604e809b01c217f430189131e4a16ec8458353019f087c6df8f6719a1026e089809d043e02ec070860309ba149c0be84f5022a189404d8a2912323c94063909b019e1504226409b8c06038404e821f022613745808527022a13d405d85fd02e2049c90883e705b6026a08ac4f5017617f430181a506de16ec13189132662049a089c60309ba044c293817d0c4e04549034171834a4cc208ac4dd0226149c04e821f017604540e187c0822b1374089860316020384115411381c2)) (q (ReplayFast.packedGroup 6 0x93c27389b4816f087476a8c9923ca2d8421283250f7e19d4265839508a203d2059c3790795018e40480628153453c95540958aaa40ba031c80b2066203a025c0b7203500d650a84ea802b087c000c001006a0054304402391ee1fd2000c0230002086400a804b0cb6053401a80050176018c1b383b125420f2424d88cc80c7005410c8001078a033c92e92a0809700d40028001017602a40258f67012a01cc483812b2406343a025c035000a02ec899800123f60dec7b3803781fe01ca011c035000a084405e80b9002a086400080bb033200dc8fd802306f60ec41b381e0806f02f405c8199006a001400a8219000202ec05484e11ece071c007804b023602cc031865b2266025443b84a5078a0b44197803681670b8c17485c305063e0204ac0731c2a3604204817700de3732025c0bd017200d400280150432000405d80a905924c3448982e30cb644cc74789b91c5634fc6d08e8d03ce247201bce23231100d600080b9009600d4669801519a100d605e80150432000410e809f070e03842a98095035600dc01a90de806f14547e38c94806b086400080e1006e33b401a4037812a086400080e1006e00d204ac21d013e0e1c2a980150432140a01bc505043a027c1c3855304320004070801501760c5c87087430eda00dc1e2837b01660cdc2a09029162d00de2828095042202f405c80150432000405d821d11621844164890507020a142638145006e0ec463c4095812a02f40b98baf002a125204ac219235a00040708015192a00d2044c4c709ee438a031c65b00e500d6000806b002a08640398231011100560008015265e005401a85ff0d3a02ec03183530652025432a8625197a2a0204ac64b06560c140b34063806a021c000806b002a052c14c8219012a119c0318b3900e6125c31885d080c7018c3e7888c812b00d404380010d3a086432a86271b7e17441ce408980c6019444640158002086400a893901e608640008075032202243e784671d690226000819a802b00d40798219000202ec05c80bd04220014927806b0b661a742f085df122600541c0833100ea06446fa81930f9e23740ae8d06806b022409f88ab0112000401a4089811202541e2916d0d3a445a04ac09504320004066865720c2119c8db835701e61f3c0c840cf87260e542608c8e819b025411f8219000203341688e3b0d3a025405c82110cbe1f3c963813d00963c22066c641043203cc04a86571156119c3e78600812b000404480750432000404482d11c76305c0318376811300040798301265d01d6035833100c7033c2c1404b805a0ea201ac21912710006003803500c616ec88b806304ce00d4000918b225216ec2d380bb043a0f1403a837b23f6012c3df907f12624144971869906be09aa03ac00500c7001c01a8635000202ec054918b00c601d41ae83c50cae022404a8cd5019a379c06c915f227a039c09c81e725c5039e05d91fb06f503662e88e4b1a7e2dd46d040cd817602a432080cd1ca236b45ba8d4a819b02ec68a85470f561d4405fc3bb1eaa343204ac467078a07140008035231644a410e8505196a149404a821d0c822c3430090df0f9e085a04ac39308a2179c5964089806a01d432b8467078a07140318001231644a43df819701120dcc0c48c3304ca4d5a044c21d126e478c7b487870ece02ec04480951f6617b42fa840e812b0df4108820b081e2a948278f8a81133da43c3876712960df41088cf70416269a03ad11700c74ce401ac001006a01d410c8063019a084443f912910da154c935829680eb00d405f821912760004044887300e9022604a8035043202fc49d806301121f3c242894c81130a640448918817f018c24387ef00c641043c387790432033401a80bf078a24b449587910a8224cc2cd8fc5124102fe01a8219125211040314095806a10dc0314075806a018c0008879206500d610880630002033401a8075043202543e7844311c9025634b9129222212c43c687af012a110c4c9855324d62a7204acac307ba265203ac0630002086415c91110002018c066803504320ae48948eff057e3e2c561807501b222da01ac035057200d400082192252033403180bf0aa6039c04a926b14be01d414b40958aa60a6489486971232230453385e1088204d42d883c5154e444404a81790961039e05f80350532086406680630002039c48c85e1227e08d40e191e881cf44a488880d98aa649ac1698697096233dc3c381e51e9a1de43928fe3040205ec3e18fc5201e2a6205fc0350532000410c9129019a018c4418995054e25dc03a897f21b6263c214838680eb41043c4879d1e92121c17a859b0c3a04d49538fbb1efe14fc8058712806b018c06680d90f9e00d41e28001043244a403a899513164d4c4c4407580c6033406c87cf0d2e000410c912909621e343d787870ece3d3401a83c506ba17bc05d80a90aa63cdc7f780750a12154c9358ad7154e0df47b88fe3017e344203ac505052e2a7c54a876b1ee23f8c8268a2b039201d41618d07087205da06cc001046100d600082192252033403180e7006a036421a816f070d036606c848709022aca073c063019a1a5c0008219225212c43c687af0f9e04540738a92822b20e412a40e7a2521f3c22089870aa649ac46140d9888222d2066c063043a08a2031c219000202ec06c80cd126a) (ReplayFast.packedGroup 6 0xc52026c04d01b7086c06d404d8c4e16ec043804d00d60a12026c5bb010e01ac31286270c2e0ad403980e904aa0b7411081810b723d1404388dd11424d548e5804c81d303a445642b585d60bdc4564255859641c446f4187830e0952141c283115104760d2811c838307041cc40038baa000a158cddd26910ab66ea896c854317a49ac429fa29e4a4214ac3711a2105ee6e78c3082c7058c0bd90768527177c66f42918d3a1952146c5950c5e1332030c309011e0182062cf1701860312060d17501810a164468a6100e50a0e0438a14800300048df40a9800202a2031c00100c5074e00081d284ff0004256426f80020c2a06dc00101b501c6000807084d7000426a426980020fc2131c00108c9095600083c0849f000487540ab800202aa02cc00100b107fe00081fe802f000400b4247800248aa118c001145908be0008a908457000475e41dd80020772114c00114f5087e0009258843b000463b421980021fda10bc00110910856000881084230004427420b8002201a101c00125350806000882c83f7000441741f18002306a0f0c0011f4d06ee00081ba837b000441241b58002208a0d1c0011051066e000880a832f000440a418f800220820c5c00110350626000881682f30004423416f800220020b3c0011019057e000885c82a7000441e414d800220da0a5c00110c90516000885082830004429413f8002203a09ec001103d04ee0008812824f0004419411b8002200a07fc001106103de000881c81eb000441f40e580020f3a06fc00110a9031606280e51cfa391467e8d9881a700cc0f4803a814f32d405340c7838a029e9a28d8281433b741c083ef0992130c9a4403b9a1e355c07a83f50812101c6a88073014e3562012c57f007600840128f7d09be00040508891233a149c27a80c724562fec01b40a1807617bc0128d0f1efa01cc7b5801106ba0dcc6a78d5718ea1d2435680051ab20d0c69c8c6f0142349c091812d1a7d02861ae93011aa2168c38d403b804a343c7b5801109be4d747da85290a4a102c6a78d2706ba138c01d8d5718ea1d24356930106821bfc6a840258a0a2dbc12480071a7e037c2b380051ab2343c6ab8d310bee14c4050935d244a353c1ae8025075631d40c58f0f0e9216142c3868b1de2034c2a981f8814303dc6988007000a355c68784df01be159c8b480010042087c91591bf03fa02840fc8cef0e2e353c3a88c7481ef34c46ab8d0f01be159c26f8001260e4d141b980211a9e085410f40df800a355c6878d591a6214c4203875681b30ab4158840e819b189c8434069800201a40df40b18162086c8be8a8e8163000418980cd01b20a6406f914b1282211c465805701623b6c3a08315063a0bdc34982c313d9037e06689410002211c02b80d905320c4c07b82d105be2b9c06f929081ef03344a08001108e015c06c829905862b9406f92aa81b3033406c86950002250442391cd01bf023c10989988163232c0588ac881b30364066822f15c903662f085eb15bd033606c8ed3019a049a06cd1170bc2036414c822e81b330a43e7847f25264d6a066c2df0afe177c5e58f630af60a6418787cf0c4a2b445f68469119100de0358036817b0b4407940ad80020f4a02fc0010799015617482e304ce2efa022ca3b122900ce02f8ea900aa3a347578db707560004003803307c63ac407b80de806744cc6db8d551d5e0eec1d580451c6602f40de8749004a00cc35584d9015a039459a40bd817a36da056cdb7015a02f60378e58815b01cc0168db700aa3a3475783bb0e9201147198033037a001c1d5802509b22cd40c786aa808b0154746800700be3aa40568f5b097e011478083ed00d502b60568d551b6e39647578c9b00e644cc018c06f075613640188b34815b015474680071d5e36dc1d590ad21ba037c758405f9d5e36dc066805f00e6015465d8e8c80bf119c07180731b6e3abc02f8ea880ab015412b405f82be05cc146405581b23abc05e8db71cb201bc7b38eb109b6355400e80e307560154753859f0a0e017c7384055803a0fec0bb80ad00aa03fa05ec2991ece02f207fc3fb0f961d343d487490756136c72c806f0e3233f47ba83d7150a157a06cceaf1ece36dc75883ab0236036475440df81be3a3475780731e0e1d343d487530d961d243918ef10822136c013802b01fe001c6db8ea7122e20d409d86390c6e39645328a1f216207e467e8f151ce20b6404781570aa60d0c05183648277256472c411b822a037e06f8072822b00041c4405f8532169c5f2840721e2017a06fc0ff1e0e16b475387491ce21ab42d180df000212e40348c0b1c660d741e88ea281ff0ffc6db8eaf01eb0eac02d40e7825601ca06ccf671d5e36dc066ccb71cb102f65f284a681731a4406940a9961202a442840b3817a03cc10d83cb016608740288379019a03640738601042602e4587885320ce4a4205cc689088602e442840e781660f2c1bc80cd017a087476a8641072e13047ff40d981660f2c1bc9304819b086c2bd85811272244c7c084ae817b0f0c1e540bb836227bc3ee40b9a12e2bb2059c0b3016f08747d240b38796087491483c3007e084c60587b501e602cc0e2802b0d4e02dc35180471faa0efc2de861103e21fec7b3837d017237d499440b9981606cc10140b7843a014405b80b90366467a05cc85f22de)))) (q (q (q (ReplayFast.packedGroup 6 0x296201ac04b14b500560258014803f012c07280f112860edc0568005019e193400f8035000e070c00a816914fe367c07d8c4b01e72d8459640f181e2043400380f2821b03c4326864b06fe074407dc04b1d320392078c64d003e00d4067c04b07720392060c6a10181022e025805b013e2c5c092808b02bd0336025919d082d02fe02580be8177012c05640b78096285c2a08a128167012c07240b19dae0a3a057c3b704b102a602b817880a30524239404b80a2001c02540658156110c91f80570281012e0288c0f009602a410d80870af61604028857f0532019413082c92336138400f8213015e08448c4899d00ae023c9519291161502be6be828d120902a610d805102b2012c96f409599460caa025c57b0096160403bc277006a00dc8ed404b8436012c2bf80951fd203ec03b409580a21484130407782b20142034c267253901460df80b304363fa41e1837900a2084c04a808700d204340ed8077028a0a7c5854077815e0a5a034c0b3012a0a5c10d808704263fa41e1805100d201dc05480af8f9e4a7c0ee80bb15dd01de10d809503b63fa2034c21b012a021c1098fe907860dd4059805100d202bc5a38c3300ee0aec21640af8436025405980511fd20dd41e1821300d2119c06685d10c6a0a5c043835d06f2159c054848126820cb43a687a90a8a3a3a034c08700d21f3c0544069810e2d1c5828c3323461744216903300d1025610980b304363fa41e1837506f201440258641129636fc05785f9042a1efc8f1840f18662c747c581e5012a45ba057c10d093d01de152829680d30aec584404b80ee012c1e1806880ef001c025857f076e0f0c7f48077076202c203bc21b0591019633882d08097086c0258007019e019400783970c5a447c16882c90d46097c197931480cb012c0038a811ed6086c16882c90d464c52025c04b072a367c0df405f82de371a025c1bf1f8a086c7f4802b01660d74025805f0ba23ad403b817680bf159c7258da11d1e383c078404b84363f14109857f00ca16047f48375016600ac028804b02ba27242708f67016e42945a380af00be030205bc0b7022f045c78840af98ae2d1c0fd88bf066a02ba0aecfe906ba02cc9638be511ca127c0ae4177837609b20aec5671d5a36d472b8f8d1d55012e05985d100964b1c639817b093e17e4760404b8166174401589c90eaa13847b3815d0c4a421c025805f188a4d2408b83910031017e0fd88bf0552020c204805e82bb02cc20d4065816618440868f67093e068412b889b0ba21024032415981620b220abc48508f9047614482c104f1038e19d86be817f008400a40979ebe337a037cd4b017e038c1ed80bf1a1a34bc29881591a9a04746a4806f09b2457c3e587571eea025c0bb87490e9a15ac0ad815702ba3bc43d481f907ae023c30e86de817f05646a6811d1a9213648af81910e920dac05f4191866205646a68d0d1a5e01bc77892cf05a6440c69b90b300750566697915f02b2064419841599a1a056401d41919baa34dc042803a8303086c056416f88c207a475a410d803e184207dc2951295021e11f8a9a80cb10045658e1680bf2ce41fa84511aed013604389dd00ca276c026822913c6120c07d89e50a82008c2d381b51fda141402f842f13c218448d782c881f7021c4ee83c300bd021e4ed81b50352278c07d89e907ca1e3476d8091010e02d207dc03700c9021e02b890280cb278c22183c680bf276422089e2809b27a401bc01f08f6007c13488aa803f16e42dd81c7005a004400f804d0d3a19543108ec6803f16cc2dc85bb0c96007c2ab830f215a06fa00fc03700be007c1bc83e3248d007e01b864b0d3a007c1828474803f16cc2dc805f0ac219f401b835d00ca16ec043869d0c6a14b41a980fb034a00ec00a806b207201cc27d801f10de38546d98f0e81f70014923405f81ca192c2dc869d033a475c03285bb010e125c1ce838b1c4500de325805f23d603ec03285bb010e00dc7f4913281df0abc3e740e992ea4212032c5b30b7201942ab855b01c90196325804d0b76021c34e819d061e177c03580e9066212ac077806481d3192c34e819d0bbe12bc02685bb010e12ac03282f104aa064c14e83e880cb10e498f404d8b76021c34e80db009a03a4086806502de095453040658302119c026869d021a16ec06d830f095e021c14d819100ca01d20c0c04d052105be12a82b4821b013434e8e3d01b616cc2dc85610aae027c121855b0a96021c2f78635021a05bc8948071206608c436b92890ede1a5c87281a71fde2a847fe83b509a240fc2978c7f0f4e151a0b7c10d01b616cc2dc8557013e156c043816f1172235c10f81af0d320c6c81287430eda3ff41d2805a821b16cc2dc8557013e156c07480db010e04340b788b911ae0b3c02d410d81b616cc2dc85610aae027c12185bb01d2021c17b87e714c2054c086807081d3013406d85b30b7216ec043869d1126277c07482ed13a2095432a8467030109562578ca8830328143f281bd0ac2155c121809f021b04340d340e981b616ec4ef81bd009a1a745028e3d19b501362dd804d140a036c2dd804d13be021c449862713a20bb43128a03037a11bc66d404d8c4e036c2dd8087009a0ad4530404d81b6021c02687330c4a03a40a98aad117622e4799805a81d3036c043804d0e621cec894900125da) (ReplayFast.packedGroup 6 0x3fc1b98c6f1f3a008401b808700b601c407092930489022627984190111049e0e880ad857e02b201ac035149a049c4be905714ad021603791910256079c74f8e9d1cd60214727412b9c5a389471080851c5d04860ac92230419040e01b849e81bf01bc2778eb501bd02ae01d8e23015503ee138804c81eb083c47f409186ba02ea00cc08701b2013459682990f7e3c3411b8f0518660d2c6ea81c302e60064918901e810f02440628087012203d40d8813120fe03ec081926b0cc202ec05983fd1552418c2cf834681f7024409880fb020710e455940fba0fe04c404890a701ea06c42a0926b1fda008c33085050b4e0ff4308919b20f210ec06840f5812210e40a94091817641fc09680fb024241fc081812b01ea2a8c048820300ae279c7f586cf066e3d24038848d085603ac7dd8ab514c647149088fc5031a451c1714131806e41fa096c037157d035e3458541091e035a095c0f50242015c83f8103040603d403880eb025a28bc1998109025604c2096c42b235e2ad2081c0f50242015c0a68103025a032c0ab8332825b001c0964103917a03ec83f80f50352048402b8aa30fba3fac36883370dce2aa461991c50666040c2b2412d829a03ec07a81a90242015c92080cb059204b45518feb066e30cc554412d829a03d409080572482032c164803d20fe22f401b812d0029055e8d78aa8829b41fc547843d00e104b601d89d302860b8c140894282571ba42508086825306c40ab4121824210fc49741218176066c0d481d112560d2449a8121127615047f6802309a649ac2a7854d0fc20d7482e85a9125d048601b840e822f061c125410f80a234aa07fc24d01fd01a60348358821b082c03640ff821e013207ccbe905d103ce094816281af122c3dc87d320090346003804c816f41043c4879d1e921e1c39884870c3a0bd43778cb11f763dfc06b804d81e606f402680150a6e03cc06d404d8a6e013401b89f8809b03cc06880b71ef21e4c3a2820f009a4ae407c9031121103e606880b71ef21e4c3a2820f009a4ae466d80ff01e6043407c9296822b3e04002927c821b03cc28a40ff81e6242410780f3009a48d401b903081f30a6483c89130cd619dc03b82ad177e4afc315922309be0572030cf690f0e3d343c985531fde30543b78f6f003a06e416b812100c103ce21c80b681a302dc062c439013d02de0628a17016e2432062c0c501a222544fa810d034614ac07940b7816e00dc8a440c5816e0a6406240d1816e0a648c29149121902de08681a3121a034405b80f9009a06bc95c917b0e7e154438689fd0002072402b81ea816f04340d1890d01a203e4026801525721cfc3a0870d0f5e03fc1e38037016e27d207fc10d121a14347f881ed044e27f207cc10d0346083c4b9808f251a279c4e586d5058a1ee41ee83c681a3034403781a300ae2432079c20f12e503460688009222d034603a9185018b031402640cb801201ba062c1a3121a485402b805100dd030e10780dc8183034407c40b18042489204bc009025601ba028c0091fd100ae1de9136804f154c961400986ba025c02880c100560f8c85680051ece09249a080b106620f6c3a487531de21c8c39b8027019618d42db8fb90186056c0048f17018a190490d8eb48187027c6c38dad1b56364429882d516b615a4061822d14ee053417f858f02d5032e198800526821384079815b1732361c6c880cb1b4d03ce5cc80c4804f009c6d08e691c96030c12d402b80a2025c1f1802b01e609c413783db01b6001400a924709720832028c09707c60304028802b0972045a028c051088617bc15f841c81e742b404b40c19392025a028c0971392025c1f1802b0eaa045425c92b100a229ac2078a4b08724b9a056c2a70159014604b83e3022a083c25c8051230a06cc2074051893e0142036c2a701fd0146015809707c613847b38755022a001425c92b11816367c0288e97018201b423580f30ff501b620782ab25ce06b403687891e920a9c0968a251f762292060c02b012e13847b381151816367c06085c11659030614980db23763b1a028c46702e60304239846711ca16d42358f81052603cc0284115812e00ac1f1826f0eaa138425c8015000a06842ae82b1051503ce1c580b281634d0419883db1f9d025e015819304de045425c809701b619bc0d040978056367c60581930972025c0588273121603ca058cd9f181612e404b802b032604540588c6f165902c604f824d016206f44e28909034e4a344a182428327045400384b9007a036c1668aab01b62cb208ac16d012f00ac25c8c0b1b3e0eb408a809b16fa3b3c7658007038a025c8c28a7f0cda08ca04bc015032215740c99247012e2cb20eec6a124de45b2092c057024905f60fe801481d3309457340df82fa037a025c04b01d1029e02580a6818f012c0634001809600020edc04b04fd027e025809e80e3012c03841d1809642120e3c04b04c506fe0258274836b012c9a241a7809607fa00bc04b002d01b6025806c8343012c123419d809608ba0c9c04b22d10646025822a82f7012c4b24177809619e20b7c04b11e9057e025840a82bb012c2914159809646720a5c04b232d052602589a4828b012c4774141809626da092c04b029504360258a1281f7012c55d40f7809603da078c04b137503960258888819f012c5a940ad8096)) (q (ReplayFast.packedGroup 6 0x83c08b404786f6034412480390642011c1628037041e004c029875500223b4402e8ef301ba01da02ec249016637240b4918e80a7334c06d404781a200e41908249059a4d9400988af0b3e458201cc00f01a2092401c82d1059217847c14039810e003c068824905320b4401b800106f60cdc00982f905ee05bc100851111b500be0398e230411003e068824900d60dec835820f01a2003c2338299010e1f3c1308037234a004a007c37b20d6083c1bd86bf050e3d4c244850104c22264068824904d60664017875509c20c3c0078011051a18a40a7402f806e09241fc8012804f3efc071402380ba000a00ac09f0222022a009c0e70075002e0af804102ed001e093820f00960afc973811300d9000e00184370026002c001c1d1002a1a2c00392cb002601f443e81b725c24754352820f230a00848c0804d00960a6448d83090aa60424001808d03a2012c2a9891b009a17bc3f1868b06ba2494671830d05e6088c834803312be05c47398e270a7614fc0e7905c802b01f49888968800f01f4003813b03a225a4009894d251203d2003c00702ce10e409f400b8872036a003c1d10d1605440f892cb002601f400a80230096154c0478027005e01c44b1861b00a62494005911b141e246c0518ba3081e257c00386a50042011a005c1d103e2186c029808f0aa60c243f1868b06ba3cfc03d807f00c2002c37687b10f9a05942ba90a31efe1f5c01c84e50a7617c42c2905c8017023c2a983091e9a1de40338f6f089e0414299800a80a7023c2a983090d160bd402980b50d9a1b3c7a687310132019c3ce8205020e018a038c08f03e207447e2892519c60bd40298061971603ac4ab405385ea023c2a983090d16014c030871f0e661f4c080820500c71f5c0f940618dea024c08f8fba805f04dc09a89631f8a2492013c15110f1008e1078012802b0d740e880b7014a41043c687af1db61e1c7a6868b0aa6009c93b808f1ede428c10284d109d242c438886af0886145a009c08700fa02fc02680c1002648fc05e8f25002a248c1b09032802b499c8c44013818202fc02680870356074434c807d0692033c1519033002621cc10c8fc5002a126c0fe802f00c221fc438854124d6008c11a854d03ee39fa030c08301e61fc2017c34903a2398c2a0887f12ba020c0384013817e013403e80870356030406782bd05320a8c20783492066018c0a881d100c2012c017807901ae150405980e114e2158c00940d7810e06ac0608151069201f406782bd206602fc0e8806300c2012c02682990546103c017807914e23da43c687af24e64acc2a580d712a2004c070c0870356030403e80cf057a02fc031804d05320a8c207802f00f23c344b040d7869207447f685050356008c2d38610802708e42f08013041a01440e281c30a0e07545608d79071e1332017c34903a208f40a183df20f20b8c48f81470c2e19ac2a080ed0fea14142d3802e80c7021c03e81ab0182033c1a480bf009a018c1ef821c819f07441a48f690f261d148938086818302fc0268087035601f40e8817b129225a409f8349121e103443e90c702860f7c1718333123608848bd92b90212199484f40bf810e06ac03e81d104920abc05e8349017e05ec4b4863f081902fe0778086817b01f411240a5841e012a034c037017901567f481791282015c15c806e806b00dc8c2820f0d4a3d040c18055009601a406d80350872051408d928d114500d606d8069006a09c4308403581d601cc19882a7006a0bd421c8a2281030afc067407d806e4b8a025c04b014901c624080eb02c5012e07b8037009601c44df404b818203dc00a80370d4a02fc07080570176012c2a0807d010206dc8c291d5058a01340468983061a0bcc0288e14811b1684387408180fa005407b80e100ae02ec0258037110e035c08c812b009a283c0ce897b054e032a03ec0e101ee015c05d804b0a8206a405f801524d64aa424187f10fd23f5c33286610f16008c040807d02fe02341fe872d0b4e0d640728881054e09ec21c81c10f8903968c291d50532013412e87c4809706a400a80f10d1a04a41f280e50f161e348c286e71db60a6402587dd085e05fc0a4859d028103de24980f6817f124c05f80f780e226f2070c18b035a03840608493027a005401b818f031603dc2a0926b2552120c01186650cc21e2c3c685a707fa1cb43d79167004206241ac819702120a9c13d80cb04a60b1c02640e1892604f400a8037031606b407b80c101c2150493586652552120c01180210f161e342d3872d0f5e0d642b88197021209f2096d1d5009904660a889bf0232035a095c98305ea221a08bc117139a092a08cc9bf05fa221a08acd2d03d2078c71f40e180ae063a060c071133d029647e80718872090a02dc08f0e3e1b544f34049965a4bdc71c85e708a24532020c021002a0124103804100b606ec0604049804200544a180b28083010402d8021000a19bc00a8f7d14e20682020c3730042005428d854906f2083c02d800500e200dc0598001014a010406f81cd00920fca020c20f00e2045417280b30cb2016c002802d006e19bc03c85e1002601040ed823b259a41b42544079810e0ccc792807925aa2462038c05b0a3e175a02dc379000a01c407f81c3022a0dcc07080ff1f3a016c61b83ab18a903869088c33238a04645dc4071800a) (ReplayFast.packedGroup 5 0x3c44336803f008608ca007c019003e06dc004800f0032007c096837b165a0d14059401f8012026c0048707001203ec00c800d003e077424f803a803f0034004801f008e47d477686dd00fa00ca004c009001a0064015918524de013479e804d00320294032807280570024036800d0032000c034807309c200ac26384c91ef60a8403886a5006e01dc67483b9098a2354017407180e20cc403a844308c501ce001800d1a0e03fc039807f01960cc4761919102b609747508cfd1ca501ce0aa80d280db0144026c00d0032000c034803500da01849588039000602cc026809c80db00640018069001a00d4036890b1bb24584525803880d3006405280659eda0dea02fc003018a020201dc0031a0e017c06f829701a605846944027800602b406281250195007e0528019803200b400f8f670c21007e00c8027257e2fec0288037005a1844923837b0976318c00f4027804e014400c8037005a18440348f7b00e6129200cc03b003200b400480cb0166000c032804d82d2131201dc0270076009c01687070071009e013804c801f0924007402b849200aa01ac035009902261248088809704840254077849201da042c0c70099020e12481de80eb092403a407f849205d203ec1d7009901ee02582b1009901e61248a2680e7092432d407184920ada036c273009901ae2ae804a80d309248ed4067a086012a031c13300950186133804c80bb09940264053838a0132023c1c3009900ce0fe81d8804f014400180870572070c0e2802d000601bc023827104ca009c042913d03ce04e2013c37b1f7e3f440578026803b368400e8032808f00b401c40339b42392c0198e8f1c1e07e42688b76807703640434039812e0cc2016c00d0175007e35f81a0801b014400f8321001a0344124837b005a0a0c0618076805b092418f800f06f600e401d400f805a03f427c820f001d00ee001837b06420c7c124870f17f6420401d839b023a13240614039841e41aa015c5c7006e172200fc37b003e02cc4e683bd0341007e1bd800d0d7e41ac00f92a51ece3d6c05981c7098605a40858240803f0034068824900d2021c1bd8f51053202cc0b481731ad2119c3e789d30155005e1248c94801f2734127400d80720c7c00680d10492014a006c04702060dec01c8321008e003c0688249059a005c3aa800d003e2aac015401f89c20c4400f8094802f034400780470072000c1248321063e00ec02e806100c6418465282e1139a005a031c49d115d018600180d1001e01cc70a92530411017610780388077094401d81f5025e09746e981e71a3500ee01d81e71e9638da023c0d1049200e418f804700a7))) (q (q (ReplayFast.packedGroup 4 0x3e7400b8059004900060048005001e00041c680088003002c000800d001e00240208505014a000c02f81b500ba4ac4009800703c6154c02d84ec8017003400780a5000200340048041036a017495880270aa60c24064814b008e014c06581ef0016141400a801106461a8432b819f030a06fc1ea846719ee185c0f085cf0171005627a84f30082012427740118006015c0e9400f801e0004004800b001a010407f84df24320324008808916d2029c0c6818501f1004e0868002801f003c0018009000201040da81ef002602140c2819501424582009c1b501fe242c9a6400f800200e2006c00d00120e340048005001a000402080ff09be06d40059219029600440d08b69032a029a006c00900020104006800f00a6011c0f7814b019206840c884f5032a03547188b2c801f002400080410369003600480010082014c0da81ef02fa01ec3df8038800300040048021001203440da84df03de0e149268b2c800300241bc8009245e00240d285050002013c06884df04c22fec95f80870006432c28d817d001a0684033806b0a9643f47ce92bb013d0036068826109be069409181cb02da29e400940018012069414c808701a2098497c801b001a048c03c8001235a0052006c1a51f5a05b415a801280130064004801f001e00a40068a7f230a) (ReplayFast.packedGroup 2 0x2c043805508720162003c00305660004048800701d200dc0c08ee2800f024400180050002001c05280b100160114004805101a6043c958863d00c20452005c005004200d2004cf6d225d001e04382b900050016000802d01624894002817d007a48bc06880cd2442012c01b90cb09ea018c0ca8bfb238a)) (q (ReplayFast.packedGroup 1 0x20a005c05100de021c0be830305f236847478e4b003a14141c680310661000e028806f0046000c10b8443015100260008051000a001c03780230006) (ReplayFast.packedGroup 0 0x144002800700de00040118003006e0024074800b230a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25396 : (runProg 6 (evenMask 217) (s25396,get4 s25396 0) p25396).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h34 h44 h76 h82 h84 h86 h88 h94 h102 h104 h106 h112
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u98 := (R u34 Z1712 34)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s25396 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4761 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1151 u24 24),(R Z5566 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u44 (R u34 Z2147 34) 44),Z6158,(R u44 (R u34 Z2147 34) 44),(R u44 (R u34 Z2147 34) 44)⟩,⟨Z3106,(R Z7120 u94 94),Z3106,Z3106⟩⟩,⟨⟨Z260,Z5089,Z260,Z260⟩,⟨Z1369,Z5701,Z1369,Z1369⟩,⟨Z2361,Z6479,Z2361,Z2361⟩,⟨(R u127 Z3259 127),(R Z7630 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5222 u84 84),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1525 u22 22),(R Z5805 u102 102),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2636 113),(R Z6711 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3465⟩,⟨⟨(R u15 Z741 15),(R Z5447 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1885,Z6015,Z1885,Z1885⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z6921 u70 70) u94 94),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3745⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4812,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1235,Z5592,Z1235,Z1235⟩,⟨(R Z2237 u108 108),Z6260,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3151 127),(R Z7295 u85 85),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z5120 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1399,(R Z5725 u106 106),Z1399,Z1399⟩,⟨Z2401,(R (R Z6527 u94 94) u118 118),Z2401,Z2401⟩,⟨(R u127 Z3294 127),(R Z7687 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u12 Z573 12),(R Z5247 u84 84),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u88 Z1650 88),(R Z5832 u112 112),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2690,(R Z6746 u118 118),Z2690,Z2690⟩,Z3543⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z5481 u106 106),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u34 Z1931 34),(R (R Z6043 u70 70) u85 85),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u113 Z2956 113),(R (R Z6971 u70 70) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4857,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1283 u81 81),(R Z5623 u102 102),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z6320 u85 85),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3197,(R (R Z7412 u85 85) u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u1 Z408 1),Z5147,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1421,Z5750,Z1421,Z1421⟩,⟨(R u113 Z2526 113),Z6600,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3352,(R Z7849 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5273 u84 84) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1789 u33 33),(R Z5852 u106 106),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2767,Z6820,Z2767,Z2767⟩,Z3617⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5509,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2029,(R Z6086 u70 70),Z2029,Z2029⟩,⟨(R Z3012 u106 106),(R Z7013 u70 70),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3848⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4892,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1317,(R Z5656 u106 106),Z1317,Z1317⟩,⟨Z2344,Z6428,Z2344,Z2344⟩,⟨(R u63 Z3238 63),(R Z7467 u85 85),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z455,(R (R Z5174 u106 106) u112 112),Z455,Z455⟩,⟨Z1492,(R Z5779 u112 112),Z1492,Z1492⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6670,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3418⟩,⟨⟨Z691,(R Z5302 u84 84),Z691,Z691⟩,⟨(R u34 Z1821 34),Z5960,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u127 Z2850 127),(R Z6872 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3661⟩,⟨⟨(R Z969 u81 81),Z5536,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2107 u33 33),Z6120,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u127 Z3051 127),(R (R Z7071 u85 85) u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4209 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4772 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1162 88),(R Z5570 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u44 (R u34 Z2151 34) 44),(R Z6163 u118 118),(R u44 (R u34 Z2151 34) 44),(R u44 (R u34 Z2151 34) 44)⟩,⟨Z3115,(R Z7143 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R Z272 u22 22),Z5099,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1376,Z5707,Z1376,Z1376⟩,⟨Z2365,Z6490,Z2365,Z2365⟩,⟨(R u63 Z3265 63),(R Z7637 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5228 u84 84) u106 106),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5812 u102 102) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2660,(R (R Z6716 u70 70) u85 85),Z2660,Z2660⟩,Z3501⟩,⟨⟨(R u79 Z745 79),(R Z5455 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1896 u33 33),(R Z6023 u118 118),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u49 Z2920 49),(R (R (R Z6935 u70 70) u85 85) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4822 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1251,Z5598,Z1251,Z1251⟩,⟨(R u44 Z2243 44),Z6280,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3162 127),Z7331,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z353,Z5127,Z353,Z353⟩,⟨Z1403,(R Z5732 u106 106),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6532 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3316 u112 112),(R Z7727 u94 94),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u12 Z579 12),(R Z5258 u84 84),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5839 u106 106) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2698 u84 84),Z6775,(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3561⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R Z5488 u106 106),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u34 Z1942 34),(R Z6052 u70 70),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2971,(R Z6978 u70 70),Z2971,Z2971⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4866,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1288,(R Z5635 u106 106),Z1288,Z1288⟩,⟨Z2295,(R (R Z6342 u85 85) u118 118),Z2295,Z2295⟩,⟨Z3201,(R Z7422 u85 85),Z3201,Z3201⟩⟩,⟨⟨(R u1 Z423 1),Z5152,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5757 u102 102) u112 112),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2534 113),Z6618,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3378⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5281 u84 84) u102 102) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1799,(R Z5859 u112 112),Z1799,Z1799⟩,⟨(R Z2779 u22 22),Z6826,(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3632⟩,⟨⟨Z917,Z5516,Z917,Z917⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R Z6091 u70 70),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨(R Z3016 u106 106),(R (R Z7032 u70 70) u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4900 u112 112),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1324,(R Z5663 u102 102),Z1324,Z1324⟩,⟨Z2349,(R Z6443 u118 118),Z2349,Z2349⟩,⟨(R u63 Z3247 63),(R Z7567 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u12 Z471 12),(R Z5179 u112 112),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R (R Z1497 u85 85) u94 94),(R (R Z5789 u102 102) u106 106),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u49 Z2598 49),(R Z6694 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3436⟩,⟨⟨Z704,(R (R Z5309 u84 84) u112 112),Z704,Z704⟩,⟨Z1828,Z5980,Z1828,Z1828⟩,⟨Z2860,Z6882,Z2860,Z2860⟩,Z3682⟩,⟨⟨Z990,Z5541,Z990,Z990⟩,⟨Z2125,(R Z6126 u94 94),Z2125,Z2125⟩,⟨(R u127 Z3062 127),(R Z7096 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4593 u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4782 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5579,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u34 Z2156 34),(R Z6234 u85 85),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R Z3121 u108 108),Z7160,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z309 15),(R Z5106 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1389,Z5715,Z1389,Z1389⟩,⟨Z2369,(R Z6503 u94 94),Z2369,Z2369⟩,⟨(R u63 Z3269 63),(R Z7642 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z5235 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5817 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2667,(R Z6723 u70 70),Z2667,Z2667⟩,Z3519⟩,⟨⟨(R u79 Z749 79),(R Z5460 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1917,Z6028,Z1917,Z1917⟩,⟨(R u49 Z2932 49),(R Z6959 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4836,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1259,Z5605,Z1259,Z1259⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6290,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨(R u127 Z3166 127),(R Z7349 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z5136,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1407,(R Z5736 u106 106),Z1407,Z1407⟩,⟨(R Z2478 u40 40),Z6580,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3321,(R Z7731 u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u12 Z586 12),(R Z5262 u84 84),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨(R u34 (R Z1735 u33 33) 34),(R (R Z5843 u106 106) u112 112),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u49 Z2707 49),(R (R Z6782 u85 85) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3589⟩,⟨⟨(R u15 Z767 15),(R Z5492 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1998 u40 40),(R (R Z6058 u70 70) u94 94),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2991,(R (R Z6983 u70 70) u94 94),Z2991,Z2991⟩,Z3826⟩⟩,⟨⟨⟨Z141,(R (R Z4872 u102 102) u112 112),Z141,Z141⟩,⟨Z1294,Z5641,Z1294,Z1294⟩,⟨Z2326,(R Z6348 u85 85),Z2326,Z2326⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z7432 u85 85) u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5161 u102 102) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5769 u106 106),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u49 Z2542 49),Z6626,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3394⟩,⟨⟨Z671,(R Z5291 u84 84),Z671,Z671⟩,⟨Z1811,(R Z5865 u112 112),Z1811,Z1811⟩,⟨(R u63 Z2814 63),(R Z6833 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3639⟩,⟨⟨Z941,(R Z5525 u106 106),Z941,Z941⟩,⟨(R (R u104 Z2081 104) u112 112),(R (R Z6096 u70 70) u118 118),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u63 Z3025 63),(R (R Z7036 u70 70) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5060 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u82 Z1334 82),(R Z5679 u102 102),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2353,(R Z6450 u94 94),Z2353,Z2353⟩,⟨(R u127 Z3251 127),(R Z7585 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z484,(R Z5188 u112 112),Z484,Z484⟩,⟨Z1506,(R (R Z5796 u102 102) u106 106),Z1506,Z1506⟩,⟨(R u113 Z2621 113),Z6700,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3454⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z5425,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u44 Z1838 44),(R Z5986 u94 94),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6889 u70 70),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3697⟩,⟨⟨Z1037,Z5550,Z1037,Z1037⟩,⟨(R Z2134 u106 106),Z6136,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3073,(R Z7107 u94 94),Z3073,Z3073⟩,(R Z4668 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4806 u106 106),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5584,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2229,Z6246,Z2229,Z2229⟩,⟨(R u63 Z3125 63),Z7169,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z331 79),Z5113,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1394,(R Z5720 u102 102),Z1394,Z1394⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6520 u94 94),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3273 63),(R Z7683 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5240 u84 84) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1629,Z5823,Z1629,Z1629⟩,⟨Z2678,(R Z6730 u70 70),Z2678,Z2678⟩,Z3525⟩,⟨⟨(R u79 Z753 79),(R Z5469 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1922 u102 102),(R Z6038 u70 70),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2947 113),(R Z6965 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4848,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1265,(R Z5613 u112 112),Z1265,Z1265⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z6302 u85 85),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3188,Z7387,Z3188,Z3188⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z5141 u106 106),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u12 Z1411 12),Z5745,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u49 Z2515 49),(R Z6595 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3326,(R Z7815 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z630 15),(R Z5266 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1783,(R (R Z5848 u106 106) u112 112),Z1783,Z1783⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6807 u94 94),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3613⟩,⟨⟨(R u79 Z792 79),Z5497,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 Z2006 104),(R Z6068 u70 70),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3002,(R (R (R Z6990 u70 70) u94 94) u118 118),Z3002,Z3002⟩,Z3831⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4885 u106 106) u112 112),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1301,Z5650,Z1301,Z1301⟩,⟨Z2338,Z6414,Z2338,Z2338⟩,⟨(R (R Z3229 u94 94) u118 118),(R (R Z7441 u85 85) u94 94),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z447 65),(R Z5168 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1464,(R Z5773 u106 106),Z1464,Z1464⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6663,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,Z3403⟩,⟨⟨Z685,(R (R Z5295 u84 84) u106 106),Z685,Z685⟩,⟨Z1815,Z5872,Z1815,Z1815⟩,⟨(R u127 Z2837 127),(R Z6838 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3645⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z5532,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2096,Z6106,Z2096,Z2096⟩,⟨(R u63 Z3037 63),Z7062,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z5064 u84 84) u102 102),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1356,(R Z5692 u106 106),Z1356,Z1356⟩,⟨Z2357,Z6462,Z2357,Z2357⟩,⟨(R u127 Z3255 127),Z7604,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5211 u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1513,(R (R Z5800 u102 102) u106 106),Z1513,Z1513⟩,⟨(R u113 Z2632 113),Z6706,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3460⟩,⟨⟨(R u15 Z730 15),(R Z5436 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 Z1863 104),Z5996,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u88 Z2892 88),(R Z6897 u70 70),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3733⟩,⟨⟨(R Z1046 u22 22),(R Z5558 u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u34 Z2141 34),Z6148,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u44 Z3091 44),Z7115,(R u44 Z3091 44),(R u44 Z3091 44)⟩,Z4754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4764 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1153 u24 24),(R Z5567 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 Z2148 44),Z6160,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3108,(R Z7125 u94 94),Z3108,Z3108⟩⟩,⟨⟨Z262,Z5091,Z262,Z262⟩,⟨Z1370,(R Z5702 u112 112),Z1370,Z1370⟩,⟨Z2362,Z6480,Z2362,Z2362⟩,⟨(R u127 Z3260 127),Z7631,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z512,(R Z5224 u84 84),Z512,Z512⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5807 u102 102) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2645,(R Z6712 u118 118),Z2645,Z2645⟩,Z3467⟩,⟨⟨(R u79 Z742 79),(R Z5450 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1892 u33 33),Z6016,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2912,(R Z6929 u70 70),Z2912,Z2912⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4815,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1236,(R Z5594 u112 112),Z1236,Z1236⟩,⟨(R Z2238 u108 108),Z6264,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3152 127),(R (R Z7296 u85 85) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z5123 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u12 Z1400 12),(R Z5728 u112 112),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6528 u94 94) u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3295 127),(R Z7702 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R (R Z5249 u84 84) u102 102),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R Z1655 u94 94),(R Z5833 u112 112),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2694,Z6747,Z2694,Z2694⟩,Z3553⟩,⟨⟨(R u15 Z760 15),(R Z5484 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1933,(R (R Z6044 u70 70) u85 85),Z1933,Z1933⟩,⟨(R u113 Z2958 113),(R Z6973 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4858,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1285 u81 81),(R Z5632 u106 106),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z6328 u85 85),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3198,(R Z7415 u85 85),Z3198,Z3198⟩⟩,⟨⟨(R u1 Z414 1),(R Z5148 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1424,Z5752,Z1424,Z1424⟩,⟨(R u113 Z2527 113),Z6607,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3357,(R Z7852 u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z647 79),(R Z5275 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1791 u33 33),(R Z5853 u112 112),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R Z2776 u22 22),Z6821,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3618⟩,⟨⟨(R u86 (R u82 Z907 82) 86),Z5510,(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨(R u104 Z2062 104),(R Z6087 u70 70),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3013,(R (R Z7014 u70 70) u118 118),Z3013,Z3013⟩,Z3854⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4894 u112 112),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1318,(R Z5659 u112 112),Z1318,Z1318⟩,⟨Z2345,Z6436,Z2345,Z2345⟩,⟨(R u63 Z3239 63),(R (R Z7484 u85 85) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z459,(R Z5175 u106 106),Z459,Z459⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5783 u112 112),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2594,Z6672,Z2594,Z2594⟩,Z3420⟩,⟨⟨Z693,(R (R Z5303 u84 84) u112 112),Z693,Z693⟩,⟨(R u34 Z1822 34),Z5968,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u127 Z2852 127),Z6878,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3665⟩,⟨⟨Z978,(R Z5538 u112 112),Z978,Z978⟩,⟨(R Z2108 u33 33),Z6122,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u127 Z3056 127),(R (R Z7080 u85 85) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4237 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R Z4773 u84 84),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u88 Z1165 88),(R Z5571 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u44 Z2152 44),(R Z6164 u118 118),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3118 u108 108),Z7144,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z273 u22 22),Z5103,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1381,(R Z5708 u102 102),Z1381,Z1381⟩,⟨Z2366,Z6492,Z2366,Z2366⟩,⟨(R u63 Z3266 63),(R Z7639 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z5229 u84 84),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5813 u102 102) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2664,(R Z6718 u70 70),Z2664,Z2664⟩,Z3506⟩,⟨⟨(R u79 Z746 79),Z5456,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1911,(R Z6024 u118 118),Z1911,Z1911⟩,⟨(R u49 Z2921 49),(R (R Z6938 u70 70) u85 85),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4824,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1254,(R Z5599 u102 102),Z1254,Z1254⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6282,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R u127 Z3163 127),(R Z7332 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z354,(R Z5129 u102 102),Z354,Z354⟩,⟨(R u12 Z1404 12),(R Z5733 u106 106),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6571,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3317,(R (R Z7728 u94 94) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R Z5259 u84 84) u102 102),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u34 Z1723 34),(R Z5840 u106 106),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R Z2699 u84 84),(R Z6777 u118 118),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3572⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R Z5489 u106 106),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R u34 Z1943 34),(R Z6054 u70 70),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2986,(R Z6979 u70 70),Z2986,Z2986⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4867,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1289,(R Z5636 u106 106),Z1289,Z1289⟩,⟨Z2300,(R (R Z6344 u85 85) u118 118),Z2300,Z2300⟩,⟨Z3209,(R (R Z7423 u85 85) u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u1 Z426 1),(R Z5153 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1442 u84 84),(R Z5760 u102 102),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2537 113),Z6619,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3380⟩,⟨⟨(R u79 Z658 79),(R (R Z5283 u84 84) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1800,Z5862,Z1800,Z1800⟩,⟨Z2806,(R Z6827 u118 118),Z2806,Z2806⟩,Z3633⟩,⟨⟨Z922,(R Z5517 u112 112),Z922,Z922⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),(R Z6092 u70 70),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R Z3017 u106 106),(R Z7033 u70 70),(R Z3017 u106 106),(R Z3017 u106 106)⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4903,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u82 Z1328 82),(R (R Z5673 u102 102) u106 106),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2350,(R Z6444 u118 118),Z2350,Z2350⟩,⟨(R u127 Z3248 127),Z7575,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u12 Z472 12),(R Z5183 u112 112),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1501,(R Z5791 u102 102),Z1501,Z1501⟩,⟨(R u49 Z2607 49),(R Z6695 u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3437⟩,⟨⟨Z710,(R Z5310 u84 84),Z710,Z710⟩,⟨(R u44 (R u34 Z1832 34) 44),Z5982,(R u44 (R u34 Z1832 34) 44),(R u44 (R u34 Z1832 34) 44)⟩,⟨Z2870,(R Z6883 u118 118),Z2870,Z2870⟩,Z3684⟩,⟨⟨(R (R Z991 u18 18) u24 24),(R Z5544 u106 106),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R Z2130 u106 106),(R Z6127 u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3063 127),Z7104,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4652 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4783 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5581 u112 112),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2189,(R Z6236 u85 85),Z2189,Z2189⟩,⟨(R Z3122 u108 108),(R Z7161 u118 118),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z317 15),(R Z5108 u106 106),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1390,Z5716,Z1390,Z1390⟩,⟨Z2384,(R Z6504 u94 94),Z2384,Z2384⟩,⟨(R u63 Z3270 63),(R Z7658 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z5236 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1606,(R (R Z5819 u106 106) u112 112),Z1606,Z1606⟩,⟨Z2668,(R Z6727 u70 70),Z2668,Z2668⟩,Z3521⟩,⟨⟨(R u79 Z750 79),Z5462,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1918 u102 102),(R Z6030 u70 70),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2940 113),(R (R Z6960 u70 70) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4837,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1260,Z5606,Z1260,Z1260⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6292,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3175,(R Z7350 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z5137,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u12 Z1408 12),(R Z5737 u106 106),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u49 Z2509 49),Z6587,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3323,(R (R Z7732 u94 94) u118 118),Z3323,Z3323⟩⟩,⟨⟨Z618,(R Z5263 u84 84),Z618,Z618⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z5844 u106 106),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u49 Z2719 49),(R (R Z6791 u85 85) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3595⟩,⟨⟨(R u15 Z768 15),(R Z5493 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2001 u40 40),(R (R Z6059 u70 70) u94 94),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2992,(R (R Z6984 u70 70) u94 94),Z2992,Z2992⟩,Z3827⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4874 u102 102),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1295,(R Z5647 u112 112),Z1295,Z1295⟩,⟨Z2327,Z6402,Z2327,Z2327⟩,⟨(R Z3226 u94 94),(R Z7433 u85 85),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u65 Z440 65),(R Z5163 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1447,(R (R Z5770 u106 106) u112 112),Z1447,Z1447⟩,⟨(R u49 Z2543 49),Z6628,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3395⟩,⟨⟨Z676,(R (R Z5292 u84 84) u106 106),Z676,Z676⟩,⟨Z1812,(R Z5869 u112 112),Z1812,Z1812⟩,⟨(R u63 Z2815 63),(R Z6835 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3641⟩,⟨⟨Z960,(R Z5528 u112 112),Z960,Z960⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),(R Z6098 u70 70),(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨(R u63 Z3030 63),Z7055,(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z5061 u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1337 u94 94),(R (R Z5689 u106 106) u112 112),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2354,(R Z6452 u94 94),Z2354,Z2354⟩,⟨(R u127 Z3252 127),(R (R Z7586 u94 94) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z491,(R Z5189 u112 112),Z491,Z491⟩,⟨Z1507,(R (R Z5797 u102 102) u106 106),Z1507,Z1507⟩,⟨(R u113 Z2622 113),(R Z6702 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3455⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z5427 u112 112),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u104 Z1850 104),(R Z5987 u94 94),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6890 u70 70) u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3703⟩,⟨⟨Z1038,(R (R Z5552 u102 102) u106 106),Z1038,Z1038⟩,⟨Z2135,Z6138,Z2135,Z2135⟩,⟨(R u44 Z3085 44),Z7109,(R u44 Z3085 44),(R u44 Z3085 44)⟩,(R Z4680 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4809 u112 112),Z35,Z35⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5586,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2230,Z6248,Z2230,Z2230⟩,⟨(R u63 Z3127 63),(R Z7170 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z335 79),Z5114,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1395,(R (R Z5721 u102 102) u112 112),Z1395,Z1395⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6521 u94 94),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3274 63),Z7684,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5243 u84 84) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1630 u24 24),(R Z5824 u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2681,Z6735,Z2681,Z2681⟩,Z3536⟩,⟨⟨(R u79 Z754 79),(R (R Z5474 u102 102) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1923,(R Z6039 u70 70),Z1923,Z1923⟩,⟨(R u113 Z2952 113),(R Z6968 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4849,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1267,Z5615,Z1267,Z1267⟩,⟨(R u44 Z2256 44),(R (R Z6306 u85 85) u94 94),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3194,Z7392,Z3194,Z3194⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z5143,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1412,(R Z5747 u112 112),Z1412,Z1412⟩,⟨(R u49 Z2518 49),(R Z6596 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3328,(R Z7817 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z631 15),(R Z5267 u84 84),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1786 u33 33),(R (R Z5849 u106 106) u112 112),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2755,(R Z6816 u118 118),Z2755,Z2755⟩,Z3614⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5503 u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u104 Z2007 104),(R Z6071 u70 70),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3004,(R (R Z6991 u70 70) u94 94),Z3004,Z3004⟩,Z3832⟩⟩,⟨⟨⟨Z160,(R Z4886 u106 106),Z160,Z160⟩,⟨Z1304,Z5651,Z1304,Z1304⟩,⟨Z2340,Z6416,Z2340,Z2340⟩,⟨(R u63 Z3234 63),(R (R Z7443 u85 85) u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z449 65),Z5171,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1465,Z5774,Z1465,Z1465⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6664,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,Z3412⟩,⟨⟨Z688,(R (R Z5296 u84 84) u106 106),Z688,Z688⟩,⟨Z1817,(R Z5954 u70 70),Z1817,Z1817⟩,⟨(R u127 Z2846 127),Z6853,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3647⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z5533 u102 102),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2099,(R Z6110 u85 85),Z2099,Z2099⟩,⟨(R u127 Z3045 127),(R Z7066 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3885⟩⟩,⟨⟨⟨Z249,(R (R Z5066 u84 84) u106 106),Z249,Z249⟩,⟨Z1364,(R Z5694 u112 112),Z1364,Z1364⟩,⟨Z2358,Z6470,Z2358,Z2358⟩,⟨(R u127 Z3256 127),(R Z7610 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5215 u84 84) u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1516,(R (R Z5801 u102 102) u106 106),Z1516,Z1516⟩,⟨(R u113 Z2633 113),Z6707,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3462⟩,⟨⟨(R u15 Z732 15),(R Z5439 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5999,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z6899 u70 70) u118 118),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3735⟩,⟨⟨(R Z1048 u22 22),(R Z5559 u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u34 Z2144 34),Z6154,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3093,(R Z7116 u118 118),Z3093,Z3093⟩,Z4756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4767,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1154 u24 24),(R (R Z5568 u106 106) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2149 44),(R Z6161 u118 118),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3110,(R (R Z7126 u94 94) u118 118),Z3110,Z3110⟩⟩,⟨⟨(R Z270 u22 22),(R Z5095 u106 106),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1371,(R Z5703 u112 112),Z1371,Z1371⟩,⟨Z2363,(R Z6486 u118 118),Z2363,Z2363⟩,⟨(R u127 Z3261 127),(R Z7632 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R Z5225 u84 84),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5810 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2647,(R Z6713 u70 70),Z2647,Z2647⟩,Z3498⟩,⟨⟨(R u79 Z743 79),Z5453,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1893 u33 33),Z6018,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u49 Z2914 49),(R (R Z6933 u70 70) u85 85),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z4819 u106 106),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1239,Z5596,Z1239,Z1239⟩,⟨(R Z2240 u108 108),Z6272,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3153 127),Z7320,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z346 79),Z5125,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1401,Z5730,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6530 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3297 127),(R (R Z7710 u94 94) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u12 Z576 12),(R (R Z5254 u84 84) u112 112),(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5834 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2695 u84 84),Z6767,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3557⟩,⟨⟨(R u15 Z761 15),Z5485,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1934,(R Z6050 u70 70),Z1934,Z1934⟩,⟨Z2961,(R Z6974 u70 70),Z2961,Z2961⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4861 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1286 u81 81),(R Z5633 u106 106),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u44 (R u12 Z2262 12) 44),(R Z6336 u85 85),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3199,(R Z7417 u85 85),Z3199,Z3199⟩⟩,⟨⟨(R u1 Z415 1),(R Z5150 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1427,(R (R Z5754 u102 102) u106 106),Z1427,Z1427⟩,⟨(R u113 Z2530 113),Z6608,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3372⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5278 u84 84) u102 102) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1796,(R Z5857 u112 112),Z1796,Z1796⟩,⟨(R Z2777 u22 22),Z6823,(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3619⟩,⟨⟨(R u86 (R u82 Z908 82) 86),(R Z5514 u106 106),(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨(R u104 Z2063 104),(R Z6088 u70 70),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R Z3014 u106 106),(R Z7015 u70 70),(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z3861⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4898 u112 112),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u82 Z1322 82),Z5661,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2347,Z6438,Z2347,Z2347⟩,⟨(R u63 Z3241 63),(R (R Z7486 u85 85) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u12 Z460 12),(R Z5176 u106 106),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5784 u112 112),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u49 Z2596 49),Z6690,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3432⟩,⟨⟨Z694,(R (R Z5307 u84 84) u112 112),Z694,Z694⟩,⟨(R u44 Z1826 44),(R Z5970 u85 85),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2855,(R Z6879 u118 118),Z2855,Z2855⟩,Z3668⟩,⟨⟨Z979,Z5539,Z979,Z979⟩,⟨(R Z2109 u33 33),Z6124,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u127 Z3057 127),(R Z7081 u85 85),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4393 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4777 u84 84) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1181 u85 85),(R Z5573 u112 112),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u34 Z2153 34),Z6166,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z3119,(R Z7150 u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z305 15),Z5104,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1387,(R Z5710 u106 106),Z1387,Z1387⟩,⟨Z2367,(R Z6498 u94 94),Z2367,Z2367⟩,⟨(R u63 Z3267 63),(R Z7640 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z5231 u84 84) u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5814 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2665,(R Z6719 u70 70),Z2665,Z2665⟩,Z3510⟩,⟨⟨(R u79 Z747 79),(R Z5457 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1912,Z6026,Z1912,Z1912⟩,⟨(R u49 Z2927 49),(R (R (R Z6944 u70 70) u85 85) u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4825,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1256,(R Z5601 u106 106),Z1256,Z1256⟩,⟨(R u44 Z2248 44),(R Z6286 u118 118),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3164 127),(R Z7341 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z364,(R Z5131 u106 106),Z364,Z364⟩,⟨Z1405,(R (R Z5734 u106 106) u112 112),Z1405,Z1405⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6572,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3318,(R Z7729 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R Z5260 u84 84),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u34 (R Z1733 u33 33) 34),(R Z5841 u106 106),(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨Z2700,Z6778,Z2700,Z2700⟩,Z3575⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R Z5490 u106 106) u112 112),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z1944,(R Z6055 u70 70),Z1944,Z1944⟩,⟨Z2989,(R (R Z6980 u70 70) u118 118),Z2989,Z2989⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4869 u102 102) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1291,(R Z5637 u106 106),Z1291,Z1291⟩,⟨Z2318,(R Z6346 u85 85),Z2318,Z2318⟩,⟨Z3215,(R Z7426 u85 85),Z3215,Z3215⟩⟩,⟨⟨Z429,Z5156,Z429,Z429⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5761 u106 106),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6623 u118 118),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3392⟩,⟨⟨(R u79 Z660 79),(R (R Z5284 u84 84) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1808,(R Z5863 u112 112),Z1808,Z1808⟩,⟨(R u63 Z2808 63),Z6828,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3635⟩,⟨⟨Z924,Z5521,Z924,Z924⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z6094 u70 70) u118 118),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z3018,(R (R Z7034 u70 70) u118 118),Z3018,Z3018⟩,Z3873⟩⟩,⟨⟨⟨Z194,(R Z5058 u84 84),Z194,Z194⟩,⟨(R u82 Z1329 82),(R (R Z5676 u102 102) u112 112),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2351,Z6446,Z2351,Z2351⟩,⟨(R u127 Z3249 127),Z7577,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u12 Z475 12),Z5186,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1503,(R (R Z5792 u102 102) u112 112),Z1503,Z1503⟩,⟨(R u49 Z2609 49),(R Z6696 u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3451⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z5312 u84 84),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u44 (R u34 Z1833 34) 44),Z5984,(R u44 (R u34 Z1833 34) 44),(R u44 (R u34 Z1833 34) 44)⟩,⟨(R Z2880 u40 40),(R (R Z6886 u70 70) u85 85),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3686⟩,⟨⟨(R (R Z992 u18 18) u24 24),(R Z5547 u112 112),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R Z2131 u106 106),(R Z6128 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3068,(R Z7105 u118 118),Z3068,Z3068⟩,(R (R Z4657 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4800,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1216 88),(R Z5582 u112 112),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u44 Z2191 44),Z6242,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3123 u108 108),Z7162,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z320 15),(R Z5111 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1392,(R Z5717 u102 102),Z1392,Z1392⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R Z6512 u94 94),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3271 63),(R Z7665 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z5237 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1627 u24 24),(R Z5820 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2670,(R Z6728 u70 70),Z2670,Z2670⟩,Z3522⟩,⟨⟨(R u79 Z751 79),Z5463,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1919 u102 102),(R Z6031 u70 70),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2943 113),(R Z6962 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4838,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1262,Z5607,Z1262,Z1262⟩,⟨(R u44 Z2253 44),(R Z6298 u85 85),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3177,(R (R Z7351 u94 94) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z5138,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1409,(R Z5739 u112 112),Z1409,Z1409⟩,⟨(R u49 Z2510 49),Z6588,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,(R Z7794 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5264 u84 84) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z5845 u106 106),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u113 Z2738 113),(R Z6792 u85 85),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3602⟩,⟨⟨(R u79 Z786 79),(R Z5495 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2002 u40 40),(R (R Z6060 u70 70) u94 94),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2995,(R (R Z6988 u70 70) u94 94),Z2995,Z2995⟩,Z3829⟩⟩,⟨⟨⟨Z147,(R Z4875 u102 102),Z147,Z147⟩,⟨Z1298,(R Z5648 u112 112),Z1298,Z1298⟩,⟨Z2329,Z6404,Z2329,Z2329⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R Z7436 u85 85) u94 94),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z441 65),(R Z5164 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1452,(R Z5771 u106 106),Z1452,Z1452⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6660,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,Z3397⟩,⟨⟨Z679,(R (R Z5293 u84 84) u106 106),Z679,Z679⟩,⟨Z1813,(R Z5870 u112 112),Z1813,Z1813⟩,⟨(R u63 Z2826 63),(R Z6836 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3642⟩,⟨⟨Z961,Z5529,Z961,Z961⟩,⟨Z2084,(R Z6099 u70 70),Z2084,Z2084⟩,⟨(R u63 Z3031 63),Z7056,(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5062 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1341,(R Z5690 u106 106),Z1341,Z1341⟩,⟨Z2355,Z6458,Z2355,Z2355⟩,⟨(R u127 Z3253 127),(R Z7587 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z502,Z5191,Z502,Z502⟩,⟨Z1510,(R (R (R Z5798 u102 102) u106 106) u112 112),Z1510,Z1510⟩,⟨(R u113 Z2623 113),(R Z6703 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3456⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z5429,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u104 Z1851 104),(R Z5988 u94 94),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6893 u70 70),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3726⟩,⟨⟨(R Z1044 u22 22),(R (R Z5555 u102 102) u112 112),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u44 (R u34 Z2138 34) 44),Z6139,(R u44 (R u34 Z2138 34) 44),(R u44 (R u34 Z2138 34) 44)⟩,⟨Z3086,Z7112,Z3086,Z3086⟩,(R Z4716 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4810,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5587,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2235,(R Z6250 u94 94),Z2235,Z2235⟩,⟨(R u63 Z3128 63),Z7171,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z340 79),Z5115,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1396,(R Z5723 u102 102),Z1396,Z1396⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6522 u94 94),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3291 127),(R Z7685 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z5245 u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1631 u24 24),Z5826,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2684,Z6736,Z2684,Z2684⟩,Z3539⟩,⟨⟨(R u79 Z757 79),(R Z5475 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u34 Z1929 34),(R Z6040 u70 70),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u113 Z2953 113),(R (R Z6969 u70 70) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4852 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1268,(R (R Z5618 u102 102) u106 106),Z1268,Z1268⟩,⟨(R u44 (R u12 Z2257 12) 44),(R (R Z6308 u85 85) u94 94),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3195,(R Z7395 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z5144 u112 112),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u12 Z1413 12),(R Z5748 u112 112),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6598,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3335,Z7839,Z3335,Z3335⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5270 u84 84) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1787 u33 33),(R Z5850 u106 106),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2756,Z6817,Z2756,Z2756⟩,Z3615⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5504 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2009 104),(R Z6079 u70 70),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3006,(R Z7008 u70 70),Z3006,Z3006⟩,Z3842⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4888 u106 106),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1307,Z5652,Z1307,Z1307⟩,⟨Z2342,Z6418,Z2342,Z2342⟩,⟨(R u63 Z3235 63),(R (R Z7459 u85 85) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z5172 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1470,(R Z5775 u112 112),Z1470,Z1470⟩,⟨(R u113 Z2569 113),(R Z6667 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3415⟩,⟨⟨Z689,(R (R Z5297 u84 84) u106 106),Z689,Z689⟩,⟨Z1818,(R Z5955 u70 70),Z1818,Z1818⟩,⟨(R u127 Z2847 127),(R Z6854 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3649⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z5534,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R Z2104 u33 33),(R Z6112 u85 85),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u127 Z3049 127),Z7067,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3886⟩⟩,⟨⟨⟨Z251,(R (R Z5069 u84 84) u112 112),Z251,Z251⟩,⟨Z1366,(R Z5698 u112 112),Z1366,Z1366⟩,⟨Z2359,Z6472,Z2359,Z2359⟩,⟨(R u127 Z3257 127),(R Z7621 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5218 u84 84) u112 112),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1519,(R Z5802 u102 102),Z1519,Z1519⟩,⟨(R u113 Z2634 113),Z6708,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3463⟩,⟨⟨(R u15 Z734 15),Z5442,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1871,Z6000,Z1871,Z1871⟩,⟨(R u88 Z2903 88),(R Z6900 u70 70),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3739⟩,⟨⟨Z1129,(R Z5562 u112 112),Z1129,Z1129⟩,⟨(R u34 Z2145 34),Z6155,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3099,Z7117,Z3099,Z3099⟩,Z4757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4771 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1161 88),(R Z5569 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u44 (R u34 Z2150 34) 44),(R Z6162 u118 118),(R u44 (R u34 Z2150 34) 44),(R u44 (R u34 Z2150 34) 44)⟩,⟨Z3112,(R Z7127 u94 94),Z3112,Z3112⟩⟩,⟨⟨(R Z271 u22 22),(R Z5098 u112 112),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1375,(R Z5704 u112 112),Z1375,Z1375⟩,⟨Z2364,(R Z6488 u118 118),Z2364,Z2364⟩,⟨(R u127 Z3263 127),(R Z7635 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z5226 u84 84) u102 102),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5811 u102 102) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2652,(R Z6715 u70 70),Z2652,Z2652⟩,Z3500⟩,⟨⟨(R u79 Z744 79),Z5454,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1894 u33 33),(R Z6022 u118 118),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u49 Z2917 49),(R (R Z6934 u70 70) u85 85),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4820,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1247,Z5597,Z1247,Z1247⟩,⟨Z2241,Z6279,Z2241,Z2241⟩,⟨(R u127 Z3154 127),(R Z7321 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z349,Z5126,Z349,Z349⟩,⟨(R u12 Z1402 12),Z5731,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6531 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3299 127),(R Z7720 u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u44 (R u12 Z578 12) 44),(R Z5257 u84 84),(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5838 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2696 u84 84),(R Z6768 u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3560⟩,⟨⟨(R u15 Z762 15),Z5486,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u34 Z1941 34),(R Z6051 u70 70),(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨Z2965,(R Z6976 u70 70),Z2965,Z2965⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4864 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1287 u81 81),(R (R Z5634 u106 106) u112 112),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u44 Z2263 44),(R Z6338 u85 85),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3200,(R (R Z7421 u85 85) u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u1 Z420 1),Z5151,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1433,(R Z5755 u102 102),Z1433,Z1433⟩,⟨(R u113 Z2531 113),Z6616,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3375⟩,⟨⟨(R u79 Z656 79),(R (R Z5279 u84 84) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1798,(R Z5858 u112 112),Z1798,Z1798⟩,⟨(R Z2778 u22 22),Z6825,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3620⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z5515,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R u104 Z2075 104),(R Z6090 u70 70),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R Z3015 u106 106),(R Z7031 u70 70),(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4899 u112 112),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u82 Z1323 82),Z5662,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2348,(R Z6442 u118 118),Z2348,Z2348⟩,⟨(R u63 Z3244 63),(R (R Z7488 u85 85) u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u12 Z470 12),(R Z5177 u106 106),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R Z1496 u94 94),(R Z5785 u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2597 49),Z6691,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3434⟩,⟨⟨Z695,(R (R Z5308 u84 84) u112 112),Z695,Z695⟩,⟨(R u44 Z1827 44),Z5978,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2859,(R Z6881 u118 118),Z2859,Z2859⟩,Z3680⟩,⟨⟨Z980,Z5540,Z980,Z980⟩,⟨Z2122,(R Z6125 u94 94),Z2122,Z2122⟩,⟨(R u127 Z3061 127),Z7095,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4525 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4780 u84 84) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5574,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u34 Z2154 34),Z6168,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R Z3120 u108 108),Z7159,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z308 15),Z5105,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1388,(R Z5713 u112 112),Z1388,Z1388⟩,⟨Z2368,(R Z6500 u94 94),Z2368,Z2368⟩,⟨(R u63 Z3268 63),(R (R Z7641 u94 94) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z5233 u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5816 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2666,(R (R Z6720 u70 70) u94 94),Z2666,Z2666⟩,Z3517⟩,⟨⟨(R u79 Z748 79),Z5458,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1913,Z6027,Z1913,Z1913⟩,⟨(R u49 Z2930 49),(R (R Z6945 u70 70) u85 85),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3762⟩⟩,⟨⟨⟨Z88,Z4827,Z88,Z88⟩,⟨Z1257,(R Z5604 u112 112),Z1257,Z1257⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z6288 u118 118),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u127 Z3165 127),Z7342,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z5134 u112 112),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u12 Z1406 12),(R Z5735 u106 106),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6579,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3320,(R (R Z7730 u94 94) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R (R Z5261 u84 84) u106 106),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u34 (R Z1734 u33 33) 34),(R Z5842 u106 106),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u49 Z2706 49),(R Z6781 u85 85),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3579⟩,⟨⟨(R u15 Z766 15),(R Z5491 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1977,(R Z6056 u70 70),Z1977,Z1977⟩,⟨Z2990,(R Z6981 u70 70),Z2990,Z2990⟩,Z3823⟩⟩,⟨⟨⟨Z139,(R Z4870 u102 102),Z139,Z139⟩,⟨Z1292,(R Z5639 u112 112),Z1292,Z1292⟩,⟨Z2319,(R Z6347 u85 85),Z2319,Z2319⟩,⟨(R Z3224 u118 118),(R Z7431 u85 85),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5158 u102 102) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5768 u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2541,(R Z6624 u118 118),Z2541,Z2541⟩,Z3393⟩,⟨⟨Z669,(R (R Z5288 u84 84) u112 112),Z669,Z669⟩,⟨Z1809,(R Z5864 u112 112),Z1809,Z1809⟩,⟨(R u63 Z2811 63),(R Z6830 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3637⟩,⟨⟨Z935,(R Z5523 u102 102),Z935,Z935⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R Z6095 u70 70) u118 118),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u63 Z3024 63),(R Z7035 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5059 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1330,(R Z5678 u102 102),Z1330,Z1330⟩,⟨Z2352,Z6448,Z2352,Z2352⟩,⟨(R u127 Z3250 127),(R Z7580 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z478,(R Z5187 u112 112),Z478,Z478⟩,⟨Z1504,(R Z5795 u102 102),Z1504,Z1504⟩,⟨(R u49 Z2610 49),Z6698,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3452⟩,⟨⟨(R Z719 u70 70),(R Z5424 u106 106),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u34 Z1834 34),(R Z5985 u94 94),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R Z2881 u24 24),(R Z6888 u70 70),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3688⟩,⟨⟨(R Z995 u24 24),Z5549,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2133 u106 106),Z6135,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3071,Z7106,Z3071,Z3071⟩,(R (R Z4660 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4803,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1217 88),(R Z5583 u112 112),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2205,Z6244,Z2205,Z2205⟩,⟨Z3124,(R Z7168 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z328 79),Z5112,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1393,(R (R Z5718 u102 102) u106 106),Z1393,Z1393⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z6519 u94 94),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3272 63),Z7677,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5238 u84 84) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1628 u24 24),(R Z5822 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2671,(R (R Z6729 u70 70) u118 118),Z2671,Z2671⟩,Z3524⟩,⟨⟨(R u79 Z752 79),(R Z5466 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1920 u102 102),(R Z6032 u70 70),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2946 113),(R Z6963 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4842 u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1264,(R Z5610 u106 106),Z1264,Z1264⟩,⟨(R u44 Z2254 44),(R Z6300 u85 85),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3182,(R Z7352 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5139 u102 102),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u12 Z1410 12),(R Z5743 u112 112),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u49 Z2511 49),Z6590,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3325,(R Z7813 u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z622 15),(R Z5265 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1765,(R (R Z5847 u106 106) u112 112),Z1765,Z1765⟩,⟨(R u113 Z2743 113),Z6806,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3604⟩,⟨⟨(R u79 Z787 79),Z5496,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z2004 104),(R Z6067 u70 70),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2998,(R (R Z6989 u70 70) u94 94),Z2998,Z2998⟩,Z3830⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4883 u106 106),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1300,(R Z5649 u112 112),Z1300,Z1300⟩,⟨Z2330,(R Z6408 u94 94),Z2330,Z2330⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R Z7440 u85 85) u94 94),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5165 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1455,(R Z5772 u106 106),Z1455,Z1455⟩,⟨(R u49 Z2546 49),Z6662,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3399⟩,⟨⟨Z682,(R (R (R Z5294 u84 84) u106 106) u112 112),Z682,Z682⟩,⟨Z1814,(R Z5871 u112 112),Z1814,Z1814⟩,⟨(R u127 Z2834 127),(R (R Z6837 u94 94) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3644⟩,⟨⟨Z963,Z5531,Z963,Z963⟩,⟨Z2095,(R Z6100 u70 70),Z2095,Z2095⟩,⟨(R u63 Z3036 63),(R Z7057 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5063 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1343,(R Z5691 u106 106),Z1343,Z1343⟩,⟨Z2356,Z6460,Z2356,Z2356⟩,⟨(R u127 Z3254 127),(R Z7603 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z506 u76 76),Z5192,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1512,(R (R Z5799 u102 102) u106 106),Z1512,Z1512⟩,⟨(R u113 Z2624 113),(R Z6704 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3458⟩,⟨⟨(R u15 Z728 15),Z5432,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1854,Z5994,Z1854,Z1854⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6895 u70 70),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3729⟩,⟨⟨(R Z1045 u22 22),(R Z5557 u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u44 Z2139 44),Z6146,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u44 Z3087 44),Z7114,(R u44 Z3087 44),(R u44 Z3087 44)⟩,(R Z4751 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4811,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5589 u102 102),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2236 u108 108),(R Z6252 u94 94),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3140 63),(R Z7172 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z341 79),Z5116,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u12 Z1397 12),(R Z5724 u102 102),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R Z6526 u94 94) u118 118),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3292 127),Z7686,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u12 Z567 12),(R Z5246 u84 84),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u88 Z1649 88),(R Z5828 u112 112),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2687,(R Z6737 u94 94),Z2687,Z2687⟩,Z3542⟩,⟨⟨Z758,(R (R Z5477 u102 102) u112 112),Z758,Z758⟩,⟨(R u34 Z1930 34),(R (R Z6042 u70 70) u85 85),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u113 Z2955 113),(R Z6970 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4855 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1282 u81 81),(R (R Z5621 u102 102) u112 112),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u44 (R u12 Z2258 12) 44),(R Z6314 u85 85),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3196,Z7396,Z3196,Z3196⟩⟩,⟨⟨Z406,Z5146,Z406,Z406⟩,⟨(R u12 Z1414 12),(R Z5749 u112 112),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u113 Z2525 113),Z6599,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3341,Z7841,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z645 79),(R Z5271 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1788 u33 33),(R Z5851 u106 106),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2764,(R Z6818 u94 94),Z2764,Z2764⟩,Z3616⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5505 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2010 104),(R Z6080 u70 70),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3009,(R Z7012 u70 70),Z3009,Z3009⟩,Z3847⟩⟩,⟨⟨⟨Z164,(R Z4890 u112 112),Z164,Z164⟩,⟨(R u82 Z1316 82),(R Z5654 u102 102),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2343,Z6426,Z2343,Z2343⟩,⟨(R u63 Z3237 63),(R (R Z7466 u85 85) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z5173 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1471,Z5777,Z1471,Z1471⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6668 u118 118),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3417⟩,⟨⟨Z690,(R (R Z5299 u84 84) u112 112),Z690,Z690⟩,⟨(R u44 (R u34 Z1820 34) 44),Z5958,(R u44 (R u34 Z1820 34) 44),(R u44 (R u34 Z1820 34) 44)⟩,⟨(R u127 Z2849 127),(R Z6861 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3651⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z5535 u106 106),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R Z2105 u33 33),Z6118,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u127 Z3050 127),(R Z7070 u85 85),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4173 u112 112)⟩⟩,⟨⟨⟨Z258,(R Z5072 u84 84),Z258,Z258⟩,⟨Z1367,Z5700,Z1367,Z1367⟩,⟨Z2360,Z6478,Z2360,Z2360⟩,⟨(R u127 Z3258 127),(R Z7628 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z5221 u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1522 u22 22),(R (R Z5803 u102 102) u112 112),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2635 113),(R Z6710 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3464⟩,⟨⟨(R u15 Z735 15),Z5443,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1873,Z6007,Z1873,Z1873⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6920 u70 70),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3742⟩,⟨⟨Z1141,Z5564,Z1141,Z1141⟩,⟨Z2146,Z6156,Z2146,Z2146⟩,⟨Z3101,(R Z7119 u94 94),Z3101,Z3101⟩,(R Z4759 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25396 ok25396)
