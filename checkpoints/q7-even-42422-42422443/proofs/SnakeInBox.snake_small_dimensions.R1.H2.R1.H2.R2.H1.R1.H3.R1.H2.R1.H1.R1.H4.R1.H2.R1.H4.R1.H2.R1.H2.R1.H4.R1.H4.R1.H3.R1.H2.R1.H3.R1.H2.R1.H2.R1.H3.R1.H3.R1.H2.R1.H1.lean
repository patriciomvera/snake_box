import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s30753 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 8707755023276515573828) (lf 57349)) (node (lf 6510092321) (lf 15033983072) (lf 6510092321) (lf 6510092321)) (node (lf 1941645) (lf 8043708263219759530048) (lf 1941645) (lf 1941645)) (node (lf 16040714415) (lf 666607514057605128) (lf 16040714415) (lf 16040714415))) (node (node (lf 1138699) (lf 3342701) (lf 1138699) (lf 1138699)) (node (lf 8633859947400709554314) (lf 113259361976336) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 66526963769417) (lf 9298240000213807661152) (lf 66526963769417) (lf 66526963769417)) (node (lf 7986798679) (lf 81373255860236) (lf 7986798679) (lf 7986798679))) (node (node (lf 1319057) (lf 1135014318145765392) (lf 1319057) (lf 1319057)) (node (lf 64324987297813) (lf 102266124582956) (lf 64324987297813) (lf 64324987297813)) (node (lf 17248821465) (lf 1004418175557320724) (lf 17248821465) (lf 17248821465)) (node (lf 141304224719085) (lf 8560181044298291658772) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3959644179) (lf 837769597188259894) (lf 3959644179) (lf 3959644179)) (node (lf 614467) (lf 7896071253637961613364) (lf 614467) (lf 614467)) (node (lf 7584161865) (lf 13288333382) (lf 7584161865) (lf 7584161865)) (node (lf 3211529) (lf 134151559610406) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204359) (lf 3490121) (lf 8707836095766389784658) (lf 1204359)) (node (lf 1400995) (lf 1135030262339436640) (lf 1400995) (lf 1400995)) (node (lf 1843407) (lf 13825065032) (lf 1843407) (lf 1843407)) (node (lf 17248952557) (lf 1062924286098178056) (lf 17248952557) (lf 17248952557))) (node (node (lf 15944059559947) (lf 3449251) (lf 15944059559947) (lf 15944059559947)) (node (lf 11142112669538808283150) (lf 7084360458003596869660) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 121510733439179) (lf 9127583752) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259515496) (lf 7969759128750899150860) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 29139004465171) (lf 963877533110681628) (lf 29139004465171) (lf 29139004465171)) (node (lf 16577388723) (lf 9150512896649229615148) (lf 16577388723) (lf 16577388723)) (node (lf 1990887) (lf 1564708) (lf 1990887) (lf 1990887)) (node (lf 1007711) (lf 882798990016725028) (lf 1007711) (lf 1007711))) (node (node (lf 10477894764999764770828) (lf 12483584058) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 98530627489893313900199942) (lf 123157382692916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040960235) (lf 16376389748) (lf 16040960235) (lf 16040960235)) (node (lf 3326229) (lf 8560172049193664806954) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483200005) (lf 3473751) (lf 2483200005) (lf 2483200005)) (node (lf 127005338427527) (lf 9150359758868735950864) (lf 127005338427527) (lf 127005338427527)) (node (lf 12470512451469747699730) (lf 1135030259721961544) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443662515) (lf 8560090965708674318344) (lf 16443662515) (lf 16443662515))) (node (node (lf 11610988677) (lf 3441023) (lf 11610988677) (lf 11610988677)) (node (lf 16174817455) (lf 1008892084880998428) (lf 16174817455) (lf 16174817455)) (node (lf 68725718605853) (lf 1099000913752653832) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249018073) (lf 8707908114877520871436) (lf 17249018073) (lf 17249018073))) (node (node (lf 1237015) (lf 927836092177694764) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 7084360467899201519662) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315693605) (lf 122610311200804) (lf 7315693605) (lf 7315693605)) (node (lf 1958111) (lf 16375513124) (lf 1958111) (lf 1958111))) (node (node (lf 990878240020267148) (lf 12885426211) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729259986953) (lf 8265006136212335362102) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788193594314407980) (lf 972886377539240006) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3424553) (lf 9002893911361545863218) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11208302727) (lf 3408225) (lf 11208302727) (lf 11208302727)) (node (lf 58827831877675) (lf 7084387473004291375120) (lf 58827831877675) (lf 58827831877675)) (node (lf 103367511432038939215052822) (lf 138552827412566) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641320629) (lf 7969885227341442498568) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11745222791) (lf 878301992559493136) (lf 11745222791) (lf 11745222791)) (node (lf 32439284424723) (lf 9298239962830412316700) (lf 32439284424723) (lf 32439284424723)) (node (lf 794719) (lf 105013292859412) (lf 794719) (lf 794719)) (node (lf 16846315707) (lf 7969795161945964691476) (lf 16846315707) (lf 16846315707))) (node (node (lf 10805747849) (lf 13087653934) (lf 10805747849) (lf 10805747849)) (node (lf 516151) (lf 8265069182209072152622) (lf 516151) (lf 516151)) (node (lf 16040927463) (lf 1004421475300212774) (lf 16040927463) (lf 16040927463)) (node (lf 17249050817) (lf 1062977062656868388) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564833) (lf 123156241842248) (lf 1564833) (lf 1564833)) (node (lf 14698537163) (lf 12482838586) (lf 14698537163) (lf 14698537163)) (node (lf 7584211051) (lf 990910671653404760) (lf 7584211051) (lf 7584211051)) (node (lf 3359031) (lf 118760812511306) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548869) (lf 3195205) (lf 8707836088069808390212) (lf 548869)) (node (lf 15100813469) (lf 16913031292) (lf 15100813469) (lf 15100813469)) (node (lf 1695823) (lf 117660629778496) (lf 1695823) (lf 1695823)) (node (lf 70926084186217) (lf 7231790284410349322248) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5033517067) (lf 3441009) (lf 5033517067) (lf 5033517067)) (node (lf 24741897609229) (lf 8265123208911926280208) (lf 24741897609229) (lf 24741897609229)) (node (lf 1549304248956297288) (lf 666607518017028104) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 16712130791) (lf 747674506507878412) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 878300893853155356) (lf 5570207763) (lf 5570207763)) (node (lf 12148170901) (lf 8265006130714777223212) (lf 12148170901) (lf 12148170901)) (node (lf 876645) (lf 1004423673115541524) (lf 876645) (lf 876645)) (node (lf 9445872513900345131228) (lf 9002983966861419020308) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10537361547) (lf 13087719478) (lf 10537361547) (lf 10537361547)) (node (lf 1663171) (lf 9298023803242437673012) (lf 1663171) (lf 1663171)) (node (lf 136905372803301) (lf 14966997074) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293453) (lf 8560280133385698639910) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335435) (lf 3260747) (lf 9003056061838852423768) (lf 1335435)) (node (lf 6778363941) (lf 7084252365015470014480) (lf 6778363941) (lf 6778363941)) (node (lf 15101190289) (lf 1117005965339246664) (lf 15101190289) (lf 15101190289)) (node (lf 2105585) (lf 7231871349203642138632) (lf 2105585) (lf 2105585))) (node (node (lf 24740957921293) (lf 3187075) (lf 24740957921293) (lf 24740957921293)) (node (lf 11745452175) (lf 100066027552796) (lf 11745452175) (lf 11745452175)) (node (lf 138003407855819) (lf 891817738707189768) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872528070710125199448) (lf 120955675049996) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 1243022086335799314) (lf 1080953531236483100) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 12953510069) (lf 131952938975276) (lf 12953510069) (lf 12953510069)) (node (lf 1925315) (lf 107758515421220) (lf 1925315) (lf 1925315)) (node (lf 2105595) (lf 882803388063301668) (lf 2105595) (lf 2105595))) (node (node (lf 10478164982626875768844) (lf 981891933633462330) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 127008023109831) (lf 8265105214304626065460) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 1004413780731969604) (lf 16846250187) (lf 16846250187)) (node (lf 3490077) (lf 8560262121186212380714) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981061849222) (lf 7084360451406527102992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410953375891) (lf 123159127523406) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315699) (lf 111059801817096) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140973579) (lf 89619861889040) (lf 1140973579) (lf 1140973579)) (node (lf 16174653585) (lf 113260167282716) (lf 16174653585) (lf 16174653585)) (node (lf 1567320846287716380) (lf 122604942032908) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8389615731) (lf 882786895388770324) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237127) (lf 981879287706239020) (lf 1237127) (lf 1237127)) (node (lf 11585104751532957843482) (lf 9297969756748374245422) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15906709733) (lf 129749620613156) (lf 15906709733) (lf 15906709733)) (node (lf 8658067569) (lf 1062957271447273508) (lf 8658067569) (lf 8658067569))) (node (node (lf 270351) (lf 981890282822516800) (lf 270351) (lf 270351)) (node (lf 57730333745161) (lf 1116992771199664182) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175177963) (lf 1062972120894373958) (lf 16175177963) (lf 16175177963)) (node (lf 3162411) (lf 8560262125584258891826) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 11208417415) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 7600923328666862616592) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311441649815) (lf 138553095848026) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641205941) (lf 8560199052099731406856) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1187857) (lf 864770297789153296) (lf 1187857) (lf 1187857)) (node (lf 92487031319405306755432466) (lf 7084360466799689891884) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1843423) (lf 1004393986301149204) (lf 1843423) (lf 1843423)) (node (lf 9298289549712696230074) (lf 111060607123476) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14563844233) (lf 1116999921649516590) (lf 14563844233) (lf 14563844233)) (node (lf 1564855) (lf 7084369478396991160372) (lf 1564855) (lf 1564855)) (node (lf 16040911047) (lf 882798991828877354) (lf 16040911047) (lf 16040911047)) (node (lf 17248952545) (lf 93469628776486) (lf 17248952545) (lf 17248952545))) (node (node (lf 1564827) (lf 963883583041880142) (lf 1564827) (lf 1564827)) (node (lf 1663173) (lf 123157785346106) (lf 1663173) (lf 1663173)) (node (lf 7449960527) (lf 1062972122102333528) (lf 7449960527) (lf 7449960527)) (node (lf 3522871) (lf 120960775323736) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286739) (lf 3342661) (lf 9003074065242245660740) (lf 286739)) (node (lf 15100813457) (lf 1008926174237950042) (lf 15100813457) (lf 15100813457)) (node (lf 16040714443) (lf 136352327729216) (lf 16040714443) (lf 16040714443)) (node (lf 1657395039200723048) (lf 765686706262540296) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13624254603) (lf 3539313) (lf 13624254603) (lf 13624254603)) (node (lf 1351139264859242508) (lf 9298167898639304491024) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 16711950553) (lf 122604673597448) (lf 16711950553) (lf 16711950553)) (node (lf 16577880247) (lf 891789696731217932) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013707411) (lf 878304192388087836) (lf 12013707411) (lf 12013707411)) (node (lf 134152566751380) (lf 11543314476) (lf 134152566751380) (lf 134152566751380)) (node (lf 942115) (lf 1099000914557960212) (lf 942115) (lf 942115)) (node (lf 1139548161054703836) (lf 11140382756) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14698111123) (lf 1080963977066709046) (lf 14698111123) (lf 14698111123)) (node (lf 1459205866317692932) (lf 1008905279020531764) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 136355080093924) (lf 14764728412) (lf 136355080093924) (lf 136355080093924)) (node (lf 3440913) (lf 107763548586026) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1089541) (lf 3440975) (lf 1089541) (lf 1089541)) (node (lf 3691372583) (lf 9297861653864642740240) (lf 3691372583) (lf 3691372583)) (node (lf 1974417) (lf 16107044936) (lf 1974417) (lf 1974417)) (node (lf 7852679219) (lf 93467615510536) (lf 7852679219) (lf 7852679219))) (node (node (lf 95118293049483) (lf 3416479) (lf 95118293049483) (lf 95118293049483)) (node (lf 96218744414351) (lf 105563585773596) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956933029675210) (lf 1004418174752014344) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130777) (lf 7305793435686459179020) (lf 16712130777) (lf 16712130777))) (node (node (lf 10537312403) (lf 1134996726765027356) (lf 10537312403) (lf 10537312403)) (node (lf 16711688375) (lf 9150548925446248644652) (lf 16711688375) (lf 16711688375)) (node (lf 1597603) (lf 122608834625572) (lf 1597603) (lf 1597603)) (node (lf 2105535) (lf 13153894436) (lf 2105535) (lf 2105535))) (node (node (lf 88521223348365) (lf 1080971125435793466) (lf 88521223348365) (lf 88521223348365)) (node (lf 1035941177349128326) (lf 8855446060660679245876) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941613) (lf 1004421477313478724) (lf 1941613) (lf 1941613)) (node (lf 3473695) (lf 118759201898546) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221666949) (lf 3539291) (lf 13221666949) (lf 13221666949)) (node (lf 7046750217) (lf 7896017190651223769104) (lf 7046750217) (lf 7046750217)) (node (lf 981902380672499858) (lf 8265105228598277226574) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727329415221) (lf 127552476479496) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3154239499) (lf 123156241842243) (lf 3154239499) (lf 3154239499)) (node (lf 131953073684624) (lf 131951865233436) (lf 131953073684624) (lf 131953073684624)) (node (lf 16980353243) (lf 882782499154460684) (lf 16980353243) (lf 16980353243)) (node (lf 8255332411) (lf 1044916484390027284) (lf 8255332411) (lf 8255332411))) (node (node (lf 14429642887) (lf 1080958479508570156) (lf 14429642887) (lf 14429642887)) (node (lf 138001260044443) (lf 105564793733166) (lf 138001260044443) (lf 138001260044443)) (node (lf 15906676933) (lf 1004400584578973734) (lf 15906676933) (lf 15906676933)) (node (lf 8658034785) (lf 1098987168514752548) (lf 8658034785) (lf 8658034785))) (node (node (lf 778267) (lf 1080969471201902627) (lf 778267) (lf 778267)) (node (lf 12101532535098123534344) (lf 138550679928886) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16980517101) (lf 990902975072010314) (lf 16980517101) (lf 16980517101)) (node (lf 3391789) (lf 111063828348996) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122313) (lf 3309923) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 8265006115321614434320) (lf 129204361732267) (lf 129204361732267)) (node (lf 8191327264458147414166) (lf 136355548954736) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135043461982863540) (lf 8707836055084459556872) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1224996691971784716) (lf 13087408144) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 8929061901273753084066) (lf 8043591158634331406380) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1843297) (lf 14966489108) (lf 1843297) (lf 1843297)) (node (lf 68727329366109) (lf 127553281785876) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1777825) (lf 107214463893556) (lf 1777825) (lf 1777825)) (node (lf 175930450911294) (lf 8264961099116549947444) (lf 175930450911294) (lf 175930450911294)) (node (lf 15503777959) (lf 882803389875388466) (lf 15503777959) (lf 15503777959)) (node (lf 3162371) (lf 7969795171841569341478) (lf 3162371) (lf 3162371))) (node (node (lf 1826967) (lf 1135020366734786638) (lf 1826967) (lf 1826967)) (node (lf 13624713357) (lf 927847081589669952) (lf 13624713357) (lf 13624713357)) (node (lf 16175194347) (lf 5460866824533992112136) (lf 16175194347) (lf 16175194347)) (node (lf 3473723) (lf 127558113624156) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 8707908146763358076998) (lf 1204357)) (node (lf 319523) (lf 1135026963804553306) (lf 319523) (lf 319523)) (node (lf 16040714383) (lf 9150593972437638709312) (lf 16040714383) (lf 16040714383)) (node (lf 16175194345) (lf 891787497707962376) (lf 16175194345) (lf 16175194345))) (node (node (lf 13624369291) (lf 3252619) (lf 13624369291) (lf 13624369291)) (node (lf 15906218125) (lf 8264916049926136627228) (lf 15906218125) (lf 15906218125)) (node (lf 67626206978123) (lf 860285394489851912) (lf 67626206978123) (lf 67626206978123)) (node (lf 9150697582724241866934) (lf 91268860657676) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013756563) (lf 927848736091652124) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 1116987273641525292) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1990885) (lf 93464864047140) (lf 1990885) (lf 1990885)) (node (lf 1056879) (lf 990883183660941348) (lf 1056879) (lf 1056879))) (node (node (lf 8043618171440365453450) (lf 864793393975787578) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125357547602052) (lf 8265069185507607035956) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315742795) (lf 15571083368) (lf 7315742795) (lf 7315742795)) (node (lf 3178773) (lf 120957688315946) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3227987) (lf 4630585349) (lf 4630585349)) (node (lf 6912663591) (lf 774698305577123856) (lf 6912663591) (lf 6912663591)) (node (lf 50033618214931) (lf 1008926169741606984) (lf 50033618214931) (lf 50033618214931)) (node (lf 7718199347) (lf 97865662087176) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537279629) (lf 3539325) (lf 10537279629) (lf 10537279629)) (node (lf 12953444525) (lf 9298023790048298139676) (lf 12953444525) (lf 12953444525)) (node (lf 9224371956382669815962) (lf 1044909887320743944) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905641238745) (lf 7969885229540465754124) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12147990677) (lf 864785697394393132) (lf 12147990677) (lf 12147990677)) (node (lf 2039989) (lf 9298167914032467279916) (lf 2039989) (lf 2039989)) (node (lf 7047258181) (lf 118760074313764) (lf 7047258181) (lf 7047258181)) (node (lf 2056383) (lf 14496235556) (lf 2056383) (lf 2056383))) (node (node (lf 720662262378037388) (lf 105557948629027) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 57729259987013) (lf 8264979114614571089974) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792429613) (lf 1062972120760156228) (lf 68726792429613) (lf 68726792429613)) (node (lf 3260709) (lf 134152364916786) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764803079) (lf 3293533) (lf 4764803079) (lf 4764803079)) (node (lf 162734700527624) (lf 7084369458605781860368) (lf 162734700527624) (lf 162734700527624)) (node (lf 1761367) (lf 119861129461846) (lf 1761367) (lf 1761367)) (node (lf 13724936103172250681444) (lf 7969876220142187741192) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731956871) (lf 878296495001272336) (lf 9731956871) (lf 9731956871)) (node (lf 1466419) (lf 8855419025868775440412) (lf 1466419) (lf 1466419)) (node (lf 15101304989) (lf 1004413776973873164) (lf 15101304989) (lf 15101304989)) (node (lf 16980599019) (lf 93468420816916) (lf 16980599019) (lf 16980599019))) (node (node (lf 14563860629) (lf 1135001675037114412) (lf 14563860629) (lf 14563860629)) (node (lf 1126004372998013082) (lf 11677532206) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7047274567) (lf 1004410480183771174) (lf 7047274567) (lf 7047274567)) (node (lf 8657838145) (lf 1062968266563715108) (lf 8657838145) (lf 8657838145))) (node (node (lf 86441664369572614215221262) (lf 113260637044808) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175256455500754599946) (lf 105565599039546) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906676909) (lf 990907373118521426) (lf 15906676909) (lf 15906676909)) (node (lf 3522863) (lf 129755526299716) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4899020805) (lf 3178861) (lf 4899020805) (lf 4899020805)) (node (lf 129205167055019) (lf 9664266256) (lf 129205167055019) (lf 129205167055019)) (node (lf 1777753) (lf 9150566962934502342742) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 8707908112678497615880) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 1008913528579162128) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 819749695013699628) (lf 1482805) (lf 1482805)) (node (lf 106390194929471084095537184) (lf 1004411578487455764) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 14020102025498824900700) (lf 7969876226739257507860) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1946378259) (lf 1080962877555081268) (lf 1946378259) (lf 1946378259)) (node (lf 2105537) (lf 8264979113515059462196) (lf 2105537) (lf 2105537)) (node (lf 66527500755017) (lf 1099000916571226162) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227907) (lf 118758396592166) (lf 3227907) (lf 3227907))) (node (node (lf 4362346525) (lf 14631329882) (lf 4362346525) (lf 4362346525)) (node (lf 1941701) (lf 1080969471201968192) (lf 1941701) (lf 1941701)) (node (lf 16040943823) (lf 7231754255613330292744) (lf 16040943823) (lf 16040943823)) (node (lf 3375425) (lf 134155988795496) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 9002902928456405270596) (lf 90117)) (node (lf 1319069) (lf 16107724912) (lf 1319069) (lf 1319069)) (node (lf 15906611397) (lf 8265069192104676802624) (lf 15906611397) (lf 15906611397)) (node (lf 8855513644349823500462) (lf 6124985639985762959368) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2885787659) (lf 3285391) (lf 2885787659) (lf 2885787659)) (node (lf 8633913990596238000266) (lf 123154966773776) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12691900407449987498056) (lf 9298276029010826690656) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 7986798647) (lf 7231790286609372577804) (lf 7986798647) (lf 7986798647))) (node (node (lf 1204243) (lf 774708756574732316) (lf 1204243) (lf 1204243)) (node (lf 1387172460461703204) (lf 864785691287486508) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101272225) (lf 972858889748545556) (lf 15101272225) (lf 15101272225)) (node (lf 141304224719069) (lf 9002902902068126203924) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3959644171) (lf 878304194132918326) (lf 3959644171) (lf 3959644171)) (node (lf 680003) (lf 8043645206227906461748) (lf 680003) (lf 680003)) (node (lf 8121032777) (lf 14966898758) (lf 8121032777) (lf 8121032777)) (node (lf 3178765) (lf 7969876236634862157862) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335431) (lf 3162443) (lf 8560280160873489334360) (lf 1335431)) (node (lf 1466531) (lf 1117024659922944112) (lf 1466531) (lf 1466531)) (node (lf 1974479) (lf 963883575726948424) (lf 1974479) (lf 1974479)) (node (lf 1974509) (lf 1098953083654012936) (lf 1974509) (lf 1974509))) (node (node (lf 24740152582155) (lf 3473785) (lf 24740152582155) (lf 24740152582155)) (node (lf 11142328850567594852366) (lf 98966515908636) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 138003542139091) (lf 14966390792) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872528070710259515480) (lf 97865930522636) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 29139004465157) (lf 981874339434151964) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282290327) (lf 117659287601196) (lf 12282290327) (lf 12282290327)) (node (lf 1892547) (lf 778276) (lf 1892547) (lf 1892547)) (node (lf 974959) (lf 972870983906312228) (lf 974959) (lf 974959))) (node (node (lf 10478164982626875818004) (lf 13087752250) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 98531217785703672605851654) (lf 131953475846196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846266603) (lf 891820484734795844) (lf 16846266603) (lf 16846266603)) (node (lf 3375389) (lf 8707746001783609655338) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3178841) (lf 4630683653) (lf 4630683653)) (node (lf 819750800901554310) (lf 7084333429808762830864) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12470512453668770955282) (lf 1135043453861691464) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577880275) (lf 9002812823478508863496) (lf 16577880275) (lf 16577880275))) (node (node (lf 11611119757) (lf 3473791) (lf 11611119757) (lf 11611119757)) (node (lf 16174669969) (lf 1080949679992668188) (lf 16174669969) (lf 16174669969)) (node (lf 68725987057693) (lf 1004384090159480844) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712016089) (lf 747678904554389524) (lf 16712016089) (lf 16712016089))) (node (node (lf 3691175955) (lf 927848737165393964) (lf 3691175955) (lf 3691175955)) (node (lf 67623924949035) (lf 810743595270570030) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852564549) (lf 127556167467044) (lf 7852564549) (lf 7852564549)) (node (lf 1958079) (lf 891820483057057828) (lf 1958079) (lf 1958079))) (node (node (lf 990879889489035404) (lf 12886237248) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 57730333745221) (lf 8855301946572114755638) (lf 57730333745221) (lf 57730333745221)) (node (lf 13429788191944845590572) (lf 1004421477447696454) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3457321) (lf 7969885250431186681906) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13355786375) (lf 3440993) (lf 13355786375) (lf 13355786375)) (node (lf 32438747488267) (lf 837748700360425488) (lf 32438747488267) (lf 32438747488267)) (node (lf 119311441748167) (lf 123159932829786) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664576181) (lf 8560181037701221892104) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13892706439) (lf 837759150552727568) (lf 13892706439) (lf 13892706439)) (node (lf 63225878470707) (lf 6641611587432091074604) (lf 63225878470707) (lf 63225878470707)) (node (lf 778331) (lf 81370236092436) (lf 778331) (lf 778331)) (node (lf 16846250203) (lf 8560090972305744085012) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319061) (lf 981891932828155950) (lf 1319061) (lf 1319061)) (node (lf 516143) (lf 123156980039726) (lf 516143) (lf 516143)) (node (lf 16577798375) (lf 990883183862710310) (lf 16577798375) (lf 16577798375)) (node (lf 17249018097) (lf 1099005860212703268) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826977) (lf 123158389325896) (lf 1826977) (lf 1826977)) (node (lf 15772377291) (lf 1008908577555415098) (lf 15772377291) (lf 15772377291)) (node (lf 7584211047) (lf 1004423677678944344) (lf 7584211047) (lf 7584211047)) (node (lf 3408183) (lf 127556905664586) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 90119) (lf 3227973) (lf 9002983993249698086980) (lf 90119)) (node (lf 1319057) (lf 1008923975214694486) (lf 1319057) (lf 1319057)) (node (lf 12322920488879339945998) (lf 119859653066816) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13577380161132323242088) (lf 7305577260705321746440) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9597722763) (lf 3457393) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964965) (lf 9150566924451595370512) (lf 59926403964965) (lf 59926403964965)) (node (lf 136904298930391) (lf 1004384089891045384) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130775) (lf 801717702841630732) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570453523) (lf 819744752848519196) (lf 5570453523) (lf 5570453523)) (node (lf 16443154611) (lf 9150449846254446313516) (lf 16443154611) (lf 16443154611)) (node (lf 942181) (lf 1044916484390510612) (lf 942181) (lf 942181)) (node (lf 1153060609606975724) (lf 9003056024455457079316) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12550643867) (lf 981884785264377910) (lf 12550643867) (lf 12550643867)) (node (lf 1728707) (lf 927840484519903284) (lf 1728707) (lf 1728707)) (node (lf 1117024664621465828) (lf 14497079384) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326221) (lf 9003001991155533185062) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597579) (lf 3293515) (lf 1597579) (lf 1597579)) (node (lf 3557072901) (lf 85771570872336) (lf 3557072901) (lf 3557072901)) (node (lf 16174932113) (lf 14362001480) (lf 16174932113) (lf 16174932113)) (node (lf 1990771) (lf 7969741112153366380552) (lf 1990771) (lf 1990771))) (node (node (lf 9887652990688889487364) (lf 3219847) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040452267) (lf 102265050841116) (lf 16040452267) (lf 16040452267)) (node (lf 120410684874907) (lf 1004411577682149384) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775554777) (lf 127552744914956) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1243022085866012676) (lf 1080971123422527516) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1499317) (lf 136350985551916) (lf 1499317) (lf 1499317)) (node (lf 1925283) (lf 122608700391460) (lf 1925283) (lf 1925283)) (node (lf 2105591) (lf 891810587452260388) (lf 2105591) (lf 2105591))) (node (node (lf 86322065875085) (lf 1008908582051905594) (lf 86322065875085) (lf 86322065875085)) (node (lf 118211393151111) (lf 8855401024664405458996) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250155) (lf 945863680263340100) (lf 16846250155) (lf 16846250155)) (node (lf 3522845) (lf 8707836073776157229098) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 810727102596153360) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133605092909203) (lf 131955220676686) (lf 133605092909203) (lf 133605092909203)) (node (lf 16309182643) (lf 115457848393736) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140973575) (lf 89620667195420) (lf 1140973575) (lf 1140973575)) (node (lf 16174817425) (lf 117658213859356) (lf 16174817425) (lf 16174817425)) (node (lf 15101305051) (lf 1004393985764278284) (lf 15101305051) (lf 15101305051)) (node (lf 8389615723) (lf 891794094777729044) (lf 8389615723) (lf 8389615723))) (node (node (lf 1499287) (lf 981891932693938220) (lf 1499287) (lf 1499287)) (node (lf 102816351084699) (lf 9150404811357684154414) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443580645) (lf 129757338239012) (lf 16443580645) (lf 16443580645)) (node (lf 8658067553) (lf 1098986069003108388) (lf 8658067553) (lf 8658067553))) (node (node (lf 778273) (lf 1008911876090232867) (lf 778273) (lf 778273)) (node (lf 12101532535098123534404) (lf 119858981978166) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16980484331) (lf 945866978798223434) (lf 16980484331) (lf 16980484331)) (node (lf 3244331) (lf 9002983983354093436978) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355901063) (lf 3539297) (lf 13355901063) (lf 13355901063)) (node (lf 90068884532266470469812234) (lf 105562780467216) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 135804116164807) (lf 131956428636256) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664461493) (lf 8560235080896750436360) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 18143082815497) (lf 89619861930000) (lf 18143082815497) (lf 18143082815497)) (node (lf 133603213615283) (lf 810742495758942252) (lf 133603213615283) (lf 133603213615283)) (node (lf 1827035) (lf 1004396185324437524) (lf 1827035) (lf 1827035)) (node (lf 2072701) (lf 115458653700116) (lf 2072701) (lf 2072701))) (node (node (lf 1777813) (lf 819754099167117364) (lf 1777813) (lf 1777813)) (node (lf 1564847) (lf 819754093060210740) (lf 1564847) (lf 1564847)) (node (lf 16040911015) (lf 990885382885965866) (lf 16040911015) (lf 16040911015)) (node (lf 17248952513) (lf 7453250308979743342630) (lf 17248952513) (lf 17248952513))) (node (node (lf 1826971) (lf 981897981551394894) (lf 1826971) (lf 1826971)) (node (lf 1810635) (lf 131953878499386) (lf 1810635) (lf 1810635)) (node (lf 7449927759) (lf 1099000919121363032) (lf 7449927759) (lf 7449927759)) (node (lf 3359035) (lf 127557845188696) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 8560262136579375169606) (lf 77978150488493595035746308)) (node (lf 15101075617) (lf 1008926176385433690) (lf 15101075617) (lf 15101075617)) (node (lf 13893197967) (lf 138551351017536) (lf 13893197967) (lf 13893197967)) (node (lf 1657395039200706664) (lf 801715503818375176) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 11476787339) (lf 3277173) (lf 11476787339) (lf 11476787339)) (node (lf 11611234445) (lf 7084324429206577840156) (lf 11611234445) (lf 11611234445)) (node (lf 136354476007638) (lf 747672311309844488) (lf 136354476007638) (lf 136354476007638)) (node (lf 16577781975) (lf 945832893064970252) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 864780749122306076) (lf 14161191059) (lf 14161191059)) (node (lf 30239992635415) (lf 963864884029227052) (lf 30239992635415) (lf 30239992635415)) (node (lf 106994141370981130044981282) (lf 91265840758820) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153060609204256988) (lf 882796790993436708) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 12550627467) (lf 1080971125167358006) (lf 12550627467) (lf 12550627467)) (node (lf 11953940559313576148996) (lf 1080962874132201524) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136355549880550) (lf 14967079004) (lf 136355549880550) (lf 136355549880550)) (node (lf 3457297) (lf 108863060230186) (lf 3457297) (lf 3457297)))) (node (node (node (lf 872488965) (lf 3457359) (lf 872488965) (lf 872488965)) (node (lf 3154436103) (lf 6641602564839673528336) (lf 3154436103) (lf 3154436103)) (node (lf 16175079569) (lf 16643981384) (lf 16175079569) (lf 16175079569)) (node (lf 7986896979) (lf 7231889363602151653384) (lf 7986896979) (lf 7986896979))) (node (node (lf 10537246859) (lf 3441021) (lf 10537246859) (lf 10537246859)) (node (lf 131403384971431) (lf 8043645193033766928412) (lf 131403384971431) (lf 131403384971431)) (node (lf 8191345281055680184474) (lf 972852292678778888) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956283625) (lf 7969876222341210996748) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12147925139) (lf 810742501865848876) (lf 12147925139) (lf 12147925139)) (node (lf 2039991) (lf 8265123224305089069100) (lf 2039991) (lf 2039991)) (node (lf 8929278100447367282850) (lf 111057050353700) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056439) (lf 13288128548) (lf 2056439) (lf 2056439))) (node (node (lf 121506840682645) (lf 1116994973108994106) (lf 121506840682645) (lf 121506840682645)) (node (lf 1035945575395639430) (lf 9298167918430513791028) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930667) (lf 990899676537126980) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490079) (lf 120958225186866) (lf 3490079) (lf 3490079)))) (node (node (node (lf 882786900221427845) (lf 3178845) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 7046733833) (lf 8043591143241168617488) (lf 7046733833) (lf 7046733833)) (node (lf 1089988771729391762) (lf 8855419053356566134862) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727597867109) (lf 129751499767816) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3154239495) (lf 734172510832263184) (lf 3154239495) (lf 3154239495)) (node (lf 1080969475363537040) (lf 136349911810076) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 14832853149) (lf 1004410478438940684) (lf 14832853149) (lf 14832853149)) (node (lf 8255266875) (lf 91269397528596) (lf 8255266875) (lf 8255266875))) (node (node (lf 14429905047) (lf 1080971124496269356) (lf 14429905047) (lf 14429905047)) (node (lf 855786745484361882) (lf 8265006131814288850990) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16443547845) (lf 12819152934) (lf 16443547845) (lf 16443547845)) (node (lf 8658034753) (lf 1098993765584617508) (lf 8658034753) (lf 8658034753))) (node (node (lf 188431) (lf 1080969474624847936) (lf 188431) (lf 188431)) (node (lf 12101532535098123517960) (lf 8265105215404137693238) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 139104396091565) (lf 1044946171204460618) (lf 139104396091565) (lf 139104396091565)) (node (lf 3359023) (lf 118760409858116) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1140924423) (lf 3342691) (lf 1140924423) (lf 1140924423)) (node (lf 102815948431499) (lf 8855301925681393827856) (lf 102815948431499) (lf 102815948431499)) (node (lf 9076798002144061571222) (lf 138554572243056) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1117027414004498612) (lf 9002983960264349253640) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1224996691971784712) (lf 963877532305375248) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 8929043885775664726162) (lf 8264952087519248678956) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332555800609) (lf 882786897200971796) (lf 53332555800609) (lf 53332555800609)) (node (lf 14020102025499227619436) (lf 129752305074196) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1777801) (lf 13087703092) (lf 1777801) (lf 1777801)) (node (lf 1441222253865320480) (lf 8855256909476329340980) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 9076870068535266164902) (lf 1004418177570586674) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3187075) (lf 107763280150566) (lf 3187075) (lf 3187075))) (node (node (lf 1564815) (lf 1135020368882270286) (lf 1564815) (lf 1564815)) (node (lf 15906611403) (lf 12885491776) (lf 15906611403) (lf 15906611403)) (node (lf 16175194343) (lf 630578717038575624) (lf 16175194343) (lf 16175194343)) (node (lf 3506491) (lf 129757136912476) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3375433) (lf 9003056051943247773766) (lf 1335429)) (node (lf 352291) (lf 1080987066810892384) (lf 352291) (lf 352291)) (node (lf 131405532717255) (lf 9298167925027583557696) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974511) (lf 972852292208590856) (lf 1974511) (lf 1974511))) (node (node (lf 13624500363) (lf 3375481) (lf 13624500363) (lf 13624500363)) (node (lf 129753983303820) (lf 9297933718055750565916) (lf 129753983303820) (lf 129753983303820)) (node (lf 51133398212635) (lf 1004400582565707784) (lf 51133398212635) (lf 51133398212635)) (node (lf 2039929) (lf 8560036924712169029644) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 10940022812) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503480342) (lf 1135001672419442732) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1876163) (lf 122606955348004) (lf 1876163) (lf 1876163)) (node (lf 1056863) (lf 1062940778772611108) (lf 1056863) (lf 1056863))) (node (node (lf 1286173) (lf 107214866546746) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 8855364995867386429492) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 15838576735) (lf 7315742763) (lf 7315742763)) (node (lf 3227925) (lf 127554758180906) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409392645) (lf 3277139) (lf 1409392645) (lf 1409392645)) (node (lf 56628540137479) (lf 94567664025616) (lf 56628540137479) (lf 56628540137479)) (node (lf 63227757748243) (lf 1117012562409111624) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577896691) (lf 7231925392399170682888) (lf 16577896691) (lf 16577896691))) (node (node (lf 11611021453) (lf 3359103) (lf 11611021453) (lf 11611021453)) (node (lf 11745468561) (lf 10469572636) (lf 11745468561) (lf 11745468561)) (node (lf 1810525) (lf 1062924286098661384) (lf 1810525) (lf 1810525)) (node (lf 16712114409) (lf 8560181039900245147660) (lf 16712114409) (lf 16712114409))) (node (node (lf 12147925125) (lf 94568939323436) (lf 12147925125) (lf 12147925125)) (node (lf 2040001) (lf 9150666019036560490540) (lf 2040001) (lf 2040001)) (node (lf 7047258149) (lf 118753631862820) (lf 7047258149) (lf 7047258149)) (node (lf 2023663) (lf 14764703780) (lf 2023663) (lf 2023663))) (node (node (lf 8117288054694580748428) (lf 105564055601216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 40136939708425) (lf 864791188845625398) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429788193594314408036) (lf 1099000917779185732) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309861) (lf 7305793456577180106802) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3342685) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 100065222246416) (lf 1400875) (lf 1400875)) (node (lf 48934106587207) (lf 123159664394326) (lf 48934106587207) (lf 48934106587207)) (node (lf 13724918087124272316468) (lf 8560172030501967134728) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 11745239183) (lf 810737552788455440) (lf 11745239183) (lf 11745239183)) (node (lf 32439284441139) (lf 8855446047466539712540) (lf 32439284441139) (lf 32439284441139)) (node (lf 139103322218653) (lf 1004421473555382284) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599003) (lf 97866467393556) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237129) (lf 1135014320024813612) (lf 1237129) (lf 1237129)) (node (lf 9224227823600260169882) (lf 1008901980485648430) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274535) (lf 909818390569893926) (lf 7047274535) (lf 7047274535)) (node (lf 17249050873) (lf 1098997064119549988) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319067) (lf 1597512) (lf 1319067) (lf 1319067)) (node (lf 12175328513094792527882) (lf 8265006138411358617658) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980484269) (lf 1044950569250971730) (lf 16980484269) (lf 16980484269)) (node (lf 3162419) (lf 134153572876356) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4899086345) (lf 3244397) (lf 4899086345) (lf 4899086345)) (node (lf 129204361715851) (lf 963849490866438160) (lf 129204361715851) (lf 129204361715851)) (node (lf 53332287348809) (lf 9150666044325327929434) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147479) (lf 9003056017858387312648) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940489) (lf 1080971122617221136) (lf 9731940489) (lf 9731940489)) (node (lf 29140480991253) (lf 100067101294636) (lf 29140480991253) (lf 29140480991253)) (node (lf 12987084341976450695200) (lf 909808494965243924) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067245805) (lf 8560172037099036901396) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1946378251) (lf 1080971125033140276) (lf 1946378251) (lf 1946378251)) (node (lf 1597507) (lf 864790089333997620) (lf 1597507) (lf 1597507)) (node (lf 7584161893) (lf 13154902084) (lf 7584161893) (lf 7584161893)) (node (lf 3285391) (lf 120957419880486) (lf 3285391) (lf 3285391))) (node (node (lf 6509830173) (lf 15033172003) (lf 6509830173) (lf 6509830173)) (node (lf 1613965) (lf 1116998268757803072) (lf 1613965) (lf 1613965)) (node (lf 16040943791) (lf 7305541231908302716936) (lf 16040943791) (lf 16040943791)) (node (lf 3408193) (lf 134156257230956) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 8560235113882099269700) (lf 155653)) (node (lf 10805813393) (lf 16644595832) (lf 10805813393) (lf 10805813393)) (node (lf 14832672909) (lf 8855365002464456196160) (lf 14832672909) (lf 14832672909)) (node (lf 1974385) (lf 6567707497755597504520) (lf 1974385) (lf 1974385))) (node (node (lf 5033271307) (lf 3375473) (lf 5033271307) (lf 5033271307)) (node (lf 8633913991695749628042) (lf 131951059927056) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1549291054346977352) (lf 9298276037806919712880) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 7986667575) (lf 7969660049559096819724) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675923) (lf 878296495806578716) (lf 1543675923) (lf 1543675923)) (node (lf 1387172460461703188) (lf 7600923344060025405484) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9445746397716005191840) (lf 1004421474092253204) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 141304224653533) (lf 8560262109091584475156) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6107389979) (lf 864791194952532022) (lf 6107389979) (lf 6107389979)) (node (lf 1614019) (lf 8265006135112823734324) (lf 1614019) (lf 1614019)) (node (lf 108807751488355205487820872) (lf 13556768842) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3244301) (lf 8560172046994641551398) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597575) (lf 3195211) (lf 9003002018643323879512) (lf 1597575)) (node (lf 3557138469) (lf 1117024662070427760) (lf 3557138469) (lf 3557138469)) (node (lf 1695889) (lf 981897974504865864) (lf 1695889) (lf 1695889)) (node (lf 17248952553) (lf 6272640657369000624136) (lf 17248952553) (lf 17248952553))) (node (node (lf 15944059559941) (lf 3506553) (lf 15944059559941) (lf 15944059559941)) (node (lf 11142328850567594819598) (lf 8043591149838238384156) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121510733439131) (lf 882780300131205128) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872496543863466164312) (lf 107761535320076) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10182836931262867980292) (lf 1008895937198424092) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16577388711) (lf 119858310889516) (lf 16577388711) (lf 16577388711)) (node (lf 1892515) (lf 1826852) (lf 1892515) (lf 1892515)) (node (lf 909407) (lf 1044928579017981988) (lf 909407) (lf 909407))) (node (node (lf 10478164982626875817996) (lf 963877535123947578) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 98531217821732469624815622) (lf 136351522422836) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726059) (lf 1004411581708681284) (lf 15906726059) (lf 15906726059)) (node (lf 3391773) (lf 8560181056392919564330) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3211609) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981531652258) (lf 95667175669776) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 102158438020456222074355730) (lf 117661569302606) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880243) (lf 107761266884616) (lf 16577880243) (lf 16577880243))) (node (node (lf 6346382602072256233604) (lf 3506559) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953428113) (lf 1116978477548503068) (lf 12953428113) (lf 12953428113)) (node (lf 1567320846489067610) (lf 105012755988492) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 9445854497302812360920) (lf 801722100888141844) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5838921751) (lf 11544059948) (lf 5838921751) (lf 5838921751)) (node (lf 11585104751532957909034) (lf 98967723868206) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7852564517) (lf 127550328922148) (lf 7852564517) (lf 7852564517)) (node (lf 9445859000902036996286) (lf 972885277557686308) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270363) (lf 12885450816) (lf 270363) (lf 270363)) (node (lf 48933166948361) (lf 12214403126) (lf 48933166948361) (lf 48933166948361)) (node (lf 13429788193594314358828) (lf 1044943972181205062) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3506473) (lf 8560181060790966075442) (lf 3506473) (lf 3506473)))) (node (node (node (lf 11208351879) (lf 3473761) (lf 11208351879) (lf 11208351879)) (node (lf 58827831894059) (lf 8043618164838932889616) (lf 58827831894059) (lf 58827831894059)) (node (lf 135804250415315) (lf 131956025983066) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104933028069) (lf 8707754990291166740488) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892968591) (lf 878304191582781456) (lf 13892968591) (lf 13892968591)) (node (lf 63225878437907) (lf 95669054717996) (lf 63225878437907) (lf 63225878437907)) (node (lf 778327) (lf 122605478903828) (lf 778327) (lf 778327)) (node (lf 16846250171) (lf 107762072190996) (lf 16846250171) (lf 16846250171))) (node (node (lf 14563942549) (lf 1008913530592428078) (lf 14563942549) (lf 14563942549)) (node (lf 1581247) (lf 131953073193006) (lf 1581247) (lf 1581247)) (node (lf 15638257863) (lf 1062940778773078054) (lf 15638257863) (lf 15638257863)) (node (lf 17249018081) (lf 1099008059235991588) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269911) (lf 131952334995528) (lf 1269911) (lf 1269911)) (node (lf 14698504331) (lf 1080966172667084858) (lf 14698504331) (lf 14698504331)) (node (lf 7584211023) (lf 1044953867785855064) (lf 7584211023) (lf 7584211023)) (node (lf 3424567) (lf 118761349382226) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155655) (lf 3260741) (lf 8707908145663846449220) (lf 155655)) (node (lf 1581217) (lf 1008923977362178134) (lf 1581217) (lf 1581217)) (node (lf 12322920488879339913230) (lf 123158187999296) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657386792662171752) (lf 8559955857719852957704) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10403029131) (lf 3482023) (lf 10403029131) (lf 10403029131)) (node (lf 59926403964941) (lf 9298140877041540218896) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101272279) (lf 105012487553032) (lf 15101272279) (lf 15101272279)) (node (lf 16712130743) (lf 9395535884) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 878301993364799516) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573461) (lf 9298023798844391161900) (lf 134702322573461) (lf 134702322573461)) (node (lf 876647) (lf 1062930883168428052) (lf 876647) (lf 876647)) (node (lf 1153060609606975708) (lf 765703198936973348) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698127515) (lf 1008906383028650038) (lf 14698127515) (lf 14698127515)) (node (lf 1613893) (lf 12080185396) (lf 1613893) (lf 1613893)) (node (lf 1117024664621465828) (lf 14967046232) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3375377) (lf 8707908129171172032550) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597587) (lf 3342667) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 8043483056850111528976) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1974497) (lf 14630469704) (lf 1974497) (lf 1974497)) (node (lf 8255348851) (lf 8117315064743311228936) (lf 8255348851) (lf 8255348851))) (node (node (lf 9887652997285959254020) (lf 3375485) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11745419407) (lf 864776895194464284) (lf 11745419407) (lf 11745419407)) (node (lf 138003407855771) (lf 909801897895477256) (lf 138003407855771) (lf 138003407855771)) (node (lf 16712130805) (lf 129751768203276) (lf 16712130805) (lf 16712130805))) (node (node (lf 10182836931262867980292) (lf 1116982328255512604) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16711606453) (lf 138550008840236) (lf 16711606453) (lf 16711606453)) (node (lf 1990851) (lf 108864469516324) (lf 1990851) (lf 1990851)) (node (lf 2105583) (lf 972875381952888868) (lf 2105583) (lf 2105583))) (node (node (lf 121506572230805) (lf 1008913531397734458) (lf 121506572230805) (lf 121506572230805)) (node (lf 1035945575865442498) (lf 9298122882434240004148) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15772246187) (lf 1004418178778546244) (lf 15772246187) (lf 15772246187)) (node (lf 3359007) (lf 8707908131370195288106) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000375941) (lf 3473755) (lf 10000375941) (lf 10000375941)) (node (lf 2617548809) (lf 7600869285471334072336) (lf 2617548809) (lf 2617548809)) (node (lf 133605361344659) (lf 138552290541646) (lf 133605361344659) (lf 133605361344659)) (node (lf 2007157) (lf 118756383326216) (lf 2007157) (lf 2007157))) (node (node (lf 3154255887) (lf 102265520676922) (lf 3154255887) (lf 3154255887)) (node (lf 105564794618000) (lf 119857237147676) (lf 105564794618000) (lf 105564794618000)) (node (lf 139103322218715) (lf 9396019212) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615707) (lf 945837291111481364) (lf 8389615707) (lf 8389615707))) (node (node (lf 1761431) (lf 1008900885470511148) (lf 1761431) (lf 1761431)) (node (lf 138001260109995) (lf 837765193034842158) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638241477) (lf 134153237332004) (lf 15638241477) (lf 15638241477)) (node (lf 8658067521) (lf 972886377069330468) (lf 8658067521) (lf 8658067521))) (node (node (lf 221207) (lf 1008911880586788928) (lf 221207) (lf 221207)) (node (lf 12101460469257547055112) (lf 123157516910646) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906726061) (lf 972888576562495562) (lf 15906726061) (lf 15906726061)) (node (lf 3309867) (lf 9003056040948131495986) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13356032135) (lf 3162467) (lf 13356032135) (lf 13356032135)) (node (lf 102816082665643) (lf 7896071233846752313360) (lf 102816082665643) (lf 102816082665643)) (node (lf 118211661586583) (lf 136354475212896) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135043461982863588) (lf 8117540244724680163336) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10035172900632860393480) (lf 107212047974416) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 102816619585683) (lf 7600869300864496861228) (lf 102816619585683) (lf 102816619585683)) (node (lf 1827031) (lf 801722103908155412) (lf 1827031) (lf 1827031)) (node (lf 68727732084845) (lf 118757188632596) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319049) (lf 837768497676632116) (lf 1319049) (lf 1319049)) (node (lf 1581121) (lf 100067638165556) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 1062972119015325738) (lf 16577781959) (lf 16577781959)) (node (lf 17248821441) (lf 8560054953404329705510) (lf 17248821441) (lf 17248821441))) (node (node (lf 1237135) (lf 1008919579315667022) (lf 1237135) (lf 1237135)) (node (lf 1941707) (lf 138550948364346) (lf 1941707) (lf 1941707)) (node (lf 7449927727) (lf 1062970465587028060) (lf 7449927727) (lf 7449927727)) (node (lf 3391803) (lf 129756868477016) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 8707836089169320017990) (lf 1106053)) (node (lf 1335331) (lf 1080983770423492698) (lf 1335331) (lf 1335331)) (node (lf 16040714439) (lf 8265123235300205346880) (lf 16040714439) (lf 16040714439)) (node (lf 132507192107241) (lf 9127100424) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13624270987) (lf 3309941) (lf 13624270987) (lf 13624270987)) (node (lf 15906218155) (lf 94568469331996) (lf 15906218155) (lf 15906218155)) (node (lf 1794139) (lf 1004393985495842824) (lf 1794139) (lf 1794139)) (node (lf 16577781943) (lf 972854491231846412) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 107212853280796) (lf 12013723795) (lf 12013723795)) (node (lf 65424633258007) (lf 1008900880974020652) (lf 65424633258007) (lf 65424633258007)) (node (lf 1892581) (lf 122606686879780) (lf 1892581) (lf 1892581)) (node (lf 1056891) (lf 891803990382395428) (lf 1056891) (lf 1056891))) (node (node (lf 14698111115) (lf 1116992774085738550) (lf 14698111115) (lf 14698111115)) (node (lf 11953940559313576148996) (lf 1135006070465953844) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136355549880548) (lf 15570108479) (lf 136355549880548) (lf 136355549880548)) (node (lf 3490065) (lf 111062083518506) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409359877) (lf 3490127) (lf 1409359877) (lf 1409359877)) (node (lf 6912598055) (lf 6715389541134645952528) (lf 6912598055) (lf 6912598055)) (node (lf 131956429406352) (lf 16912449608) (lf 131956429406352) (lf 131956429406352)) (node (lf 7986896947) (lf 7305676339897124077576) (lf 7986896947) (lf 7986896947))) (node (node (lf 86321394720901) (lf 3473789) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384971407) (lf 8265006121918684200988) (lf 131403384971407) (lf 131403384971407)) (node (lf 9224371956933029675162) (lf 1004421473286946824) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283609) (lf 8560172032700990390284) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 99516339626131) (lf 819749701120606252) (lf 99516339626131) (lf 99516339626131)) (node (lf 1581237) (lf 9298140892434703007788) (lf 1581237) (lf 1581237)) (node (lf 7315726437) (lf 115455096930340) (lf 7315726437) (lf 7315726437)) (node (lf 2056431) (lf 13556596772) (lf 2056431) (lf 2056431))) (node (node (lf 121506840682637) (lf 1135009371618508858) (lf 121506840682637) (lf 121506840682637)) (node (lf 8486466157489704943750) (lf 7084387493895012302902) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930661) (lf 1044942872669577284) (lf 68727060930661) (lf 68727060930661)) (node (lf 3178789) (lf 127555295051826) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3244381) (lf 1105927) (lf 1105927)) (node (lf 162734700544036) (lf 8264952072126085890064) (lf 162734700544036) (lf 162734700544036)) (node (lf 1089990970752647314) (lf 9150593980134220103758) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727597867061) (lf 134149546344456) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5301985295) (lf 878287698908119056) (lf 5301985295) (lf 5301985295)) (node (lf 131954281660560) (lf 138548935098396) (lf 131954281660560) (lf 131954281660560)) (node (lf 139103053766813) (lf 1004411577950584844) (lf 139103053766813) (lf 139103053766813)) (node (lf 8255135803) (lf 7231871355800711905300) (lf 8255135803) (lf 8255135803))) (node (node (lf 10134659209) (lf 1116987276527599660) (lf 10134659209) (lf 10134659209)) (node (lf 1126004372998078634) (lf 8855301942174068244526) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1099008067021611204) (lf 14966636582) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8657969249) (lf 990910671452045348) (lf 8657969249) (lf 8657969249))) (node (node (lf 778263) (lf 1116998271643877440) (lf 778263) (lf 778263)) (node (lf 1663051) (lf 8855401025763917086774) (lf 1663051) (lf 1663051)) (node (lf 16175177901) (lf 1062960569982378058) (lf 16175177901) (lf 16175177901)) (node (lf 3457327) (lf 120959433146436) (lf 3457327) (lf 3457327)))) (node (node (node (lf 40133315338247) (lf 3539303) (lf 40133315338247) (lf 40133315338247)) (node (lf 129205167038635) (lf 9150449830861283524624) (lf 129205167038635) (lf 129205167038635)) (node (lf 9076798002144061472918) (lf 138555109113976) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135041812513980596) (lf 8560280116893024223240) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1224996691971768328) (lf 981891930814890000) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 8929061900174174208146) (lf 9297969755648862617644) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12987084341976450695256) (lf 1004410478975811604) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 14020102025499227619420) (lf 134150351650836) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 972865490509791368) (lf 981891933230809140) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1441222253865320480) (lf 9297978767246163886132) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1908841) (lf 1004421476105519154) (lf 1908841) (lf 1908841)) (node (lf 3195139) (lf 108862791794726) (lf 3195139) (lf 3195139))) (node (node (lf 8191210140627507527822) (lf 14362894422) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15906463885) (lf 963875879145504832) (lf 15906463885) (lf 15906463885)) (node (lf 16175194319) (lf 6124949611188743929864) (lf 16175194319) (lf 16175194319)) (node (lf 3522875) (lf 134155183489116) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 8560262138778398425162) (lf 1597573)) (node (lf 417827) (lf 1080987068958376032) (lf 417827) (lf 417827)) (node (lf 113813078204559) (lf 9150666030031676768320) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303419347177) (lf 990866690986508296) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7453250302387237781643) (lf 3408249) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 95667980976156) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357961242) (lf 9127321608) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528306077785) (lf 93467883945996) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161436819) (lf 13087506460) (lf 14161436819) (lf 14161436819)) (node (lf 12282388647) (lf 113261241024556) (lf 12282388647) (lf 12282388647)) (node (lf 1876131) (lf 105015306240036) (lf 1876131) (lf 1876131)) (node (lf 1007735) (lf 1098969576328445988) (lf 1007735) (lf 1007735))) (node (node (lf 51129505521677) (lf 927843788759089210) (lf 51129505521677) (lf 51129505521677)) (node (lf 47834058006599) (lf 117659824472116) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449960523) (lf 15839518828) (lf 7449960523) (lf 7449960523)) (node (lf 3277077) (lf 129753781469226) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3359063) (lf 2483134469) (lf 2483134469)) (node (lf 100617059360903) (lf 8043555114444149587984) (lf 100617059360903) (lf 100617059360903)) (node (lf 12470512453668972421186) (lf 1080987063388209224) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846332147) (lf 7305712368694143107080) (lf 16846332147) (lf 16846332147))) (node (node (lf 95118293049477) (lf 3383707) (lf 95118293049477) (lf 95118293049477)) (node (lf 16174669997) (lf 963856087936204828) (lf 16174669997) (lf 16174669997)) (node (lf 68725987057755) (lf 1062972116733624328) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712114393) (lf 8560262104693537964044) (lf 16712114393) (lf 16712114393))) (node (node (lf 99516339626117) (lf 94562832375852) (lf 99516339626117) (lf 99516339626117)) (node (lf 136352328237236) (lf 9298276000423524368428) (lf 136352328237236) (lf 136352328237236)) (node (lf 7852630117) (lf 122610042732580) (lf 7852630117) (lf 7852630117)) (node (lf 2023647) (lf 15570108452) (lf 2023647) (lf 2023647))) (node (node (lf 990879889489084564) (lf 105557948653632) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57730333745223) (lf 7600923349557583544374) (lf 57730333745223) (lf 57730333745223)) (node (lf 110016824881924623630630956) (lf 909835982755938374) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3326245) (lf 7969876243231931924530) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9597689991) (lf 9597689991)) (node (lf 32438747504683) (lf 8043600150440423374864) (lf 32438747504683) (lf 32438747504683)) (node (lf 65426915254355) (lf 131955757547606) (lf 65426915254355) (lf 65426915254355)) (node (lf 13724936101522781798452) (lf 8707745983091911983112) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 11745222795) (lf 878300893047848976) (lf 11745222795) (lf 11745222795)) (node (lf 32439150206995) (lf 9298167905236374257692) (lf 32439150206995) (lf 32439150206995)) (node (lf 16980353181) (lf 990868890211549196) (lf 16980353181) (lf 16980353181)) (node (lf 16980598971) (lf 7231925398996240449556) (lf 16980598971) (lf 16980598971))) (node (node (lf 14563860617) (lf 878304193596047406) (lf 14563860617) (lf 14563860617)) (node (lf 532543) (lf 113261375242286) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 1004418176765280294) (lf 6912794663) (lf 6912794663)) (node (lf 17249050865) (lf 1044956066809085988) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319063) (lf 117658683621448) (lf 1319063) (lf 1319063)) (node (lf 12175328519691862294538) (lf 8855301948771138011194) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 9298240007368016167084) (lf 1062964968028889170) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3375413) (lf 118760544075846) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740205138888510980100) (lf 3260781) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6862972516324592599178) (lf 1008885487811231760) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 66526963769431) (lf 9298239996915272777818) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147447) (lf 666609713080860684) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187981) (lf 1116999919636250640) (lf 1187981) (lf 1187981)) (node (lf 64324987412517) (lf 8264961094718503436332) (lf 64324987412517) (lf 64324987412517)) (node (lf 12987084341976450662432) (lf 1004413777510744084) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 139105067245789) (lf 9002893894868871446548) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3959660571) (lf 1135006070465912884) (lf 3959660571) (lf 3959660571)) (node (lf 565315) (lf 7600923348458071916596) (lf 565315) (lf 565315)) (node (lf 66528037642313) (lf 13154115652) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293443) (lf 127554489745446) (lf 3293443) (lf 3293443))) (node (node (lf 4362346513) (lf 15033720928) (lf 4362346513) (lf 4362346513)) (node (lf 1941725) (lf 1135012667535720512) (lf 1941725) (lf 1941725)) (node (lf 16040911055) (lf 7969624018563054534664) (lf 16040911055) (lf 16040911055)) (node (lf 3440961) (lf 7969885260326791331908) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 8560262135479863541828) (lf 286725)) (node (lf 12953329821) (lf 16912769148) (lf 12953329821) (lf 12953329821)) (node (lf 1062970471896088716) (lf 9298086860234290741312) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 62129856946281) (lf 81372987424776) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2885804043) (lf 3408241) (lf 2885804043) (lf 2885804043)) (node (lf 1417261) (lf 136349106503696) (lf 1417261) (lf 1417261)) (node (lf 1549304248486510664) (lf 1004379691844468744) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 16712130803) (lf 8559955859918876213260) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422724115) (lf 878297595318222876) (lf 3422724115) (lf 3422724115)) (node (lf 1387172460461588500) (lf 105564659515436) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 843877) (lf 990873288258060308) (lf 843877) (lf 843877)) (node (lf 139104664527069) (lf 8707836061681529323540) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10537361555) (lf 107214598111286) (lf 10537361555) (lf 10537361555)) (node (lf 1630403) (lf 8855301945472603127860) (lf 1630403) (lf 1630403)) (node (lf 136905372803303) (lf 14966931530) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260685) (lf 8560262118987189125158) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204363) (lf 3244363) (lf 8707908156658962727000) (lf 1204363)) (node (lf 3020201989) (lf 1135039058432458864) (lf 3020201989) (lf 3020201989)) (node (lf 16175079631) (lf 1008919572671742024) (lf 16175079631) (lf 16175079631)) (node (lf 1974505) (lf 91268592222216) (lf 1974505) (lf 1974505))) (node (node (lf 24740152582149) (lf 3539321) (lf 24740152582149) (lf 24740152582149)) (node (lf 11745452199) (lf 8264952078723155656732) (lf 11745452199) (lf 11745452199)) (node (lf 138003542139035) (lf 1004410478170505224) (lf 138003542139035) (lf 138003542139035)) (node (lf 13872528070710259417176) (lf 118756651761676) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 1243008891726479364) (lf 1008913529384468508) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9076653868811560468630) (lf 123156845821996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990891) (lf 107764957872164) (lf 1990891) (lf 1990891)) (node (lf 115457138689183988937637950) (lf 11945787428) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10478164980977407000588) (lf 981886984287633466) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 98531217821735768159698950) (lf 138550545711156) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943787) (lf 909834883244310596) (lf 16040943787) (lf 16040943787)) (node (lf 3473693) (lf 8560199070791429079082) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9463472261) (lf 3277145) (lf 9463472261) (lf 9463472261)) (node (lf 1035923583015338118) (lf 6715425569931664982032) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 133605361377491) (lf 119860592590926) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315731) (lf 108860778528776) (lf 16846315731) (lf 16846315731))) (node (node (lf 1171471) (lf 3539327) (lf 1171471) (lf 1171471)) (node (lf 16174817453) (lf 1134992876326420508) (lf 16174817453) (lf 16174817453)) (node (lf 1567305453124927516) (lf 76972189581324) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2056315) (lf 9932406804) (lf 2056315) (lf 2056315))) (node (node (lf 1237139) (lf 13087637548) (lf 1237139) (lf 1237139)) (node (lf 11585104751532957909018) (lf 8264952088618760306734) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6778560549) (lf 129755190755364) (lf 6778560549) (lf 6778560549)) (node (lf 8658067577) (lf 1044942872669356068) (lf 8658067577) (lf 8658067577))) (node (node (lf 270359) (lf 13087801408) (lf 270359) (lf 270359)) (node (lf 57729259970569) (lf 1008906378532159542) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091627) (lf 1062958370959122502) (lf 139104396091627) (lf 139104396091627)) (node (lf 3522857) (lf 9002902918560800620594) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13355835527) (lf 3490145) (lf 13355835527) (lf 13355835527)) (node (lf 90068884532267570048622626) (lf 864770298124697616) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 135804250415303) (lf 136354072559706) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104933028021) (lf 9002902895471056437256) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7600842263877932630150) (lf 864780748316999696) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 92487031301390908245950482) (lf 6715425585324827770924) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 778319) (lf 747678908379611156) (lf 778319) (lf 778319)) (node (lf 16846119099) (lf 108861583835156) (lf 16846119099) (lf 16846119099))) (node (node (lf 1220745) (lf 1080971124630487086) (lf 1220745) (lf 1220745)) (node (lf 1564859) (lf 136351119769646) (lf 1564859) (lf 1564859)) (node (lf 15638257831) (lf 1099000915765919782) (lf 15638257831) (lf 15638257831)) (node (lf 17249018049) (lf 6567806593440074252326) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269903) (lf 13826023502) (lf 1269903) (lf 1269903)) (node (lf 8634058124478159274122) (lf 119859250413626) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 1062968266563772504) (lf 7584210991) (lf 7584210991)) (node (lf 3506487) (lf 127557442535506) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 155659) (lf 3293509) (lf 9003056050843736145988) (lf 155659)) (node (lf 1843361) (lf 1080981571400237142) (lf 1843361) (lf 1843361)) (node (lf 13893198023) (lf 131954281152576) (lf 13893198023) (lf 13893198023)) (node (lf 1657395039200723052) (lf 9002677715489687502856) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11476770955) (lf 3506545) (lf 11476770955) (lf 11476770955)) (node (lf 59926403915789) (lf 9150593946049359642640) (lf 59926403915789) (lf 59926403915789)) (node (lf 16711885015) (lf 74773166325768) (lf 16711885015) (lf 16711885015)) (node (lf 16577880279) (lf 882782497342259212) (lf 16577880279) (lf 16577880279))) (node (node (lf 10403094675) (lf 837759151358033948) (lf 10403094675) (lf 10403094675)) (node (lf 16443154581) (lf 927836086473392172) (lf 16443154581) (lf 16443154581)) (node (lf 942187) (lf 1062972117538930708) (lf 942187) (lf 942187)) (node (lf 1153060609606910172) (lf 801731996492808228) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12550627475) (lf 1008913531129298998) (lf 12550627475) (lf 12550627475)) (node (lf 1459221259681833026) (lf 963869282075738164) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 131957033582820) (lf 14765514844) (lf 131957033582820) (lf 131957033582820)) (node (lf 3408145) (lf 97867943788586) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 8264843985735028801552) (lf 1368103) (lf 1368103)) (node (lf 1843345) (lf 15033172040) (lf 1843345) (lf 1843345)) (node (lf 7852679251) (lf 8707610875103090622472) (lf 7852679251) (lf 7852679251))) (node (node (lf 86321394720907) (lf 3391869) (lf 86321394720907) (lf 86321394720907)) (node (lf 16040452263) (lf 7600923335263932383260) (lf 16040452263) (lf 16040452263)) (node (lf 138003407790235) (lf 945830694914506760) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712130793) (lf 134149814779916) (lf 16712130793) (lf 16712130793))) (node (node (lf 1243022086335799300) (lf 1116999920441557020) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 1581239) (lf 8265105209906579554348) (lf 1581239) (lf 1581239)) (node (lf 1990819) (lf 108858027065380) (lf 1990819) (lf 1990819)) (node (lf 2105567) (lf 1044932977064558628) (lf 2105567) (lf 2105567))) (node (node (lf 121506572230797) (lf 1080966176089964602) (lf 121506572230797) (lf 121506572230797)) (node (lf 963883583311200390) (lf 8265123228703135580212) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9224444023324234301610) (lf 972885278027612228) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408159) (lf 107764085456946) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221601413) (lf 3490139) (lf 13221601413) (lf 13221601413)) (node (lf 7046750245) (lf 98965710602256) (lf 7046750245) (lf 7046750245)) (node (lf 1089990970954113218) (lf 8043744299713359953998) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867123) (lf 120955406614536) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5301739535) (lf 1597475) (lf 5301739535) (lf 5301739535)) (node (lf 131954281660588) (lf 123155772080156) (lf 131954281660588) (lf 131954281660588)) (node (lf 123709890977949) (lf 14966423564) (lf 123709890977949) (lf 123709890977949)) (node (lf 8389615675) (lf 972858889278357524) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642899) (lf 1008913530458210348) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109979) (lf 864786790799114286) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443613413) (lf 134155384815652) (lf 16443613413) (lf 16443613413)) (node (lf 8658034801) (lf 1044943972181000228) (lf 8658034801) (lf 8658034801))) (node (node (lf 221199) (lf 1008911876090257472) (lf 221199) (lf 221199)) (node (lf 12101532526851584983048) (lf 131953610063926) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16175177957) (lf 1004421477716131914) (lf 16175177957) (lf 16175177957)) (node (lf 3326251) (lf 108864805060676) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7305658333200028598407) (lf 3228003) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218878664843) (lf 8043645186436697161744) (lf 96218878664843) (lf 96218878664843)) (node (lf 9076798002144061571270) (lf 138553498501216) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9298276040563618513076) (lf 8560262102494514708488) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1224988445433233416) (lf 927848735286345744) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 6863008549520194945170) (lf 98967589650476) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1827023) (lf 1004400583371014164) (lf 1827023) (lf 1827023)) (node (lf 70926889492573) (lf 120956211920916) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14563942537) (lf 864790095440904244) (lf 14563942537) (lf 14563942537)) (node (lf 175926223028256) (lf 7896026217641687826484) (lf 175926223028256) (lf 175926223028256)) (node (lf 16577781927) (lf 14966734898) (lf 16577781927) (lf 16577781927)) (node (lf 9482761497348356702400) (lf 97867675353126) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1564823) (lf 1080977173353726030) (lf 1564823) (lf 1564823)) (node (lf 1663117) (lf 9150566947541339553850) (lf 1663117) (lf 1663117)) (node (lf 7449731119) (lf 1062977062656868447) (lf 7449731119) (lf 7449731119)) (node (lf 3440955) (lf 134154915053656) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 9002983994349209714758) (lf 1138821)) (node (lf 303139) (lf 1117012562409111619) (lf 303139) (lf 303139)) (node (lf 13893165199) (lf 9298140903429819285568) (lf 13893165199) (lf 13893165199)) (node (lf 16175194349) (lf 882780298319003656) (lf 16175194349) (lf 16175194349))) (node (node (lf 11476885643) (lf 3342709) (lf 11476885643) (lf 11476885643)) (node (lf 130303739125901) (lf 8043555121041219354652) (lf 130303739125901) (lf 130303739125901)) (node (lf 51133398278219) (lf 1004396184519131144) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577650871) (lf 1044912086343516172) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161207443) (lf 927831143905607708) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 1080958476085690412) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1925349) (lf 105014769303588) (lf 1925349) (lf 1925349)) (node (lf 1056887) (lf 972868784883023908) (lf 1056887) (lf 1056887))) (node (node (lf 14698373275) (lf 1135007172595253302) (lf 14698373275) (lf 14698373275)) (node (lf 1459221259480481796) (lf 113261777895476) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925227) (lf 15570821224) (lf 1925227) (lf 1925227)) (node (lf 3522833) (lf 118758665027626) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483101701) (lf 3162451) (lf 2483101701) (lf 2483101701)) (node (lf 3691307015) (lf 7084324422609508073488) (lf 3691307015) (lf 3691307015)) (node (lf 1728595) (lf 981902372551442504) (lf 1728595) (lf 1728595)) (node (lf 8255332403) (lf 8560054936911655288840) (lf 8255332403) (lf 8255332403))) (node (node (lf 95118293082253) (lf 3506557) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781505959233624260750) (lf 8855301932278463594524) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956933029609626) (lf 1044940126038065160) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249018101) (lf 8707745985290935238668) (lf 17249018101) (lf 17249018101))) (node (node (lf 10537312389) (lf 837764099630121004) (lf 10537312389) (lf 10537312389)) (node (lf 16711688373) (lf 9150593961442522431532) (lf 16711688373) (lf 16711688373)) (node (lf 7852597349) (lf 122609640030244) (lf 7852597349) (lf 7852597349)) (node (lf 2056415) (lf 14093533220) (lf 2056415) (lf 2056415))) (node (node (lf 121506572181645) (lf 1135014320964337722) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933166964805) (lf 837769591081353270) (lf 48933166964805) (lf 48933166964805)) (node (lf 68727060930605) (lf 1062957271447494724) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227941) (lf 129754318340146) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617319431) (lf 3277149) (lf 2617319431) (lf 2617319431)) (node (lf 162734700544008) (lf 8855247882485865283600) (lf 162734700544008) (lf 162734700544008)) (node (lf 8929206034056095482002) (lf 9298167932724164952142) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329300533) (lf 7305793433487435923464) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 9731956875) (lf 774708755769425936) (lf 9731956875) (lf 9731956875)) (node (lf 131954281644176) (lf 9150548916650155622428) (lf 131954281644176) (lf 131954281644176)) (node (lf 16980386013) (lf 909804096918732812) (lf 16980386013) (lf 16980386013)) (node (lf 16980599027) (lf 8560036929110215540756) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237141) (lf 1116999921515298860) (lf 1237141) (lf 1237141)) (node (lf 1126004372998078618) (lf 9298023799943902789678) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892455) (lf 882796792805621798) (lf 1892455) (lf 1892455)) (node (lf 8657969217) (lf 1044953867785797668) (lf 8657969217) (lf 8657969217))) (node (node (lf 778255) (lf 1135012670153392192) (lf 778255) (lf 778255)) (node (lf 12175328519692063694914) (lf 864793387868880954) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980484325) (lf 1004421478253002834) (lf 16980484325) (lf 16980484325)) (node (lf 3506479) (lf 127556503011396) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1140924421) (lf 3211625) (lf 1140924421) (lf 1140924421)) (node (lf 129204227498123) (lf 9298023783451228373008) (lf 129204227498123) (lf 129204227498123)) (node (lf 9076798001593970114710) (lf 8265123247394833252438) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135043461982748852) (lf 9003001974662858768392) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1187983) (lf 1008895936393117712) (lf 1187983) (lf 1187983)) (node (lf 8929061901273685835922) (lf 7084369473998944649260) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12986944728738600517664) (lf 891794096455729172) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 14020102025499227553884) (lf 7305793440084505690132) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1269787) (lf 1008905283517022260) (lf 1269787) (lf 1269787)) (node (lf 1581217) (lf 837768491569725492) (lf 1581217) (lf 1581217)) (node (lf 7584161895) (lf 1062972119552196658) (lf 7584161895) (lf 7584161895)) (node (lf 3219847) (lf 111061815083046) (lf 3219847) (lf 3219847))) (node (node (lf 2214830097) (lf 14631067738) (lf 2214830097) (lf 2214830097)) (node (lf 1810629) (lf 1008911876090298432) (lf 1810629) (lf 1810629)) (node (lf 16175194287) (lf 76974940848136) (lf 16175194287) (lf 16175194287)) (node (lf 3350935) (lf 129757942218856) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3457353) (lf 8560262143176444936274) (lf 1138823)) (node (lf 1368227) (lf 1117015865977405536) (lf 1368227) (lf 1368227)) (node (lf 8781650092016033906830) (lf 9298239982621621616704) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177961) (lf 1044909887320260616) (lf 16175177961) (lf 16175177961))) (node (node (lf 1155085) (lf 3424633) (lf 1155085) (lf 1155085)) (node (lf 61026049810471) (lf 6715425576528734748700) (lf 61026049810471) (lf 61026049810471)) (node (lf 104576584825608357357895706) (lf 12818907144) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955258445950943320) (lf 7231889365801174908940) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1220629) (lf 963859940924637212) (lf 1220629) (lf 1220629)) (node (lf 12282388631) (lf 8265069181109560524844) (lf 12282388631) (lf 12282388631)) (node (lf 1925351) (lf 122607492284452) (lf 1925351) (lf 1925351)) (node (lf 1007727) (lf 11408850980) (lf 1007727) (lf 1007727))) (node (node (lf 51129237020685) (lf 927848738104918074) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217821735768226848834) (lf 119858847760436) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7181262891) (lf 16375513183) (lf 7181262891) (lf 7181262891)) (node (lf 3293461) (lf 7305793452179133595690) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 8264916043329066860560) (lf 127005875364007) (lf 127005875364007)) (node (lf 12470404365078690807826) (lf 1117015860944044104) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16443662547) (lf 7969795155348894924808) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537246853) (lf 3408255) (lf 10537246853) (lf 10537246853)) (node (lf 12953444497) (lf 981870486714122268) (lf 12953444497) (lf 12953444497)) (node (lf 53332555816989) (lf 1098983321566609416) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249018089) (lf 8707836057283482812428) (lf 17249018089) (lf 17249018089))) (node (node (lf 810733704834072708) (lf 107213927022636) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1531963) (lf 6715425586424339398702) (lf 1531963) (lf 1531963)) (node (lf 7315693637) (lf 120952655151140) (lf 7315693637) (lf 7315693637)) (node (lf 2023615) (lf 15838576676) (lf 2023615) (lf 2023615))) (node (node (lf 990879889489084556) (lf 927847087293972544) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 48933166964745) (lf 105565330604086) (lf 48933166964745) (lf 48933166964745)) (node (lf 13429734148749317144620) (lf 945864779774967878) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3375401) (lf 8560172053591711318066) (lf 3375401) (lf 3375401)))) (node (node (node (lf 10134560903) (lf 3375457) (lf 10134560903) (lf 10134560903)) (node (lf 32438613270539) (lf 8264961079325340647440) (lf 32438613270539) (lf 32438613270539)) (node (lf 65426915254295) (lf 136353804124246) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104933028083) (lf 9002893888271801679880) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892706443) (lf 819744752043212816) (lf 13892706443) (lf 13892706443)) (node (lf 63225878454323) (lf 9150666010240467468316) (lf 63225878454323) (lf 63225878454323)) (node (lf 1135030266232520860) (lf 1062926485121916940) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846315739) (lf 7305712375291212873748) (lf 16846315739) (lf 16846315739))) (node (node (lf 1777815) (lf 11678277678) (lf 1777815) (lf 1777815)) (node (lf 516155) (lf 7896134300734210031662) (lf 516155) (lf 516155)) (node (lf 108203214782563847118569510) (lf 972868785353195558) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 17249050849) (lf 1098999263142838308) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319055) (lf 117660831105096) (lf 1319055) (lf 1319055)) (node (lf 99740291233317385788735498) (lf 927843783054786618) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 1099000918718709842) (lf 1957999) (lf 1957999)) (node (lf 3424565) (lf 127556637229126) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79174032212100) (lf 3309933) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633913991695816810658) (lf 1116971880478736400) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 66526426882121) (lf 9150666047623862812768) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986896983) (lf 6124985642184786214924) (lf 7986896983) (lf 7986896983))) (node (node (lf 1187977) (lf 1134996725959720976) (lf 1187977) (lf 1187977)) (node (lf 64324987412501) (lf 837764093523214380) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101305049) (lf 945837291984273428) (lf 15101305049) (lf 15101305049)) (node (lf 139105067180253) (lf 7969885233938512265236) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6107144219) (lf 1135014320561684532) (lf 6107144219) (lf 6107144219)) (node (lf 581699) (lf 105565196386356) (lf 581699) (lf 581699)) (node (lf 8121098345) (lf 14966882372) (lf 8121098345) (lf 8121098345)) (node (lf 3318163) (lf 129753513033766) (lf 3318163) (lf 3318163))) (node (node (lf 6509830161) (lf 15033172035) (lf 6509830161) (lf 6509830161)) (node (lf 1810573) (lf 113262583201856) (lf 1810573) (lf 1810573)) (node (lf 16040911023) (lf 8559919828922833928200) (lf 16040911023) (lf 16040911023)) (node (lf 3473729) (lf 8560181070686570725444) (lf 3473729) (lf 3473729)))))))
set_option maxRecDepth 524288 in
private def p30753 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45760ff90d6a0571d6481550f18b3e43c2870c0e121c1432632590c8a0ff0df483f508f8a82423a849c063212542ae1af90aaa1430dfc85051238a9a417215bc36b056d107e277841e84fb088413e428184420a0213fc22104fd12c627584b087cf0e241f3503d844640f2193c369064d113e1c5844e86b70d9c1ad435586ce0d521a9c36706a5092610f8248848b087c122424b843e092a141c221050540fe110903e85df088c17742f384460bca22bc38b08ad11461c584508487087c12143b3870e0eca23bc4ed08ed11d6276847488e713b423942f784460bda178c22305e10bd611182f4850b088414243b1870e0ec21d6c38707590ebe1c383ae88ab0e2c22a446f89da11ba238c4ed08e114162748504897313ac25c44b589d612d2259c4eb096512de27584b6876b0e1c1da51178716445a880c221220114c62989122a0f313b483c50a38446428a2e2c21f0b89091e2b882468f5f1ebc0ec515b8a4219ba3e0c8a10f811f9645087e4a2b309b41a95157831606e28aac65b072a454e4078894a2a3041c897514f8552024c140514d8f3e22528a5c065229242e21dac06d0ae20ed28a4c0e101ba00ba1cac37d0729451e29180252171114e1c58452a28b05f40d151438a9216423d5c8050f5544ae100912aa2831b741aa44fd89c213f21ccc04b073144fe27684e9092544f62b38590a27717cc2f88532a273218c44fc8a1113d44de2b3858ca26b381c6fb819f1c9d44ce153827ea2631cac3998708a25f0df4021812b21ce0e52229c64b08a544b63ae85d30e15114e08e8452a25713843ac84f9215e0dd2894c3890b5a14ca893c04d224b0a4c83851238a460094124435786ce0d5a890c59b0106144c13488730f9f1fdc3e7511f840644760f281bca237044c22a511980c2092288bc4eb09da113a88ac56f0ad61d12889c26d06a90b9e10e82e6a2230e2c0898452a21f1b741ab50a78eba429a886c38b08a5442e1c385650761442610f85670489419e06683610bce1d5485886110fa7419c3e95107819a0a921acc36706b144161b386dd06b1440e0c581bea20316b404d8282a1ff1d1c32a86f4a1fb17fc2fd8532a027086c041826a9ffb404c80383c11ff943b614690eca0270f1c1dd9012a1f70f1c29c8394a1f341943c150f7829a11ca830c3810b3e418487850f5807e43ba879c1db03ca05d2878c21b011209aa877c53f072d43b629f859b06fa086c041803f04d61f241cb480f90ba203a83bd07702551e7e42e879ea1d7189430c8744a1d3088c0a481150492148417950e790221e863fb87a0a1cb147c29086e8a08715c482150e38a92159c85d50e18e721cd412082b6a1bf1d8438750dd8bce0d8c06682a2910f22bc4588886a1b71d2c81550d98bce16dc30743738e9a0dca86bc4e10eaa13ea86ac5410b36086c041908f04d2434e83287b4a1a342ec3ad8744a19f0e1c27784ed0769433635786bf0e89432e04482688fb722a43ed5011a19615142a09010a1973d2429e8f4aa193047422b431986c20c621c9c039072601f43c0c781101140ae1ae902aa18f00e41c94247843e01b41578246a18b0d743aa90ad2162430e3fc90c1917a1f4a85fc861217b22c43d250bb8db21b5c29950b9843e091a821c21f208542de36d84d50e1d42d60bf849ea167179c30850b18bce08c415250af9002219e4348866a15b0d8481550ab8daa06141a350a986ce1b94853c5f10e89429627583670dce1d12851c64b023a0bca0e1c63b0a661a2433941c18382076c0e150918a2642442e150a18aba016c1d2478191561e0284fc0fb00fd427636e8744a1371d74384509990f61eda84bc6f10b8542563b98806a127146c28a83b0a12321e4454886ca11f085c01e828f045942362cc85bea117066c0965089818a06ac0d881f4a10f0e4c2e19083901621ee44c887a8f93420c3e4508581fe01fa0aac08d02a9208e41190839152201a840c01f002e01fa0aac08b02c205540fa507f8a86010c1cb507d821204b283dc545060208b283cc69702a611ca3d6c1fb03b213e43d688bd10bd41de3dc879d91061e7283ac82311521e0a839c6a70fc222f444d5071811e03122e2c567064601a412445c18b8a14242e0506f82c6055c0fa506d8b32170a835c5330c0618f43a2410f811e0a9c140410d821e04340fa471389de180420f47118e221ca4389503b84460c3481d50698e4e184445d9067917a2212409c8a910451dce3b98812a0cb22a43e44007800e000c2cd8268907705340fa477b8ef620ea43bc55907451dde3bb8876902b1ddc40a5063904e226441c506187b6417e3bf87cca0bb0e141cc505b8b86416641188a910f1415e3a48610a0ab189c829c6bb0b254146313858e9057044409f477f8efe20aa3e5c8990f95413e089813ea09b03d4825c8650f2722343c95049829e054401750478292051c0175045819a03ca821c06d049141063f588bd11590dd61ae8374a07f024c1548284a07b0c2408882f28cef02a407646718cee1464338503b82221904179503983ba07940df50378e621cbc0d681b303e940d60ef81e7037d39861dc83c707863982819cea31d1a0bf47575031822200bc29682f4a05f019403481f4a05b013409f439186fa0e426f8d02d1be200cc01b8e7c9be340b4700803d1be140b601a803b008237ca815c20106e5) (ReplayFast.packedGroup 6 0x11d2921c4f922cb459437a52418fd222ea8b3c74b22cd48fe1c58389096548f60c581bca4771a1418c523987ca065425b51cd8e9207dc2db91078152441a418d1cd106148de03880f2a46b1b3c3668beea46746b40d251af82fa1b3c8d781a4a463013406247a589861e92917c0ab245b1e2c40851bb80261f32090c121237548ae3bb880880bf012402f802ea453459427c52279c9e3dec1268f3aa3331b6c8cc5225a17a0692911c2812443145c2938672a43f152c339521d840606fa90dc84b10c148661ba81a50f52200290bc0cf01e148560a68476a42709b48825211830e0624017520f831a06fa906c63f22211e5e2c0807b0c1a1e5c07a477d8f261df28b6c58100f645b2905c18b220948263c987ff2055481e39587330e1d48162e192038f162202900c0c30bb6440c0df870f031247fe36c91fd850a0a6a8fdc203220547e636e870ea3ef1d348d851f58ba21c3a8f9c68f0e8947c62f7840a8c8b19143a251ef8bde0a8a8f6d15f080d47ae400886709f947a601f80aca3cf16ac14251e58db6133438751e38e760ada8f0c4c30e9613ea8efc86511161e4c42f90c1019a179c85988c104a203ca8eec5db0dba1d7c8edc4d70e1d47660be86cf0691475e2a9905c907713b441d51d58e9a474e1ba86f723a3224c3fd481f903e21928e7c137026200ba8e6c83f08c1472e1009160a2ff45fc30751c98f7a20428e3d04b09f94716860878ca387083c28251c181aa10328dfc1f9098645828dec6e7097146ee0bc81a2a37311ec1ce8685028a11828dbc6cf02fa0d7c261874b03f6138442f88610fd642f44498349068e068c0d286f70dea431c041859b0c62041c2df887920ca1f6c436826905ce1a0c2f6886ea36b033c20683c10c2146ce06691b186ea463407851af8dee46b63d588b89d433a841478faaa2d706948b580f0a35701ec87451a9830a127a8d3c1df03da05d28d2c0612171459e8b384faa34746341ba51a1831a12da8cfc07b01e546762b883b2a33705fc26086cd093d46661f084b6a32f1504147908f2132170a8cac1cf22f70a241a450978d9e425c2f3825d110a43043f5917b0545464e0cb86e7096d184e39d84748c1b184c38c860ca32307e48c7c75706e946363ca8800a3171d641ba51618eb245828c4c14b0679461e2a58590a30b222c308518382fa06928c0c5e5073a1032448c803112145fe8bb84fca2fb0e741e8517b839e0d228bcc05f00fd45de433888ea2eb1e5c07951738b0242ca8b8c5ef054945be2b39118a2db03cc3cb8610a2d71e4c3d351698ef62032443c8870ded459e37b9165912621828b1d04b01e545861ba880110ce13ea8acc39522ab203c3d8514b8f9e1eca899c86f10bd017e02e805f03e9448600987b0a22715942a4858ca09b41348ae510781e2183c3cbc797112143ee2a19154a1df1b3444c50e9819e03ca871c74b098613e286cc7f510d5435608e864b05e9432e00a8021027d431e37a853d0ded42260269088a16b086c89047ad89c21eb2843c37d210d0e4e1be8392a15b087c8a550a7806a04aa84bc74921b141ee29e90968cef07dc33b5031844640c2830c36722b1411601c90fa918f1b6485348c581124182461c21f226523061b19106917f0dac88948bd829643a2458c21f21c50dce1ae8372915f0df487748ab851e4352454c37d218d22862cf90ca9133138c85a487786fe21da446c04120f521a63ac90ac90bb011c84f410f8442043a151c3630545099e10d826684d7086c1354269843609a21efc38107bd213e0fe904489f7138427d439f86fe0e7a1d2c37f07490c6e1b0831a854b0d8c15242a186c60a821edc38107b50c5e1b08316868b0d7c1a2422d842e08b2174c21d05d10dc61ae837086df0d741b7480580860e421c7c37d071d0e5e1be839688830e0c22043a186fe0e821d1c37f07450e9e1bf83a6887b0e0c21e44458706111221fc383087d127e271849e8817139c2054803900a200a3fac8050fe91fa640287e88fb320143ec47c7900a1f1a3cbc8050f2d076643481d88f5321a43d4483590d220d2410c869109d1e5643487948fef21a441047bd8fee1ef23c5c7f70f15004e42e801290b3217442c478990ba1e22445c88d111520ce4468832903f223440f47d5911a1f523e1c88d0f851f7e45087de907f228441f481d91422072449c8b1115d212e458884a8fdb22c43f647d191621f42437c8bd10dd212645e8848907b22f441e482f917a20ba3f5c8bd0fd51f8645e87e09107220c44948579106215a423c883108d215644c8854904f2264413478591321e12422c8ab108921b6454886c8ee322a43b84837915220da393c8c30e4d22ee463872690eb22fc3934873918a1c9a438c8c10e4d21be45d87268abf21d42af451390de144a436c86d0a251ece43985128f6321c428941d98f6607623bec7b103b1004e3be80128ef31de400947758eea004a3b8c77100251e960fd84e109f6218445887a502fa068c45786cf0dea217c45e87eb05fe0d1a8afc40f07cd0d1e1af834686930d7c1a4449d89c61272230c4e508c11036273840c87b30e041ec43dd87020f721ebc38107ad110e1c1844289f3138427c44f589c213d227bc4e109ed453e110914ea2830d9c8a04399870a0e6288cc21f223143de27690f6a2530884894510f86ce443a88dc38b2235)) (q (ReplayFast.packedGroup 6 0xe8a220c63908814d6e3bc882707b544e689c86a6a6b3208c45753578b3220e43bd8827101a0f7400188aea19f018c86753558aa64d4e028905ca6a313b42779280a69f027c0f181eb09d6047c0cf81bb092e2b329a6c47d18cd4d2e14e80e90599298e1468a62a693149c22b412b825620429a3c4e909d62b5463484bf18dd4d1627584ef2687026c2d683e6a683190417a533f8dd6137a99ec01f01894cee44f86a6a67313b4275931ea66f1cdc397870ea3df03548f753358ba210d2999c4010e1d4cc60fd917709f54cbe60491cb18b54cb68738126908b1214404c84510114cae084862f22414ca63ab85e503fa4c9e8c28374a64b1d548ae9177a2ee1842991c75706e146168c287fea3a3474437a532189da13ac99051178c7e445a990c11308a14c7e1c590c8a503018c1d746f98e961be226dc75f09b64a0298ecad5263712f456653198dce065c1ac51d38e9a1b348e953178b32331629f8cc4a33b01b48ce509d8eba427298ac33f05054c4e2b392f890d302144344e13851e22323f6c7ed068d381670282fd05fe3802702ce050602384a988c50f08854c3e3ce8786a61b110400683a4a6171b6c2585309854e4972983c51f21714c1615390b8a60710241ed5301810a02aa97fc17102be07d297ec18d09714bee10181b887b702142cc83daa553042495450138b360a3480952f9863a092297bc6dd0e154bd618e82f282571e840955077a0ee423a979c14d08e14bc6335870aa4df1a5c93752ef808a08b282dc0850b32416c1ed52ed83e60da41b2824f049a0cf40b386bb196d4bae8b48396a5c301142a3839684c31d6427d425f84c2097c11bc219046e08e4890521983f2486296fc10b0c72110a96dc707259f153c33a4be397c608b2966c59b0b854a7e3dd879f024947de35e8670a18b200c4534d5390060dd26a6c75306e9351e28b8d398a4e19b2696c4970885349e06681fd23ed34763b887989a2f166c2df4ce18a4214642c84cc5872e420c2df4ca9a2d211025f2c2c90b1d2f8e3dd880f072d2f7e1b5836505a92ede3f2879094c7166c83d4869892e0f723bbd0990b7d07ce6a9929f259a4b6c0f942e5810a0f6a0f9cd53253e0b940f98c8d00663312172d2e103e64b941fd8d2683e71ddc69383f906ce0dac6a98369048a147c121801f050a1ddc68b8055259a350c9678d2d1a4e4a7c64683c107f6331404192d91a3a08741bf85570e8607cc6a385350b360a341f4841f05ca1814218842d0b7e298c43442e5843a0dac1b282d51a9a10bc3c182e517c92d3600a905c94c70b9443c486986ce0da41b5836514c62f5c5db8b4d17c62f7c2f788c1218621a2172c77105ca21b25f2c36706d20dac1b28bd7176e2d345f18be517be03548624777a59a350c1b3836b1aa60da4122851f0486007c14285570a724b3c94f8ca9072a20243bb88110f160d9468b8d4d0c0a161434d8d39067a338417c92de9a9b0dac1b282cf05aa0a1c07480bb25ae331269cc36906ca1a6c19e816b061e34e434e8d4ca5d318fc88652e78a964172972c04500723232971c527050932a61dc83c719514b8694f8d52a5bf0da41b582450a420d9c1b4912f0206041c17b8d1ca5bb348494f92db9b2e094c64f473186d20d9439852d986ce0da41b5824300420bdc2908244a5af020c05552d58b5a026c14252d38b3621b2966d2cd1aa545362cf83daa14f041c17f92c1229a429a960c53705fe4b02968c77b10311dd640a8774a58318c496052cf86d20dac2b8806d04954b361b4836b22114b2e2ac839ea593118c963c06307654b16044859f07b94b0e04280aca5831a7432d52bf8c7e19b295ec11d0c960bda95dc05122451e163c280aaa5731f6445d52b386ce0dac95952b78c820bc2901d20301594ad604180ac8f0b1e143db502d836e40b2959c08f04f94ac61e0855900b20e92957c46322214ab62b283b2a55718e408584408f7308b432d88830f714aa63cf812a8e631cc419e52a78aa60e62952c54d07314a8e31382d4a54318fc88d47318e621cfc0b586c4a53f0da41b5929d80c2090a94dc35f0d9e21ba94cc1450d0a0b6c18c83730fc21fe294bc757236307f48d8444b8a420ec422584768c8b192432252958d9e1bda949c20f029a14143958474a52319ec23f869ea51f15f4306528d8f3204aa8f8c0d523e147860a68174a2cb12f4366874b03f645948f04841817208140df4833819e210441e883310be103438c927e8f031e041c844b5832e1b9c25a52438e96490a945c0d701b200ba944c17d250f1b3c1a352858d2a0c9a941c74b097a13ea940c2090a09485e0ff9216a4ff07fc27e527d8d0a051418d527b84ba476293cc4c3034949de3f287eea4eb193418852738bca183a3d3c88b0f4d49c62608c6e95372a5c59a84bf15352a5e25e84c3152d49be0a98476a2cf1b348b3526d830e06e2935c11b022e07d2934c58107a1499e0df910303120a0a932c367031607d2931c18b06b1454e8a98658a477051491d518b8402097436a8185231649861a4925f8fda1fea92ec5a5050116560c5910e8b27164c28a8594a4b7033c0fb9259a3c2495e82580f08efb1df40785255808e0312927d24f03220bba927d0a3249e0bc2929c1fb23c1494636686f6a49f192425a524d85b642aa925c2db068d492608882eea48f054c23a5245829a) (ReplayFast.packedGroup 6 0x110464593650e791106220845699d70c2c179445799963632220c73d1aba01846bf8ccb192a346c29c8043072a202c43d880d108e20443d08807106e1dcc32684e909de03fc21a807f0c46006422b8ceb1ac244bc2208d67024d110617d8d3708b611026b3cd731a3e35dc22d843f238e089424291650b85358608481071ae5115e27684eb0c7e115a6aec11f1996433a6acd31d159d332e6928253199533ae1858cea9a2b35bc17d8d2499d71cdc0f58641063a0bcc17880212629332e0b98ca293bf011c030909e93bb125c98888688e7b1cf46b081731a82345239ec1f103c615d423c89dd1ab2277c08f873d02e9277e0ce934493bb32541de83b50aea14e49b98d5d033a322c6658d15042e41341bf84ed08b627744ef8395100e1dcc41b91c7074a21b402a862f0c72359c6758d509abb4dcc29c8c95077a13b41ca880d110643246ae845b1855432627684eb21914dce0228d14a58300041ca50c98716432488b8d512582359a9a2c3fb19951cf60258c95077a11e4397873d0aea475c36293451865223610b888d21a622829a2cd670d3a358298ac243253f0a9c1ac4d0f8e16137a64acc951a1d433e0f881e302e9343e27684ef26f932566878c949b070c7419e4d0fa6a2360a2add29f04590ba63ed821d10da0ba42cb9314876b155c2ad85591a1e0ed48679344a6e30c74179802125f14d162ac8d829a1f094c6874c9584a60ed627684ef19560ed464a504da64235726a0c24f04a63252687c4ed09de4dfa684c62305a133e6047828099d7013439b81eb02224d9c017808f06b1330e0ce8401199d322e0ce8cc3191610046874ce98a9e19ca645c19d198633a46cc819d1986322c67c8d089917339410b8ceb191634446a08d9926e614ec1c087b1101e413467a92d3808a0e52826c19d07f6330a645c19d198636646458cf9209a154c67a4c8b99d6322a67ec4eb09de02441f34ceb8b32166c67e934519d5413667c8cf5192f013c82e4c8b992e33940ce8cc31b32322c684c3fb19e9322e6458ce987de33f2645c3ff042e14ec9b98383008a0e54403886d0c7233bc4098d09092e0f740448ceb049e094c67493711915350627684eb0c5e18c4680931f19dd346e1de83b91b6131f60ff904c95c3086c29a92d2952f31f4570419d833a0fb454b8cf0992f445c6804a97992e2a5c0ce93451b32346c1f58d4126f60fa4695537b8b360a34041853506fa00fc6b68d4f264234dc87a90ed100e2044405833f106e1e2c43d9367015a170c68f84c125bd4dd63788658a45748ac1ca4d6d86fa298c84190f4992f352c54bcd9926f62a5c687816704a632f254bcc97033a4d149bd8d6d1b322a5c9ba93731a02093c674859b010614ec10b8253191601849c783eb27094e3e1c1906510da09a431c829d19de0c741215389813e0a6a9c2cd090b3600f429d84e909d61e0c43c938525694dd654b8c97033a36641c484ed09d64324677937507d233d29bad373007a14ec1be9389072a33e69ba83b919f14e262cd8217100e2044832886d0f7a404c16f908ea70f20443c592d6952f325c2cd819d268a4dec6b6803d1b3214ec54b819b270d2a5e64b859b033a4d149bd8d6d007a366429d8a97270f4ad43c58811110216fc1298581072a0fa49c74a97833a4dec9a2809f05362a5a63ecc7d097e32029c2c5c32707130459ac4c318c52a5e9a28d6d0e6e1cbc27484eb07d61c3c6c98a97167212fc59a4a9789d213ac2608a971665325e0ce93451b3233ac9a2825302ce325a6b6c28f051235b29bdc3ed033921fe1cb922d015906760ce8cf127064e146ce8d87270e16646cc853527121bac2e1887f101e4e449bd5389833a33c49c193851b3a366429a93871b0e02149c884e909d6137c0cd80ad0f1620449bdc3f71a564e249bd8c9102d234f29c8cd9904a6059c651538f82ce329a9c6c3c711514e2e0cd933ea71336649c2819d270636742cc8085270e14d427484eb078e22a484388110dd61e2c056819b09bd4e1e01e803f07ee34aa9c2d3831b3a0a3c692538387fa06729c0c5a505054dfe2ad855926fb34541da8d30a6f70f0c1ca5379a45a0e529bbc1b909bd4dd627684ef078e0ebc0318c8a833b0674678537389da13bc2ad855919d20ed467c530d958a12fc61f51c78a1e1434986477f819e07fc221d1c701e506760b5819c8023125c1c0886910521dfc3bd87b10022110a9b8c061063a0a9c1214c678a420eb20cec73d033a1cbc3628d931b324dc4633869d1b32059c65a82531a794dc66cc8d4f02ce094c6604c678e6e1cbc27484eb18ce31b425e870d18e94dbe08882f4a6db0bf46b7536b81fe10d20cecd9919e24d540ce8d92a6c7445c6c4419d9b0e445c0ce84971b1116762d285dc833b027c203854f1b0e021488b859d1b5a14e401f8397100e204440688130f16215c1ee8597033a02b426482870dd64d822cecd7f09d6027c6c381e303d614e401f8397100e204c434819d037e2b320cecd870b3a13a42758c63013e101c2d891170336067426193470ba2349463293630eaa11e48bf5369892e4b7a9b3c64102220c3417a5365863a40ea9b1c03d0a7613b42778d7f1b2636346c48d87092e0e5c4038813106e21a4287843d08b6360c1da824f1aa94d8631185dca5df151c977535fa56a48b44574871913e21c29aec05b0aba))) (q (q (ReplayFast.packedGroup 6 0x443aa11c26d24c55086366817f09821272a0fc2f70621436692990d923b150763ef8304a83707940f6809d208d1f8e3f1901ea8331d0c3a085a7050a4fcc04981f48fd30d7c33e82db11761fa43fa9417a03e1fb60e683468fc71fb43f154158cc60c4260dc75318352d8606780cd16c1476e2ed91da956712f45595413840213f2a08c3b108ed503e2ed90dea81b047422a540b899a1c22a04c67d2735476e39a872d23b54ea602d93a8a80f07fc9d05405875601baa01c3bb202d500609a81b89d0b3b3c01e8e8498371d1c60d5229898648a29f9c09727e5207e40f83d0a7ff19cc38453e1a7c2373a9fec64105e54e6e3a9939aa7f703640374bd58cf619f45ea53f9820e1dc2919d2331ead4fde9fb83c3079239129fbcfd7078a39429facfeb1fa60f1c72653f38b4e0a129f8c4bf18594fb62b483ac842308442824c178a2a4fb255ccab9097e305a9f7c66322591c5e9e7871695af11ec56b53ed8a2e180a9f5c08d011607d29f4c015002e039a7fec0670761118633d839d1ffa11829f3c5a705014f9604b81f4a7c70f1c6fe53e18c9a1a929bfc4e126fe35829efc93f127614ca9eec5610b1d4f6e01183b0a7b3148429386028327064c14053d78e6a1cb438553d5a5361b3c45686f48bf317f42fc42eb85d60d5a9e4d3c916214f4e2be9372a7a311cc237815107614f3e1c5838708dd4f364aa89570a65253e4a6894f0a654f2e396873b029a123c362863f08e53cb617f8f2c96631b540c2849c965f2cbc59b847b16612cbe240847f165d4f26591847f16554f1e7a783bb1e8d1036067840c8e2f412423a46a98c7e19ca352c6a90e2e1a929e2c18d03754f0e07381f4a78307ec51444b789a212da9c8c75127213c1623a8f0508dd4efe0498280a77b0354206c145081946b6366817f0dea46b40d15229a4524a52206c39d0d0a10329cec58307a5468626a91a0a4fb1d4427e4f2f804e0084073415382a60c9a795cdcf1bc60f040d44dcf9b9e3cac7978f62835306a49ce4f2f85fe0c04797524186c21a14920927c9063387c17e8e40881b20c420653bb898644aa782c14f08a93bfe77c8eff07723c129dcc1e5064d4ede16c901ea76b07ec8c153b38eaa13f2795cdcf1da1378e6f18f2a9ffb074c2064e599ffa39629d8c3c707823d0a9d7c3c71c614eb63a187410e760c9c1a581f4a7571bb443753a98aba0e9a0c7c197031e115280ad0090772405280cce79201a0eec80c481b828a206a839d07324f94e9e3f0831aa4673c1417d8fc89c8749ac22a4e0f82fe48cc9284e058d86164a0d4ce051c1e0bec72141a7834e07140d452f18e6a1cb497853a586022f8a3d2c74b0f494e8e03482489ea30cec2c94f2b9ea23b2c17f8f2aa7431d449ba539f80da42e29cbc069272d4e767028e22a7370dd486286a69cc319546394e599cde398472c533d802a4cf2787cec305fe3c3a9ccd083115d4e5e1918248907b20f49cb8e17076e38629cbc3bf078a3d0a9c6c20127194e563c59300a2fb1234922483d9c363d141dd8f4c90370e748be8461107a206a40fc81f09f94e4e01a8e16a72307ec9ba538f82220bca800c3c1078e40029c6c759270b47ac815537f8daa44ca9becaef165a1954595537b804e03129bac481227213f29b9c67d0d4d4d8e031910a90e321c4353534f913e2222159c2b30c05347668e812ca68b018c1d8531d825a003c0565315803e0a0283bc03d20ed42d614690b4a10f14fc8434edf83fa3b7a988c53d26e9459e25e9166a4f307ec93c51b383fa46ca6b0c1fb1ac11cf625f873ca13b0d9c84e4e13842e384a976c30f25d94c1601f8396a5a714fc8365271897e49c28b0c1ff22c142c61b190b0a527151c9695165851a4592923c48d2525471e0fc8372a33313448cc50f586fa43d2450c21b1141043e149810ea36b14e49c64be38a8e2f8a8b2c0830b3609a28acc3c50729433e086813ea1931a5c923509f8a961ae489e504d8ac2158c3a250458c820c2c339502f8ace4c1280fc67d0631400e13693189f9b40748118497203d3f1e291851b0b153c2e03583ae889700840a7844a9e0715a41d84ee380ce07d276fc36f218623026f1cde305fa0bec7814de39dbe0c047e34dcf9b9e3f341808ee29b9f0bf417d8f0a9b1b400c17e8fba9aef445481782489ae7191417a4d67843e0e1c2b890ba9ac312fc27c44c9892e4da4264885510710c1616d83049a5b179406788010ffe1e5441a888b236a03ca2fcc5f90a6533f62db87490c1d3366109876d0a092f8e0228be29997023c1414cc38e5a1cd43844ca98eb61b1264dc5e526491cf60bf873c991707ec0d1473d83f60692173c63105cd115e18082ff1a3d0ed666583b5222e115c39e8cdb1bae0fdc2ba819d1bc64d3c1f48dce8e7b0ed41fb8d93192a115c1da857526c6116c25d84ed03c607ac6458acb0376047c0ce873d092e0fa466c4c8b88b613a4276873d097e316a39ec4ed09d6116c62c445787f60ed2220c1091a590ed66658c9506fe0ed42ba8d1b1afe14e4220819d1916330c99084570e7a336c69e8de91bae35d410b80450c7245642cb859919fa373a39ec4570aea11046459321199635fc2ba8c8b192a346c1bf81671936347c69b873d08b618e40858ca8993714e40228395100e20dc1298cb11936357622d92aa8e7b411464844578aea) (ReplayFast.packedGroup 6 0x467e0fe919ea2e303548b853858eae08049c2546d8d121a1c29951a383fa468aa21c3390b25468e8d180f2a1671d5493f47d38afe1d3c06690b30fa642c2a01c46d00d60eca9ffc68b08e9113622684b8a7c3179c066916c9e0b145428c93d11e0a115401083b0a7b70eb49f693cf8ada1d125eac5170a4e2f5299dd0f303754ca62a8905ca017402ca018e72a57311fc44451f18eca124428251e3826e04c41b5914903ea06248e74bd58db24ffa528c21f056d103620684d914a22f5466c517da2020ada818c1fd28a534e68f1832694a334e48f8836b081a136410484e90a0a1cac3968421038204c409b8a51279e05348be90f714ae452441d9265031a062488d91cf0a4e146403683e720ba0adc20382950505294621684d9081a47c421081c125722942633c51520b9294609c82090a0a1d943959103037e40e481a8a5103120cf409b813918ce087c11e91ce98cf0c9c818936f18ce01ba95cc4d9081a059c0e051f189b234e42168cd9223b10bc16a4e7580ce0eba528c387070a4f3c52889da9cd707f41ba4e6982720702696c1fd0eae34b41ba4d39881a13645eac16b03811d0e3a78742876b17bc8f883b505492e6e27383630bde4ae415248898bca1d3c2be86111112223c41f883508c12e2e0fe91a301d92dce2a78d390bb92a06290858a94af14949ed4a519f8e510c72c493b927624fc017440d818602e426c842d081a336416b440d818602e4216840d149b0cd416b4a47984230cc53c8c3117e615fc994481b8a2a147c2ee440d8842030c2068b11103610b420684910b26123423c8a4717162e3c5d285e50cf61d3c2bf861126762222523cc33044a28f62bf8f3c903710b4618840d885a12442c9848d08f2030c05c80b309b2082427482d705a21db419a842108020fbca36946f02e605ac88e82d728e20d94168819b28e607d4197818d030e114420686eb0e22437c3268735056e08bc40d8a3d149a01ec2c08a46949b31c403d8583148f39ac7348e750992390251eca8715022a142f2857d0e9e4f849a7861090371b1c5d2881b14ae28f45268a51148e1d3c27185e52481206ea3a8b7317562e6c5ea807b0b06206aa3ac57d0d4a229c3e3807b04ad10363388f2b172e2db45ce8ba3149e17942065473a8e20d9493281f5065e061c177547183ce06f2a37c36505520aaca37851f0a4e16ac3a2832f0d3151be141818b24ca05640de546da7da46741d68f0b075e147c033926505060adaa35c06300fd29962ed871094bb07dc0548e0e94a7168c2ee4a3d8db61b7453286d705e228f23f1c1c7038a1f8a3f6c7fd0ff21f943f587ed063128f65298a5d05b60cf415c8a3d044a3c9a721c74f1c8547ae3a98201205612048f554698b12161c85d43b5906a1f5a097c3b51b3104a609780050251519e5d18b7f149e4ca45cb54658aca163a998c5490a3e168c866858ca0531d549985017a0520f0480b5461870e5182a31c7550e96307aa26c5810c19456601a91588567169c159543d8a8e5132a1bc5b12879306e3a88c1aa7df1b5c9f751c18bde4702225c68f0895468636d91a0a73f15c49cf520189ba4802978d4372765105620a8f028c2b185497854618ad214ca8e4d1c9211d4e1e841838e9f5b4e1c1ca4eada8be3ab2790cc2f186611f46154e9f9d3e0a3c1468f209d3f3a7c1458e8e9ec3095c3e087fc9d833d847d68ec0a8bf3a84746828b1d393a861478ea0a8bb3dfc79f824f1fed516e0318f028c07056c0fa45618ac2180aa2ccf3d1d560a247cd4f799fd63de41278f38a297303455884bf18153eae2a88398883715a420d93449f1b0e5c2628f8990aa202a78ccff91f02093c7a04ed59ee63cc41278fd69cf33b2476a824f1df538be73c8e2e9daf093476b4e1d9c3a3c64129824d1f1115ae2b582449e473de4726824d1e713c6e2cf914b11410ace2b582b29d7f2c0c8e58b149cdf12ec3874e2b9cde38ac1278e1a9d430a3478f4e799d423c8c1468e949c5f3eac75f82891eb138867108f8d1ec2093473c4e219e3638841278e2e9e37094c78d4f879f0e09347ab53f5a7ee4fd2a29d453231d37ee6fd83b91bfd515e2c1858118e151563de822ca8a72244a15514d81124532716cea71e720a247cb4e1d9c5a38741278e749d373a5c1268e9aa243016c8904df59bea093c6ff4f5d9d2e09447444f199eba094478c54518a863d8a78dcf1b04a23d8278ac05700b23c52897c109225d513e97791c92525513629f85391ec1403629d85410a8e4032a25c03921f51976318865ca893201c40983dc9e273d1c78982511c2d389671b824f1c49511e317865ca88b51147288e15049e389aa22d4451e7a09447885445849a094c7be5443940a11fc4fa5441861e05d2978c5610a92163a90ad21509253c963358f249edb1cd4396870b25e23c96331913a9e1b3c9412882531e193c96792824d1ed93eb61448fac9d430a2c750540d8c965032a1fc0411c1148162cd828d01064814055543d8a7e4042a1dc66b0aa950e639a872d0e1d50de3aa9176a30b1d5c8c29190a86b05f490c54339d560a3c79e4ead9d5a3e741448f3ea86309748f74e43a76615f48bb47438afa18423a0c7430e82390aa17c17f097e322aa16c67d062d50ae3ab860ea8534304152542787763aea305c7570c1550963ab860b1122463a0c9d1410326)) (q (ReplayFast.packedGroup 6 0x136c0c689f90316268c28d802b0a52148c14382830ffe271c1658a0313b60afc07f8961228e163c12e85811e1a38da3ffc385071208043ac918b12c20b0c50183750ffe222c20385b1084a50ac4b9c5e513cd1f8e26d81e70fc62804a8c89c712e603f447849738eb2027c4b955198fc6280404f84db0316268c07e88f12a320b1c160894712c209748e2842313cd471690b91c523dd546626d81e701fa23c48fd87e3140206344fc8a030eaa07fc04f838b080203c43c9886506764a0c27e8a05141211e423e920721ee27d23f1c0fd09b6027c0f381db11e21f8c4e391f1140a1d4c4b9d1fb23611f8e26d81e723f6027c0c689f909c6062c4d186d506be05dca8c877d066a0cec1978973140a1f8c4c45519870e491c19789f5028a26228fdc3870712033406791fa89b7136ca8b89728e2703943895517840604e40de5167870a0e2420385b122cd54564c4926f13e947ee4f3871312c1136e90e84db0d0b103450044db89b6282491f89f9097a030c4a382251e75136e17c852d0a361a14339871109b610048fd44db85f214b43428a05005a0e1c1c589a305ea080c0de816b02ce055c26d8471140227d433d847d1c9a54544c482db1f61545619789c704024e6c1298f388d0b0be491f89f90a5a00b4199898905e616544d186d505b60e2c19d82032766271c8f889f514021a143f6902aaa27080c93253c584064f12a88c4811821543e36d8454aa1b3bcc79f83011ff51c163a284a929f11bfe38286ff0e89542e2408ba0a58f15b434b92c68fd319f43f44efd81320f9a76ecedd1df9168e2d085a30e894f0e9f593c2aa13153c784c63f0ce93b867848ecf05fa3b82a83c5d90b9a14caa1ec14f2a01403631f84549e934034a1e8f490a6a3d1aa82c65f0cca14ca97bc76125ed540e2d58356aa031a2c23954ffa29a417c45053b3829a1a2c2478472a4fb07ec25f84faa4d34ecc431881d24d149de0ff927c82a71a5c0a94efd9dfa3d2a21dc2db249a49dc91d438380b20e0c3b9877108764ac2a7ec40f1e1553ee2078588a9f351e422a549ba9362062a7bc5210a32162aa7ac6270b2553ce2b39050801b003409354f185fa0c0476d4fb99dea0bec7dc5059a0b23e82707d18d01dd1f6e2608e0e85cf145c293867484771f6c10c8631020e21b43b8823b05cd53be83f82ff020e04ae021812aa60f04bca3951f389da47ca0e4c64505ed043e15690b881eb0a9c983810e81df03bc0e480f4a9db1c2c8a08295032507860f081ef02e953ae3a6817f0982486290dc4fb2436127a930d19102fa4982a74c71d068d0bae37082eaa1bf1b7486f48b5916a222c67e53158a2a148433a51a1848a090c28f931487eb06348d084d5216e0fd40df54e789ba1c429f2c27d01264f92a72c6db0e1d538e11880cd0bce23048e280f2a2ef179c3aa917721653f06110829a9dfb3b747e082fb1df9514629c9450a9c3149428e858c9f47147c28b858a94a308845284eb78a9a15942c84e9f9d3e3e8c7a482891d6d505e35d8592a77b08c457353a7859e10c41665375881e4d8a917c36706d20c24177522d8d72461a890c5ef27791fa624087510b0608c49b993751136071c9d347dda45a0e4210dc21b01061dc23cdc21922410d1691788a8860b152430f85dc83030b6c33e86cf0e8e1954a0b87dd113622b418283030d421bcc020853529c21fbc9448347068a07440c0859b05161fa430381270f3621ec2df54e18caa1b3c3a382db282e19f444d86a10fba0c0c3f2824f062d1f8e16d87e2a82f1f843f59416a83b50743f75243898607ec92150afa16642bc8c754df840a02dc0df54dd8aca0eb2a6dc63f21ed530e0ca94c2a9b30534a6bc20302e95336a6686f2a9ab3e2426354d38aa619b2a67c197237a114ca6754d1832e533e3738356a99b354c45c54cb8aca4b1aa64d0c50d41531e2a9905d003614caa62c33b05a9530e0c8802e888f111c34793d0a98307b423b51bd832e46f2a5fc4e309c2318aa5ec6df0dc614caa54c543295152ee27384e3188d52e627384e1189152de153939e8007139c2718002a96b00fca4c8823072952ce30b874487bf139c27180890b3e0f7aa46d49d291a528aa58c763295f1a2c36254ada55e3772a55c04b28d5000e40b8773104e201c1ec80030729526627384e32931528e27184e1294552a61ca9169294f138c272862f08795296010910ca943138c272862f294222baa51c6f1098952868b4843ca93f211c40c549d89ce138c2cc83d6a597139c27292caa937211c2425499810a0f62a4bd169292552560cf84c6a927138c2728109087d52461ec948d9026214a9ffc05907414f8626e8a64a78f129422a84510d1e49127d0c59907b93e7e24793fe876b03541da4f1b84363c6a794c75727c1162603694908b0f16242c385329dbb3ca418082fd1db938ce7cf8fa1078238ca75cceb31d720ee475e53b1a91a4ec49e34f2b82e605ac79554918ae20ec2a47d0d30459523670f8e1707723862a45cdcf077a378aa44c69308e9521e0d49485877e378a794cec905fe3ca2a41c51f0a2e1642a40c64505e151fe61a8b8d0caa30ca3dcc5450f7151f671f8e3d076e38eaa3dca09140a19544b954798c8e190c3a254778d1e1d143238476a8eb159c1245041a0820d22a39c63d0c761d12a37c1f701520692883c1f7220d) (ReplayFast.packedGroup 6 0x117e26e845e89b7280c4fc835f0daa136c271892f12ca281446c886f110a25943a189e289b724bc42588f1084a25cc26d4989a256132226dc92f140a0e1c1c584db130f19ec33e951489b70d7c0a2937f123a137426d484b8daa138c1af8a05028a42cc42f89870cf6212a4c3c1452166217c2718a05070e0e2c4fa926f131219f4425c86f0bca179c42589e692a7160ca03449d870e0e241c587330e6a12723d7c1450d461a9433e89868a5b16c42ed85d1251e254a0c9d02b099100b6296802d0a521ebc0c949198ea23582483c0cf019a24643ff8906930f261c2be8992943b07fc8b148d9870e0e2c33d867d11b11e5e1c3838b0cf619f43cb445d818607020a2c479143a11e40a28f5d12ae11745004f878eca14127aecf5d13e93dc636e870c88bb11744fa4f5d93b611fc5024f178406455a244c489072320241c84145828a3c5c50049658bca179c4f687ff12c93c5e78b845d88f6276a0a2cf1709ae276c23f84bb140a282426c84cb066624744fc8989085e10b4210817f0d9a0d840a288f11406279c0fb8749019e179422e4f1788f228744fa4e9b8e92326e0fb8a25819e17948b6484b8ffe25823d7c32f05e5117627181d90f5e21cc425845c9133219c4108898943f1d341b84a1d870e0e2c9794a1581524862507c1eb0e8928361478f3893df01142a389ee93e703ec92a49efa5d64da24f4c62305ad26de264896092ff062c1a9497b9fba0ee47f5444589ca138c222497580fe148a4b8c52301fe45fc2914969858e271a4adc33305e5253e3028409086914c607f85238a360e1429183870a62414472c45318a36148c4a7853112b641444b3cf8704a6094478b495b9c56146c2919050929f0cac79c8e4d129e094c7f5851b0a460ccc2c8494f8a5a00b4179894f049a14c47b8494f92e20bec776897105fa3fbc4c3897105b6266c296802d05e6253a4abc7652385253e296802d0a36007433a8595027d251e29f88a8928742541ca493f8a7e0a342df9083115124ee19d89c6924302242cf9448921b1ccc385490189e21324012802b1202039c482c19b22ce271c3b08365099214b401680250a3600ac29483850a4600741c3838b00fe164472c92150926083419a873324de20ec179867329da0662480c9c709920b2c480896712d21794721490189ee217c41791c1073a24142c08900920b0e1c1c58a25141e49bc3f48992920317bc814489991321c5493e449da982107a22ec45d093923ee06688b583fe495c27d47db829a22d2264c4c9057e271a264c9c709921f6c160891d09b223ea47ed4f11f7123ee3ff843491e724840dc48dd864a09223edc9c70992237415c87da91df0e1c1c584e109ca139c4f689e9091a4bca45ac3870716123423847db916a1ffc3ed8943019e256c0fb82c112a617943a4916d127d1f6e16088b50152066c015801d018a07dc25d87ff07120e2c3ed89ef019e03c43c790bd28de460c0bf89b1237a28523edc8b5015207dc25d87ff0fb623bc4f989b7019e05f48b548ef815207dc3a485b7235e47344cf47db87160e248de88b5066a02a40fb890512fe25d43a485b70fb523764e384c9116a12ec26b88dd0582066c015801d018a1ffc296851b0a52148c477894312a6253c64d857f0676255a477c7ff07120e2c05488ef13de287490b878f217a4ed44d891bd0e7a2852477c0a90ffe0094291833b065e3f1c497824911da31f44f68a1f019e17942bf9433220d23b67ae82531d35237615c89c691b3263c9378a0c916b1ffc47788dd11f20b0415c84d711b223ec2f284bb12021d242db84cb11ea22d492848dd91ba0b0447d48dd91ba0cec47e460f8b62183a470c5b72529237625d88dd11aa1ffc47785e50afe40a246ec7ff11de139c25d8389071623cc470836111ba23f43a8867d058223ec2f288ed10be21bc36392fd11ea1b3426e890091db1d4427a848111d92376160833711ba137448088fb0a3614a415c88d90bba16dc1128f3e91e723cc19888fc91e70e1c1c5926f11e619ec23e8751058223ec2bf913909e9132647889c7121a1322497c92f143e1d54512492f8e9e1d4450e492183160bda486c2c10ffe103421a44c9938e00ac00e84c9057203123cbc90d24de2482264c2c10992251c28d852905721772264c9470b621ffc0168025005600742ed85d1099207dc19a87971286254c067893b289a01ec8ba49098f2a03ca3cbc1f701521e5c482c2251d1913264a385db0ba216c4482892b065e0cd43b086eb0a5a00b448482f3044a132436e870d0c9a1b743ff89190ec20dac887835503d60aac3a286790d5a24bc3a7857f24e64d3c35044c98a5a00b41c4838b05ea3cd479b8f2709923cea3cbc97b0f2e25c23d2d2530f4a46da8e6c0cf0bca47328dcc91d09862802721c4811c85462e10791f0a2ff009400e807ea2cf0e241c586db09a212c23ffc6010ffd20ce1ce91b908f620ca3ffc3870712039420f47e39fe63e641458f3a8d0b247426dc68508bf1f8c26d818d13f2062c4d181e703ca05dc3ff88f103fe117c8b38a0888bf47ec0ff89470b62138c36a835f070e0e2c2e88a030eaa451c307917f111e221423c81d910de11c422f89f4a28f0e1c1c485df0bca107c4f34947870a0e2420347ff8ffe251c3f184db031a27e41c28389080e176c50484bd058a472c4e347ff8fc6)))) (q (q (q (ReplayFast.packedGroup 6 0x14ac2ee822112523ab426188b88c17182c4489322922b27f448d84bf13ed24162178904922310b416b49078a3a087c29288ed0b1e5112482c8ed085a240628e85250b1e23e610f944491eb033c3cb48f183fa463a477c57f032523b6011801b00fd23964768df51be52386072860114a1236610f88cf1d3223561278eaa919f087c11082891ed2093c7cd48b9813e50d2459c0c30baa3f02444cff51e760bf47d947b9823e0bfc3dc48758de622e440193229097030c14d483f8c4e1632417d4e114791ffea7087f582ce511218cd4e906311f6e3a488e08f73088c7dc8f408f5f3e047a0824d1ca90d6e0cb835a8f5b0ce433a479b86760cd433847978ea6468a36ac57f0d3d1ad63a893728d57118c8ce46a386ae0d4c2d58cf88d3f08042f281928d0b0a9c167464f8d561ad43a2453198822b042608c388a37010c28d452d8e761cb436245238d1215ca28dd32d072910ee6168be1185610ec5e244db83be51c2264c04b00fd12763a691d106e1118600e86e10dca161a1c5c55d0f350e2617e87b8870f11ec7bc438583f607e40fb8a7086b7088c11086e706b50dee0fc81f711cd08ee26186f683271d5c9934145828a39141e08fd6828b0eec1dc8e50820b150c1ca402d8922041200ec14512e200742488a01005a05149c6410589ae255a016c93b003900ae39a870c804b0f1c7d2401d803a0094015823b140100ae082823b070e0e2c90a819306f6176c0158385057e0cd40164385870e0e2c11d849324de1cac0c985d1140a1d4436e8145138e504c431889f0f5e19341fe870c86f710c45028751032600ac36e823b028a0e1c1c5810509264854937872b06f612ec3a18863113e1c2c32687ae86f747e40c94105828a14c2015c4250326459c11d8105140a05144d689111352266c4cf891910c6217c41f889f105e00ac21889b08057041411d89ad140a1d440a285e527a61184327401d803a00960cd819309ba1a1200ec02511aa00741fe823b124e2454502814524ee21943c98863113e07fc4838387071600ac90a92370a4500ae3958193020a244436e8a050476249c3a88797028a1c2c32685830d3d007611d892711aa2454502814524ee21944458193070e0e2c00e89710a5a481c90a401d8476249c46a8a05028a49dc432888b032600ac1c2801d07120a1c06284070b621744947892a804b08ec0a28025003a0dec249897486f708ec0c9851b070e0e241c5814d08ee1cac39d8733093a13241fe84350ffe107c1bd81e70e1641141ab44c9893a0e1c1c5814d08ee1ccc395867924de064c2e88423097608ec0828145004a00ac26d86a30992271c0738335120a00b44cd46a383261c2c25d823b140a051432686a32256160c4f146a383f228143a9823b028a1a7c45288670e8650244c744db8476064c5028145058e271c896864d09b6229443387950e8627b44f188f90a53033c8cf44db940a271c3a981450d4512761c3838b029a11dc399872b032647d41c3838b029a11dc39d872b04760e2421a87ff093a107c0f384db06f708ec0828a05028a26b44cd89b111ca0dec4ae44db847610d43ff8193005614a4882870f0bb60a0211dc7db047610844f3423b940a0514216823a86f715f48bb4193820a28141c4838b09b6268c50491bd0e8e27e427186cd0f5a064c4f3837b0da9064e504838b071204144d191bd13f21b34502874703261eb41c58389020a268c8de89f909c6136c502842d1406212c4ed4193940205145028a0907160e2408289a3237a27e425e874310d6200c271874710be1b3426d87ad032621ba3d6c35d06c626da3d5c80720fd1d0e3a884f48ca719f435141d58eba1b740ea464f870e0e2c4d2926f130517ae399870c83ab188c3854105820a10340ea4105820a247222fc1c5208107560ea81050d09075625d8a0503aa1d1c367835f028a136c50084e108bd064e2f7819312c1117e1bd89e708be21cc2f7898912c1117e43384f486f705143ff8425084625844788a032166179c89941d588be2822082c45f1412066c1af8a05070e0e241c586cf0e8e041425d91b9098210bc21689f909b623c4501923f096210840f281e70e66279c8fd914708ee139c43989f5106a46044ed4105940a1d1c367845f028a136c082947b0dea22cc44f86a2820b28140a282f9020a279c0ea81fb03f207dc50089c711e21f6c165823b93ea276c4448a0283ab041447789e709b628143a381d512c2132411d85e50bd217ac6a98a030992233c50287470d9e05f41bd88b90dea431c94a864f0a260b0c43d88f1142a16fa11dc7470d9e0d7c45d8803238d0756367817d06be05141c283890bde22ec43988750f56219c44981a509f24a5404f8971140216c427f8406820b136c50287470d9e05f41af837b0ffe1094211896111e2280c0fb80cd0bce1d0c0ea88bb27aa1eac3ec87f50ca606948a290dd054a4a24041803b020a099411d928c8e8705143d686d58842280222fd16706be281422f89f909c61b543a1842d09b6276c501874f109717942be90688e87279c210845e89b728141c3838b130d117e502814509b6117c50987510e86252c16488f503fe13f44358803205625a23a1c751084627ac3a1843111e91d0e0a2927f10be21ac86088031cd61324a18896288bf136c500842308be247425f89e713b6472c0fd81451201) (ReplayFast.packedGroup 6 0x8841a9818b050e1474014852b00360314346d3611d59167e49184bd1249144e2608a10847714bc1108973130a02ac10f823b080225ac1f9c231058508ee0558287058614ac10f82211d5a0c1411888d91e21069e0d388ff01560b0c143852b044208ec118899712e626d412e8f1f12ca093c7188f9b01f20c14756423b834e23fc05582870a56087c1108f111ed20a241458e991efe03e41829444834f02ac161852f050e4d2a0bcd02b1cd623da055ca0702f202ac29782c3053a08ec49c8937059e1d34215842d06e225043fc85ef01aa069ca14423b8a3a14945f2821f04750dee161829d0f460b3a0bcc52f05860a7411082cd05aa22cc2ea829b013e05e448989311a4e234a0bcca070a5e270c297837b01560b0c14e82cd05aa08842ea829b013e05e48e394eb10021e541f988e3019a03b44b2859f01124b1482f826a87e7471c3fc87eb10021e543d494eb0a5e0dec1c082c3042a0fcc0be842d2512476426181a101124b1447b8107104e0334076807700e61de2183c8d51d1908ee07f944482f321340bc42338c4e51120bcc0ab0a5e0b0c14e81791272256449b894d0e9a40ac3fc90c110a20b340d391710465069e86082c3034e08d68f78233885625020d3c223043e0b0c1188935129a138414f929b0cf205ee0a5832682f305e4055852f034e275c4898999139a08cc161829d097612f44e4818d116605ea119c52f13ae1d2c36782c3053a087c1108233053616c494a88b7104246a44e4818d09a63dec79d94df049e0b5430f8ff084670b0c04f80b711f6239a0d3ca0702f2069c061891a834f05e448d822105361d341b887fb1126069c25d8223043e40e40e082330592537c11a83270d1a1ffa11ac18d0586087c11a823107da3dda11ac98d097a262a119c221053614bc161829d0baa0b520d3c74d02f202ac1618221034e1bdc2d8829b013e472c49280b71a4e23da0d3c6cf239626aa0bdc84105a905e6055852f05860854503884d126608ec0e7817d02f605e44cc88cd1356471c26187fd10021fe43fd87df0f52430444981a70e3e1b2c36482a5054608c411a823304d626043e687cb0656004c289896d0456195c0918306834f1d34111822112c61bd42d8864d0536027c0d3811f0f7108ee29780ab140e213449986f9100222dc8e389cd047642f44309252847708844cc89cd0d9e1d2c93c895d04751be6433852f0156281c42686f924a6273237cc7a91266088c11091c70ff6224c4c189ab098649e4645809f023e0a6c2d886f90c9a1ee6188896d29e21ee4793498387e6130c4fe4933844624e449b894d0e9a471c367817d098620043fc87fb0f521fac4498c8b25121bd408f82ff0c9a0c44499485185860a74167484d8a5e10b4161829d22391e8e161829d0442127e14d80bb05a90fce8e387fb11261d340be8221252a257490c40ab8a5e0b0c111822106b60d541a989730d8e05dc0c583f313ae265c50c893103f208c405587a31306127a3d1c2c3109a21443ea880322e240ac8c789f11442109c51340ab85860fcc4b9899704620cfc05587a293070b0c14e84bf1442252e217842d05a91e8e10f82211ed23c447bf90f10a82419443c906c81570cfc1f98973132e08841ea82c304622564297821f05323da47888e9921e243e44ac803d05860a7410f82210baa0b5407492d7015602147b543f38a5e0b0c3d1823107e51e8e111822106a6062c1aa86c712e60d6c4c2893513161e8c48543f3843e3c441118f6f12e614bc1f982f905fa0bec7c08ed3067a1aec3fa47a383f21304a75895d23a90fce111822106a6062c48d821f1e2208847b4833f0f463dfc4a58f7b07e6100c7bb8f7321e2434c977496383f247524a5c35b12951e8e1ad87a3129713044fb47a38a5e0cfc1ad822304420d5436383530316087c7b48f6f1e22252c2d8829b013e05dc3d189c90e9a48623d1c21f0a5e0cfc1ad822304420d54363835303163da47b78f11129616c414d87a3013e05dc0d280bb06f51e8e110821f1ed20cfc16187a3218221248b888c521dd252e49c8949120613040fc94eb093a474c01e82fd0a8a523c809452f92c60b144a5852e92eb0cd449982db1edd252e4a5851d0a56258c16582c50bba0b0c10f8221046225aa4b8cf6905163c424a5c94b0a3a14ac4b182cb058a17741978997126a16dc4a849018a3a087c29282211ed23c7c12789011f35254610f82211d5a3dfc79f80f9049a394a4a5c51d0a56258c16582c50bba0b0c110895112e208c44c88ead01f2252a4b9c223043e08841aa83530e664ee24b8c21f044225ae7b48f1105163dfa4b4c207241d25762d8938891b7236c161897912ba2e924b2c21f044225924aac2c3043e25b44c0822504623c42297c2c30a5e147410f895906760cd44aa866f12660cbc32a893504623e024b2cf69049a3c7a4b1c01b004601fc28e85250676164447c4961858614bc28e852b0a4a235c9ef80cd03fe03cc3c9886524fe120419d93cc92bf0b0c110825d1c6125763e9896a92af0b0c118832f1319252e28e852511f22406198858c91c30cec2c642c391c2257c07f82c3120124be2bf8610920b176c04f8fc091c324144af88e1125e10d249dc14d1f3d24be10f862711da5112495c33913a9249e19d94e0923b1d347354919819e468a45cc9d30eb2289c4d789510a3a)) (q (ReplayFast.packedGroup 6 0xb1416388e3135e538c118906704a63c42068c2c304620b0c81584331002073c06680d301a21ea40d04179844608840559141121e0d6c11a828700460b0c10f87190bce17bc14f89af133a0b1c2e982c913320a6c0bc809f10021ea4462873d1eee0f844d34009846a0a1c01180ab0dd60b0c1118215043e09941f98f6f1e220b8c16d81d90bce17b413185d31efe15042e1909111020024a2a4263843e25e419c94e114463df42c189e483b3088c10f83f31ede0b6c011834306820b0c132823506b610ac270836304c6117c15281d90ea20dec163892b12dd07663eb87d503b20c54393445f846a02ac2ed821f0586008c06a8f11046a0a1c05586eb04420a6c7bf85410b8621e444088130f7a45349778f7707e23dca131c223043e0fcc7b782e300460d0c1a082c304c609941ad84e1046a0d8c3ac902b086620043fc80cd01a61ea4437868308be3dfc10f8f110a8208d41ad842b050e008c05586eb042a42440d088ca88bf176c0554433a056430c152442b840207fc0fd8913058a234a1bdc7590ea21d544e9833b14450d6e11a817f131a008c1618223044202ac8a089ab04c60d6c1bd826511a20a1c3758215043e0a641188f6f1e223dfc17182e105b615044bb842b1c4e03e447b8335139a42442f68ede885715041618231042a094c01b822d0f6a1edc3b8886d10f6034c02c85ed0d0616f485887d90abd0dee161821f04623a621adc905015505fe0bf8235065e27344928223043e054c50584e503f208840559141135605f416185db0536027c05d88f7019a0d6c400836e86b702ac16183630446087c3d481d9034a05041ad417f865e08d41118221015645041bd81770856176c14d809f017640ac400879502fe243c4698185242e248c8cc891682ff05dc1118221015645040be817f11c6269c90b9199133910ae4cc817d1225068610f8f1104463dbc14380ab0dd6085411085db05363dfc04f80bb0b3615040d088c90b86041c020887b0ef10dee197823501560b0c14e822106f60b543ae85d30536027c215843303f6069485e87fb2056270a219c223043e054c489891f225611f4199892c885702ac25d870f0db624521bdc2350156176c11a82c90a3a087c2928221053603e4a2283330b190d6e19384bb240d08d611a8944860b07ec86b42a38d8e1c3a11ac023044608840559141058600a410f801b04ba243c4d5823505120a2c15180c511c63ab474c80cd053e188c4d78755220d0a8e05582a30ba22542151c223044202ac8a0851d0a4a03f415189990597238446c42a385860a741b682ce846b0b0c12e8029003608d407e80c4846b088405582c3053a3ab42e882cf034f088c11080ab228226bc10f8f11058608c44c08331105e26ca011c023034e0b0c11a82c70596253446b80cd12ca0c143eb82a30e322582182c2c70596235c4b282c3019a240c0fd8908846b008c0d38305046a087c11089571ed10c1611082c3043e3da44808231126908d60118223044202ac8a082c3058a0c144d788e30bce1d5486e90c1110a183c11a43058586088c10f822106760cd419794e111b60c1411882db1ecd0c161108995132215fc7cd423580460b14110829b0156087c29283ff0e2223b411a90531e1908d61108e30804708d401182cd860a02aa011c2c90442008c00d896500fe38c211ac1a705860a7449c894d059a0b3c3ac83710ff2430411a43058bb60dea0d3c1a7050e0b0c14e8305059e088478f821f1ed225941278e311f3603e430f8eac860b069c16582211e3e087c7b4851d0a4a08ee12788e11f35069e14380290036031414380ab05860a741108ead0ba20b42055c2c3053a14bc0558287059a08ec05582c306b610cc0d3825d1341069e28e852b01560a1c2ee83050476069c29782211f3a16dc4d7892913a6476492f91c686b70c141ad823b034e02ac29782c30b3e1a3412e842b08bd1a3648784c31355167e48984c3139910ae0d38305047610ac055445f860a08ec0d380ab050e14bc28e852b044217747ce85b71172286a215c2c30e9a0dc43fc90c10fd647bc211899d24f6245a182c0ab050e0b0c29582210856097478f845f0b3e02e474e8305119d167e16180ab050e14bc289c29d0599117e11082c3015610ac12e835b034e0a1c297829d1d5a3e7404f80b90dde0b4c211862707f6295c7cd8f911f260ee44dd91b311d50d6e05582870a5e0b0c14e822106b6117ca2f80b90599117e055852f0476117c4cc835b034e0a1c28e852b0a264d847f9451389b2134c4d589a70402474a22fc35b01560b0c110825d1f32117c1fe8f9c88bf0b0c05582870a5e0a741668221015602e4a2f435b8476069c05582870a5e0b0c014822100360d6c489890f04ba117ca2f80c501f225944af445f8d9e1d3494a845f23a90d6e11d81a7015614bc1618513133209740be835a8a2702ac16181a7238e1fe43f5927b085708ec4d0435ba4f61fcc3f887eb0f521f54456946f0fb6239c4e9842b23de26fa11dc1a70156088c110835b06a625cc0c5823b0a26262c48581f9098253ac75091d28a271b24111822106a6062c1ad81a70d1a10bc2cf84c30a251a36111822106a6062c055868d013e1b24161823b034e1d340bb83550d8e087c90c86cb046225c2365d1d5040210bc492468d81560884143851d0a561a32364c0ab0446) (ReplayFast.packedGroup 6 0x4bc6cc824f1206241c4718d1f0c820be441f88fb08ae04bc2e88d9325b623fc0b98d3d09da13bc9408d371a62352c69583b711a614fc0218942907f20fc48149079946241c6cc890304a204ba483c90311c61aec2a58907208a347a483c903049a152c35d88e3208a44f46a849039b4234941808cf102ce240a482c0612625240e692830119e224146518d2511c635bc17c873703d609344818d54920b238c6b78d25060233c408882f90ba2364c0ce902d199d240e18e9109253e492222bc437222e4c8422b4901804e0a0a471c2d91a2a238a473c3bd11cd238e16c88e291ff17441fb8d9291c723fc4718d2491ff20fc47dccf1025e34940b3824d194520fe17c86bb0a96487c290883e91f30a349af48f797062e1425e8b8885ff0bfc8a848ed902620dc4ee48999132130c25e8aa491d70a2c96648e788b6234c96892aa91c3238465a83bb1b61238e9b68da091c30efc1db8ca691bf4d241f348db854e0a4c16848d99a3613b42778db11b4a0f249408ca691a7116c85048b995e22bcc25e8af488af13ac2768457263e22e468048d189da13bca6e465d8a8a0bf432e46318c5e18c469b93391a3d23265188a2d097a28ba095c12b20fd174646985d1025e36641278d24918b04bc4688d988ba3234c46488c50ba2505a462c8c51191235e31384e909de4daa46acacb08fa2b4a468c22f1a82094464848c9919223449a348d3919212ec39b872f11a21c349a348d1919213a427588d126362b3a468c4e909d64e0a467c4e909da3c84240847f88fe316a466c47d18e9232e59684bd164923260f584bb03c606fc0de88c9264213ac6c483fb07de10046bf8d871b3a125c9ab8c6925be1bc46b78da1061a40ec1998670919312ec0f181eb037e1cdc3979332918b12ec99b48b99bbe0c0469b445788ae344467282fd19dd115e22b8d7905f6353a459c899176519a6193832b05e9182e2bf860a8c4307cc6cb824f1a41173e31094b28b9317242e7837a8c07025c0b686028cc319a4330837a91634e7c86446f992424a4a0a7c6f9029e11c2456d0a32379226655384c1175d2206054925882f307dc0bc4875a17a51ba428c3b71d7521361f981749083152c33a482f8a921772035c06b1dc51ffe2608a5c8ff71d2432a887486af065c37384b508a60d5a3f8c0a923611f6e02f81ba8137026c2d682808faf062c3e547d588460b5a3e5c20303791ee6a0e924c8f470ae4900477d9f1e3c9c1458fb68e4f3d0417f8f2689ab038c01740b5831a1354a8b40af840607940dc80af016a0fca37cc46f21921a3c17946f7a2020af496a46cb8a4a159c2b2806f005d1b2636d870a8d1b2d045bd8b7d16d244845c046838ace163a2b4c569279d007600e95048c1f0074a8345f9803a531a2f6c01d2979174e00e94c28b87007490845bd803a51a22ddc01d28d9167e00e91e28b0f00742c3458d803a3c922afc01d1ed914ce00e941a8a5f00742fc452b803a4a2a289c01d239d143e00e90fc80bf007402f44b7803a42b222fc01d2275113600e88b0888f007486841c3803a070a219c01d217510ae00e906a87e700748234389803a4122017c01d005d0dee00e853286331ff43fc87e50fd60c621b1c6f10b810d6e287907a868718c41c443418a7e0e4a18acf0d1c4a3842189c58327210b3e0f48a0e82ff07ec0bf42cd897e2262165c67d12a50b260f99306853f14842234265840242ba131c1fd1e5108ee36d84b6846b150c98242238a8e514210ac295261106460c8844c83b31d64a3141a7822248ba0d0c01d053a0b0c8a4417f8e9648a20bcc4c12359050627292408157061ca0040298ea64dca00dc53f0b75002611082c302f2002412e817f0c4e188c7cd8ead013e03f4216842307f6295c7c88f93077223ac4f091c513b100260bf8179001202ac16183630446087c26e88b30ba207640d0920709c606140d388d7019a07fc00d809f005225042f792170efa1e340a090c10fd60c9c46090ab062624d2014c42302fd006e055800902fe1d742e890b7005214ac00d842307cd006e0bf80ab0ba2006a0d3c43102ff08540bc82c3043e08840bf81a704ba08c47b441a782fe241c16281790586088c10f823112e905fe1978907058a05e4161851d043e1494110893504ba3da411d8f1e82f3088c11080ab228205fc0bc8937066a0cbc4aa417f82f2069c28982c282f305fc11082230156450411a809f0586069c47180cd135e4a5c0bc4235844608840559141034e238c161829b0b62174c4d785e7206205e60bc8998834f069c00480b9044608840559141059217447568936834f002405580b9044608848a0851d0a4a085416281a7059624da10ac2c3053a0b34167401b801202ac26e851d0036417420341d981561d7400488b30ba242dc4a441a1801222cc216894c82ff22cc00441798586088c11080ab2282238c4d7832f13021f4c19d89b281a70cec5d240098012034c0bc82c300120a7449382d4801310bc004417991da23e2069c42d001103463af91e480471f4c5d24009846a088c11080ab228205fc1ad80091302242c01189850eb20b343ae85d30536027ca1a84bb097e1c3c36d898a804702ac485842b05860b1416388df13221d548ef84fb24fa12ec4c586db281d002611a835b0856008c111822101564504161821f0012243c0bc80d11332))) (q (q (ReplayFast.packedGroup 6 0xf1ca1349fd8a4244324fcc3fd19b127de2e8824893eb3ac475a83c11bf1053e851814e93e31b841bd49eda3e61a4c1bd49eb9b9e3b741e189619dc225847968f5a93cf149c141485190a23ac41de8eb490a30f0c42849e593ca3d0c1de8f4693cb0f0c1db8f4e93c720fc88649e198da31d42618ad293bb15a41d849db93b63bec70683bb1e01276e4ed83c70772382a4edce0907823bda4ecc6950d220dea4ebc2830a4e0bda4eac74f0ea230f24e9c6ad0d6e13a24e6cf571e8a0ee47a649c99c363d5c1e38f44938f191481e49c38d621b0427449a19d56268475249bf8126039a4ddc9bb1fae0ef47e749bb876e0f0c7ef49b79af6327c1e38d96936b40648008e5d07723992012ce33136a009471a49b587720eec71b49b3985e4fc455d49b181522ab24d2c145134a3f3a4d7cebd27c63aca4d6c573086526ae04786a304f926a604680c491bb15bc46e49a78eb61c2a0dac1b5035e07d230ec5490d7e187489b49a59fbe0f1c72349a3840620ea4d0c3c71bed267e1f9891a933b1c0447f446988d20eba4cdcf3d078e38524ccc16d02b6242a0b7c16d02b607d20aec15d02de07d2125c5d10495265e2e181f4932b154c78449938eb610cc384499197322a9c5d885e52309263e13a85ae8f3f17b4258478980761e7c3c4931c931b0e24238498b807a4c024c4d49f0905261e4238482930b1a2c9e8490992122e924a6c67d1299260e1a5829a93030c047f749798c8a0bca257c4af07cd25de30c93dc87cf16a41f34975895a0b3a4a8c951146525ce1a8828292e33d841ba4129810a067c01d80ad261e04a24b7c351050925b61b3846109d12596084819f007623b43cc812c888318bc220472f810a1cba4b1c5d307ca02724b0cee106020bec7e5495f87ca12ca4aecb2f16322c4c23e8b1492b3130c25e8abe92af08c40a0495588f62e024a9ce4d07763f724a8caf315ce0b2c575494d846241ca4a4c369029607d247ed3192819036e10580db03e91c9e47e87271d8d25162a4946492871d7c2668504894b11ac25184a509d201ac20a49418ebe135c282493983420ada04dc2a7013524de034806503e924d608e864b25e924ce35e85150ce524c646b892d835607d2318c36b06d218c40f9492b812e07d2494c6cf2485249e1039156924b0c04a27444d8a921134529412f8cda04bc31d863d118d04be540866c80d704bc0354569825e15a2301c12f0c051f6e09787da8b9f04bc2e7464f825e193a491c12f2901248609793c28b4704bc2d14705825e1c1248fc12f29f1246e09795128dff04bc37f4917825e4bfa48ac12f27c9072609781c8922704bca3b490f825e35ca2cfc12f0b3d242e09793ea920704bca3c48ff825e51ca47dc12f27b52386097917891b304bc99848d7825e433a468c12f1aed233e097904c918f04bc87548c5825e4272322c12f0c89225e0979264907f04bc935405f825e017a3a2c12f21111cde09788c68ba304bc88a44ef825e4332223c12f088d13b609790a882ab04bc0aa44eb825e41ba215c12f08550436097810c89d304bc3a241f5825e07d2262c12f00d60ec217fc12f043e1bec38085cb222a0dea0f8c765091652ba0f1c5652591067642b84c4825f07c439b812f03c60e3427784ed033a4a046e18d1b11ae3662097c737033a07c409781671a0904be0f180430e6e06740b9883f112e37ac0828811101a1e84441812f05fe375a097c1e3008604bc2e88d9309d213ac83e938b288d225e41f81e3025e445c8978dd6907f078c2a38d3c85ff078c88b93391bd60bfc6ba473783c61cdc1db89028f0b189ca2147378e6e06749a88d99192a093c698473783c606742e88d9309de4d8c39b8cd507fa372487a819d09de4d8c09788110f7a423c69843b584620ed20f1c8ff1a561cdc66981e31b7604bc2e88d9309d213bc2a28785086a0fac1fe86051b5236e4847828f213242323c2c0ff03391cbe847803d0f09196e29085190b1d18c65e3823116b5100e23d8c5e83d7157443641e391fe078c39b8cd283c723fc0ce81e302ce33d20f1c8ff0ba2364c08f809f09d2078c0f584eb0806225c6dc440391fe445c6d68109025e41dc69541f182e606760f8913f0cb607c43188d2b107e1cdc664819d023e100c35e872e8c63196c64881f1025e231434d86c30d7a36646a783c70c62512a462d13f03e1225e38393768cb707c4651913f0d86238222bcae922562bca201c5d10806364a0f8c1f10cb632d469e8037025e17446c984570a8e0ffc1fe839519b647246f444578ba2115c6c9465b996a17446c9865b1b320f1c22bc3f71b6107c647d8457198207c435d88c483e307c40f194411215115e0f881e308ae05d232dc8ff11a1115e64885450c9a04bc9908cb10c5e233c32d88970f7a243c653845711b1243e648812f0ba2364c2028403190e423c65e48d99922329c02288d8919f1a6c4674457871a0edc22b490b825e2e9409784e909da24265d0847d1739241e153829a91f723ec481c12f09d213b47908339171923ee2e88d93077e0fdc22b48e184a6366217fc54305fd1cde2e883ff1b251cbe0f181eb037217446c987370e5e13a42758d0e91a3234447048e38a4219ca470c8e108ae370a46cc12f194e43ec660483f89d213b4361849288af115c6cc88d119560f146d2445787862362097c903107e) (ReplayFast.packedGroup 6 0x26c60c690e48d1b4e34346496d837a0ffc0dc46899362299a343c6890d0d22e65928e5282a31d8c004896d121d038e0a880e288af22e422b401b803622ba071c0e328092bd69598af519953d0e51b938d147d33162cd8cc49e5b420c1ca4f299f220a347ec4f258e6615ca00dd08300353c6e15e939e8eef15043bb822c9e1b240c227495392a63f4a738c0211ce12cee2c08b3a9e170fdc8c54f098aa6325a77cc11505e53b8e76c8e81051a3bca770c14d13da184c39d94db28c1235e02888d69caf0f2472b4edf86760b5a511c23d274d1a1e399868714451d16110804d011e4acc1f98744940b15945024ec18c021c4c072917c9d7703348b14e2da4ba38b2752c6011d493ace218933d08460ec2758cf391fda0a2c7cb4e1b9c360f047a64ea581ca0ada750ca7d01522b0274ec2a71d0a0ca49d34e85854e4682741c4e90ad21a62738c01f033224da732c391090d01f601c807c9cbb045417b4e37833201aa71ac34b033138ce16b93a701ee0ada4c3c80d0d3a261a3ffc5b70e921ffa715c08f1c4f0aac9f34a8989822a22712c63d0dfa2102708d19d08df41e4821846f08e215bc9d14e0b86ca0dac9d34e0981521cf26fdc11906b137d608a82f49be70bcc851943c9987330c6174de99bd23be26f5c2fb1f5d37a67a282fb1f791ba635b88ff0dd1377e7c18f45049e401a56ccebd15b2409a6ebd4331fed37266168531186a474c5f94d518a4e35425fccbfb0afe2fe26e1d00717c63d5a6ddcc21186630c45f985e50c1536966d283b29b7330bc8e58bf2998744ac5f94a0d9fda28347534b6196c2468a4d6ccc3135936c65e68b63076a31226d6cb0723962c9a3e6cf3b1ef6093c7f846e98dd2274a3c4cfd11dca3f547c88ea51142067c3c487cc9b5335dc1164da5a1ca15a262ccc61097a316269ec1e51a79345628a915a93cb0bd49ec890e822b045468a49cd93ca27326d0c7650ebe19c2669ccd312c12c5e58c857f162d17762a785a30df61772254c4a9080d25d65c8938d16f50f9e37e86db07ce101a41fc975107d36769fe864116b7046408a8b5b05e12e4e5d285830afe2e4a6ccd3d911fd365e5d0912b16fd364e6a78f3c840b08148ab4d8d97422e8c9c28b7e9b131bf46b749138b56169c4e946138c26244a6bbc0451aed361e2c18581183928061b48a009aff0d2c97182f69af3147c28b858e99df16ac677828296d300fc5b44d77807a01047414d7583162fd26b9c063082935be39987290d89358696a94d1268535567e9944f1e7133263ad8cc89aa729ac8958a829aa314642ee4adf8b02160c56f4d4f9f6a0bec7784d4b8e9a24626a0ce8500763a5269ec1dd0371284e2788a1292db1d8c4b642ff8bae0bfa334c14b0cd134de36b950e8b3f080c2cf48eb8a8223aa329c7530ca502be00480ae91f300fc47c4ceb83f6438a4afc64119d506560ca895e81b70dac06d4bc78ec23dc236fc649178d064636f81908ba308bc2e84d318ade13a21a2c039068924fe2cd893e8a2303fc4b343838a220e0a695c3811e35349e08d93c691b3080c99d45a18b4223622afc0090abd349607381f49a3f1e543e24a238012288a301c0930c05346e004851325f5192e325818f21a9345608c81f488ff11fc6364d11801214aa687c14d248a1cfc4894d059dda3ce417d8fb09a031d34a664cf5a9162582678d51117e533be1a6831085d74b54175912887130e242394ccf999e43da511c45f144533965a7823117752fd604b82848bdf2fd45a78bbb17e21d2c2f7814088071204201443b88762e3241fc83f123d27b64f684e899b74e5c105893701b642e266ac75d0e1d334e6f183b71db9333e39989ec999316ec50586fb09d1330631f8310997b3ce45f18fd2967b130c59e4cb591fe487a658c6dd14a504f69c68b36826b04d409e802e92cf259c7154cab9c2a513c722413b9c0e3b4c1268ec6826704ec099802e994f39441de8e46993f07cc64f824d1a41328e29f93870b7d325634b8492992308bc12285d183e61742645cb11165612045934c759e1631d2643cb03271a2c52276c51f0a4e1a642764c75a73e4a141d64c5f8ec61864357896c916322c40a945d38ba612ca5f2cf3b1c9e094c7f84bc7869e046417b4bc58a9e2e025cdc0d5173523ce4798310970730d461784c31575161629c922b0b092e0647f866c9227244ca44837a96d3010c73e47178d2615ca2e4c3890e2e522434785c896b70d9c0fa4b41891e4fb2597cf3d05163e6a4acce1d0a6314c44ac93f1158d2c9670a828b1c610c1e1838e98868301641a04b138a2a1484336438b86fe0e2a57ac5ab09d12bc681590c50d692ace3b186c50e7e2aca56cc28f1ead2b2ea2f8ec088d301ac23481f495671d8c36294b115652afe7ec8e53078e3fda256c14b06d21a5c937891309d2046c2564ab38e6623ea552c1530b12432254bce71204e094c7ac44ad83ca11dc256845495030d441674a5d80de170a529c75d0e15294647f8645062128f65d2950b171928c61e283bf1b1928b64b08edd078a06a2513c051265117162e28174944716bc1bd4a21812e0a0a50dc5430a8e50dc7b24a1991fe19ca509ca97098612f456c4a1186ce13a44f8c4ed13e1283e2388698941716ec3624a09a02a409a503c4c31565281603583b2940724dc1214a0193b213a24fac9f51bf6)) (q (ReplayFast.packedGroup 6 0x3c7416c861d1b1a2b4c11f85b111fa176c65e8fb709e61e247a28c5920561ff43f2923b179612f45e844f386660c7446a8f22813b182c30e8d8d15a608fc004829505320a1c2d885d90336070481a897f040604c409b81bf031a176c32b8705199e13cc819809d0666183c25e8c650c1a302a04ec33d0ede02744668c59097a4d32382cba7097a2e7a32bcc0d18d62e846378be918c64c8c36787f90ff61fac636924d13c11836815889128a6183438f85e10bc615d468093f70cae19443ee8e151e623c9c454837d043a45522ecc60b0c3a3634569823f052a16c447e8ccf0e4e055c2ed8c9f197a13cc2ec83330fda4c643828c5908f637223f6c60f09862ac45688aab155240aca2986cf05b61c8c3f6460f982631cc5f68bd12056514c16d87230e3e1fb22ecc5cd0bb2002419e876f11aa27641939079219215c43074cbd981a31ac6378acf264613043fc8c630fd64c645f486cf25121fec16d8c6d13c30ccc5e648fd97422a8c26185db174d184e15b82d48c1718746c68ad3047e002414a8299050e16c417c832b067239a4309830911fa07842ed89e10bb217343058fa511aa32f2309c2991cd20ce419582f90c3a3634569823f052a0a1c2d8831102ae176c3b789e10bb217343058cbd0c26235646684c311a9184e64f80091f2a11d430991132889182e6068c6b159e182c93885e50bce318c6248b6307c23dda7bdcf93231d363e25e8c2c8e0b0d541a981e52a01183e123860e8c8f467472c409d86d241e434b90c902a601b4123802f0b861c1404e461d95a608fc32389031112393c79d8ff51b1e0c04777824d17ca04440b18f7b26260c7497a861d1c46432c924864928453ee61018b449f6f4ecc83c833c8c8f363411f828705f2191a7d2c14d08e61cac7ca490396fe472c5d046479fd2393c79d8fd5078a513a309c22f208607cc23a872b0c250d5698c940d06aa0d4c323818e8c1f240c3074d8d8bb63e946c68ad302d60c4411f876f1c0a0cac0b88da1288a3ec696c8e229b4305ac195800906d6511415782ad14a2245c6d0860e9f4b0ce46c6cad3047e0a646c685db02d6070423c8fa516fe2e845d393bb15453e960b587271b063e7670294448ff730343fd8c6e9b1b11e4569823f0d821b0c0b8833302d63e746c64f9f8dba248a7cec727288a4b7471182af055a04544bc4f9796fe4e345d04ad3866a2b4a7cac7330e7627b22b7d39f048a280c2b5856f03ca079c41f84769f0706fc0c485129ec740f4179814702e93c7678e940c968b0704881936e95a70ae4162832f06762d1419d8593053208fc1b28377058a0de415c832f06762b4c7b19445273e09142b792451ee93df61d584349eeb100c7904f63999e388c4b34ad382d607043938e2315a644d409d8c61060209347c04f1da6324352711c2451406368636f85d08f134c64927447f9c463d8c1288f1c847f1e2411f816d02e611fc38387010a0911fe3c4823f02da05cc6d083390656059c589905308fd36866d083fd0a091e260b98167047e3dd41958339288611fe14a8299050e03fc19a82f905aa11fc14e8421148e27345f183fd07da1e227bac23f1efa3e0c15d8f750b623e3c5c98b7f149e2e8c4788f93912218327bac16702e608fc7be8f830e4e3dd415d82951f1e164c19e8d8320f23a949408a4713763de27c7c3fd23153e0e07f82d49efb05cc4fc823e9eeb503480190d49dc34f645284dc39fbe093c7ba4d4f9a9e35cc17d824f1edd35ce769824f1d8d1f7601e82fd1f1e3ebc3ee92b4999f3fbc7d882fd1e7108fe07f823f065e05cc0b682d506660da400482950bb617642e6876f13b210d41f6860101ca3a943898949233a20fc83c423f81fe08fa5adc7330e761cfc4f6465596b60bca23fc36b0012410ca358ea500324a049a286930a2a147c87b8cc111fa0c4458987010db63b8211fc23f05aa0a5421a83ed1eed08fe11f817302ce0ae494e833b1ea20cd41bc836500120a1c2ed85d90b9a1e6c32a872721463de420192f31ae6333a201c40308fd19565c98a3d1b8508fe0048295053219541b4832b065e059c19980ff086a0b542ed85d907fa17343008ea50ede07044ec84e9047e17b4a3f86710a62137c7fa4655852a03fc21a83ed1eee0b5419a86549eef3a9482187128cab03fc0b3829907fa07040b9815b0bb60d941bc82b91ea20cec3cd929d0caa018c20a946b003225e4796c727171923f647e92bc8cab002414385db0bb20ff42e686710c2619545a2cba5168a2e8c5b687d3149d195679688cd1e321f3432a89e095a72b4c5688aa9153a1f4c5154f738ad20dea630cf3b1d8e067c74648cd98c223346374f2d9dda3ce47f789251fa53306a068cc108a916fe79685be9ee32b3c0548a829edb4ebc7cd4973812e25ca480c5ab069a24040e44f6b986a2aec53c8c2f24b6308271bd1ed00dd025604a85129b4b369400f80211c6d3da653b84c3145122060ff88809d431a248e58ea09ecf166c2cc8f949ecb4e9c30d82b694bb29740df4f6180424ab27aec4330e153d6e03581f5012600ba7acc56524593d369cc85c09257024c4954eb580324dea6ffc0bf01660fca0acc1591bf3242c91844c58222243a225c44b098a0ec400f8198935f26bc75a8dff078637e275ac3c507923ad27a2cab118161304609401b8de2006a52ed03514b9) (q (ReplayFast.packedGroup 6 0x2e1e70b83c91e8d2d7e64c8cbf06863232599d19d056e3a949f64341934a0d02095cef11fae3fe47da8fe7021604aa1a0cff71fae39441a08fde91bf04544c193408133046c04c44ab8e661ca42ee4099813212ac46f49bb86d2252408a8dfa906320c44dd45378a6e2eaa56bcb331c3120c65af8831077e30724ddc9bb170e2b5c7ab4b8798760bf471f83c11f85255e5c391cb1761255638888991fd224241998955168e2ecc5d48bb1175e2dc42f387490d9a255a4aad1cb12a9386e2a686831ea24f747194dfb812e38d26c3c4ef0b25038e23780e28dc712d488082830dc612c2418c8311cf530767a7901b05fa3f125afc3bd079230ec599ce3d05fa399a56bc2fd1f911a7e1008b3308f61a7a4aac95516f51a7e34f8b5f03252a6656b938d17f126464c88b84952751145f28e8515324e345fc94591d562b4c5494a9995ae51647558ad315312fe66c38bf895af30f456b8c1c987b160c2bf8c3c97a32f447b14ca787f231e67568e85288930ee70d83c9077a38625d5c69d0cb12cce5d5847b17611c2e39c870a953707d408a8d7e94273be49df8dfa91ef2a6c59948b3994e0f241df8fde913322cc298889911ee284c23d9384986f3f8c7fb8f3d0e5e3aaa56bc581187d2af656b848108fa2af256bcc37261a12fc56b4c37987611ec63c4abd957a12fc61b4ab98c0e4eaa508ca11098924e649c93a694df29bc53884bd14ed281e5038ab89ebb0a2c7c84f258e163c947ae4faf9afe0a6a7b3c3e306f5328e7b38ca2829f43240a74f958a720e3a680cccf207a260217fc36905fd25e668089789ee7168c7b94b0195f62cac5968aef03022c027c9c08b01cd3af6583938d164d314627084e509ce3142734ce69170937f675e8dfd1a63094c74a49bf848a15ac8728d308bdb13a42b985ec85630ac44df4f8b8baa37227c1ce071d4f3bc41298ec692cb3fa47f28ea71fc225947764f5f8c56113a6bfc0971afd1cbe147872e9b1f1d548b945fd80ca363a1d4c5fd07513d2e3138e04840b02dc1024e778b4e39da257c099095d24c60268930825f152c0974f458bc2178c43647058e0a2e82599cb391666130454c4f23a3261b6c91c93809e3b130c59347ff8ffe2e7a6fdc2f31bf60bc22a2c111271e151417745eb8c0203942f54eef85e60bc408c91049cef0ad49df4e73a6de4e3c0a5891a983b31fc9c68c1c96b71cac5ad4e6983fe292272fc26d26dd38ee0ff93c09c53068416a4e23822a0bba701c7e5247537261fc809c9b87370c7994bad80320144a0f4b5f8bce2d7a44cc8991759256e088895a9b773bbc79d83011fe9260677689811e7136860d4948512c1132603084c88593410c38982c89b1f0ac41214d8d91b240d403749bba02e39ca4bdc9bb12f63f4a214c5010edd088e21482231e9614dc7a34d259dca0c047ed4d0186ce0bba65ecc310afe30ca63ac15318e931b62c489a4985b0d342624bed9cbe0bf471d48ad915a0bc25e8c2ef0c920d62033c09300ce039a569c19f1de123660048f8311b1280611e833c93df1d9450549b7837e440c5fa49778072010c70040bd9b1e30d2058c0b1017a080c289884c91fb1c04479cd990ce5233649b83231a491e7e0f381df03711c5e9c68bf28c170c7c19085eb869e0b3c0fa44d589aa3cf22e6c60b1fcd135679c869d1e8110ae1278e0285934e7c121856b00ca107a14cce771ebe09347c540ab815623ca06fc0df09a900ae396802a847f04540e442118e5617aa0bdc1dd119904060bd833c813b02742a7823f052a0a642e687170bb6542496783fd07da002498a879f05ce1af435686b70d7604048c582e70d6e1aec004843504223a94a6242118c7a08bc12382c90e2615ac19882d48203002415d810104221094215836903d2235412281bf12b11f763ee8ba08e2f0ce42e6c09d0b9a1c5a306c4031cb117363068593047e4fd404e860d0b9a164c11f848d0bb62c4c21083ad1349173604e860d0a9e08fc14a83350656176c2e683ed11fa0b547bb843491fb00243b7866d0c762c4c2c982bb084a26dc215460d813a183438bc5db0ce1183604e830f047e164c2a780090532176c95f8b1307fa0fb43cf81c10c190ea61d4871691ab35ec6c583c5078632da466cb5b08e522a60d98174832306441774891820a150c8a941b3836606b40fa47fb82a63c7483c47ed9c52093c72d409d87fa02721dacb51177e0ed45ff4247a086091c50047dd8e0a240a3c4c4330e19195e7988faf05fa3f6a2a2c64924c50d3e0fa834f1be910a611185450a76403a04ec09d081a10a22ecc2991cd110a604e82950bb210a42a48cd90b261d94282821103be0b544bb858f0ace0ada307c2531e6110a604e85d919b208fc2d8918b27ea183c2148dba8c1f108452345d99c0a176411f860f06ca0ddc1bc82b9065e388ca22460f8bb2027411f860f2316360ca22461d89160eba307c5d9013a140411f842f1b420b522ecc23f05321764162833502d61c9c5518a4f226a01ec5c645d988f208fc14c82870b62176c2ec816b1be21c9c5bf8ba315462e9c89a8c6103f2094ca1287230e3e4e6c6808ba506861b0c7da460d97ca30d455d84c11859182e7f18fb51fae27bc79e45d982d60c42279cf7705a9027611f82990c16027427981c1207240d47dc891b24920ccc18e94f7288913ce14a860b013a) (ReplayFast.packedGroup 6 0x14e217805301b64fd415f833b065e0cd406d820b08621dbc865864a8edf47840ba87811e42051c4c0895f1a09014e21780528c8f491c69392f280a703f418a80db00a61dbc19c90cb27ea191a426c5690765191e21880db066603f49d3829d05862c4463c944504920abc28a851f1992206a201c3c50786387a029c0db27ea036c10591e102ea052c2018339274e0a741618053109a43cc32386b7288a2c4466d88d118f21bec98a46479ade36e425d92391365100e45884030c8e1442458c4311e42321c2888a991bfa1a147ab82891f5120f66458c86862b03fc218831528860cd419c842f0edf109406d93f50edd1cbe397901c8edf10c436a460d8806259a18ac0fd0c1a0c5415d84250862164c35f86af02ae02741058a93053603dc11181f48c1b10bc212820b062a03dc0ab81f5058a432c15d80db0c960ccc306464b84865112306d0cb067a192c1d7860d1e421c5a18ac42f06290ed64da8b8c862b036c1058175234e0b140a5833d00a6478418a8221109a09cc71183b50d761c9c34fcb8d0a672dfc5d08b9d0a4b11ec9c643b58416036c0ba814b057643cc5019444862b036c1058175234e0b140a5833d0292014c8f082bb08621494004884d0a660f5418a85750cb61aec7b18425076a36c44b1938d239626cca43869e862b1094218809d1e92036c105817523c2014c004853307aa21340a582bb21e6280c8d381491be203a44b3896307d60c544728e211c3a48144d98db10dd611ec62c464ba0f2192c458468da9ee487a299c1570a650e4e667883d14622b5a167c0570725088e04b82cf0b5625ba06dc22306760ccc2488479091e036c15d80fd084a03dc60b83390d7a1b0c0af816b04160a6c346862103e91a360f48b8f0e4e1a345d042b3875e0eb400a8c668447036c60b842f01b605cc10582c50862164c0af847901ee088c0fa81f3153232da111c1e901b60b1405d82bb084a088c218829b13ea0acc338876f061636646b0866d080e145c26f819717e90ace4fa80db01760a6c07b8493058a082c15d8425044610c423c82b305f20c2c6b08ade85670a6c19e869711be35840a98407056630f246fc1e911bd27d624980db058a02ec111815f08f20fdc1f489f505f22b7e218859301d22a6461b4ac395be2b142bf8ac28447088c07b891782e6327c48b4cb7996e09346a1422381b6305c111412b8862164c23c8a990255305e2188dc888972fd414d422383ce082c0f48c17022a036c05d82bb04460cac7d7422383ce05cc10580db01760aec162894b0926305c4c1816b1be210940f481150862164c074833d0c960bd46c189e524de1484293842908962fd437584d126160fa411188e51c42481418a4c99974a2e8c5ce8b9725722e3260bc0db0862372406d80bb05760b144a5849302d6305c188833d02a64e7c85c926f0a3e148414d818f17e9305e0b980db05760b144a58479182e326421885930681326606d82bb058a326260bc01502e6036c15d82c51296124c212843102be0fdc82e8515182e32f49fd8245095a1c442144cbd81b60aec64cc94b092605ac5d58467062204025c0c51717012caea2b8cbc81b703fc06d4313964e2c4454a8b2b06262bea38bc717185d275e58889d7164d036e07e80da991b33e44d585270ca92b9657282ce987b1c0c37e82ce97c326740804ae586a22bd250dca1b202126d676e81a9136a378a36acbf3185e30cc61886d518412afe10f806d005d2a4e60b93dc93cf145c33649d795ca2bec3f48b2a93770cec58b49a196b22f8461890971869238e28a88e291fb2afc4d0828d1eda3ca2299c0530a65036e21780da8dbf26cc661412b88f20d04231812a85ff025c08a834b13ad036e06d86df06563a1417f46ff822a0d2c0e446df8dbe0ff436f80db066a4e9c7a5832b05f2009675684bb053a0fdc75f80252086511236fc0db066a3d2c195833902d611e42188a92862719f418946918ce210c42a7842511f9036e06d8379057e0cec1978e0b04160bfc2b7849285ff3d2ca2240db82be4e9c06d8f4b02d60bfc34883330dbe0abca2246df8d7a1ac470589c30dbe129c39384df15de1bfc63c4691867a0bfc0af93a701b6082c07b8e0b08621a44342899d02a6124a4cec0970696279c6fa469188f20ff47568ebc85ff057c9d380db041603dc2188c3d0d7a19c419e82ff0d0a26ec080869119d2481a17fcc3d0d7a0cf433893a702be3d2c07b8e0b02d610c46468d83055e3264756899d05fd326658b8d9315dd323615b8d390e5a1cd482285d70e1d27d61fc842513e930f6646833302be4e9c06d8f4b1c1605ac23c9445055e270c36f8c3c9377025c4dd864b0dc532360b58f4b08f251146c18c3d8e4e3e5a61dc6411ddd27d62a9867120ba19cc90380150a4218fca0849b580b20e4a1a0c43101d22a641a04525829253f41d985250a6500964fa93b1004a22ac4da4b8f8696388a4eace0310c501f64ea8657171e01f417e8e54971f195c03e8e388f032e945c98b6b171e2d0c484878093ab3cc403e8e14929b37ac798478193aa25323bec2db0ef901f601c878100f92fb66bd8d8b25ca0f145af4ad7a8fa20f45f68ad705fa0edc8054c1d9cb220c44844b3b987a30fa58bcb170b062cea5d9d3b1004a0a244fa4baf877a3eea5d5c06d0ae210941d84ba9886210942038d791df9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cfe5c18db88d97009431186cb05ad1cbe6dc86d5817a30ba365c62307fa100428c85171a12336421a83ed0e261b2c8ce81c112d2446c23746cb840e336493386919d4a10d2189c1e703160c4a321caef13d62c42305c60b0ca918c628c851526e112d685184b5249d18360ab8d3c8173225c05c45dd804a0b5a2d0c47d24ed14ce15f84e88a5738b4506451da77a2b8a135c59b04d514462d0882e895f00fc9bc91e888ff35dc5b4445ba09603ba22bc4e90642248a225c22107e60a0c14081a1123510ee53f80a9158904be35c812e885312ec8f643b589ba070203fc019004201fa073c05d01cd0d661e283588727188c7c58a4c86b30edc7314325864a09121a0d101080d0c562c08c84859f4e7c63a42c5906e10fa15fc5ab05010aee2618b0c84171c8c9d042058eb64f5c7cf89a683e7388c32a818b0dc232341ac41ef9a4a3cc209ec6f1186903de18e865481b30c7c4ce81f481af04f458540b99bea0c9a05bcaeb16362be40c08afe815f1c2489889ac80a711ac2b686430d31009607f8053004a0dac1b280af0862082c01281ef017202dc0b5831503e607a41b4836b06ca014c0df84bb26aa235467291cb09b218c205cc0b702ce00940f9822f06ca014c05b81390e7e0d9c1b4924902021a6c05c816b086203a495d8e0b013a0a1c50d82ce8173014c05b81390e62009205bc02503d20dac1b2805325f602be05b93a6804b014c05c80ff0862009406c820b01ee014c05781f502ea22a40c48187031a04dc95d80d681b310c4702802481af1b2c2c78549175102be0298157015d009607f8024812f28049d3402581fa014c1058025027204dc098809726a6289c9aa8425081a0fdc28a85170a3214742958e73058a055c06b891b03ea0acc0c4818d1e0a1c441da868b05063ab46458fe9199e1c1206bc053026e04c4295820b02ae246c0fa818914ba0ed41a08283057e3ab458888b31d79025e01282bb01ae03dc1628053026e04c409c820b02ae081448d81f5268206240c68abf254203641c9833b2766025c59993a68727014c48d820b03ea03640c681890ce20e4c15f83790d221c3c36c91ec87274e9c7db810116664e0490340d78576009416280d700a604c409b8139041610c40ab8205123607d446c8d8d01b20e4c19d86b70d5a4e9c15789d30bba109425784068727238c1a082bf14010d069d382ff865e091206cc431013a0a6c1da85170a4e244c33940d780a6079c06b80d91a350aee0298025026e04c415d80f70416055c0fa8189157e511215dc2c5004a03dc02981370262082c0ab820511b2363415d82ff065e288a17fc053027204dc0988157040a082c0fa818d1b1a246c92482ff1276269421d42ff841610c419e82bf19b20de42b78c1d0f023c8466742bb82ae014c48d84310576027414d92d5080d0b160b58024840b34440d9402580a6082c1c9802500a6082c23c8491040a070497d879f06760ccc19c86bd031a062c71184dd07fa1c9c63c8456840b009424880530416081416281c10f3e0ccc19c86bd0976388c095c72712050096029820b0726014c105843106820be41959157066a070497d84ff0896109426e83fd0852116c9d3812b004a0aac5c08a208257116c19a8053038212ec3cf92fb04160cac17c82ff0256124a22dc05325f6082c8ab84310576116c6cc89e70769116e02982bb0656082c2188ee10155112e02983f703810bfe17f8ead1b590d06029843103824bec27f8189031613741fb83fd06820cbc16282bf04fa275c47e89a08683014c0e084dd07fa0fdc21284ff09264bec105926d0f3e11e4218833d08521a5c22582bb068216245f086d511fa3af2225c053084a062c0c6820b086227940a98bab095a49bc9ec8740876b0aec2254393815e05d2189ca21056d025e04b8913050507862aa8a0a81b74efca81891480a7036c705805281b703fc189828701b6014c0f7820b086203a40f081a72576027418a8a1b0b261a6c167cd7b25ca07cc5af8bed059d0c56a2086bb0d190c4e07f805303e606a6117944480a7036c105843100a606a495283f70a9a196c6bc935320ba1a0c2c994431ea247848d390f3085e0fe41f4801700320ccc35d89e305e612cc18a8e1b0506443c3938312862b036c10591e108620aec39389548627226491341a981fe014c10581a907f6109421783f907d20c5418980f711ae0cac63c431380a606a41fd8425085e0fe41f4831501b6082c1c9833906560c4a1c9cb1126a614549aa805111ae20ac5778ffd10610c5606d820b02ea052c18a82f9067231e421880e919162c5c54b8dfd0e5e3d5a18ac0db041605d40a58ca701b6082c0ba91e105662c445779445117a22cc68241a980a6036c0d4832b062a43cc9a982bb0a2a0914a22431583520cac10580f7107607d40a482bb048610bc19c80db0c1a3c8428841a980a6036c10581a903ce235c87941a984160aec07b81f512920524325407d8352373c12982511e1e11fa029c0ff085e036c02984311ea201f42c983332886082c32d8f630d7615d418a90cb084a442c49d839312a6264423d8b9c862b4784516853280fb0c5402980e90416036c21894430cb6164c35d83331ec60ed48659475162210948858b8d044a01f478a8e14876b47848d390f3140a278c5c68b1118560ed44b08edd1bc6089422d85431ea5) (ReplayFast.packedGroup 6 0x15761448ef11d8e107477383b909160854779853f008a0e544039065289e0be429085150ab203dc703816506fa3b642cd90870dd62b843288ef50cde15741f783331dd24a7414e88a08abb3b6407b8e0702ca018410a8ef31d020a6c8b2829d1511122e1448ef1083a3b9c2ac83b901ee381c0b291a5053a0a9c76c82151de6166c02282891de203dc703816500c214fc1be8395289e201c8328ae104ce4be416f8eda883b03dc7038165004a08547798571273e282ca358589296e0a74774804708123b6457694fe851303dc7038165042a277c030902f0c4e0a6c59941659da63b1c0b2824f1de1059676981651dce0a2476380f71c0e1074403877326ba10242ae805b074a1164012862729ea01fc32d843509223bb488688d31dd5107602282151de6106e29f839482cb0a247638045042a3bcc29f8d731de20e5440887bd100e204c1448ec701ee381c01282151de6532c2b2936300fe51ac0a68409008e3a0414783db211e3ba417c841b083a05b4245905502c9122e1b2834f11ca231c6c342899ae63bc41448ee701ee381c012946b008e3a049b18409042a3bcc9ba8ee907b6204c40390f4851303dc70383b7170103de07b8ec6821f122c21a40f79d4e0d940388025042a3bcc1448f4b1dda0f14313872b05a20b5c76c837706f20a2c09d8567021e0abc8298165289e191417c80f68e57189c1448071004a0b44153813a8a930d9465a42899e9601c477683c50276159c82a8567050e0594a27831d26260be412280210c620af415789790d7e44da10acb691c0e3b1c2008e81007a1524778853b16be093c7698061210a005c02582151dca2e3c76c8395051220443c5872b01d2188c4dd82d6971f3b9477883c3170305cc7764b699d8e15241298ef096bf15247788ec716be094c7034b5f9f56188c04e45498c3e0fe404e861f0a922cce07f8edf0b2515262a4861f0d0604ea169c42508460b4a596ceaf1e820a3c7fd4a9786ca2a5a310c583273514ce1b28e770a650d961b2862086d70e04042935a86cb0dac1b2802525452c8e23192e895132a241214887910e3f6258ecff1033e3aaa58dc40708464d0a586c1fd28112bfe0fc8d4c95f703fca35897a95f30cd42ee41eb86fe07aa576c5b11dc524be1918a02910f3d74798474999fa16dc3a4888685bb1d3c497421b85ba086a4fac04b13e9271e8988ca892630dec21985a30e1d20fe18e895e83d307a441f47318e6224c20d3c1a7138d23f62d388fc82b31cc40ac4ad78a7e4232323c48d0c8d1ce62ed8ad6869f1ce41a749018e5224023a2c0250e8905563988154957f1d7c55f48e58e762392087c065021d11fe1c6847e856301941584119823235fa496c04d018a06c4398892c919b08040128e3a86d3080c6c6424786d2233210fc21f048d16fe29f85be95bf08847ad4a198aa6286241fc1db107d0f9e37d83e68b9300242e44ad789a23c8a1a7c649069d2b163988df892031cd44804a6589ae299255fc6db28152a5e49582809527014482748319e5620c2544c331274d11ce23984710ada0ec253dca951e3a2cb2499c5211265297619b82d4949b0a4c8a74a3b94761d443a98bf6947730fc3ac8bfa9463463473544af80760e5440887a1095e288e00781269417103c9a24a01808e51aa4fac061210927a6160832f253922b61f587128323428c45691bd03211dd602c87752561279e290800913b24a1446282f493cb070454a49d7a33a3a9473a8b32936b130c54440b7816e2c624d6c1b70e2125664d2895887134ecc1c448d585b638e2398c0fd17be189c4d68e0b050e0fec690873105f235ec0b3816b11aa513a4d6d2ed1a41268601282d493233d9416b487f807e21fa096c043025a439c1cb496f999628840dc40b1801202c24b4c0252989258e75282931a790d9e0c5836711c2011c8ab495585260aa49d3491b89ba06f23ebca83239629aa230c7d708c2055c1b38137040604c40c583331236068450187f48d5f4234042920288c3055c48d81370262068419d8367004a002435782d508c2231a486c0931cee0afc2774545831615141a947d78fae0ffc78b48fd85561582478c24f11e123d66ce8d048c17191430548f19efe0a3c74c472b807a0a2496b444f804a1154227911b00fe47822e8c69b29e90c96399872b0ba20c92472c72b064225e2221c751090201ec2214833962228ec57d8b27164620cc58e447d94fe29ec23e8a7c91bf238c1d848d98656446246bc0ff28d50596393944e82b305940ac47c98f9245920acc02502b1234619782d48c9f0cf493790d502a5070e274864f2442070a45ec2a705a90e269108673038618fc1c448b39c1e23c2458c0c3076a4d549f0470b8e2206cc81b870a8c270a4c30948a98e56243244ccaed174a28cc574858711e91c262a6868281f7011c07d88e08dc710849a146cba542446c36b87088c873e241cb4587946601ec57545518b0e35ba0cac76f07da009431185510f0227e421a871301ca175c1fe836b07261b2c2a785490a32145c28a819528061b8c0c786428dc703941b5832f1eee2884321c37703e9065638980e50c8606543718ea508de2cca321c0e50c860cbc3ffc20d0ca9190e44c86430e4e2e9c5d18a4f0ffe2a8a44cd0cb02ce0cbc1249444905f3e0478882fd1edd1e0601289e88edf188c3a0c02505a1)) (q (ReplayFast.packedGroup 6 0x2a746ea409988c6103c1d78c510132140c03542359b3e529c3bd880d0469128601f8d9f0a8629142508ddd25d6529a250ca4516b20eec65d8d9f0a862d746f684ff09c6138454e8c63094237525aeca451b3e138c2708235101a215c5ae84c696b3291401f8d9f0a86138c27094b5295237546ee8b591bda08d4403880d0ee6215c50c84c719762d760cf81691a192d6627184e109fe128461c4b5184a634ea1efcd6907be369a59ac2531a512cce6da83c119492bb627284e10d3a0f0c24188091f292b8696083a095bf009453e498789ca13844c34ad789c61384a4a4a9da932208c9824a9ba12a4b2a4c3c3c3130e0412522c401148a367a528c7bd10b529161f683f9199a35f411a8807102652646c2441b807e106a50cc4e709ca01641dd83a094230b2c5844a0b891a43dc922820f0eca12948c54911912e248a3a7d18929ad156e020855a837300240d0826f03710b9e15389b682cb0b9c0b241af808e06bc38443599dee0ef477d4149829239620dcc3f303e905260a483c306b105260a483bf077a396a0a4ce571ffd02c6a6b814921e6080c05881b88d1f11c423a868f089d1a365ac8025148a1a3419d8b5103fa0dbc40087950a522d7421194c48d1b0094522868d16ba033c5ac8b670e9e2d8c0128a45088707fc221462183fa18823a7cb670d1a10b45b2874f16ba2d640128a4516ca289420681f715391a365ac8b67004a29142108b6303fe108c1058b648a932e8c7308c708a0b1a343ae85488567189ca0b417b89ae1d7c8e18a0b02f60fec21792e7002e1ae48ee85db0ebe48b42c98645057a47fa0bdc3fb142210bc2ed84d70ebe1c3c36c80d123b6282c33191dd12220024206829b207e108482e8017003206648ff900d054e15cc1598a1902f6141250cc50308d128460168a0b12221d7c5088a138e6e19ca2b9d2070ae624c2508c4d7085e176ca1c4a0b89ae0fe43884a0583860b5a488c5d709ae154c388442f838610bc4884a03884e2caa0aec08b011a05724fbc69909d1266673f8e7d049e3a1a1b2c365133124be1b2892e92630d94498416f86ca05ba4f8c3651cb924ae1b2892a81f70d9407d40b986ca02e2288c3650a2104be1b2812e840b0d94102445786ca115a426c3651099182e1b2860a83e70d940f940db86ca036a37fc3650dfd26761b2899c93db0d9471149e386ca3dca4eec3651425274e1b28a1093870d945e245eb86ca17aa2f6c3650bd926fe1b289be8adf0d942b741b386ca06ca4ddc3651f4908fe1b2823e93470d94786499786ca36920dac3650369254e1b28ade92030d94480493786ca2862499c3651d05248e1b28df492430d94502411586ca0452255c3650955244e1b28912923f0d944f1491586ca27b2487c365199124361b28a5088d30d94234415d86ca0572485c36513b923fe1b289f691fb0d944e948fb86ca270a479c365140523861b289a2894b0d9425248d386ca24da035c36500d515a61b285688fb70d943ed45cf86ca173a468c3651245233e1b289208b470d942d148c786ca247a41dc365122907261b281c890570d94487476d86ca242a39bc36511fd1cae1b288fa8e130d9447046e986ca20ea322c365119d15f61b288c68ac30d94322405f86ca017a299c3650e6d13be1b284ee888f0d94223410d86ca0432274c36509d107d61b281f489d70aa49f4421f9ace087a262c3e10e251066031885c861b0c3441543419ab249c459a8c6883f7130c0fd9253217e460a13fcb8d17462a8c5278b970e9e326a125cccb0681084e1b2892b0509070e19a836509ae070c13f80d121be084c4a0840d049639c4499832f0491092e109894102e610b47ce41c386ca084c4a0876d04fe092c210842f001210b42eb85db072612ac47981c3055e05cc7ce427f89ae1c44109842f072610b44a0824b084212341b2876d02d600ac5e3832f12461c9c64c424b842612444a0422186ca0bc49fe86dd004213a4287824a834f0cec2ee41518e6627c206cc0d9098a054406c82ab044105460b1836501b21314088830911ca054447e86bf04fe10640d38157153513161b286bf061230b427741a7863e0c749d6941881b30d94184811111ca058c0d3831f01b2131413f84eb29ee3e8c9b7834d069613a40fa84190ac113ae1b28619185a231a262c309022223940b181a701b20094312837929ee397c16a41a78612069c1bc833c81b30d9418f80d91256453c15485330c4a3e8a0a8c3650c320542110c365061208849d3890d06620ddc0128e2318be0b4213fc36504da0aac26241a7a07a069c30c94f681bb0d94141827f14420374275420b9c8615f4105466f85b249d2301c6630cd60dea2b3c3650406265a2aec04b11ad12be1f0841e8917067c257441d86ca13aa0b2c3650dd219c209dc95302760efc1db8e4482773f3c1e28e4681ef059477880f71dca04ec9528e06851301b4817413b80e2059477880f71dca04ec10ac6270e1105962ba8f831d8e03dc7728025049e132476940f781ee381c0b28061042a3bcc7638289051e0a2c74080f51db10a261b282891de23b1c20e8ee7077203dc7038165008a018410a8ef30a7e0094245851f072a513c40388111016204c3c5887b0aba0a9c30180f5050a4a74740831d29a253c42b38ee92686108c46845678b322b5c969898b010a18241ee817923d1) (ReplayFast.packedGroup 6 0x34ca0ebc1cb0996072c27384e316bd072e39284e70396075c38d84e1189210942118b5d185d08ee2a787010b9615a41bd41d183463334686819f1bd9068e505872911be133c1c68895080e1d2402d863f222212ec4c480090e6a108c11d84e103462b7456d8ccd099e00fc392872103a2361244ac05b0e5208ec18795088e6b044c39a4749931252e211dc05b0e5218fc8888a0b1312237c267838d09ce138436d823b09a20794203854f0e02176c2e5873900122d6c1bd891513c61914a44852f02d22c7c5d98c268e6b0634470813701bd1ca646f898914162914267838d00b61d2498584b1080e1ca439a93b313851d26505898909c2134c0d18ace83a31d2444a41a39416134425d8989023e016c32687250e42139c0e881cb03ae1c6c27081a30f5222dc37a8c57084a108c6208a9122da3202522c4e509c2316a505c989297d262e831810a9313016c27384e309ca083c21089892542313c9d9848d029a4bcc87b869312824d14a2086709313016c210820f131218fc888848d029a262c4a18b130ce251049a284cb248d262646f8421099612c44c48733091a43da4c5c68b1415237e5b1842100b60c3c46f498989ce139462248df96c60fac02d84e709ca261c46f92471889261e20690ca91bf462c46f484180122452359c6b310823894322801c918734fc4c48d32899f35f41f484cf1b360fe46be44cf9afa20e4666805b26aa0fdc6c284cf19c6262469f44cf89ce0f6c4098879105a1e2c39281cb03ae1c6c2a0828f131645b48464209899e063410481ba912b526483a92c290fb094c6974859a6aa016a1cbd2cb072e32e242ac6eb0ce111162b2905500b5042e31c810b08891eae1e185390729190e27184e1008614fc7c645d38a720f0c0f1c8450729016e0f1805b148a174c66f8d9f07ee0fa466e948d19ad174e1fd81e2872f139c27293fe846b52746d341e3846a0e5c0f1803910aa29141f785d31bda0d6c6e845d39b3e29143218d9a872f08d402d8a45072e367a0f1c23500b629146cf81e3072f33446db8db3291a0fbc6d341e390fa08d452281e31bda34fc022835b10b1078e43e8a451b3e225402186431976011c0f18de716b20e5a0f1ca451b3e010c32188c31bde277c6b2804703c6371c1de87730f55078e004823509c613849ba81e300c6532c2e9848d18c5230e6cf80430c8629144c381731bcd225644a88c31a76338c0b48c8e918729146cf80450c86343465d81691bcd225652288951a1a059c65d48959b3e150ca51864315da214c42b804510262034a4e838f076e35146478d3326ea34ba43ec23500b621540228cc690b30fbc6e846438a86190a42acd9f0a86016c5228cdf19ba190e32194a287bf024404783de8f7b00e40218c888a6f139c27284e1076e121442188470ee62034570439791ae371a1add359293908d61ff8ccd00b7367c11a853d00b600fca508397153a203442b94a306b6372c1f58dd886b7016c01f8d9f046a14f41cb88070ee62a7427284e106b614dc1f58cfb10721ef46e684ff18b6118c0b48dbd143232b23dec53d153a1ef241cc4e709c230bc2108c208f7b0f141db8cad1b7a012602488d68a6f00fc29e8397101a215ca518d9086b7367c11a805b007e14f41cb88110f7a384c406885729460d6c1f58d3e86b714f454e8d8480b708d46cf8ad711860fa41fb805b023e215202dcd9f046a2b5c46183f707d23744a518859112a215c43e86f1107233ec95d805b1ba634cc6e6828f06b614da42acd331ba233eca518a511c2520e64618ad7046a367c5318dcb294e20e442a94a307ee3742531c3e911872b5c6d38235148a367c27388c31b661bc4a51885710fa298c6b48b630dc62afc1f08c4c96c752fc1f094b89187230c56bcd9f046a2b5c6be4b5f8842311a5aecc6b22da2a0a56bc3f709ce0f6c414885729461deca538dd91a7e139c1ed882d0f7a1e2c01e828f1c26423c9618d0705f2066c54948c387d6369a1dec4e709ca4ea202dc2351b3e1bc425d853d013e139c02d8ad7077a338c1f488c2877b139c1f493530a324abc69783bd1b792b5e5228da30132101a02dc6f1097614f46be83e909ce016c67188c399f60ef6147905a80b7139c27292bb26a6145c28c911b23260ef46998d4507b6416c2ac8825050e0a3440a8d19074e230c02d8d12877b139c147905b1ba605a41298cac846b29141de8de7046a36dc56b8dc707d237545af8085148a367c27384e313120f64686882900a21dec82e94a70a3252b256bca4515ae37bc1de8de7046a36dc1fb8ded16ba0fa46ea4b5d948a139c27184e5010a26241ec8d0d104a205495881691975262604284e709c6262256bca45046a36dc27384e3257634341fb8ded07d237540428989a9222b5a1deca45046a36dc6cf8b5d1b8e0ef46f783e90a9a2d8c6ea43bd89ca13841de869d13124b2a5b2c4e709ca13841df805929360e825aeca45046a36dc1f48dd516ba157465d4b63810a291411a8db709ce138c5b14b5d810a291411a8db709ce138c5ae83c91bde15345b1c3d91052215c9a98d0d15ae2d7e1fb8dec96bb139427084851086204ca4c4235948a367c2a1803f046a379c4c38a9d1bde37545ac84a18942371a5accd9f09ca13841db8845020912862739375081e32ec1e28c20846b367c2a18a450942371c11a8ddd0132))) (q (q (ReplayFast.packedGroup 6 0x4a848d3405b8c461d8c218800908be016a048c6650862002432f845f11fa1af46c486230ec60af41998091008e51ac94e8572812336248c582bd01224e7ca224091992e1b6c0a480c300c326cc5f2405b8012011ca35885d00c215ca017c92f11a6233a006c479001a12440b5872712e90036004831102b202cc09a40058c161c9a001c565130a5372000c001088a000a000c0011b01000e00080031b8a21f40064003801a000c1048b351b69000e0068003000a2d446f2400580b6139c272816b000a342c0178ddb08c62c8c622811b082e245a017cd4529261dec40692e0800b016c0b586bd001a0f1c0178091000a04ca048c00d078e1092017c4e709ca118c611842109250036650800d000600040b98dc0800b525c8da4003800a000c0218091078a00ba048c0990122016c1598cb88133000c002804309ca13842e940918122003620c800c812302440008005078604bc6e2409180060014021802f89ca13841c88484800b00040068005041200340178419194900be104805b005e36d435d805b0c4e0262045c20d23c100be1048b348007003402d8003005e3c24679402f82c6000c07e800d0012022c01781ab00d6144a017c00300120034026808b01fa016c42c80910c7e44440898161005e0eaca5c4091801a013402d8dab046a20a43bd810b061a35c2045c00d00b6022c048808d12921ba481d920d02aa10141ef8dab131635c20aac4e709c6139427084b3189e108463b40fd80020034002c3fb1b45000e001800501fa083c0aa8161801a013402d8009022600bc187898682ab003402d863f2222022c04686e881fb055407e8161001a0fbc2008d851b36328469183c50829055600680090226013406f94b881fb003402d80fd03ca0c3c39840fd80b618fc3749110800b003407e800519120f142738c21000233dc006840f19f61004686894710465272097c2b300b500160008cf714020032001c4e309ca13840018cff025e055468583c302d2121400282c5108505560008cf70aca4dd4a658ce319f64ecc022835b22863432097c00319fe139427087bd191205541e28d0b025e1744241415580061ef467f83c302d104ce02d84e309ca46d44038837087e042c0818ced12be0c740e840998a9615942c54003833a000c23c8099078a04cc0aa8045001a0fbc2008cad06b632ea0aac009001a01340aa8001001a139c27184e507de4b844038813106e10fc007810307b200bc0318dbc82670034026800100b636fc6578ddb00c6532c0aa854b001204cc1c44099833a1394270809882d313942708168833b13942708d3502ce323c01c83c502d31214097c4e309ca210c4238837101a10f428583948007059c1e184e509c2000c6478099908a4a4a001c3c30a721394270803903c500060978209001a00046d78235104a20541de8d5716ca075a000c00d07de068c0978001102e209c00183b71bce52746e640038ee6201c04c8817104e139c27180030a120f5a04ccdd50a7e0e3a000c00d07de04bc27384e309ca28641de8099076e0e841cf800b0002141c1ca880710260f6465689df1ab504be02d83b9025e1bac0d1800d09c613841ff81691bda427c6b283bd033a20620b4c00d07fe0a7c25083bb00b60ee409786eb072e072c26383bd102e209ca4e8cad1ba205a43218cfa898f324c6b181690c86339a250c05b07721ae42a58209046a209440a83bd227a355a1dcc29f02e612841dc83bb197112861048b32884b0e5c6e58425082a34d2212c00d0802377220ad49d10464a4a1d3c6b929e908d6006840107de08d46db429f853e0824006805b08020fbc6db8da7293a209440a83bd2596355c84f8db4853f0a7c40b8773104e201c94981a31a9252749498d33072f0fbc006429f801a139c27283a100aa217427384e5073e155c02d922d072d08261fd800c83af277c65241d184a2339a0e5d09f00b5068e200800c8133003465989df1abd00360eb83eb03ae068c267800d0132340c0e583c3076e0f146858cf726ea32220e5c1d10396139c27184211849074600681a30132340c0eb84cf07da343429f81d10a6e33da0e8c05b034602640e88d0b0a9600340eb840f14ae53742b2829f1ecd074626781a30132003468183c3107102660e5800d19b2068c2678ccd0e4a139c210842d0132082441c8ac917fe0e9c6254099839610b42108099001a33640eb84cf199a1c9427384e30dc630946008c5303a20e9e0cf9185078637820e8c4cf199a43d4406885709c6138426388f91ad5026604c81d107da075a0e8c00d199a133c01f84e309c237b46f38def03a253543d54099801a075c26784e309c20fb46f68de703a2131c42b880d100a0edc250400d83ae333426784e309c2364400683a7033e131c4298857106e2034a4990f507da075c6e380991bb90e9e0eb81a300b633dca7d841519ce32241288f591a15003666684cf03ae068c02d8425001a342c1f68d0d21ea15a4403400d999a133c01f84e709c61394270819f098e214c42d88570ee61e8440693050a0e00341d34415839614040eb805b081e018c20a90930c3a242c39b94bb0db619b22b4c773077a427c6734425899e14e4666803f07722a6c1ca41d7999a075c21294991026201c0d184cf25c2230c671442583ae068c2678ccd09c613846e88cfb033e131c42b880d25c2) (ReplayFast.packedGroup 6 0x3fc6f8448582e637c2223c0ff00fd00ee00484470869007623f84831be24a9419c8009090a12842f8803b02e614b400e89948077128439d876308fe120c6f892a5007612ac0b986c48957154c32081e2807737c423f84830666121488c92a50076010401e8998807737c425085f528b612cc263847f090637c495284c50666121488c803b1d8a3b0c0b988e71a8100ee23f84831be24a942628333090a446401d8e8b1d12239c0b98e94894337c423f84830ec64a942508431006205b4842805d295624ec19c833300fe25e419d817307d20fdc21684ab20b9131e766803b1d251316768803b1d2d12ce748803b1d9512ae28c8553123e35bc84d84b10e5e33d43ee44a188fe120c0189328890b10c42f992a5099252ac29144839aee3a3c01d8ec888bf17dc2fa8f2e88af1b3c925444b82fa492a1c3c11f0976067c4f2418f81fe0e1c0b3804b20ba146499492a702b605b40b9855d210a1c2402e844b05f20c4419589f1031e11c41fb834b07d20fec4b289831d5a4f22225c4c90aba05cc1c3816701ee012c99492a7254a0fdc38884570e4e54344c0814f1eea10b4595844b1e79115e3888ba71e321f34378945c870f15741fb804b20ba1454199911902ce4a9c19c851900fe0bcc39392a5067205cc49d918b173a2e841c38b8c88973fe47f883010de22e9a223c0df00c1111607b8d931a0a0f0c4a64155906a055221fd20d1c9510f61db8d5d22d24a4a212c5a3229e24ac9c082ab150207d220bcdc905ad10565c18be4880b3a947fe4403919a0e1455a43df9f66067c75143d9898a10d2034c06905350f5e0228976877b010c020939287774394322400585f2001218fc311022a0c7c17b423b89561c0439b823a8773232c59343ab8ac615f21b0d1cb16150d7e1b0835d06be2ed21cfc8f3031a26fa1bdc2d704e20b521adc03b033e0d6a103c20724790d3e0e88710847f185c2af4209a40e082410841df8dfa1c0c27441b184da0b5a0a8c75301c3033c8d840af8ebe470a048c03f0f76203c457407d915a10d2030c3e9083d016e22d9276801b0ce4006402f9d62321a006c627001a016c3b1861b0e6e19d403e83fb085a0e7c313800d005e186c47e86bd0292511403093a7054e0ab402d86230a2a4e5c04880fd29ad01861608331048a1454030402f8676277c30d8047001a0e7c218802f00fe24e2017c43105da023c023800900fe0fcc489812e801b0e7c21683ff0c461d8c21880090c360034023908110ba03141f98333067601743888461040624b40fa823f031a0c441d5400d86760ce403e83fb07fe0fbc216839f0c4e4e9c30d802f0a46188c3b1843100121554057800d01c21a1c4c885ed13a6079c0ef896d12b10386004856106f6054413c8456801b188c3b18555274e06c415480e10d0e1b144d2800c8363188c3b184310aaa148c4c8815111f605243a28f2c82a30024399815115e901a60d88730805f1d8c313862307f60e7c2aa83ef00fa0ffc211842d0862186c01782a70d0e1b141608479134a1c5a017d3a715120194192833706620ddc99e80690e2213a47428245005e0d3c4bf89b087571c9c3ee439f86660a4c31380c3085a0fbc1ff83fb00fa188c3b1839f0e22155434386c502e62f944d28b82873f0a4c313828707de0fec03e8623073e1af41d0c97b0c0a51746518ed4873f186c3b187370c4e016c15e82450a2a1eb2032c0651f2507260e4831087230084415407d8ec6108c2168589073e10641d0802107221b0c35e833302d62d0419c833b12f201f47cb43918722108c1cf85890d7610644b343a1883216248858967091e0eba1cfc41908f2108c2c483910d7651121cbc61b09d10e46211862715650e3e2018b868713306c3534037806e50fa1adc8ed0f064b0a186c8c9136a2a3425f8a9085eb28cc5798ae303fe120475d927685db023c92a42c59d820b42161d08311d50a7e01382ed050909f62338932848f0aa413e42418c820904335824705ea061c9b382031235091e123903b0dba482c120866b0a2e19040b1831f0642225c52682a9168a1c0c274832f0c360b52123c18b24160904335851704064bec52689491b3909060e89044846b1bec380820909d2173c2ed87410c020094206933484131c1c10485d90427188c57c42098c76153c33981d18cca074437d80090412171c2dd85ce8413074437d88fd03a2197c33281d7004a176c16841e38012117a0ebc29d0586143a0e8c46103a2030c0e88203004a1ab430681d7298a14cc109829a83af18340e888b104061ab43ad90b70012197c332850f09d2111c37e86d9038240d40df8167039606241208e3683a30cec10186ad0012197c332875b03a2069c9d3845f0a6613a422386fd0382499c87081ca83a31aec02d81a68397055c2cf41a3a3f22bd2000c00110e106760008ab882d300048344161800222ea0aac00110e504d6000886e82671db4123412f840624ac2254113a2de1712085c3851d42472c5fe8a6724a6220443081cf244902666208a7d15822fdc58a874d0fe2073c50a4091886202442118ead013e3daa048ca7b1d7d018602d863d0ce9016e33280090cbe117c35688c50ec6024457a86670c4623f436d84470a661af46c4833b23164e9c02d8c97013215cc0a482ad01fa01846ff94d681fb055c0b18730813315c44eb82b71376)) (q (ReplayFast.packedGroup 6 0x12840774041804a10340208a8f183202560fe836f10021e5429487d518a9010620680411819024e3c887ef22f603ba03ac2e10286407a020c05f040601c4012836705f210340cd8753150627ec4ff8bcd17d2160c3cb80751cd6073c0e980c90ffa0c643e080f705c209640208d1c80df11e402f840d040647847ba406d8b06035a035c17300be0e3419589db208601ac0368ed71c1901b61e3842a80d73b441e183c71d9e05cc7004069912e27b2018c20300621d843d14031806205cc1638f51065e0cd402f833b08ba19c4012805f081a080c0d791570f3e27b43938b93147a3faa018c203066a017c061879f065e455c4f681c100ce11e4163833b081a009415c84dd0ce21c9c5c9803080cf02c402fc13700d6017c163809500ce030c035406780d240d4269806d00d201ac02f829b207e149c1018025001204c4049833b0b56147c09b81a103da506406f8067223600240b5832f06f226344fb406980d6017c15c813900d610740f28069004a002409b841d0b8606240d6806d00be01bc197806b058e0cec206829327e62fd48f3852702d6059c1bc83691efa24ca037c06b00be01b409881370406030c14d82b900de35d4071828480df147c17f405f80d604dc02f806f012b4ca404e406f80be055c035806f026204dc09c80251c5222f4034405f82ae01ac03780c300be04c409b813904060254513905d0a2a145c25b82e700d102560ab806b00de030c02f8139040600242ea8407025e234c04a841c825f17540f3818d163601a2037c06f081a0094097869105a904be037806b0c46212a037c13700de448c3fa406f840604c40358137025e06e402f826f0356063414a80090b86079413881a1080e457c0b3806e834700742c9412f80d60a4c101805f136e01ac097802506f606fc0c68517026e417458d412f852e16944db405f87fa017a071c1b9125e24aa02fc1ad027204c4816806b026e080c004829b0372017c46988f30a26052c495405f80d604e4098902d040606b409b829b03720024071827700be0094951944481c701ac09c8131205a06b414d806d207e1072036c0e3004a002409881370316107406f806d00d60b54311812f01860ac414d412f88c204e401280e300da0cf409881370316055c0b3816b081a080c0978f752546259a097d0c912a61fea071c025001204c409b818b083a037c035840d058e10d2036c06b031604c409b813904060684a11906112921b8432a406b83960de410180e307ea0cec0b3816b046a055c09c8131026e0024035841d01fa159c0d9870b031250e45ea8505126e04bc7568e3700da0524588406b83960cbc09c802506f2080c07183f50676059c0b5823502ae04c409b800903ce068406f88f3046606dc4d68f9328721b2c104806b0a0a11dc0d189668467079c26e81be81c7072c1978167026204dc10180e3034208cc3a040db83ce39dc4bc80da846706840f388f30465038e0e5833b027219c41bc832f02d608d40ab8131081a080c20e80fd112e06cc0c6924901c63a141cf8ead055e0ee49be88c711124094237890881c710740c68157036604e407e81cb067619c40b38235081a038c75683b926fa0a62071c16702ae04dc01280090ace01bc0e5832f0406225c20e818d03120de419d816b02621034097883b1c4e149c2d582c1118e24cc0718434839708d40ab8139026204dc101802500124e9c0d081cb01fa225c0d98523012e143a291c131026e4e9c0d0823502ae148c0e8870a8a47055c1018131026e4e9c0d0889702720ccc924841d031a06cc07e802505ae17dc14e8235081a05942918e851d5a0ee47f98ea911123cec4558f988a4704e40ab8203026204dc9d381a1112e00940d980fd046a143e2878990846b08d40ab8131026e1694097423582ae04c409b80090f020de429182350c461d040d081cb03661c3487085d70865148e3c08523067604e419785451601148e3c0876f067604e40988137058206842c980fd16565162287c131026e04bc88084070a2e4172017c149005d142e10081ff14e9142636e83ff19a9141e0678442870f027c1c344c78dca263a241c1e5125d07ae10c81ea88db079c26341e983ce07a208bc11708d911fe23f8482848f024c1234037808a00da280c5530d5113160f384c488bf10c422f44e78a2a279a272c0091e49138e30982d686d340e41b444e186fe1dd2267c2870a55036e06d81f4899313c455e419d8c120672263c1db0dfd0e3e1c789c8898b076c4ce44b393e20c42236c46d13fa500a255c88124a6073c43a886085570aac14186d909d1128604f81c080eb01d406591a2890b165421882411961104e6fb8e15051e394a0d1c40d1ee900ae16b81a30ec208d4108802b223e136c21282b683470b5c3b092072872070426d81a3056d10464288eb8881f10041ff870e81ff450c14d40618b4e16ac277401d8d7e0ce436186270cb635e407f807f00121a6c030918b0d66059c199801d06760bcc21080ff254a15d49b184f10842519c4b08edd19a61222030c6bb0c4e03fc32d807f254a059c199833b02da0bcc030872712061a7c25d893b128a101a030c435081e1044209893b000a1a7a018c68d149e2e848bb8ba2803b37c407f8031003a11fc2418f0b086900c6242847f090637c495280310942002403f80df0aba0184953852c8943) (ReplayFast.packedGroup 6 0xcbc19a82c70312036c09f817300fe257c6458d04827f0cec197833501b60b043b5820d0ade238c8c3944481b704fc163820d066a1dac1978025067610b40c4872705823ec406d817329ea511209fc0db02be05cc0c2832f06760b04163820d027e3a1454b94832889036e0c2842d066a0b1c160876b065e0cec10681a101b605d48d391e10356120c30b861f000a24244b340db841a0cec1978335058e058c21681a1030a0b043b5802502b6420403f870928d6133c0f380db0c2e17240028908834300940d041ab941a469c8f08909000a186463c4185830a10b419a82c702c60b04197833b041a00940d581111d6a26a483891e117a21c9c0c4890908023ac20d5c025001237fc071870903ce062c0f9883b0e4e06242008a3d1d6106162168335058e058c160832f06760834012815f0eda03140c281e712d90616012876d018a00244cf81f5036a07cc41d818d0e4e062420094e70e0a1f8a0c1c33b29e9058e1638335065e0cec1068025002e00640c1816702b6011c0b9818502c610b40d0c189191626020c4c9511749058e00c832f12be0094106833b066a0b1c00b82c1002a060c0b3815b008e06140b988e302c64fa41d8816f15de34149e486471915058e0128427191634140b1418582e60b043b584cf030a188c9118eac830b188c06dcead165a389c14080db290600145d2869d1bad060e160832f067653d400a864a82c72e942c382f515d5055e41d84ed152d050e1f7841e827f188c756413980be081a092c12511a104de26184aa826307e425f8260825f4ae460440a38612028a092c2ef08be27b2088c36524a903ee5748ba515e647ac57540e380be535a06fc16d210201fc0cc80fa816b16ac4b940b18c4e068a055c0090f11029e1d683af0a425292051c11100be04fa04ec67b0c41024e86a8aa480f315fc47783750e46532203ac05f0f9501be012816302ae2b12036c05f0769010618a8c428053351c188400186560ce419a840d004a0104000806d005201bc51f8a4115e228d2037d38d166e2c3457e4029946e2bdc5088b0a800301041958339066a017c2068203004a000491e84bb005201bc5388a5914ea160c35a88a510ce1d0a037c02900be080c000923d0976455c04f802500820cac19c8335081a01bc02d8bc10cfa01ec2c180ef0f22227c04e405b80f6016a037cc1900f6142c22d84f68053017c1018001247a12ec8ab809f031601041958339066a1034012912b005201bc03d8075018e2e2c3a68c8312aa482a03ac025081a0ce419580410002062c02f8203247a12ec895802900f60d9c48b8e4c80df07f402f8203247a12ec8959157013e062c2068d4d10021e54037807b0c4203b433d80c70dd22f4a037c1fd1a9a1ff444f87e50ea6194c326831105b2407c0e991b080532a3c52f87530b0600a444d88a70fc2200c50f83751522071c9db910e80030104195840d004a01bc000875300ea0dc43fe889f271a297c2c1802880eb000403780410656103403a867d0c4101d60fe8d4d0ff21fac40087950ffa1f049c68bb90b0601ec310879704b203bc38e9194800301bc020832b066a0094000807500f6296203ac025081a017c33e807b14e2298447485830fd201e43a893a126e6290c0e381c5114a226c44e88670fc21fac3e884f500ea0c6c80f84bb045e0934171806b14ee29bc36793c50692027c12f85b9052101ae02f8203004a00ac3ae823f2a2e082426d81c115ca2642000c06f00820cac19a805f081a080c012806b14e22f042c1867d0002095c3e287bf0f861e543f088a301de50b43528389013e0b643269415015500060378335081a0cac0358bc10b062f6c0128a7100be080c117800105c201d4058899101be02d2000c40d00d60cd41958bc11396273c0128a710002024c1238785047208bc0378583014e010405182f900be066c07185970f661e8409280f681c700941418a212102245c4b340b5808202d206fc9f10a4e25ba049c40d00d60cd41958bc104622d4c037858317b60094538804100be080c31582e3012627c405ac7851f9205cc720409381ca024a000c40d00d60cd41958bc104622d4c117802514e201bc2c180a70082028c5ed805f1d4a264400080938126300a053c0a7044e03bc68f825881631f9c3ca80b08147160c11482590f8a1f0c3fb88a3273a150c352409385c61b4404980a3016303bc04f879e81471e343f58346812707340e2901f176e43a2000c40d00d60cd4117832b178208c45a98ea5180601bc33e8583139e2f6c1af80410126060c0c28237182a1b4c2f480b518360002049c40d066a01ac1958bc117b60094117899100de160c020867d14e202c4049809d89ba0e22049c8a5114e227c3fb87950f8e0f44077825901460e2c369809280d701bc020832b066a00943a8809d14c2296447485830cfa1fa49b993a11486229444d88a7038e219c3fb87e10f8e407c18d8743273a0f4403a825905c608bc11c84bb0a8e01141cd8ec114d20e74536814d00d62644058c05f09b501ae1c6804106720be402f8203033624ac14182e929061e64092806b1dfd02763a881ff0efe082c1658bbd08462f0a037c04106720cd4206802500de304204ac2ab056d01be9c68095151d01061958339066a01bc0208481066a0ce4608802506722a1c81588010f2a472c25d805f00e2)))) (q (q (q (ReplayFast.packedGroup 6 0x30343ab8a8303fa098c2c08a2500f61a34624810b045e25c2015c06d06760624015806d004a2a1402d819518e615243388137099630c42c98b2b19b201ec0b98e7a80b731c4036818900b631cc2a48671057201b4106832f0d1a06245d1802b179e06041188beb032e23cc7c0405b832a01b2015c06d00562b4402d8c6500da00ac04e84df067600ac5688c73098206242a486711fe902766188c6518e61b340158ad1098206245d1806d004a2a140fb807b0842312c06780f30f1e224c87f81aa80db0094542802b15a207dc607836f10021e546188529189601b46398421030d01b60128a85181e00ac56881f706de20043ca8c310a52312c04e813118ca1b6c0368c6b23d614946388c5d109e1d6c345868d0c0213a2036c4cd00d904c60128a8500562b440fb8c0f06de2004433813118d6135c0364187804a2a140158ad103ee303c1b7880110ce061a04ec025013a2a120c4c339066a303c0c4832b179d06266388025150a062463582cb18610626618802b15a22bfc4008795004a062454241958056016c568413780562b445948025150a04dc635418780562b449298c6a805700945428195181e07f40158c730e9a10346358187097613ec435880306e506560ca802b18e61d2c0128a8503fe068463883371746061c23084bb0666134c5f584fb179e319442f87eb249906860158c730e9630c40128a85090249fc42f88610fd6224c0158c7300be061c25d84d30342319449386cd17d643fc8558ba30cde1bd20d0c40d18d600ac639874b030e12ec0128a850012027c6ff81b5018e22d20c3c05f0342303c103802b17d60cec6388187066a2e8a0d0c02b081a31ac02f8203034231940c681bc834331cc0128a8503fe4a0c435880321b5016e0e18c6b004a2a1461881a1165202a402d81ab867631c202dc025150a120402d41a185720cec197868d18e21fa45e7402b89ba00aa0c3cc7303020cbc5e7409d80f630c2036c025150a462c0578c3118e211e4246809d18b900ae004820300be11743a0806d017e01d457c81870b862ca491e8beb1746136c01282d700561d84157823d1d0a001404a883f0efa2f3a0cac40d18d506262948421189502c6058812f804a29aa058c627025e03a45f9843500f602c431382d501ca18042c983390d761afc1998b7f0312059c0b6800483132dfc2c986c30d760b5432d8bf3031251d48218683219618c46d04189977e2dfc0858bd905e22352058c62705ae164c06180b10d86019a097c627181e10845f98bff041e06246098941005a12340978c108313103474d8ab0830b1c5438f8610822f0a6c16840dd80be2a4a053c463014d01be02f806e815725ec9a293f4812b009405580950bb6188c50240ab9f16084c05580950c463e3c40d8511004a0fe421082d713f205cc24683ad134a51fc5958ff8815702543118f8f16e5025604a8623004a3e2c16b843507da0cbc16440959f16009431182d706ee0de4168800907fa0fb421a871301ca3a9430085a50156057c0fa892b084a02d404a84670d62354419789328157009431182d707fa0b4421a8ea50b4a180407283ed0e260ddc1bc8393030a00240ca859d04761ce4487809501562f1c49583a901ba045c7ba800516563f345cf41858c3e372401286150b26251428884ef0dba1134162843482eb04fc9d340958bae08ec10f8211178e02520abc0730435051e0ab81470676105a0abc4dd069d051e0e8862329cd042e0d88ea481332e0c04c8ebf0216472c556413f8306036c0b39445065e0cd416080db00be432c12140db841a06140a38575027e058c160833b004a188c06d8eb11d5a055c0ba89e928d610b41fd896b110e0f0c7ca88070ee63dd422c90a11b85055e2ba820d02b6120ca2240db8c460834197833501b606140ab81470aea04fc16382c1067606240f2815b135631e20c2c147027e036c16082c7066a0cbc19d820d02e6057c0c28189a4422a5a0c2c623058222e4128896b11c609120abc02512be367403f91a6828f0cec06d8335058e0b04197820d004a055c4af92b70c82051c03f817523ee488436e89dc82af055c19d94f51b25055e19d8335174a04fc06d864d05820cbc012815714962dac5a1867d019a08c40c286a11136227445390c10fc2224c3e388c105420c5c12a871f04b6097414582d916ee1bcc8a08b94830b0cd40ab833b174a1d1c3a88b9503862e420abc33b066a04fc06d816305820cbc0128a4f174a193403d8157030a095c3e188a30d4219f40c4418582ae2e9432681a1167e0b2c42a8184834301ec0668231031222943ca8677153e10342218b708313009494886a10d4a2dbc33c8479011651ac9224157974a1d1c3a88157030a08c45ba81c316e106165a481c3168d055e38c807b04ae1efc86088c10d1904fe06d864d05820b1c19a832f0676009409f8ba515d628cc571851d15ce161c2c182570cfa1efc3e190c11146230438c86a0827f036c09f8157058e058c3b5833b041a00940c28d050c361cdc3cd93c912860534045844f28d611c20c2c0db027e0cd40e191f682af0b0419a832f041a00944af8d9d084e3cba09fc0db066a0cec338802506760cbc19a82c70312036c106813f12ba055c0f6815f11e9055e19d82c7027e2574012832f066a062406d82c10ed608340ab8c3b0926341209fc0250676) (ReplayFast.packedGroup 6 0x3ada041ce8d00663cec0e08c610b4a16b420380f71e6a02040418f3301170efc55d408388f2147c038808307660ec404582d28107145c5a64081810a0a1c13a80ad02fa04a43c38f3705f21e7486a8127020e3c9a00dc00f00360f1c8da893f101621ec1298f1f054e02041538325001e14d404f83eb0c3618a479a84e9211a16ac1438c7905024e9c19183771255020600791b504a6202c43d853507d61d0479a82872119006e01f838d013e104c00d8b29053652dc4d285bf0b320fac724401b813e104c01f838d07d6108c72485890b3226942df400f8122020c7288f3d042e003c04f80951fee50cc0408ff100363f5c01f837d011e01cc87a8be301d6201c408880b10261e2c43d83eb1fc6021498b83db25864b4c3b885e5025a0482048c0832889023e007809f012a3fdca19801b1fae00fc04780911fc64e54416409181063944007809f012a3fdca19801b1fae14fc0478fe3010a0f6c1a2840918d9023e04083eb1fe1020e04a8ff7001e006c7eb8167029e3fe479e809f28662f8c6c9864121ea202c43d880710260be40408ff10a7e009403f934105e60cfc19783eb21da3f8c7cd81c704220aa44a54081810203dc79e808f288a020c7cd82a7296e0c9408e80911ff1047600d8fd7001e02547fb808f1e7a027ca19944501063e6ca5b89a50836202c43d944f054e00941b182fd0c0a3ed406ac0a305a902467ef801b1fae05ac9b28feb1f6a10f47f392452419020e047808101ee003c04f80951fee50cc00d8fd7288a394479e803f0a7e0df40418d6d01223fe4847816b26ca4fd47da841b068a43b40ab8806811f02040b380f6810312ec04a8ff7001e006c7eb803f0a7e027c58e90f510221e84a198a2310fd006e007809f012a3fdc1fb8ff10036070456980811ff2022638886f115a9020600783f71fe2006c56980f7013e02547fb808105f20c2c79e94331f6a1504083855a8103025400783f71fe20fa47f1801b01ee02047f38501132a1adc3878d370032475a040c09f1bae05f200dc01b26aa3fe200dc00f013e02547fb94331e7a0fa47f1859907ee3fc429e86f1232e41b417c887901ba204c4348fe6801f3aac1f7800f07f63f5a007c0951fee3f8c01280891e7a0ffc00d808101ee003c04780951fee02241ff801b1e7a3f8c007811c81133e6c1ff808901ee3cf47f8838d012a3f8c00d8167288a05ac9b293f50b9a06e437c40899fe23e6c04a8ff71fc6365402188af100e202c409887b229a4b1424d8499165e4194044853f0b324c5c969826b1142179437780d520ae05a44478885106a43043f591c1054a4a1c31a81ea842753ec4d2421182da05bc1a5892284170aa41368922829f025432680f7031e3f5c79e93a51bae0fbc1ff801a825b1e9c82b411da88a02547fb8dd7165e031615383250359023e04a8ff7023e0a4c1fd8fd7008a0fbc7f18be3262e364ca228605054e028c342400f823e0a4c01282ed001e023c5f1400f85260094176819b008e235c007408f85f2364c2628074801f011c97088110f42201c40980450a7e08940b9800f025a3e840838109092a3ed47f3931f0616053a00dcff71fc616647f880251ff21bc41058f3d100e20344058045106e220c43d801b0412197496986051f363ed4143808f1c4e020407b84411fce04740e982d68103017c893400f801e020484580c484174b8479e4209858622ba0fac4dd08b907ce0ff920921d107b674f83c31595074e1bc8335065e25e20e6c483044607d20e5c02500be117416b41159a1e3dd2086c05f2789012e1798df31ec100ee01d92bb007605ac9aa8d6f0672037402f833b022a0ccc1fb918b004a25a416b88bf086a012c1f480e504de12c420e810d0331012e0e5843480770fdc8c5802512d207342ae804b00fe10d4300803a839b009419983f723160734361843507d20b24a2241cd804a25a419983f7231643cc8f0843507d20b2438989212889072e1f484f2822b0b641fb918b004a00240e58333022a025419c833b0caa27b425a90a30a42146423093b3132600ac02d83412396233486b932f13aa2efa08ac333022a257a0e5c02507ee462c21a80e512d107261ff9192838f00941ed894f2119071601f8fac837f0f148ac8809090d06f631793108373125495041b78a9a44f20dac54d0b2106ce14d801f23cd06c62048d60835b023c0d641ab820e06aa0d7c541045906b61498e2b274e0afc1bc84e881470c741bb83791f61013602680a28357020c8dd9164834b2fd415e8a20834301fc3849081033101860308282817702ec1ff918a832b1da48e141898526092a0c3c3bd1d910606903853282fb04241ad40bb817610d209bc1c9067904c619484b281db159421893a7080a264204ed0d5020101b614f866880b701b40a3833906763034541805b17d231bc48e87f90fd601b45d0820300be02741998bcd08ae49340bb8c6309a606ea04ec06d1742016c5f4833b1506303404f89e100be24743fc87eb10021e540fe84572532073c62d80ed091e01c4a6c406d80560cec606805b17d22b3c8c887f90fd60ce45d0806d1ee22c9c4f0817d08ae49346378c630bb6134404e406d974230348c887f90fd620043d4817d150607f40d284bb00da31bc1998bcd0896027438f85b128a502763ad82a3089501b60be845713c1016e617802b0676)) (q (ReplayFast.packedGroup 6 0x1c0d7406b866e003c04a8e530c12181c64e80871c7218e431b806b1c9604d417183550ff24c8c5eb40879c620c2418580f71caa24944468e4507e23922035c337065a003c04a8e530c12181c64e8637026a1fe49918bba80170a7401280951ca6181404580931bee38c464e833500160c7471c806b010e18dc31a8134810f34ac1f78e4880d700943c687f901de4c8c53a400b812a394c2cd8217193a410c723837f00d61ed4832877310da09a413388a10016021c36883a5074619fc0aa840a812f009404a8e531c2a022c0498df71c62166c45c8217273e0b4424f8e4701460de471c80d314ba0ca41218c9100aa1b1c04b87b500d74bbc035409786fe1dcc43683a5074618d40a08b9b1695022e153808f064a0b545d283770ece0cc40454093813e16c47188117053a22aa047c2a7064a0b54194837706f2022e2fe856b039901ae1fd8e4480cb40245048f07225e4082017c3ff005d015e2aa84e4805f188c388805707f600ba02bc0570eba188c218804702da0184a7281a080c3188c36e8cd4805f0184313800d01061d74211802f0c46019428a943919aa10b436e806a810704fc19e406b8862014403583b107220b3a035c149065e124c0af81710c9e12b4099406580c200343ae86232872284a030c057005e1d7421880090c460be4333858d0cd60cd43138423085a33540c09207274e1b6c36e828701be511464b80090b1201940358061122e046c90a406b829204546aa4057805e030c0ba402f8c4610c42fb800d05820af40378057005e02fc03582030e9e1c244ef8181062501ae01780bf0012188c05983f3090a1d7415e806f0bee0fec39b866b19aa060490384db12620624045402f80ae188c15982bd00de17dc1fd842d0582003421184311d6a0444035850919aa060490386db031233048d390f7056e3dd48ce802e80d710c40888eb5267a1d7419e814b00a205242c4890b1d661b6427340578bee10b415e800d084610c4035933d1d6a023c2c488dd0106015a047c2b3011305cca22406b885a0af4160800d08620904044806b067a32540804089801a02fc0048623058202cc1f982bd055a0a9c66a81810112180c045d0e10acd022604b856681071b6c030d00d2429015e3ae84e9192a23fa028c13f17e610b46178333271a472c25d805109e2188c012805700c20caca1c84790eba231427486db099241e4211809280c31d7431184850c3613a436b84790012052c10180e3210201fc33489df1eea1f6c0f4907880af472c25d80510c46481a028c14b010600943ac820109e20dd49c68061100211e443380e300e2015c23e89190846014202bc08302964e3423c80e3186a472c25e84bb00be13c4864805708324f142118c24810713c45c191ca80c3003427891cb0976018405e91ca80c304345c14057829a009420484350eb211e41b6805900ae246403880e3057a006202cc02514f1015e0748409086a01648e584bb0c4611e402b839b240e491202cc479186a053448c91bf00e2038c55d405783fa0dd4400883523821a32028cc29184e1684611404f88f21b7a01ac623239612ec66a40338db626ca00cc431085a0262009c1f50bb9004607c815d24a9000e00183f91e7d000e0088f39031e38540098f3700320efc1e483fb1e66003c7468eb707d20fdc34d80031e6a3cec20483db10520acc44181bd1e8100661fb80131e6e00649aa80f70212063c70a80350aa63cec64b8e8d18c2049c1f4879911da3cd2009c0111e72063c70a801301ee01449aa9123001e0f2400cc3f71e8216c402c8f3a802700640198f41023e0fdc1fd8f3b0382318400940338c7e00cc2a98c971d1a047c0088f39031e385425d819f0382018455d85f9079215940074019810603dc02b804f23ae3ccc00c800f00223ce40c78e15010603dc1fb8f3b077e16c47a084d50e22429c378825118863c9c78883391269020e79983f71e76004479c818f1c2a0efc2d893551e820166388813c80af3a3479983f71e76004479c818f1c2a0efc08f819f03822aea00cc0111e72063c70a8f33077e153415993531e8203dc1fd8e8d003200ce1fb8f3a803316c425d86f1033e1c440e08ac6802716c43268088802300441fd8e8c80230064007818f1c2a0fe41f483f71e7e3cd479d85350b32004c9a993550a323d0438886f1186a0f0479992af1e6e21a431788290022220c2bc865880270fe479f83e91e6a0fdc79d818f1c2a00cc04f80f718c2004c0418f370f3204240934019812a0fa41d38f411e7e14f495d80f70a9a063c70a8033013e3cd40098381010a166479b86c30b2206dc75b85571e223c5410c932a80273cfc79a8e8d010a015c1ed8fa10026102424a800f2246006422a8451004a189c08794f680af015c7468f35010a00cc4128827102a022c0838f2708a611642318f3325623d2c007405780ae016478886ab1e65022e79a83810ef2086410e8f111e4e1aac2298f3308b24ac410a800e8027166404283810a6a00cc1ed8fa108121254053940d1e663c9c02c8559043a041c00984e10f6211647af40838b3202141c08033102621a41ed8fa11e6e102424a80a7281a3ccc7938059043a4fe2030c0f71d1a3cec030809501033ab414d838680c303dc79d8c6103823a3401985a50b5a3cd42038081010609ec13c808b1e662aec1e4800f00c2) (ReplayFast.packedGroup 6 0x47403d80068173080c7db8e110766148405c407580be117402f81c1005e103403a42098c520e5a03ac6270412000419c8075031a08440b986d517c9084603a818d00be447c0e0820301c6011c46b89df1ef21a3c7ba420980be07041048173008e063c57d82108413017c0e0800f000e0824108c00d011d08261e383fb0c1d06c644782dc81532b040548ade8103040446680810361080619d8b0683d72e3401580df172e34b45bf41e9943a42ca0afc15f1631000e0018f3083c3160400741cd93da0ad446841c789a604320c3d2a7080d02060fe8080806f0f5c01b8186811f01440414025804a023a08ac025106500260048114834300940d0405b804a016a085c0250215045e01281168133009404c4147804a051a0e2c0250a1504460128110837b002430141b9801207820dbc025224906c60128402835f00941bd407d804a01f20cfc02507b10676012830c83130094120417d804a13aa0bcc02504fd05c601287d682d300942714163804a22620b0c0090aa1039e01280e682bf009421d415d804a39a20abc025056105560129466829f00245ad4145804a13ca0a0c00913dd04ce0128eb4825b00945624129804a1a22093c0251ed104860128f42823f009499e411d804a354a08dc0252101043e00489d8821300243304101804a0e1207fc025148d03ee00485bc81f300949f440ed801214ba075c009086503a6012843481bf009452740dd804a292206ac02514a903160128a3e817f009451b40bd804a2902059c02514c102b60128a42814f009453340a3804a28e204ec0251455025e0128a5a81270094539408b804a29fa043c025145102060128a2e80ff009453b406b804a2a2a02ac007001e094c0014049967a2cda022c8f11bad00fe77f8359076e0f0c780403d831e25ea005c2b30092002c031885d003a532c235803d00c6217484280950aca500c9b18593084e058c01f890505123c6c3938ead01f500fe2c98625010615f4670816d02a602742f5834d01fe05d201ec02500fe018c42e856506720c4446c832b066a510c67082f70afa0d3407f80ec8017532c9d994f4800f001c722800b07f2394a005c0071c8a0fa4724800b1bee00fc7278087001e14d42d880251c2a104c01e944500d6011407b913501020bec35782a71c72181406a4045800e39141f48e49007e393c0058df7010e01ac17c94450b62104c2cc80dd1c9621a441488130ef621e49b4907b1c724d9472a403f800e0fdc722401b8b32201c405881310f60f749698495267d001e70a800b000e02542094007871a002c6fb8087288a01ac04a82f91ca6006c7278007011638c420394b7054e391c1098087071a002c6fb80951ca6022c718803f001e14e41ca880710161dcc43d83630b7e170472a850d0dd6161434d8d152172091402a831d036221da003c087012a394c0359445001637dc00780250c0a001c71894b7054e391c16a832506ee028c2418e3905fa0bec72a80f702d6393423a843d087d006e0058df7010e0254729806b288a00fc0078539004a006c3028609000e16047188395054e201c408880b05aa204c3c5887b014638e41f582fd05f6392404292c326024b4c0bc8fa08037025400d400b9c2a10047298093052638c41ff8e4f07f639140538e55008a0a1c0058be3012e0822053c0450de2082204bc2f910a9024e0378025014e3ad470a809301ee0c0417d8e55012e38e2053c3ff01260be470a805f01ee136c88f830105f6395471c86410406244204bc087107e5112049c08700d5002e04a8e53001a021c01280091c2a511403588db00160be41158e310126025c07b830105f6395471c86b70d5a190418e8631044219d204bc0951ca6166c04383ef1c920ffc1fd8e4f1c8a4fd437c9087092a125c3788e4b25423952049c08700d6385435e8e55060205ac07b4087804a53d419d8627010e39142a683fb07f20fdc1f48df71ca6104c7278e490bba163c2cc808505360acc35f92a304da395438883bb20f6125482c40878566395470a804529ea189c19d869b0cb6177414383431c722f8c17c830112b603da003c535051a027c2d8825b0c0a16042bb8025000e045c14d829d127a42d2003c607193a024c31b86090c6a05843ec86391c9615d41468e15000e093c17c82fb010e03dc06e8e44812718ac01286050aea027c2d8825b1c725114003811705360c7417c82ad0ffe0b5a045c59b001e391429c803f1a2e16fc43c8213134a204c72493030b11021e29a85810c0e106c0e288c10f9101ae70a9445012a394c003800b00d60a741538e310b3622ac6fb83fb0eee0114722406b812a394c005800f1c2a14ec9cf806b1bee423c3db887b211a39241f489a5195501ae9cf806b012a394c00583fb195501ae72383fb0289002e04a8413018a2c92003c0951ca6003c70a824f0a76511401286050b02181c30485770afe022c45c8e310126025c14e82af00162e9404380a700d634ac0038e4906fa0fa472240a7812a394c30486070a76327409a86c711fa39544d3862d033a25f40034087804a1e343fc80ef264628cc15c8a4880d718d43198e39126a392a005c00f288a385429d824f0c0a160404a8e530c0e18242bb857f012e0a74012808b012637dc71888b900160cb48218e4706fe001c043806b0c6a38e2003c59b042e21b43d987b50f9e))) (q (q (ReplayFast.packedGroup 6 0x10b46dc40ab833a065c31384230ec610b422380ab15661b1419c816711ca240c6698db8815701d40ce81970c4e108c19c842d262a02ac6dc419d832e189c3b1842d001a188c25d8407034606740dc83e30681067630d81970c4612ec31381a3033a06b421688fd034e25ec04c41ad8c4e108c9a28ab306724c520cec6230c4e12ec0d18423033a1624a2241a7801a188c20385a9057a069c1f286e723f9069e00686230139068e03a89c6833b189c0cb8149085a2e0a0cbc627031e015206dc00d0c46036a0aec15d1e7d065674e8eac8197003431181ed1c5d016606580f2808f003402c86f6805f0c44195846c801b00bc0b98001005e046c4f98287008e06dc00694f507f60fbc20c89df0c460e82098c90d026100be313802e82ef05dc81140ed8c4603b471041918b7e3c4a017c42d03220fec9fa83ff000200bc20a419187f605ac01b8001027e00bc0b28019288a0af4192819082cb05840b241918c4618140d693a7000e003c14382531e7e3cc46628f1e830f14c403d819c82ef39b41298f5480b3065c1f5805882e31cdca69414188260f24506406987de0722005c72702820c8417c800b21aa503437382090205002e393814106660be483c8069001602e404781948173164c05c400b8016018c1d78a03001d050622382f9067a428c7db88e505e6192403485190a4e0504104865a8207177480189a080d31c9c17c817100d205c4199833b1b7600b404a817701ee1c9c17c83f71436040c0f741778e4e0be40bb410383361184009851b02060bba034c02d0976061c88f84db0666080c034418789760d0419984b482ef137c1f5819082e33dd44c04161800e0576129800e828f05d43a0412b8536069a091c2531f0903eea7a814881db0af412140dd891a470a03ec42d01da2e2406e8b8502ba01f45508b7b24a621943c9842323562df2076c42d16f62e1406e802d174a108c2838b7c80fb004c5bd402d867200b403a80950e2212ec19d807d08f205ac19982050e4e365a03ec09500ea1c443ad86c9005a269c36c86d7028e35bc0b08333040a0cec4b484bb00fa04ac865911b27664ab200bc01723ad03ae0b6803a813b016414d4085813a25ec03193f480eb01d404288fc813b21344bd4085812a01d43ad8e6f0676197c33281d703c600ac34681d1010a00b4040805b02e21d548ef8304810b0cec32f866503c600ac07681d1013a2ac45648d2d157501d633386fd00ea02148c58ba0810b0cec333807516fe074455186db173e037c25f916080eb0cec0e881a3010205dc3f587f90fe61ea436d807506de3034605942f156101d619d81d1034602040bb87eb0ff21fcc43386db00ea00ac02d918f025e452c8ae40758676074436e817703461fcc41a88210f52199407585570db61bec37e86eb0c0a00bc07d800f037627044e2812f17b23034605914b15620b34704873d1fe62cc409183d50b32021458385350b82061c15e9091084621e4003838300e906ee19d81d102ee1fac3fc81a301020dba0d1c6fd231505de19d86db0dba1b1c0e8817717b2068c1998bbe82ef0db40e886fd2316020436d86dd0d8e199c19981770056016c3aa918f10021fe443387eb03762a8c93e8b9e83770db4040875509f61d540dd81a3179612fc55441bb955649f45f341a38896493456641778dba199c19992b70dfa462c36d81d10c9a00bc0bb8bcd1742318c5f48acf05b60f7c3dc417785661b743338333256e1af437e918b0db607449c691cb02ee003c4d983c9000e059c953844483031d6c36d84d10e1d05de33381d1012a1d6c55191cb097612fca728b9e82cb266c00141598c4606020aac1dd090505163118cd4824b017c0ac411d8c46294a089c2931c55038e04a842881b70a1c63c409183ba0c7a035c27d09d101663118b1a80830164617826517e5004e101805f0002036c00980410aea0acc2c98333007625a408e85dd022601ac0718a2d12c60552035c0c303450106000804101861772020c00101b61034020809500be17744d081c1120e12ec4ab85810121010600980db00021034101805f008200ec0a389690bba030c08e89eb00d6071c2308164823b118419980db0406017c4f682ef088e469a035c60101d1010602f806b03ea0102035c0010bb9004e000805f002601ac00081ca80d701ac36080010406118419980db23ee12ec206805f01d20fac4b48145039a04aa035cf4b0083000420680410232078463f404181b6000408c812500d60104007406b823a07145d2820300be40ac9c691cb10021fe423c84bb097a1e543f5874f037604340388177031631ec0358a17109e48d45f7858103263dec45983470692178c2da82df2169049606d800100be04749c684790e9e106401e411d97f2003a08cc583001d036e0009443067202e6595800e80eb1a348e08bfe8053108c239400180be000400692fb031a080c199846106721d8c0928075028e12ec06d840d0c360594095400181720cac03a809500be137408c92fb005202e403a805f081a036c00084d309ba1cba08cc3ff00e900a614d82bd023200a46ba40b980ea02e4047c62707ee023c4bd8173134902e603a83ff0106017c10192fb24da455c3cf807500be036c26984bb081a084405c847902e6047466140b98296017c8798063258e02e2108d0d508a2118c2118aa4823b) (ReplayFast.packedGroup 6 0x21600081ae810700040cf407d800225a203ac00102f101b6000816880d7000459d406580022a62031c001158501860008b2a80af00045fc405580022c5a029c0011725013e000865a8093000407f40478002076201ec001181d00d600080e8806700045aa402f80023012014c0010125009e0008ab6804300045d8401f80022f7200cc00113a1005e0008c1e802b00044d0400d80021772004d2f70ec20cbc46840018002063c00c4001800201b401e8009001a0c4415980da801b000403680192576036a004c001050e00f4311800d1d5a02ac03680191202511403a80548003006400f82bd001a188c14d83f7002e186c31383e90c52108c03a806d027e05c400485150a2e0914000828517ea0192000c0750032003401e862305360fdc00b817107d2108c000842d232609cc1a08e1d02ce039c017816e801301d400c800d007a188c14d801702e201b4000842d26a641741cc8311121a00545d680f908da0d3402784c7122e242c1a0800902ed005e31180610e22056400b8284803f01d409f8019085a188c1fb8627003e1c449538c8b004e321a00fc423085a01d409f8001152a02640ca8157161601248e54019827e01b400f842d0042006423c81731e96036c6434019804210b403a8a3b0002007c21180190c4e00cc014883c806730a40458bfb02be0382014c001085a00cc0548029025100ce216803317ee2b7c0a88c26806710b403a8a3b000200343118029014e2fc4678877f1a622b62014c42d239600cc01a402180ea01b4010817308f2007c216862701b6009e06b81210b0601ec7284021803e4e9c2fb807500da10b400686230042189c01380fb071e26bc8218046804f1d7431384230002007c036842d0c46046c223816d02b6009c0ea86c903420664463801502de11cc0be80cb0229009e223811b007a1d7431384230c4650ec0368075001a198c1f381450412134480680270a3e4d145074027829e0212010c62712f601b4013801f0c4e18a4010814d08460034311904300a6046c0b6909300c64d14014890b0a3e015c25284a880af108c03a801f007a10b400680e3257e33bc065819502ae0d82029c00d00ea10b4311838f135e011e4b38e21051e322a013c627003e01b403a842d02ce03ec06d90431916259a010c42300da00840068411139a108c03a8001003e10b43118f7514120a3c0624021a0864a049fb8966803f0b1c0008047003e10b4006862309be027200fc423004201b401e800d0c461d749eb93ef023a0754454862705360af42d591e70446022481f801f004e015c48b841d01220ebc22a8028808f011c010842d0c4618a4364873e808f188c010800d007a18a430d82bd0c4e155414d807500da10b40238407009e014c24980850b56479c2538065a07e009c20e813680a7003431184070c52186c01e862700ea01b403285ab0412014c25c846d0622059c0b2405388921194029813702ce0522032c1a5207e21040a78917094643da027c6e704ea2104a6740478c3618a402383eb0dee0bac1ab8693214900860068623007a0b1c216807500da000415e829b061e0c2c15984230c52186c0aa890d080e01f426886fd004205cc03589a5009d00860068623007a0acc185807500da000430d842302aa0a1c15e8629085a0a6c203807d09a21bf40ef80650a3e022401093452889008603a806d001a188c01e830b056600042118155080e186c216829b057a01f40ef830f0c52243414384d10dfa019428f8699029a165c044847f05f2181423888c70042111c07680fb0eee0642032c06d007a0224159862328761bac03a800d061e11fc7a482f9085a18140de88410ada124c7ba89a31bbe3d34032407d85662c4c6a384df048a5344142811b288901b6195803c80ab0eac0da4051807e273417d8de9175e3efa01ec4230c4e020c006862300a2015405e8ead1bae05d4154806d0d2a1a5c1d6803d0106014402a80bd001a188c3138dd702ea3ab4154806d0d2e01d42168493028101b6311800d1d5a082405a891702de050202ac08300a201543138075001a188c14d82c7057a01f403686950d2e0c841d68155029648840878553011e101a0a5c8311e5604660b3800a80db052c10483270c9216ac1a6806c80fb01d42168ba500fa1d4c8f580d500f62d8205ec13f010601443138075085a04640ab8b21161602f403d81f28233046459b4157890247ac090850716090156211858901060144313805502ae00f60b9803c82af189c4d2405580ea186c314893700aa108c2c48075011d0156041831d0846162404180510c4e01543938167106101562118075001a188c02a8407027e055404d8ead02c50556006862302a90156313805482ab0af46b0829a80ab27d402a4089827e1d7400686231922090c9d386dd0365020e0418075827e000403a81730c4e022415e802d02ca0062044c423011201d430d8763001a188c9d386b10536055c1118916818b020454a8155018a2c7c59c8b0900f643a43a68a3082ab4e3415d8154832b031458f8b39161201ec6a54155a71a13dc4328793160a46ac05f40ab801a188c1438194811301d4313808880eb189c05594450c36068c3138197015623f436380750c9a0674211842d045e16240a48051186a006415e824502aa522424e85ef17ed068e31381970156108c5598149033a)) (q (ReplayFast.packedGroup 6 0x304c02d812f007e011c00b8057003a02ec00c886511161e4c431881d03fe477c04a820118162ac43468bf308f601ec00f8581144a5134604809f01422ffc49d83e107360f3c1c690f5080e201c00d906522ca43645ec826d01623e9a00cd2531561005e01f8c13002e302c097805b008e00740178017140e02ec019808109f2009c4328793155a006400f4033803a00bc040805b008e005c50384f9025e217c424942100ae10dc9d9803d233621944458793181210e4019807b17e500ce4e0805921d231f4052836b289a2fca017c01317e5007e03d80ee8033160497885e10bca13d4432888b030a218c40e807b03d20f4c0e780c9243647a483a82e4802f016c05d8017003201ec581801f0053134c062401f80f607fc023802b09fa477c5a78861217a217c3f58c35137a26e40398077155a007c8018bd6803f130c0bf914521b24a240d581fa8033007402d8047017600a405f807f014e16040098081010e049c27e92f110c6217c43085e7103a1fac85e80ad0106400c1cd80b3079624a48a294ef2511005e00a805b008e00643bf81ff002e13f4432879301e6031c00f8aad004e2abc9348601073601d200fc01900b6011c0ff84fd10ca1e4c077809f038d006600b8087031a02ec05f80c309a6487200bc05b008e00740808017005201fc67588651116029c2c0881f1b1e0e6c04180ac802f016c023877f003a040427e88650f2603cc0668019002e301c5ab83e10e2630d41cd8581103d006600e810100b6011c27e88650f2603cc0668863103a00bc00c8bf30b020f34047803280330df4028805b017600643d2801e805f016c2618047003a040427e88650f2603cc066877f005e00d408084fd10ca1e4c07980c7095e0e6c40f8bf2805f177c992802f0c0200ca03ac01d095e00d202dc01d00b6015a01fc02d00ad00ee4ef8068803b00745f9807b025d007602b918b001a0ff426c84cb00562fcc2c0805700761d94024820f09220ccc210809307d601d4223801d011a059c9d98447071a00540448099007e35bc042403f871a00fc4e6833912be02440104099871a27342ff85fb0a5a04240b3895f004200fc048c2fb24660edc7e2408d889e11449e588c680eb015c248820f09b2132c5f9803b071a1d940248015016201d40a4808927664a848f040898112275a03ac38d00e90226136899680eb07c43b2842109fe05246b7872a807702c4107802b007601d47c383f71cb601462c08bf2807701d402b805102ce00ea028d18b07fe007201dc339088e0ccc107803b0eca01444bc93fd0a59014601080491dba4c54210934500a22fca02bc057004501d60b98006803f02ac00f4069920e0052004c0090e4d001601580050afe001434d8022800b0a1c0068069012a0a1c03a8089000a05cc19a8111141a00846eb83c3044a000a044c089000b01d40029444811301d40348005050e05cc19a8447028e1034197805f0042004411282ef1a0a00d46c98ec10786157479840118022249a03ac28700df060c006406998660a1c19d800c800b001403480951d5901a614382a7028d0016143800d066a0a1c002800d00d201bc164833b00ea047c471824880eb103401a406f850e0cbc0064005850e00340a3806f00220abc156837906ee0014098802080d30a1c04d83ef07da3ab2008c08d024a051c00883ff040d00460c18075011a047c0088089012201a41ff84010842026447b8e1d065e410a04cc09901ea511204cc8b9030e1f8a048c08d0112047c2c48f0302660ddc1bc890b01220adc0f381d301310246060835108d10226046801100ea0fec0488089019602e4003833b29ea02540ae4089813e022454a80d101462c3c0fb85e5019e03c419d879503622c62068c08d07f60044065cf4b1349024630080e502850236048818b011a27cc0ed81e5025a43ca04cc6a305520d4a048c099022204cc19a820d065e01bc01080910e4e2f4408981d281230cd419d809081830aa40a3409987fe04e2048c67100eb1b743b0840e80a70ceca7a833b015d0086010805316fe0cec5d2840d084201d2029c02108420db404c402181be008400a802b00a60cec5d2832f0fa62db2029c68d004303045bf80cb012212ec0298021154600b40684021804202548df84bf174e06045cf40cb96fe024401081ff174a032c015802109761d5404a87110c9a01e2068c0c50e09032e5d2802b16fe024401081ff0eaa15fc03c8f7b23d604f2048c0210122030615c8052812345845bf408f8736020a02cc07300b1014e00680d30d36014c011d4f5001d008601080d5172203042c080cb00462dfc00a80130eae07f4459891903262a9c4b8809f17321c7c117808f0122096c9308b788047008406a82b906760cbc0118b4681972e440108581016a0032011c02316e1030606a807b1721023e04a8ea5011d02160dc80850b5d012626b8048815f018400740498842070c0168049085e05ec2ed80d101960a6c060875f01ba299405783a70a06477420680d713ae06844d240d783860052065c6e30526101a062c0c3021902f60fb94e281770a1c00640b9986a16dc01540b58306003a000c001017102ae000810281530004095409d800203aa04cc00103d5009600080248077000401d4093800202ea015c0010055016e000805a81230004085408f8002045a044c0011651) (q (ReplayFast.packedGroup 5 0x4ff42224005800a000417c800d001e0024008400f803600ac00980170eae00340cd816702e601c400083710ffa1f043ef82590af6002c00180f70c9a146c0838302801b014c007802d001e01240098015001a059c0b6817300020be419e8025001600ec00e864104161fec7ba401d85f20cf40248153004d003e00d8013002e00340b3800502e6003c34d809d1e9200ec0018f3901ee010c2448023060e122c8e5400f80360004009802b002e1d5c0b381730016003c0018f3901ee00743268063008613c40fc807909110026002802d00be00c400480550312364a008c32f067600c400880b680130be49eb8008804f006c7ba8f388027014c0138013081a00ac006806708f20102013c165004e02bc016873e804f006c007842103523c44006803301260182012c01b00ca3d5a00ec017186a003c03591bf00c5000601083390001006e04a801b00de00ba00dc035004a00fc19d8021003a006c00a802f000e0acc1268727105e0ab407e40258536009c022803d06720a1c17c944f004a53d40144045803a006c010802f0566060c0038069049a20ba01fd4f5005d009e00c83390032007400d8021004e00fc02282b30cae001c1e28cce808b00fc00d93f4807f008400e86bd02d61c9a013c019003e01f44838026807b007c017401d805e53d401a802f007a00d4017809500420acc00e80d9009a02a200ec01b003a03da01ec63129e500d63c2802f80360582014c029049a048a014c01b0fd9009ea22801b812a014c013800d0536006c19c801905f2014c00a802702ce0254153803506220acc0178028806b014c00a800d04da0aa4153801b0672006419582f9004e063c0b3847f02da025405d830b257a27c450d8ce11b52513c03087bb1cf24aa4802401b806a014c0068015004e111c01e8333003609b4177403d8042014c0b381730016014c01a8447001a005401380952682260c90986708037006c0064035804200d41598053001a00540b38095004e241c6a7403582e6059c029800a80670054483800c805f0114a274029831e3b52013c00500e2009c19d801900560cbc05a857f00aa022c5e480310572018c05e868c804f217402e89df002a01b4396860102e600d41ff91c2804700544ef885d00ba01b430080930019004602f8010803f01bc15994f50306153400f83fb065a013c04a829b002a09b45d6905c803f085495d92a5071a008407b8003003b0c043d7401b812a0a6a00cc0230b0200aa00bc017005e2ac200bc05b025e015c01f801903fe304c941885f1092508421b80172766302200bc05b002e11ec5f940198056015c05d8019040200a46054019807e) (ReplayFast.packedGroup 3 0x12a000415981831e96004408c8095000253d419981830022005c1ae869b0566013c7a5801f143600b468080030026001c32b837d078a00e40158c3526461d5c002800900161bb432887f90b66041410e8e65100e3d1443686810269000e1998011003e02543938003002a04ea001c72705b2260401b8a1b0d360ccc007802b001a4c8c00380f7000a0024001862f0ffa06fc44887e524761bc404b91610911005617c804a80270be49c740118f0a0082007c2f92145003600d8f368017006c793400980363d02002c01b1e7d000e00d80028003000417c801302e6111c0b3800500320274199833b0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30753 : (runProg 6 (evenMask 217) (s30753,get4 s30753 0) p30753).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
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
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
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
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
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
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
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
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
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
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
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
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h20 h30 h42 h76 h82 h84 h88 h92 h94 h100 h102 h104 h106
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30753 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,Z7739,(R u1 Z3 1)⟩,⟨(R u15 Z768 15),(R (R Z4660 u42 42) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5727,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u127 Z2852 127),(R Z6731 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z194,Z3817,Z194,Z194⟩,⟨Z1072,(R (R Z4876 u42 42) u106 106),Z1072,Z1072⟩,⟨Z2259,Z5870,Z2259,Z2259⟩,⟨(R u63 Z3035 63),(R (R Z6890 u30 30) u94 94),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4048,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1308,(R (R Z5356 u42 42) u106 106),Z1308,Z1308⟩,⟨(R u104 Z2497 104),Z6148,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3214,Z7142,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z630 15),Z4422,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5536,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u20 Z2666 20),(R (R Z6499 u30 30) u94 94),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3352,(R (R Z7352 u30 30) u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3658,Z7835,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4718,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R (R Z5761 u42 42) u100 100) u106 106),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u88 Z2900 88),(R Z6762 u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z249,Z3861,Z249,Z249⟩,⟨(R Z1150 u24 24),Z5104,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2326,(R (R Z5987 u30 30) u94 94),Z2326,Z2326⟩,⟨(R Z3093 u28 28),Z6941,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z465,Z4168,Z465,Z465⟩,⟨(R u92 Z1371 92),Z5395,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u113 Z2531 113),(R (R (R Z6190 u30 30) u82 82) u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3239 63),(R Z7192 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4486 u42 42) u106 106),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1787,(R (R Z5568 u42 42) u106 106),Z1787,Z1787⟩,⟨(R u113 Z2727 113),(R (R Z6532 u30 30) u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3420,Z7450,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3721,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z962,Z4797,Z962,Z962⟩,⟨(R Z2107 u42 42),(R Z5785 u100 100),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2947 113),Z6815,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3883,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u88 Z1217 88),(R Z5153 u100 100),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2358,Z6028,Z2358,Z2358⟩,⟨(R u92 Z3116 92),Z7034,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨Z512,Z4282,Z512,Z512⟩,⟨Z1464,Z5420,Z1464,Z1464⟩,⟨(R u49 Z2548 49),(R Z6220 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3260 127),(R (R (R Z7247 u30 30) u82 82) u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4525 u42 42) u106 106),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1828,Z5604,Z1828,Z1828⟩,⟨(R Z2777 u38 38),Z6583,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3510,Z7596,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1032,Z4838,Z1032,Z1032⟩,⟨Z2214,(R (R Z5842 u42 42) u106 106),Z2214,Z2214⟩,⟨Z2995,Z6851,Z2995,Z2995⟩⟩,⟨⟨(R u79 Z343 79),Z4000,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1247,Z5191,Z1247,Z1247⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6102 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3163 127),Z7102,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4344 u42 42) u106 106),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5484,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2621 113),Z6276,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3294 127),(R Z7290 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4574 u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1899 102),(R (R (R Z5665 u42 42) u100 100) u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2808 63),Z6675,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3572,(R (R Z7707 u30 30) u94 94),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3633,Z7761,(R u1 Z7 1)⟩,⟨(R u79 Z788 79),(R (R Z4672 u42 42) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1977,(R (R Z5732 u42 42) u106 106),Z1977,Z1977⟩,⟨Z2870,Z6738,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z213 1),Z3828,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1082,Z4894,Z1082,Z1082⟩,⟨(R (R Z2268 u12 12) u42 42),Z5959,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨(R u127 Z3049 127),(R Z6901 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4136,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u92 Z1317 92),Z5369,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u49 Z2510 49),Z6156,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3224,Z7166,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4444 u42 42) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5541,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2684,(R (R Z6512 u30 30) u94 94),Z2684,Z2684⟩,⟨Z3378,Z7392,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3666,Z7847,(R u65 Z29 65)⟩,⟨(R u20 Z877 20),Z4757,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u104 Z2065 104),(R Z5766 u100 100),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6769,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z261,Z3866,Z261,Z261⟩,⟨(R u88 Z1158 88),(R (R Z5120 u42 42) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2338,Z5994,Z2338,Z2338⟩,⟨(R Z3097 u28 28),(R (R Z6988 u30 30) u94 94),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4178,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨(R u92 Z1421 92),(R (R Z5400 u42 42) u106 106),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R u113 Z2535 113),(R Z6195 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3248 127),(R Z7217 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4496,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1808,Z5573,Z1808,Z1808⟩,⟨(R u113 Z2743 113),Z6540,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3456,Z7480,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z967 u84 84),Z4815,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2122,(R (R Z5819 u42 42) u106 106),Z2122,Z2122⟩,⟨(R u113 Z2956 113),(R (R Z6831 u30 30) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3895,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u88 Z1224 88),(R (R Z5165 u42 42) u106 106),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6036 u82 82),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3125 63),(R Z7043 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4294,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1471 u30 30),Z5430,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2568 113),(R Z6227 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3266 63),(R Z7255 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4534,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1838,(R Z5615 u100 100),Z1838,Z1838⟩,⟨(R u102 Z2782 102),Z6596,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3517,Z7624,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1046,Z4851,Z1046,Z1046⟩,⟨Z2224,(R (R Z5846 u42 42) u106 106),Z2224,Z2224⟩,⟨Z3006,Z6860,Z3006,Z3006⟩⟩,⟨⟨Z353,Z4007,Z353,Z353⟩,⟨Z1260,Z5329,Z1260,Z1260⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6108,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3175,(R (R Z7120 u30 30) u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z606 76),Z4364,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5510,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2632 113),Z6311,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3298 127),(R (R Z7296 u30 30) u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4628,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5689 u42 42) u106 106),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z2820 63),Z6684,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3579,(R (R Z7723 u30 30) u94 94),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,Z7768,(R u1 Z15 1)⟩,⟨(R u79 Z793 79),Z4694,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z2006 104),(R (R Z5736 u42 42) u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6749 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z227 65),Z3832,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1102 u24 24) u30 30),Z4900,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u76 Z2287 76),(R Z5964 u82 82),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3057 127),(R Z6908 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4144,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R (R Z5375 u42 42) u100 100) u106 106),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u49 Z2522 49),Z6168,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R Z3228 u94 94),(R (R (R Z7177 u30 30) u82 82) u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z657 79),Z4458,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5547 u100 100),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R Z6519 u30 30) u94 94),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3394,(R (R Z7434 u30 30) u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z35,Z3683,Z35,Z35⟩,⟨(R u20 Z922 20),Z4767,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R (R Z5771 u42 42) u100 100) u106 106),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u49 Z2921 49),(R (R Z6782 u30 30) u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z281,Z3875,Z281,Z281⟩,⟨Z1167,(R (R Z5141 u42 42) u106 106),Z1167,Z1167⟩,⟨Z2342,Z6008,Z2342,Z2342⟩,⟨(R u92 Z3107 92),Z6992,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u76 Z486 76),Z4186,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u92 Z1427 92),Z5406,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u113 Z2539 113),(R Z6200 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3252 127),(R (R (R Z7238 u30 30) u82 82) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z708,Z4504,Z708,Z708⟩,⟨(R Z1814 u100 100),Z5581,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2753,Z6552,Z2753,Z2753⟩,⟨Z3464,(R (R Z7583 u30 30) u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3741,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z980 20),Z4820,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z2131 u106 106),Z5824,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2972,(R (R Z6836 u30 30) u94 94),Z2972,Z2972⟩⟩,⟨⟨(R u15 Z314 15),Z3959,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z5175 u42 42) u106 106),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u102 Z2382 102),Z6063,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3137 63),(R Z7050 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4302,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1493,(R (R Z5457 u42 42) u106 106),Z1493,Z1493⟩,⟨(R u113 Z2573 113),Z6244,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3270 63),(R Z7264 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4541,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1843 u40 40),(R (R Z5637 u42 42) u106 106),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u102 Z2793 102),Z6615,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3528,(R (R Z7689 u30 30) u94 94),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z141,Z3773,Z141,Z141⟩,⟨Z1053,Z4855,Z1053,Z1053⟩,⟨Z2237,(R (R Z5850 u42 42) u106 106),Z2237,Z2237⟩,⟨(R Z3014 u106 106),Z6876,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4024 u42 42) u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1283,Z5335,Z1283,Z1283⟩,⟨Z2454,(R (R Z6128 u30 30) u94 94),Z2454,Z2454⟩,⟨Z3194,(R (R Z7125 u30 30) u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R Z4384 u100 100),(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),Z5517,(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨(R u113 Z2636 113),Z6411,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3317,Z7327,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z753 79),Z4646,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1957 102),(R Z5709 u100 100),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2834 127),Z6713,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3594,(R (R Z7727 u30 30) u94 94),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,Z7794,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4706,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2013 104),Z5748,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u88 Z2892 88),(R Z6755 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z238 65),Z3854,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1118 88),Z5084,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2303,Z5978,Z2303,Z2303⟩,⟨Z3068,(R (R Z6921 u30 30) u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z449 65),Z4160,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1364 u28 28),(R Z5380 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2527 113),(R Z6175 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3234 63),(R Z7184 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z669,Z4470,Z669,Z669⟩,⟨(R (R Z1762 u100 100) u106 106),Z5562,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2706 49),(R (R Z6524 u30 30) u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3412,(R (R Z7440 u30 30) u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3701,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z926 20),(R Z4789 u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2096,(R Z5779 u100 100),Z2096,Z2096⟩,⟨(R u49 Z2932 49),(R (R Z6807 u30 30) u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3879,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u88 Z1210 88),Z5147,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2347,Z6019,Z2347,Z2347⟩,⟨Z3111,Z7004,Z3111,Z3111⟩⟩,⟨⟨(R u76 Z497 76),Z4270,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u92 (R u76 Z1436 76) 92),Z5414,(R u92 (R u76 Z1436 76) 92),(R u92 (R u76 Z1436 76) 92)⟩,⟨(R u49 Z2544 49),(R Z6214 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3256 127),(R (R (R Z7243 u30 30) u82 82) u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4513 u100 100),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1821,Z5594,Z1821,Z1821⟩,⟨Z2771,Z6564,Z2771,Z2771⟩,⟨Z3493,(R (R Z7587 u30 30) u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3747,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R u20 Z996 20) u24 24) u28 28),Z4827,(R (R (R u20 Z996 20) u24 24) u28 28),(R (R (R u20 Z996 20) u24 24) u28 28)⟩,⟨Z2189,(R (R Z5838 u42 42) u106 106),Z2189,Z2189⟩,⟨(R Z2986 u42 42),Z6843,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z331 79),Z3988,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1235,Z5184,Z1235,Z1235⟩,⟨(R u102 Z2389 102),Z6072,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3152 127),(R (R Z7071 u30 30) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z595 76),Z4310,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1497 u94 94),(R (R (R Z5466 u42 42) u100 100) u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2597 49),Z6256,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3274 63),(R Z7285 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4558 u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1893 u38 38),(R (R Z5656 u42 42) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2798 102),Z6659,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3543,(R (R Z7695 u30 30) u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3810,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1064,(R (R (R Z4861 u42 42) u100 100) u106 106),Z1064,Z1064⟩,⟨Z2242,Z5855,Z2242,Z2242⟩,⟨Z3018,Z6881,Z3018,Z3018⟩⟩,⟨⟨(R u88 Z391 88),Z4036,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1288,(R Z5342 u100 100),Z1288,Z1288⟩,⟨Z2477,Z6136,Z2477,Z2477⟩,⟨(R Z3203 u30 30),Z7132,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z619 15),Z4410,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u92 (R u88 Z1650 88) 92),Z5528,(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨Z2655,Z6448,Z2655,Z2655⟩,⟨Z3321,(R (R Z7348 u30 30) u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4656 u42 42) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5714 u100 100),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z2846 127),Z6721,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3614,(R (R Z7731 u30 30) u94 94),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,Z7740,(R u1 Z4 1)⟩,⟨(R u79 (R u76 Z785 76) 79),(R (R Z4664 u42 42) u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u102 Z1967 102),Z5728,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2855,Z6732,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z200 1),Z3823,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1074,(R (R Z4885 u42 42) u106 106),Z1074,Z1074⟩,⟨(R Z2263 u42 42),Z5871,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u63 Z3036 63),Z6891,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z406,Z4126,Z406,Z406⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5363 u100 100),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u104 Z2498 104),Z6151,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3215,Z7144,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z632 15),Z4424,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5537,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u20 Z2667 20),(R (R Z6500 u30 30) u94 94),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3372,Z7357,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3661,Z7843,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4722,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5762 u100 100),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6763 u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z250,Z3862,Z250,Z250⟩,⟨(R Z1153 u24 24),(R (R Z5108 u42 42) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2327,(R (R Z5988 u30 30) u94 94),Z2327,Z2327⟩,⟨(R Z3094 u28 28),(R (R Z6960 u30 30) u94 94),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨Z476,Z4170,Z476,Z476⟩,⟨(R u92 Z1375 92),(R (R Z5397 u42 42) u106 106),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u113 Z2532 113),(R (R (R Z6191 u30 30) u82 82) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3241 63),(R Z7197 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4488 u42 42) u106 106),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1788,(R (R Z5569 u42 42) u106 106),Z1788,Z1788⟩,⟨(R u113 Z2731 113),Z6535,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3451,Z7451,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3725,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z964 u84 84),Z4802,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2108 u42 42),(R Z5788 u100 100),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2952 113),Z6817,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3884,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u88 Z1218 88),(R Z5154 u100 100),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2364,Z6032,Z2364,Z2364⟩,⟨(R u92 Z3117 92),(R Z7037 u82 82),(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u15 Z524 15),Z4284,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1465,(R Z5421 u100 100),Z1465,Z1465⟩,⟨(R u49 Z2549 49),(R Z6222 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3261 127),(R Z7248 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4526 u42 42) u106 106),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1832,Z5605,Z1832,Z1832⟩,⟨(R Z2778 u38 38),Z6584,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3512,Z7600,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1037,(R Z4839 u100 100),Z1037,Z1037⟩,⟨Z2217,(R (R Z5843 u42 42) u106 106),Z2217,Z2217⟩,⟨Z2998,Z6853,Z2998,Z2998⟩⟩,⟨⟨(R u79 Z344 79),Z4002,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1248,Z5313,Z1248,Z1248⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6103 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3164 127),Z7104,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4352,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5490 u42 42) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2622 113),Z6279,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3295 127),(R Z7291 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4576 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1905 102),(R Z5668 u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2811 63),Z6676,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3574,(R (R Z7709 u30 30) u94 94),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3635,Z7762,(R u1 Z8 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4678,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z2001 u40 40),(R (R Z5733 u42 42) u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2881 u24 24),Z6739,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z221 65),Z3829,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1083,Z4896,Z1083,Z1083⟩,⟨Z2274,Z5960,Z2274,Z2274⟩,⟨(R u127 Z3050 127),(R Z6904 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4138,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u92 Z1318 92),Z5371,(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨(R u49 Z2511 49),Z6159,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3225 u94 94),Z7171,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z647 79),Z4450,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5543 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2694 u100 100),(R (R Z6514 u30 30) u94 94),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3380,Z7394,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3668,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z878 20),(R (R Z4761 u42 42) u106 106),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u104 Z2066 104),(R (R (R Z5768 u42 42) u100 100) u106 106),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2912,Z6774,Z2912,Z2912⟩⟩,⟨⟨(R Z270 u38 38),Z3868,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u88 Z1159 88),(R (R Z5131 u42 42) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2339,Z5996,Z2339,Z2339⟩,⟨Z3100,(R (R Z6989 u30 30) u94 94),Z3100,Z3100⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4180,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R u92 (R u76 Z1423 76) 92),(R (R Z5401 u42 42) u106 106),(R u92 (R u76 Z1423 76) 92),(R u92 (R u76 Z1423 76) 92)⟩,⟨(R u113 Z2536 113),(R Z6196 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3249 127),(R Z7218 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z702,Z4498,Z702,Z702⟩,⟨Z1809,Z5574,Z1809,Z1809⟩,⟨(R u113 Z2744 113),Z6547,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3458,Z7481,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z969,(R Z4816 u100 100),Z969,Z969⟩,⟨Z2125,(R (R Z5820 u42 42) u106 106),Z2125,Z2125⟩,⟨(R u113 Z2958 113),(R (R Z6833 u30 30) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3903,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u88 Z1228 88),(R (R Z5172 u42 42) u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u102 Z2376 102),Z6040,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3126 63),(R Z7044 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4296,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1490,Z5441,Z1490,Z1490⟩,⟨(R u113 Z2569 113),(R Z6228 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3267 63),(R Z7256 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4537,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1839 u40 40),(R (R Z5633 u42 42) u106 106),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u102 Z2787 102),Z6607,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3521,Z7626,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3764,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1048,(R (R Z4852 u42 42) u106 106),Z1048,Z1048⟩,⟨Z2229,(R (R Z5847 u42 42) u106 106),Z2229,Z2229⟩,⟨Z3009,Z6871,Z3009,Z3009⟩⟩,⟨⟨Z364,(R Z4010 u100 100),Z364,Z364⟩,⟨Z1268,(R Z5330 u100 100),Z1268,Z1268⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6112,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3177,(R (R Z7122 u30 30) u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4370,(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5511 u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2633 113),Z6335,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3299 127),Z7299,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4632,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z5690 u42 42) u106 106),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z2823 63),Z6688,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3589,(R (R Z7724 u30 30) u94 94),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,Z7788,(R u1 Z18 1)⟩,⟨(R u79 Z794 79),Z4696,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z2007 104),(R (R Z5737 u42 42) u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6751 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z232 65),Z3847,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1105 88),Z5077,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R (R Z2289 u100 100) u106 106),Z5967,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u127 Z3061 127),(R Z6911 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4146,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,(R Z5376 u100 100),Z1355,Z1355⟩,⟨(R u49 Z2524 49),(R Z6171 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3229 u94 94),(R Z7178 u82 82),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z658 79),Z4460,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1735 u38 38),(R Z5548 u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2698 u84 84) u100 100),(R (R Z6520 u30 30) u94 94),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3395,(R (R Z7435 u30 30) u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3684,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z923 20),Z4785,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R u104 Z2076 104),(R (R (R Z5772 u42 42) u100 100) u106 106),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u49 Z2926 49),Z6783,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3876,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1168,Z5143,Z1168,Z1168⟩,⟨Z2343,Z6011,Z2343,Z2343⟩,⟨Z3108,Z6996,Z3108,Z3108⟩⟩,⟨⟨(R u76 Z488 76),Z4258,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u92 (R u76 Z1430 76) 92),Z5408,(R u92 (R u76 Z1430 76) 92),(R u92 (R u76 Z1430 76) 92)⟩,⟨(R u113 Z2540 113),(R Z6203 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3253 127),(R (R (R Z7239 u30 30) u82 82) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z710,Z4506,Z710,Z710⟩,⟨(R Z1815 u100 100),Z5583,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2755,Z6555,Z2755,Z2755⟩,⟨Z3465,(R (R Z7584 u30 30) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3742,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u20 Z986 20),Z4821,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z2133 u106 106),Z5829,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2976,(R (R Z6837 u30 30) u94 94),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z317 15),Z3978,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u88 Z1232 88),(R (R Z5176 u42 42) u106 106),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u102 Z2383 102),Z6064,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3139 63),(R (R Z7057 u30 30) u94 94),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4304,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1494 u94 94),Z5460,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2575 113),(R (R Z6250 u30 30) u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3271 63),(R Z7282 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4542,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1844 u40 40),Z5639,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2794,Z6619,Z2794,Z2794⟩,⟨Z3536,(R (R Z7692 u30 30) u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3774,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1057,Z4856,Z1057,Z1057⟩,⟨Z2238,(R (R Z5851 u42 42) u106 106),Z2238,Z2238⟩,⟨(R Z3015 u106 106),Z6877,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4028,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1285,Z5336,Z1285,Z1285⟩,⟨Z2467,Z6131,Z2467,Z2467⟩,⟨(R Z3199 u30 30),(R (R Z7126 u30 30) u94 94),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(R (R Z4396 u42 42) u106 106),(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨(R (R Z1629 u28 28) u30 30),Z5518,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨Z2645,Z6428,Z2645,Z2645⟩,⟨Z3318,(R (R Z7343 u30 30) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z754 79),Z4648,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1958 102),(R (R (R Z5710 u42 42) u100 100) u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2837 127),(R Z6714 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3595,(R (R Z7728 u30 30) u94 94),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3652,Z7795,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4710,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2015,Z5749,Z2015,Z2015⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6759 u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z239 65),Z3858,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5087,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2304,Z5980,Z2304,Z2304⟩,⟨Z3071,Z6929,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4162 u42 42) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1366 u28 28),(R Z5381 u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2528 113),(R Z6176 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3235 63),(R Z7186 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z671,(R Z4476 u100 100),Z671,Z671⟩,⟨Z1765,Z5563,Z1765,Z1765⟩,⟨(R u49 Z2707 49),(R (R Z6527 u30 30) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3415,(R (R Z7441 u30 30) u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3703,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z937,(R (R Z4792 u42 42) u106 106),Z937,Z937⟩,⟨Z2099,(R Z5781 u100 100),Z2099,Z2099⟩,⟨(R u113 Z2940 113),Z6808,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3880,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u88 Z1211 88),(R (R (R Z5150 u42 42) u100 100) u106 106),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2348,Z6023,Z2348,Z2348⟩,⟨(R u92 Z3112 92),Z7006,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4274 u100 100),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u92 (R u76 Z1439 76) 92),Z5415,(R u92 (R u76 Z1439 76) 92),(R u92 (R u76 Z1439 76) 92)⟩,⟨(R u49 Z2545 49),(R Z6215 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3257 127),(R (R (R Z7244 u30 30) u82 82) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z719,(R Z4514 u100 100),Z719,Z719⟩,⟨Z1822,(R Z5598 u100 100),Z1822,Z1822⟩,⟨(R Z2774 u38 38),Z6568,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3495,Z7588,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3749,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1023,(R (R Z4831 u42 42) u106 106),Z1023,Z1023⟩,⟨Z2191,(R (R Z5839 u42 42) u106 106),Z2191,Z2191⟩,⟨(R Z2989 u42 42),Z6845,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z334 79),Z3994,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1236,Z5187,Z1236,Z1236⟩,⟨Z2390,Z6084,Z2390,Z2390⟩,⟨(R u127 Z3153 127),(R (R Z7096 u30 30) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4312,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨Z1499,(R Z5469 u100 100),Z1499,Z1499⟩,⟨(R u49 Z2598 49),Z6263,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3291 127),(R Z7286 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4564 u42 42) u100 100) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1894 u38 38),Z5659,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2799 102),Z6663,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3553,(R (R Z7696 u30 30) u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3813,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1065,(R Z4862 u100 100),Z1065,Z1065⟩,⟨Z2247,Z5866,Z2247,Z2247⟩,⟨(R u63 Z3024 63),Z6882,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u104 Z392 104),Z4040,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1296,(R (R Z5345 u42 42) u106 106),Z1296,Z1296⟩,⟨(R Z2478 u40 40),Z6139,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3208,Z7134,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z620 15),Z4412,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1659,(R Z5532 u100 100),Z1659,Z1659⟩,⟨(R u20 Z2660 20),(R (R Z6494 u30 30) u94 94),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3324,(R (R Z7349 u30 30) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4657 u42 42) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5715 u100 100),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z2847 127),Z6722,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3615,(R (R Z7732 u30 30) u94 94),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,Z7756,(R u1 Z5 1)⟩,⟨(R u79 Z786 79),(R (R Z4668 u42 42) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1968 102),Z5729,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2859,Z6735,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z201 1),Z3826,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1075,(R (R Z4886 u42 42) u106 106),Z1075,Z1075⟩,⟨(R (R Z2264 u12 12) u42 42),Z5872,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u63 Z3037 63),Z6896,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4128,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5365,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2503,Z6152,Z2503,Z2503⟩,⟨Z3217,Z7164,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z634 15),Z4426,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5538,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2668,(R (R Z6503 u30 30) u94 94),Z2668,Z2668⟩,⟨Z3375,Z7359,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3663,Z7845,(R u65 Z27 65)⟩,⟨(R u20 Z875 20),Z4724,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5763 u100 100),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u88 Z2903 88),Z6764,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z258,Z3863,Z258,Z258⟩,⟨(R Z1154 u24 24),Z5110,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2328,Z5991,Z2328,Z2328⟩,⟨(R Z3095 u28 28),(R (R Z6982 u30 30) u94 94),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R Z480 u12 12),Z4174,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u92 Z1376 92),(R (R Z5398 u42 42) u106 106),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u113 Z2533 113),(R (R (R Z6192 u30 30) u82 82) u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3244 63),(R Z7199 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z695 u30 30),Z4492,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1789,(R (R Z5570 u42 42) u106 106),Z1789,Z1789⟩,⟨(R u113 Z2733 113),Z6536,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3452,Z7458,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3726,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z965 u84 84),(R (R Z4806 u42 42) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2109,(R (R Z5817 u42 42) u106 106),Z2109,Z2109⟩,⟨(R u113 Z2953 113),(R (R Z6829 u30 30) u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z294,Z3885,Z294,Z294⟩,⟨(R u88 Z1222 88),(R Z5155 u100 100),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6034 u82 82),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3118,(R Z7040 u82 82),Z3118,Z3118⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4286 u42 42) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1469 u30 30),(R (R Z5424 u42 42) u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2550 49),(R Z6223 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3263 127),(R Z7252 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4527 u42 42) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1833,(R (R (R Z5610 u42 42) u100 100) u106 106),Z1833,Z1833⟩,⟨(R Z2779 u38 38),Z6591,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3514,Z7602,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1038,Z4844,Z1038,Z1038⟩,⟨Z2218,(R (R Z5844 u42 42) u106 106),Z2218,Z2218⟩,⟨Z3002,Z6854,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z346 79),Z4004,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1254,(R (R Z5320 u42 42) u106 106),Z1254,Z1254⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6104 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3165 127),(R (R Z7118 u30 30) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z604 76),Z4356,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5491 u42 42) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2623 113),Z6287,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3296 127),(R Z7292 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4578 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1906 102),(R Z5669 u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2814 63),Z6679,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3575,(R (R Z7718 u30 30) u94 94),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3637,Z7766,(R u1 Z9 1)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4680,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z2002 u40 40),(R (R Z5734 u42 42) u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6745,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z225 65),Z3830,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1086,Z4897,Z1086,Z1086⟩,⟨(R u76 Z2275 76),(R Z5962 u82 82),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3051 127),(R (R (R Z6906 u30 30) u82 82) u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4140,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1324,Z5372,Z1324,Z1324⟩,⟨(R u49 Z2514 49),Z6163,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3226 u94 94),(R Z7173 u82 82),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z648 79),Z4454,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1712,(R (R (R Z5544 u42 42) u100 100) u106 106),Z1712,Z1712⟩,⟨(R Z2695 u84 84),(R (R Z6516 u30 30) u94 94),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3392,Z7395,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3670,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z889,Z4763,Z889,Z889⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R (R Z5769 u42 42) u100 100) u106 106),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u49 Z2917 49),Z6775,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3873,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u88 Z1161 88),(R Z5138 u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2340,Z5999,Z2340,Z2340⟩,⟨(R u92 Z3101 92),(R (R Z6990 u30 30) u94 94),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R Z484 u42 42),Z4182,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u92 Z1424 92),(R (R Z5402 u42 42) u106 106),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R u113 Z2537 113),(R Z6198 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3250 127),(R Z7222 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z704,Z4500,Z704,Z704⟩,⟨(R Z1812 u100 100),Z5576,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2745 113),Z6548,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3460,Z7486,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3738,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z973 20),Z4818,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2128,(R (R Z5822 u42 42) u106 106),Z2128,Z2128⟩,⟨Z2965,(R (R Z6834 u30 30) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z308 15),Z3927,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R Z5173 u42 42) u106 106),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2377,(R (R Z6059 u30 30) u94 94),Z2377,Z2377⟩,⟨(R u63 Z3127 63),(R Z7047 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4298,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1491,(R Z5444 u100 100),Z1491,Z1491⟩,⟨(R u113 Z2570 113),(R Z6230 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3268 63),(R Z7260 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4538,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1840 u40 40),(R (R Z5634 u42 42) u106 106),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u102 Z2789 102),Z6611,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3524,Z7631,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1051,Z4853,Z1051,Z1051⟩,⟨Z2230,(R (R Z5848 u42 42) u106 106),Z2230,Z2230⟩,⟨(R Z3012 u106 106),Z6874,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4012 u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1273,Z5332,Z1273,Z1273⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6119,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3182,(R (R Z7123 u30 30) u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z4374,(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨Z1606,(R (R Z5514 u42 42) u106 106),Z1606,Z1606⟩,⟨(R u113 Z2634 113),Z6344,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3300 127),Z7304,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4636,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5692 u42 42) u106 106),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u63 Z2824 63),Z6695,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3591,(R (R Z7725 u30 30) u94 94),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,Z7789,(R u65 Z19 65)⟩,⟨Z811,Z4700,Z811,Z811⟩,⟨(R u104 Z2009 104),Z5743,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2886,(R (R (R Z6753 u30 30) u82 82) u94 94),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z233 65),Z3848,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1106 88),(R (R Z5081 u42 42) u106 106),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2295,Z5968,Z2295,Z2295⟩,⟨(R u127 Z3062 127),(R Z6912 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4152 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1357,(R Z5378 u100 100),Z1357,Z1357⟩,⟨(R u113 Z2525 113),(R Z6172 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3232 63),(R Z7179 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4462,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1736 u42 42),(R Z5550 u100 100),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2699 u84 84) u100 100),(R (R Z6521 u30 30) u94 94),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3397,(R (R Z7436 u30 30) u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3686,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z924 20),Z4786,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R (R Z5773 u42 42) u100 100) u106 106),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u49 Z2927 49),Z6784,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z284,Z3877,Z284,Z284⟩,⟨Z1171,Z5144,Z1171,Z1171⟩,⟨Z2344,Z6012,Z2344,Z2344⟩,⟨Z3109,Z6998,Z3109,Z3109⟩⟩,⟨⟨Z491,Z4262,Z491,Z491⟩,⟨(R u92 (R u76 Z1432 76) 92),Z5411,(R u92 (R u76 Z1432 76) 92),(R u92 (R u76 Z1432 76) 92)⟩,⟨(R u49 Z2542 49),(R Z6211 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3254 127),(R (R (R Z7240 u30 30) u82 82) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z712,Z4510,Z712,Z712⟩,⟨Z1817,Z5587,Z1817,Z1817⟩,⟨Z2764,Z6559,Z2764,Z2764⟩,⟨Z3488,(R (R Z7585 u30 30) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3745,Z88,Z88⟩,⟨(R (R (R u20 Z992 20) u24 24) u28 28),Z4822,(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨(R Z2134 u106 106),Z5833,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2978,(R (R Z6838 u30 30) u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z320 15),Z3980,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5177 u42 42) u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2384,Z6068,Z2384,Z2384⟩,⟨(R u63 Z3140 63),Z7058,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z593 76),Z4306,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1495 u94 94),Z5461,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2593 u82 82),(R (R Z6252 u30 30) u94 94),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3272 63),(R Z7283 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4546,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1871,Z5640,Z1871,Z1871⟩,⟨(R u102 Z2795 102),Z6623,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3540,(R (R Z7693 u30 30) u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z148,Z3792,Z148,Z148⟩,⟨Z1058,Z4857,Z1058,Z1058⟩,⟨Z2240,(R (R Z5852 u42 42) u106 106),Z2240,Z2240⟩,⟨(R Z3016 u106 106),Z6878,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4032,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1286,Z5339,Z1286,Z1286⟩,⟨(R Z2475 u40 40),Z6132,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R Z3200 u30 30),(R (R Z7127 u30 30) u94 94),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u76 Z613 76),Z4404,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5520,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2647,Z6432,Z2647,Z2647⟩,⟨Z3319,(R (R Z7344 u30 30) u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4652 u42 42) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1960 102),(R Z5711 u100 100),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2840 127),Z6715,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3596,(R (R Z7729 u30 30) u94 94),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,Z7809,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4712,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2016,Z5750,Z2016,Z2016⟩,⟨Z2896,(R Z6760 u82 82),Z2896,Z2896⟩⟩,⟨⟨Z244,Z3859,Z244,Z244⟩,⟨Z1129,(R (R Z5095 u42 42) u106 106),Z1129,Z1129⟩,⟨Z2318,(R (R Z5985 u30 30) u94 94),Z2318,Z2318⟩,⟨Z3085,(R (R Z6935 u30 30) u94 94),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4164 u42 42) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u92 Z1369 92),(R (R Z5390 u42 42) u106 106),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u113 Z2529 113),(R Z6182 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3237 63),(R Z7187 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z686,Z4482,Z686,Z686⟩,⟨Z1770,(R (R Z5566 u42 42) u106 106),Z1770,Z1770⟩,⟨(R u49 Z2712 49),(R (R Z6528 u30 30) u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3417,(R (R Z7442 u30 30) u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z960,Z4794,Z960,Z960⟩,⟨(R Z2104 u42 42),(R Z5783 u100 100),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2943 113),Z6809,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z290,Z3881,Z290,Z290⟩,⟨(R u88 Z1212 88),(R Z5151 u100 100),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2351,Z6024,Z2351,Z2351⟩,⟨(R u92 Z3113 92),Z7028,(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨Z502,(R Z4275 u100 100),Z502,Z502⟩,⟨(R u92 (R Z1442 u84 84) 92),Z5417,(R u92 (R Z1442 u84 84) 92),(R u92 (R Z1442 u84 84) 92)⟩,⟨(R u49 Z2546 49),(R Z6216 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3258 127),(R (R (R Z7245 u30 30) u82 82) u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4515 u100 100),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1826,Z5600,Z1826,Z1826⟩,⟨Z2775,Z6571,Z2775,Z2775⟩,⟨Z3496,Z7592,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1025,Z4833,Z1025,Z1025⟩,⟨Z2192,(R (R Z5840 u42 42) u106 106),Z2192,Z2192⟩,⟨(R Z2990 u42 42),Z6846,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z340 79),Z3996,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1241,Z5189,Z1241,Z1241⟩,⟨(R u102 Z2394 102),Z6087,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3154 127),Z7097,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z600 76),Z4324,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5481 u42 42) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),Z6272,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3292 127),(R Z7287 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4566 u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1896 u38 38),Z5660,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2801,Z6667,Z2801,Z2801⟩,⟨Z3563,(R (R Z7700 u30 30) u94 94),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3814,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1070,(R Z4864 u100 100),Z1070,Z1070⟩,⟨Z2248,Z5867,Z2248,Z2248⟩,⟨(R u63 Z3025 63),(R Z6884 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4044,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1297,Z5348,Z1297,Z1297⟩,⟨(R Z2479 u40 40),Z6140,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3209,Z7136,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z621 15),Z4419,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5534,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2664,(R (R Z6495 u30 30) u94 94),Z2664,Z2664⟩,⟨Z3325,(R (R Z7350 u30 30) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4658 u42 42) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5716 u100 100),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u127 Z2849 127),Z6726,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3616,Z7736,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,Z7760,(R u1 Z6 1)⟩,⟨(R u79 Z787 79),(R (R Z4670 u42 42) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1975 102),Z5731,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2860,(R (R Z6737 u30 30) u94 94),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z206 1),Z3827,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1076,(R (R Z4887 u42 42) u106 106),Z1076,Z1076⟩,⟨(R (R Z2266 u12 12) u42 42),Z5956,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u127 Z3045 127),Z6898,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4132,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5366 u42 42) u106 106),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u49 Z2509 49),Z6155,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3220,Z7165,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z645 79),(R Z4432 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5539,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2678,(R (R Z6504 u30 30) u94 94),Z2678,Z2678⟩,⟨Z3376,Z7389,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3665,Z7846,(R u65 Z28 65)⟩,⟨(R u20 Z876 20),Z4726,(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R u104 Z2064 104),(R Z5764 u100 100),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z6768 u30 30) u94 94),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z259,Z3864,Z259,Z259⟩,⟨(R u88 Z1156 88),Z5111,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2331,Z5992,Z2331,Z2331⟩,⟨(R Z3096 u28 28),(R (R Z6987 u30 30) u94 94),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4176,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1393,(R (R Z5399 u42 42) u106 106),Z1393,Z1393⟩,⟨(R u113 Z2534 113),(R Z6194 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3247 63),(R (R (R Z7216 u30 30) u82 82) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z696 u30 30),Z4494,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1791,(R (R Z5571 u42 42) u106 106),Z1791,Z1791⟩,⟨(R u113 Z2739 113),Z6539,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3455,Z7465,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3729,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z966 u84 84),Z4813,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2121,(R (R Z5818 u42 42) u106 106),Z2121,Z2121⟩,⟨(R u113 Z2955 113),(R (R Z6830 u30 30) u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z300,Z3886,Z300,Z300⟩,⟨(R u88 Z1223 88),(R Z5156 u100 100),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6035 u82 82),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3124,(R (R (R Z7042 u30 30) u82 82) u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4288 u42 42) u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1470 u30 30),Z5427,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2551 49),(R Z6226 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3265 63),(R Z7254 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4528 u42 42) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1834,(R Z5613 u100 100),Z1834,Z1834⟩,⟨Z2781,Z6595,Z2781,Z2781⟩,⟨Z3515,Z7604,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1045,(R Z4849 u100 100),Z1045,Z1045⟩,⟨Z2223,(R (R Z5845 u42 42) u106 106),Z2223,Z2223⟩,⟨Z3004,Z6855,Z3004,Z3004⟩⟩,⟨⟨Z349,Z4006,Z349,Z349⟩,⟨Z1259,Z5327,Z1259,Z1259⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6107,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3166 127),(R (R Z7119 u30 30) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4360,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5492 u42 42) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2624 113),Z6292,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3297 127),Z7294,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4624 u42 42) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1923,(R (R Z5688 u42 42) u106 106),Z1923,Z1923⟩,⟨(R u63 Z2815 63),Z6683,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3578,(R (R Z7720 u30 30) u94 94),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3639,Z7767,(R u1 Z12 1)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4684,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u104 Z2004 104),(R (R Z5735 u42 42) u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6747,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z226 65),Z3831,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1095,Z4899,Z1095,Z1095⟩,⟨(R u76 Z2278 76),(R Z5963 u82 82),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3056 127),(R Z6907 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4142,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1330 92),(R Z5374 u100 100),(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨(R u49 Z2518 49),Z6164,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3227 u94 94),(R Z7175 u82 82),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z656 79),Z4456,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5545 u100 100),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z6518 u30 30) u94 94),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3393,(R (R Z7412 u30 30) u94 94),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,Z4764,Z917,Z917⟩,⟨(R u104 (R u102 Z2071 102) 104),(R (R (R Z5770 u42 42) u100 100) u106 106),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u49 Z2920 49),Z6777,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z275,Z3874,Z275,Z275⟩,⟨(R u88 Z1162 88),Z5140,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2341,Z6007,Z2341,Z2341⟩,⟨(R u92 Z3106 92),(R (R Z6991 u30 30) u94 94),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4184,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨(R u92 (R u76 Z1426 76) 92),Z5404,(R u92 (R u76 Z1426 76) 92),(R u92 (R u76 Z1426 76) 92)⟩,⟨(R u113 Z2538 113),(R Z6199 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3251 127),(R Z7224 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z706,Z4502,Z706,Z706⟩,⟨(R Z1813 u100 100),Z5577,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2750,Z6551,Z2750,Z2750⟩,⟨Z3462,(R (R Z7578 u30 30) u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z974 20),(R (R Z4819 u42 42) u106 106),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z2130 u106 106),Z5823,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2966,(R (R Z6835 u30 30) u94 94),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z3946 u42 42) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u88 (R Z1230 u84 84) 88),(R (R Z5174 u42 42) u106 106),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2378,(R (R Z6060 u30 30) u94 94),Z2378,Z2378⟩,⟨(R u63 Z3128 63),(R Z7048 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4300,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1492,(R Z5454 u100 100),Z1492,Z1492⟩,⟨(R u113 Z2572 113),(R Z6232 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3269 63),(R Z7262 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4539,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1841 u40 40),(R (R Z5635 u42 42) u106 106),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u102 Z2791 102),Z6612,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3525,(R (R Z7688 u30 30) u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z139,Z3769,Z139,Z139⟩,⟨Z1052,Z4854,Z1052,Z1052⟩,⟨Z2236,(R (R Z5849 u42 42) u106 106),Z2236,Z2236⟩,⟨Z3013,Z6875,Z3013,Z3013⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4020,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1282,(R (R Z5333 u42 42) u106 106),Z1282,Z1282⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6120,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3191,(R (R Z7124 u30 30) u94 94),Z3191,Z3191⟩⟩,⟨⟨(R u76 Z609 76),Z4378,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),Z5515,(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R u113 Z2635 113),(R (R Z6408 u30 30) u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3316,(R (R Z7321 u30 30) u94 94),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z752 79),Z4640,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5700,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u63 Z2826 63),Z6703,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3593,(R (R Z7726 u30 30) u94 94),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,Z7790,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4703,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2010 104),Z5746,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u88 Z2889 88),(R Z6754 u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z237 65),Z3849,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1112,Z5083,Z1112,Z1112⟩,⟨Z2300,Z5972,Z2300,Z2300⟩,⟨(R u127 Z3063 127),(R Z6914 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4158,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1363 u28 28),(R Z5379 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u113 Z2526 113),(R Z6174 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3233 63),(R Z7183 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4466,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5559 u42 42) u106 106),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2700,(R (R Z6522 u30 30) u94 94),Z2700,Z2700⟩,⟨Z3399,(R (R Z7439 u30 30) u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3697,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z925 20),Z4788,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z2083,(R Z5774 u100 100),Z2083,Z2083⟩,⟨(R u49 Z2930 49),Z6790,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z287,Z3878,Z287,Z287⟩,⟨Z1181,Z5145,Z1181,Z1181⟩,⟨Z2345,Z6018,Z2345,Z2345⟩,⟨(R u92 Z3110 92),Z6999,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u76 Z496 76),Z4266,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u92 Z1433 92),Z5413,(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R u49 Z2543 49),(R Z6212 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3255 127),(R (R (R Z7242 u30 30) u82 82) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z715,Z4512,Z715,Z715⟩,⟨Z1820,(R Z5588 u100 100),Z1820,Z1820⟩,⟨Z2768,Z6563,Z2768,Z2768⟩,⟨Z3491,(R (R Z7586 u30 30) u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3746,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R u20 Z995 20) u24 24) u28 28),Z4823,(R (R (R u20 Z995 20) u24 24) u28 28),(R (R (R u20 Z995 20) u24 24) u28 28)⟩,⟨Z2135,Z5834,Z2135,Z2135⟩,⟨Z2983,Z6839,Z2983,Z2983⟩⟩,⟨⟨(R u79 Z328 79),Z3986,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u88 (R Z1234 u84 84) 88),Z5181,(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨(R u102 Z2388 102),Z6071,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3151 127),Z7065,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4308,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨(R Z1496 u94 94),Z5463,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2594,Z6255,Z2594,Z2594⟩,⟨(R u63 Z3273 63),(R Z7284 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4550,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1892 u38 38),(R Z5653 u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2796 102),Z6656,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3542,(R (R Z7694 u30 30) u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3794,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1059,Z4858,Z1059,Z1059⟩,⟨Z2241,Z5853,Z2241,Z2241⟩,⟨(R Z3017 u106 106),Z6880,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4034,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1287,Z5341,Z1287,Z1287⟩,⟨(R Z2476 u40 40),Z6135,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R Z3201 u30 30),Z7128,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z618,Z4406,Z618,Z618⟩,⟨(R u92 (R u88 Z1649 88) 92),(R Z5522 u100 100),(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R u20 Z2654 20),Z6444,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3320,(R (R Z7345 u30 30) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4654 u42 42) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5713 u100 100),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z2841 127),(R (R Z6720 u30 30) u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3613,(R (R Z7730 u30 30) u94 94),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3656,Z7834,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4716,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2029,Z5751,Z2029,Z2029⟩,⟨(R u88 Z2898 88),(R Z6761 u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z247,Z3860,Z247,Z247⟩,⟨Z1142,Z5102,Z1142,Z1142⟩,⟨Z2319,(R (R Z5986 u30 30) u94 94),Z2319,Z2319⟩,⟨Z3092,Z6936,Z3092,Z3092⟩⟩,⟨⟨Z459,Z4166,Z459,Z459⟩,⟨(R u92 Z1370 92),Z5393,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u113 Z2530 113),(R Z6184 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3238 63),(R (R (R Z7191 u30 30) u82 82) u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z689,Z4484,Z689,Z689⟩,⟨Z1786,(R (R Z5567 u42 42) u106 106),Z1786,Z1786⟩,⟨(R u49 Z2719 49),(R (R Z6531 u30 30) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3418,Z7444,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z961,Z4795,Z961,Z961⟩,⟨(R Z2105 u42 42),(R Z5784 u100 100),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2946 113),Z6813,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3882,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u88 Z1216 88),(R Z5152 u100 100),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2352,Z6026,Z2352,Z2352⟩,⟨(R u92 Z3115 92),Z7029,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4276 u100 100),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1447,Z5418,Z1447,Z1447⟩,⟨(R u49 Z2547 49),(R Z6219 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3259 127),(R (R (R Z7246 u30 30) u82 82) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4522,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1827,(R (R Z5601 u42 42) u106 106),Z1827,Z1827⟩,⟨(R Z2776 u38 38),Z6579,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3508,Z7594,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1031,Z4834,Z1031,Z1031⟩,⟨Z2199,(R (R Z5841 u42 42) u106 106),Z2199,Z2199⟩,⟨Z2992,Z6847,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z341 79),Z3998,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1242,Z5190,Z1242,Z1242⟩,⟨(R Z2397 u106 106),Z6095,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3162 127),Z7098,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u92 (R u76 Z601 76) 92),(R (R Z4342 u42 42) u106 106),(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5482,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2619,Z6275,Z2619,Z2619⟩,⟨(R u127 Z3293 127),(R Z7289 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4568 u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1897,(R Z5664 u100 100),Z1897,Z1897⟩,⟨Z2806,Z6672,Z2806,Z2806⟩,⟨Z3566,(R (R Z7702 u30 30) u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3816,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1071,(R Z4866 u100 100),Z1071,Z1071⟩,⟨Z2250,Z5869,Z2250,Z2250⟩,⟨(R u63 Z3030 63),Z6885,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4046,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1298,(R Z5353 u100 100),Z1298,Z1298⟩,⟨(R u104 Z2491 104),Z6147,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3211,Z7140,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z622 15),Z4420,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5535 u42 42) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u20 Z2665 20),(R (R Z6496 u30 30) u94 94),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3326,(R (R Z7351 u30 30) u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4659 u42 42) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z5725 u42 42) u106 106),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z2850 127),Z6728,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3617,Z7738,Z3617,Z3617⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30753 ok30753)
