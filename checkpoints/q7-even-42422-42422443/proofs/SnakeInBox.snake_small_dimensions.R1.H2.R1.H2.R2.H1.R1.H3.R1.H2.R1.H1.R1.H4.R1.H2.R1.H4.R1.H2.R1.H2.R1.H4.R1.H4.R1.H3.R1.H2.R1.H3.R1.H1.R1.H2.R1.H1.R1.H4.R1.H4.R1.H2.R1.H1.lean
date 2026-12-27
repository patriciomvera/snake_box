import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s23508 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963877534721294388) (lf 57349) (lf 57349)) (node (lf 892971) (lf 9150548929844295155764) (lf 892971) (lf 892971)) (node (lf 1728595) (lf 8117540251321749930004) (lf 1728595) (lf 1728595)) (lf 113643749955257345633878072)) (node (node (lf 909820593553129611) (lf 702640709391581200) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1098979476296319124) (lf 1080983764853276756) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12765696388745191309338) (lf 1044932977064640562) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 1958079)) (node (node (lf 14429905047) (lf 9150666003643397701648) (lf 14429905047) (lf 14429905047)) (node (lf 35738221977629) (lf 7748515291257270468616) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047258181) (lf 134148204101692) (lf 7047258181) (lf 7047258181)) (lf 3211591)) (node (node (lf 1319055) (lf 1135006070465789992) (lf 1319055) (lf 1319055)) (node (lf 127556637982856) (lf 990899676335603724) (lf 127556637982856) (lf 127556637982856)) (lf 16040714415) (lf 927831143100301328))) (node (node (node (lf 1335435) (lf 918836589504331834) (lf 1335435) (lf 1335435)) (node (lf 131403384971407) (lf 7600923351756606799930) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158341) (lf 8117369124431514189862) (lf 64327135158341) (lf 64327135158341)) (lf 9187586568371679461560)) (node (node (lf 11745222791) (lf 927820693310341136) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651826838) (lf 747672307484426248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869853) (lf 1098976173398786098) (lf 6241869853) (lf 6241869853)) (lf 17248952513)) (node (node (lf 14564139145) (lf 8855247889082935050268) (lf 14564139145) (lf 14564139145)) (node (lf 1564847) (lf 8560280116893024223240) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 972885278900027460) (lf 16577798375) (lf 16577798375)) (lf 3375457)) (node (node (lf 1319069) (lf 1116998268757737512) (lf 1319069) (lf 1319069)) (node (lf 8043708269824413548682) (lf 1044956066809085964) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16846315731) (lf 878300893853155356))) (node (node (node (lf 13221666949) (lf 927853686511222860) (lf 13221666949) (lf 13221666949)) (node (lf 102816619602099) (lf 9150503900445091135552) (lf 102816619602099) (lf 102816619602099)) (node (lf 1761367) (lf 891803992932794406) (lf 1761367) (lf 1761367)) (lf 16846250171)) (node (node (lf 12013723795) (lf 7084369458605781860368) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184567) (lf 7969660047360073564168) (lf 136902151184567) (lf 136902151184567)) (node (lf 139103053652125) (lf 8560235107285029503032) (lf 139103053652125) (lf 139103053652125)) (lf 3522845)) (node (node (lf 14698111123) (lf 9298023790048298139676) (lf 14698111123) (lf 14698111123)) (node (lf 1663171) (lf 882796790993436684) (lf 1663171) (lf 1663171)) (node (lf 16712016103) (lf 9002956974950468698186) (lf 16712016103) (lf 16712016103)) (lf 3482023)) (node (node (lf 10847144907794660253702) (lf 1117012562409111592) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5167947789) (lf 7231925398996240449556) (lf 5167947789) (lf 5167947789)) (lf 136905641205941) (lf 102265520603176))) (node (node (node (lf 9740061023700435124228) (lf 1117005970372755534) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3557187605) (lf 981896874993287244) (lf 3557187605) (lf 3557187605)) (node (lf 9076798002144061472918) (lf 93465736609834) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140754468896988)) (node (node (lf 10537312389) (lf 7896125277042280857616) (lf 10537312389) (lf 10537312389)) (node (lf 855786745484361882) (lf 7969795155348894924808) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925349) (lf 108858899480636) (lf 1925349) (lf 1925349)) (lf 3440955)) (node (node (lf 121506840682645) (lf 1134992876326518812) (lf 121506840682645) (lf 121506840682645)) (node (lf 13893165191) (lf 972878680487821324) (lf 13893165191) (lf 13893165191)) (node (lf 8389533805) (lf 1044956067077619804) (lf 8389533805) (lf 8389533805)) (lf 3359103)) (node (node (lf 7046897705) (lf 9150449850652492824628) (lf 7046897705) (lf 7046897705)) (node (lf 5302214727) (lf 7453367392674450538516) (lf 5302214727) (lf 5302214727)) (lf 16577880279) (lf 918841538044854318)))) (node (node (node (node (lf 90119) (lf 1135006073083625524) (lf 90119) (lf 90119)) (node (lf 892989) (lf 9150666023434607001652) (lf 892989) (lf 892989)) (node (lf 133605361344659) (lf 990873289130475540) (lf 133605361344659) (lf 133605361344659)) (lf 136905775456441)) (node (node (lf 1946263557) (lf 7526974222785304559632) (lf 1946263557) (lf 1946263557)) (node (lf 93696104730989123407855654) (lf 1135039055815114836) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733373595) (lf 7748524321546269409330) (lf 121510733373595) (lf 121510733373595)) (lf 1056893)) (node (node (lf 12416376969) (lf 819740897712603164) (lf 12416376969) (lf 12416376969)) (node (lf 68723839311901) (lf 9002893888271801679880) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564549) (lf 9002902928456405270596) (lf 7852564549) (lf 7852564549)) (lf 3195211)) (node (node (lf 1564827) (lf 927841584031383592) (lf 1564827) (lf 1564827)) (node (lf 50033081294923) (lf 108858899480588) (lf 50033081294923) (lf 50033081294923)) (lf 7584211049) (lf 963877532305375248))) (node (node (node (lf 872488965) (lf 107214866645050) (lf 872488965) (lf 872488965)) (node (lf 16174817455) (lf 8855355991966666555450) (lf 16174817455) (lf 16174817455)) (node (lf 64327672078421) (lf 8560118003799113007142) (lf 64327672078421) (lf 64327672078421)) (lf 8389615707)) (node (node (lf 1187857) (lf 1134986279256391696) (lf 1187857) (lf 1187857)) (node (lf 31339772813353) (lf 882780298318807048) (lf 31339772813353) (lf 31339772813353)) (node (lf 6241820749) (lf 1044936275599523896) (lf 6241820749) (lf 6241820749)) (lf 3178761)) (node (node (lf 972878684649324680) (lf 7527091322972686172188) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11806492703664705601568) (lf 9003056017858387312648) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911015) (lf 1044942872938086468) (lf 16040911015) (lf 16040911015)) (lf 3490145)) (node (node (lf 1581217) (lf 963882476215304232) (lf 1581217) (lf 1581217)) (node (lf 1679437) (lf 1099005860212703244) (lf 1679437) (lf 1679437)) (lf 2007157) (lf 864780749122306076))) (node (node (node (lf 4765048839) (lf 981896882039767116) (lf 4765048839) (lf 4765048839)) (node (lf 133603213615283) (lf 9298086860234290741312) (lf 133603213615283) (lf 133603213615283)) (node (lf 12618104419557713788950) (lf 8560262118987189125158) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 114852675792889672658419804)) (node (node (lf 14161436819) (lf 837748701165731856) (lf 14161436819) (lf 14161436819)) (node (lf 16711622837) (lf 9002677715489687502856) (lf 16711622837) (lf 16711622837)) (node (lf 1135028616763637916) (lf 972878681830260792) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3195173)) (node (node (lf 8043618171440365453450) (lf 8043699236229295472668) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953868503918561476612) (lf 91266713174028) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16712081641) (lf 9003002010946742485066) (lf 16712081641) (lf 16712081641)) (lf 3424633)) (node (node (lf 819750800901554310) (lf 9150395804158429397038) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59929625468997) (lf 828743699323617300) (lf 59929625468997) (lf 59929625468997)) (lf 1135043461982863540) (lf 113262784528424))) (node (node (node (lf 1188972292932182020) (lf 119859854393428) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 3825639445) (lf 9150548943038434689100) (lf 3825639445) (lf 3825639445)) (node (lf 66526426882133) (lf 8117513241818613563434) (lf 66526426882133) (lf 66526426882133)) (lf 14093889000144529899582)) (node (node (lf 1237015) (lf 927820693713305616) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 7231952413996934955016) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 1044950569250865212) (lf 1925351) (lf 1925351)) (lf 3375425)) (node (node (lf 120957017759898) (lf 9298239962830412316700) (lf 120957017759898) (lf 120957017759898)) (node (lf 14564253893) (lf 1098979471933243404) (lf 14564253893) (lf 14564253893)) (lf 1957999) (lf 734172510832263184)) (node (node (lf 3959808043) (lf 8855355988668131672116) (lf 3959808043) (lf 3959808043)) (node (lf 1071978770998050958) (lf 8560172037099036901396) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16577650871) (lf 963877534318641198)))) (node (node (node (node (lf 1204357) (lf 927848737836482614) (lf 1204357) (lf 1204357)) (node (lf 11142328850567594852366) (lf 7527136373262611120182) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089990970752647314) (lf 6789167522324991524902) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 136905641238713)) (node (node (lf 5301739535) (lf 8855139796094808195088) (lf 5301739535) (lf 5301739535)) (node (lf 101717107957911) (lf 14965768204) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191345281055680184474) (lf 945853785531105330) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8658034753)) (node (node (lf 12416458901) (lf 85767544438812) (lf 12416458901) (lf 12416458901)) (node (lf 8389107741) (lf 9002920909869565952008) (lf 8389107741) (lf 8389107741)) (node (lf 15638241477) (lf 9002920942854914785348) (lf 15638241477) (lf 15638241477)) (lf 3490133)) (node (node (lf 1564815) (lf 864793387331960872) (lf 1564815) (lf 1564815)) (node (lf 129206509478091) (lf 111057922768908) (lf 129206509478091) (lf 129206509478091)) (lf 140753663541480) (lf 1116982327450206224))) (node (node (node (lf 1409392645) (lf 1080971125435793466) (lf 1409392645) (lf 1409392645)) (node (lf 16107700398) (lf 1135009369000935482) (lf 16107700398) (lf 16107700398)) (node (lf 64327403610133) (lf 990883183661121574) (lf 64327403610133) (lf 64327403610133)) (lf 8255135803)) (node (node (lf 1204243) (lf 7527082309176361648144) (lf 1204243) (lf 1204243)) (node (lf 66524279136297) (lf 1044909887320064008) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241755165) (lf 7969876246530466807864) (lf 6241755165) (lf 6241755165)) (lf 3375377)) (node (node (lf 3959660571) (lf 837755298235498524) (lf 3959660571) (lf 3959660571)) (node (lf 1153027620231119008) (lf 882786895388639244) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1908841) (lf 7969939304621831503942) (lf 1908841) (lf 1908841)) (lf 3195235)) (node (node (lf 1466531) (lf 113255335444520) (lf 1466531) (lf 1466531)) (node (lf 51132458688581) (lf 7748380189865518874644) (lf 51132458688581) (lf 51132458688581)) (lf 66528305913909) (lf 963877533110681628))) (node (node (node (lf 13355786375) (lf 113260637093966) (lf 13355786375) (lf 13355786375)) (node (lf 8929061901273753084066) (lf 9150566950839874437184) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 119311441748119) (lf 9003056034351061729318) (lf 119311441748119) (lf 119311441748119)) (lf 114852565098911132447113276)) (node (node (lf 46732801187861) (lf 7527136352371890192400) (lf 46732801187861) (lf 46732801187861)) (node (lf 33539064487979) (lf 7969741112153366380552) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 1044936275868319800) (lf 1827023) (lf 1827023)) (lf 3162407)) (node (node (lf 51131384569877) (lf 927827290783072284) (lf 51131384569877) (lf 51131384569877)) (node (lf 15369609413) (lf 891806189405683724) (lf 15369609413) (lf 15369609413)) (node (lf 8255266891) (lf 9002984000946279481426) (lf 8255266891) (lf 8255266891)) (lf 3187075)) (node (node (lf 8486322024707295297670) (lf 9150422829054728552500) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793849541) (lf 828743702544842772) (lf 121509793849541) (lf 121509793849541)) (lf 2023543) (lf 131952334995496))) (node (node (node (lf 1187977) (lf 981902379597906006) (lf 1187977) (lf 1187977)) (node (lf 7852171285) (lf 963883575726997582) (lf 7852171285) (lf 7852171285)) (node (lf 1777879) (lf 9003001993354556440618) (lf 1777879) (lf 1777879)) (lf 2105567)) (node (node (lf 1237139) (lf 981863889644453904) (lf 1237139) (lf 1237139)) (node (lf 68723839311931) (lf 828737105475076104) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990891) (lf 1044953867785797692) (lf 1990891) (lf 1990891)) (lf 3522881)) (node (node (lf 270359) (lf 819754091852234792) (lf 270359) (lf 270359)) (node (lf 14564253833) (lf 115454224334860) (lf 14564253833) (lf 14564253833)) (lf 16175194347) (lf 783715955024183312)) (node (node (lf 129205167022219) (lf 8855364995867386429492) (lf 129205167022219) (lf 129205167022219)) (node (lf 5302231057) (lf 9002902902068126203924) (lf 5302231057) (lf 5302231057)) (lf 66528306077753) (lf 1116988376039227438)))) (node (node (node (node (lf 1204359) (lf 981891933365026870) (lf 1204359) (lf 1204359)) (node (lf 16040452267) (lf 9150503894947532996662) (lf 16040452267) (lf 16040452267)) (node (lf 48933972369429) (lf 6789203551122010554406) (lf 48933972369429) (lf 48933972369429)) (lf 136904835801273)) (node (node (lf 11745239183) (lf 819734300642836496) (lf 11745239183) (lf 11745239183)) (node (lf 135801968418983) (lf 122610311200828) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 9002983983354093436978) (lf 1810525) (lf 1810525)) (lf 17249050865)) (node (node (lf 14564139157) (lf 7527055294175667142684) (lf 14564139157) (lf 14564139157)) (node (lf 516143) (lf 9002956938666584981512) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 945863681135755332) (lf 7047274567) (lf 7047274567)) (lf 3359067)) (node (node (lf 270365) (lf 918839882200645672) (lf 270365) (lf 270365)) (node (lf 129206375243915) (lf 1098993765584617484) (lf 129206375243915) (lf 129206375243915)) (lf 16443662547) (lf 89620666974236))) (node (node (node (lf 4630683653) (lf 927847087293972544) (lf 4630683653) (lf 4630683653)) (node (lf 16107700368) (lf 9298276008120105762874) (lf 16107700368) (lf 16107700368)) (node (lf 64327135043605) (lf 7748515307749944885286) (lf 64327135043605) (lf 64327135043605)) (lf 16980598971)) (node (node (lf 10134659219) (lf 8043591143241168617488) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023593) (lf 7231790284410349322248) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718491165) (lf 9002893914660080746552) (lf 68725718491165) (lf 68725718491165)) (lf 3326229)) (node (node (lf 10537361547) (lf 7527136358968959959068) (lf 10537361547) (lf 10537361547)) (node (lf 614467) (lf 1098959680723648524) (lf 614467) (lf 614467)) (node (lf 13282196226605860044840) (lf 990900776921169990) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3309929)) (node (node (lf 1315106070263562244) (lf 117653516222504) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 51132458688525) (lf 6789167512429386874900) (lf 51132458688525) (lf 51132458688525)) (lf 136905641320629) (lf 1135014318951071772))) (node (node (node (lf 13355901063) (lf 981897981551394894) (lf 13355901063) (lf 13355901063)) (node (lf 1482805) (lf 8855365009061525962828) (lf 1482805) (lf 1482805)) (node (lf 135804116164759) (lf 828755797172748330) (lf 135804116164759) (lf 135804116164759)) (lf 1153060609606975708)) (node (node (lf 10182981059645083369476) (lf 9150449830861283524624) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 102816351084699) (lf 6789167505832317108232) (lf 102816351084699) (lf 102816351084699)) (node (lf 942183) (lf 972885277557686332) (lf 942183) (lf 942183)) (lf 3359031)) (node (node (lf 85837127663781805736280076) (lf 963856087936303132) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12027736546106338197510) (lf 97860561813516) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250187) (lf 990910672525819992) (lf 16846250187) (lf 16846250187)) (lf 3416479)) (node (node (lf 31338833174537) (lf 864790090139303988) (lf 31338833174537) (lf 31338833174537)) (node (lf 14765629642) (lf 1044916484390223892) (lf 14765629642) (lf 14765629642)) (lf 16712130803) (lf 819750800632234030))) (node (node (node (lf 13624270987) (lf 1135026965952036954) (lf 13624270987) (lf 13624270987)) (node (lf 134702322573461) (lf 9150566958536455831630) (lf 134702322573461) (lf 134702322573461)) (node (lf 51133398278219) (lf 8117396152626348228658) (lf 51133398278219) (lf 51133398278219)) (lf 2056383)) (node (node (lf 12282159251) (lf 9150548910053085855760) (lf 12282159251) (lf 12282159251)) (node (lf 4094124061) (lf 990866690986704904) (lf 4094124061) (lf 4094124061)) (node (lf 1990819) (lf 120953527566396) (lf 1990819) (lf 1990819)) (lf 3227973)) (node (node (lf 516111) (lf 927840484519739432) (lf 516111) (lf 516111)) (node (lf 15637979273) (lf 7248248844) (lf 15637979273) (lf 15637979273)) (lf 16040943823) (lf 864780748316999696)) (node (node (lf 1053944578863022218) (lf 1080962874132299828) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 925773) (lf 8117513229723985657876) (lf 925773) (lf 925773)) (lf 113643749955258445950943288) (lf 878304193998700596))))) (node (node (node (node (node (lf 90117) (lf 981891933230809140) (lf 90117) (lf 90117)) (node (lf 7315365931) (lf 8855419039062914973748) (lf 7315365931) (lf 7315365931)) (node (lf 50033618231379) (lf 8560262109091584475156) (lf 50033618231379) (lf 50033618231379)) (lf 136905775554793)) (node (node (lf 1946263563) (lf 6641530507245635469328) (lf 1946263563) (lf 1946263563)) (node (lf 134152566751380) (lf 1117012562409111636) (lf 134152566751380) (lf 134152566751380)) (node (lf 121510733439179) (lf 97863783120946) (lf 121510733439179) (lf 121510733439179)) (lf 9445859000902036996286)) (node (node (lf 10134659209) (lf 9298239956233342550032) (lf 10134659209) (lf 10134659209)) (node (lf 68723839311925) (lf 7969876220142187741192) (lf 68723839311925) (lf 68723839311925)) (node (lf 860261) (lf 7748524331441874059332) (lf 860261) (lf 860261)) (lf 3227975)) (node (node (lf 1564833) (lf 837769590141796392) (lf 1564833) (lf 1564833)) (node (lf 127557845958792) (lf 107759387836428) (lf 127557845958792) (lf 127557845958792)) (lf 8855513644349823500462) (lf 927848735286345744))) (node (node (node (lf 1597579) (lf 918841538850160698) (lf 1597579) (lf 1597579)) (node (lf 131403384938639) (lf 864793388674187322) (lf 131403384938639) (lf 131403384938639)) (node (lf 46734814781461) (lf 8560090982201348735014) (lf 46734814781461) (lf 46734814781461)) (lf 9445854497302006923448)) (node (node (lf 13892706439) (lf 79170474672144) (lf 13892706439) (lf 13892706439)) (node (lf 9076653868811560468630) (lf 765686706262343688) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605909) (lf 945857082320977976) (lf 68725718605909) (lf 68725718605909)) (lf 3187075)) (node (node (lf 828750302433935496) (lf 9150395794262824747036) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1581121) (lf 990866692060708872) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 9002983993249698086980) (lf 15638257863) (lf 15638257863)) (lf 3408225)) (node (node (lf 10805813393) (lf 1135012667535654952) (lf 10805813393) (lf 10805813393)) (node (lf 8634004080183119200394) (lf 120953527566348) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16846315699) (lf 819744752848519196))) (node (node (node (lf 107762072748165) (lf 112161125466188) (lf 107762072748165) (lf 107762072748165)) (node (lf 100617462112403) (lf 9298077853035035983936) (lf 100617462112403) (lf 100617462112403)) (node (lf 48934106587159) (lf 7969939287029645459494) (lf 48934106587159) (lf 48934106587159)) (lf 16846119099)) (node (node (lf 14161207443) (lf 9150404794865009737744) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 8117233999950018412552) (lf 16711622839) (lf 16711622839)) (node (lf 138553297944780) (lf 945857084065988664) (lf 138553297944780) (lf 138553297944780)) (lf 3359007)) (node (node (lf 12550627467) (lf 7600977378459460927516) (lf 12550627467) (lf 12550627467)) (node (lf 1728707) (lf 891803990382395404) (lf 1728707) (lf 1728707)) (node (lf 136905372803301) (lf 972888577434910794) (lf 136905372803301) (lf 136905372803301)) (lf 3277173)) (node (node (lf 10847144912192706764806) (lf 1117024657037197352) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 7315628109) (lf 7969795161945964691476) (lf 7315628109) (lf 7315628109)) (lf 139104664461493) (lf 107214866432040))) (node (node (node (lf 1188959098322862084) (lf 1135020366734786638) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7852171315) (lf 1080976068271833164) (lf 7852171315) (lf 7852171315)) (node (lf 9076798001593970114710) (lf 1098971775351881770) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1056887)) (node (node (lf 12147990677) (lf 8855355968876922372112) (lf 12147990677) (lf 12147990677)) (node (lf 1126004372998078634) (lf 8117369107938839773192) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990885) (lf 111057922768956) (lf 1990885) (lf 1990885)) (lf 3506491)) (node (node (lf 87971467575444) (lf 9150548916650155622428) (lf 87971467575444) (lf 87971467575444)) (node (lf 15503909063) (lf 990893079265738764) (lf 15503909063) (lf 15503909063)) (lf 7584194637) (lf 3383707)) (node (node (lf 7046766601) (lf 9298023803242437673012) (lf 7046766601) (lf 7046766601)) (node (lf 113813078204559) (lf 7748515297854340235284) (lf 113813078204559) (lf 113813078204559)) (lf 16577880247) (lf 927848737299611694)))) (node (node (node (node (lf 9518817189505810874372) (lf 1135014320561684532) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 892941) (lf 9298239976024551850036) (lf 892941) (lf 892941)) (node (lf 1089990970954113218) (lf 9003001981259928535060) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 141303956283625)) (node (node (lf 5167620109) (lf 7600761199080276983824) (lf 5167620109) (lf 5167620109)) (node (lf 93696104730989123407855638) (lf 1135043453861691476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407855771) (lf 7969939293626715226162) (lf 138003407855771) (lf 138003407855771)) (lf 8658067521)) (node (node (lf 14563860617) (lf 837755296490520604) (lf 14563860617) (lf 14563860617)) (node (lf 4094074909) (lf 891787500258377736) (lf 4094074909) (lf 4094074909)) (node (lf 958565) (lf 7748542345840383574084) (lf 958565) (lf 958565)) (lf 3244369)) (node (node (lf 1826971) (lf 1080963973643681832) (lf 1826971) (lf 1826971)) (node (lf 99740291179273090748661770) (lf 972888576092618764) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7584194665) (lf 981891930814890000))) (node (node (node (lf 1409359877) (lf 963877535123947578) (lf 1409359877) (lf 1409359877)) (node (lf 16174669969) (lf 8855364999165921312826) (lf 16174669969) (lf 16174669969)) (node (lf 51133264076821) (lf 828753598149492774) (lf 51133264076821) (lf 51133264076821)) (lf 8389615675)) (node (node (lf 1140957193) (lf 6641611572038928285712) (lf 1140957193) (lf 1140957193)) (node (lf 66524279136309) (lf 891787497707765768) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389369941) (lf 101162318004280) (lf 8389369941) (lf 8389369941)) (lf 3211529)) (node (node (lf 972878685320429704) (lf 9150404801462079504412) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 11806492703664705568800) (lf 1098953083654602760) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781959) (lf 9003056050843736145988) (lf 16577781959) (lf 16577781959)) (lf 3514795)) (node (node (lf 12953329809) (lf 1080976068271767592) (lf 12953329809) (lf 12953329809)) (node (lf 5167996997) (lf 134148204101644) (lf 5167996997) (lf 5167996997)) (lf 68727597867093) (lf 918841536836894748))) (node (node (node (lf 9597689991) (lf 1080976073842098252) (lf 9597689991) (lf 9597689991)) (node (lf 102816619585683) (lf 1080969471202066496) (lf 102816619585683) (lf 102816619585683)) (node (lf 12618104419557713690646) (lf 9002983976757023670310) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 114852675792889672658419772)) (node (node (lf 7748434236364146507923) (lf 8855274904083629555728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711688377) (lf 6272640657369000624136) (lf 16711688377) (lf 16711688377)) (node (lf 138553297830044) (lf 9002983986652628320312) (lf 138553297830044) (lf 138553297830044)) (lf 3260709)) (node (node (lf 1286173) (lf 8855355975473992138780) (lf 1286173) (lf 1286173)) (node (lf 11953940561512599404548) (lf 828755793682972684) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1117024664621465828) (lf 1044946171472969802) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3449251)) (node (node (lf 1035927981531652258) (lf 7084369478396991160372) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51132458639373) (lf 7231952420594004721684) (lf 51132458639373) (lf 51132458639373)) (lf 1117027414004498612) (lf 13086916648))) (node (node (node (lf 9731907719) (lf 131954482479188) (lf 9731907719) (lf 9731907719)) (node (lf 7852204085) (lf 9298140910026889052236) (lf 7852204085) (lf 7852204085)) (node (lf 8120901719) (lf 945849387484594218) (lf 8120901719) (lf 8120901719)) (lf 2105595)) (node (node (lf 3691175955) (lf 8855364976076177129488) (lf 3691175955) (lf 3691175955)) (node (lf 35738222026805) (lf 7748461248061741924360) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990887) (lf 115455969345596) (lf 1990887) (lf 1990887)) (lf 3408193)) (node (node (lf 120956816408724) (lf 9298275991627431346204) (lf 120956816408724) (lf 120956816408724)) (node (lf 15637995717) (lf 107756703416332) (lf 15637995717) (lf 15637995717)) (lf 7584211023) (lf 878287698908119056)) (node (node (lf 102816082649227) (lf 9150503893848021368884) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998018190) (lf 882786898073387028) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 9150697582724241866934) (lf 981891932828155950)))) (node (node (node (node (lf 1335429) (lf 107214598209590) (lf 1335429) (lf 1335429)) (node (lf 11142328850567594819598) (lf 7600923349557583544374) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51133264076883) (lf 765703200144965670) (lf 51133264076883) (lf 51133264076883)) (lf 136905641107641)) (node (node (lf 5301985295) (lf 9150287701274697891856) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669491) (lf 14966161420) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675162) (lf 8117540267814424346674) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1056881)) (node (node (lf 14563942549) (lf 981870486713860124) (lf 14563942549) (lf 14563942549)) (node (lf 532543) (lf 7969939270536971042824) (lf 532543) (lf 532543)) (node (lf 16443547845) (lf 7969939303522319876164) (lf 16443547845) (lf 16443547845)) (lf 3408215)) (node (node (lf 8191210140627507527822) (lf 102260219002920) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 113813212455051) (lf 1098989367538040844) (lf 113813212455051) (lf 113813212455051)) (lf 7718199347) (lf 1116999919636250640))) (node (node (node (lf 106501) (lf 1135009371618508858) (lf 106501) (lf 106501)) (node (lf 16107552912) (lf 8855401027962940342330) (lf 16107552912) (lf 16107552912)) (node (lf 64327672045637) (lf 1044926379994873894) (lf 64327672045637) (lf 64327672045637)) (lf 16980599027)) (node (node (lf 3422724115) (lf 7600869285471334072336) (lf 3422724115) (lf 3422724115)) (node (lf 35737953542185) (lf 74774038544392) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369885) (lf 8117450199120411656248) (lf 8389369885) (lf 8389369885)) (lf 3408145)) (node (node (lf 6107144219) (lf 8855274910680699322396) (lf 6107144219) (lf 6107144219)) (node (lf 1597507) (lf 945837291111350284) (lf 1597507) (lf 1597507)) (node (lf 66528037642281) (lf 8117513257211776352326) (lf 66528037642281) (lf 66528037642281)) (lf 3309923)) (node (node (lf 434217) (lf 1080977167783411752) (lf 434217) (lf 434217)) (node (lf 59928551710789) (lf 7969741118750436147220) (lf 59928551710789) (lf 59928551710789)) (lf 68727329169461) (lf 981891931620196380))) (node (node (node (lf 11208351879) (lf 113262784577614) (lf 11208351879) (lf 11208351879)) (node (lf 8929043885775664726162) (lf 9298276011418640646208) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804250415303) (lf 801734196187250730) (lf 135804250415303) (lf 135804250415303)) (lf 114852675792886373586534460)) (node (node (lf 10182836931262867980292) (lf 7600923328666862616592) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 94905178124558541550665770) (lf 8117315064743311228936) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 761945) (lf 9003056044246666379320) (lf 761945) (lf 761945)) (lf 3359023)) (node (node (lf 51131384569869) (lf 8855364982673246896156) (lf 51131384569869) (lf 51131384569869)) (node (lf 13758931077) (lf 972870983906312204) (lf 13758931077) (lf 13758931077)) (node (lf 7181262891) (lf 9003002015344788996178) (lf 7181262891) (lf 7181262891)) (lf 3219847)) (node (node (lf 3825541159) (lf 9297996781644673400884) (lf 3825541159) (lf 3825541159)) (node (lf 120960038027460) (lf 9002839851673342902292) (lf 120960038027460) (lf 120960038027460)) (lf 8121147479) (lf 136350381572136))) (node (node (node (lf 5033271307) (lf 1080981571400237142) (lf 5033271307) (lf 5033271307)) (node (lf 93091568025198314593337364) (lf 1080977167783460942) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711885015) (lf 1044928579286925354) (lf 16711885015) (lf 16711885015)) (lf 2105535)) (node (node (lf 1237127) (lf 1080943082922999824) (lf 1237127) (lf 1237127)) (node (lf 4094124085) (lf 9002839845076273135624) (lf 4094124085) (lf 4094124085)) (node (lf 1925315) (lf 118754504278076) (lf 1925315) (lf 1925315)) (lf 3547567)) (node (node (lf 221207) (lf 837768490630152232) (lf 221207) (lf 221207)) (node (lf 15637995657) (lf 118753161871372) (lf 15637995657) (lf 15637995657)) (lf 16175194343) (lf 878301992559493136)) (node (node (lf 837765199679471754) (lf 9150512901047276126260) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 925775) (lf 7748542319452104507412) (lf 925775) (lf 925775)) (lf 66528305946681) (lf 1135002774548742190)))) (node (node (node (node (lf 1335431) (lf 1080971125167358006) (lf 1335431) (lf 1335431)) (node (lf 11745419407) (lf 9150512902146787754038) (lf 11745419407) (lf 11745419407)) (node (lf 51132995625029) (lf 801731997163995174) (lf 51132995625029) (lf 51132995625029)) (lf 9445854497302812360920)) (node (node (lf 13892722831) (lf 837748699420753936) (lf 13892722831) (lf 13892722831)) (node (lf 7010591510958326464662) (lf 14966161468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869909) (lf 8560280139982768406578) (lf 6241869909) (lf 6241869909)) (lf 17249050817)) (node (node (lf 12416458889) (lf 6862999529118679597084) (lf 12416458889) (lf 12416458889)) (node (lf 1581247) (lf 8117540244724680163336) (lf 1581247) (lf 1581247)) (node (lf 7047274535) (lf 9002956971651933814852) (lf 7047274535) (lf 7047274535)) (lf 3391835)) (node (node (lf 4362346513) (lf 927847081589604392) (lf 4362346513) (lf 4362346513)) (node (lf 129207314800843) (lf 1044953867785797644) (lf 129207314800843) (lf 129207314800843)) (lf 16443662515) (lf 783715955829489692))) (node (node (node (lf 565253) (lf 927848738507571264) (lf 565253) (lf 565253)) (node (lf 32439284441139) (lf 7600977398250670227520) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762974726248130400632900) (lf 7969876236634862157862) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16846315739)) (node (node (lf 10403094675) (lf 8855247882485865283600) (lf 10403094675) (lf 10403094675)) (node (lf 106115288719541) (lf 7305577260705321746440) (lf 106115288719541) (lf 106115288719541)) (node (lf 139103053766861) (lf 909828287046959160) (lf 139103053766861) (lf 139103053766861)) (lf 3375389)) (node (node (lf 12550643867) (lf 7600923335263932383260) (lf 12550643867) (lf 12550643867)) (node (lf 680003) (lf 765703198936973324) (lf 680003) (lf 680003)) (node (lf 13282196226605860028456) (lf 9003002008747719229510) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3342697)) (node (node (lf 1368103) (lf 136347495596072) (lf 1368103) (lf 1368103)) (node (lf 59928551710733) (lf 765693307761541140) (lf 59928551710733) (lf 59928551710733)) (lf 139104664576181) (lf 95668450738216))) (node (node (node (lf 13356032135) (lf 1080977171206242382) (lf 13356032135) (lf 13356032135)) (node (lf 3825639475) (lf 9150512914241415659596) (lf 3825639475) (lf 3825639475)) (node (lf 9076798002144061571270) (lf 882798990016872490) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140754468946164)) (node (node (lf 10182981059645553156100) (lf 9298023783451228373008) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 138001260109995) (lf 8560054936911655288840) (lf 138001260109995) (lf 138001260109995)) (node (lf 942187) (lf 990899676335603772) (lf 942187) (lf 942187)) (lf 3424567)) (node (node (lf 85837127663780156267462668) (lf 981870486714220572) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12027736550504384708614) (lf 101159096745996) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250155) (lf 9003002018643323879512) (lf 16846250155) (lf 16846250155)) (lf 3441021)) (node (node (lf 57728185999399) (lf 7896071253637961613364) (lf 57728185999399) (lf 57728185999399)) (node (lf 120960038027460) (lf 81371108704276) (lf 120960038027460) (lf 120960038027460)) (lf 16712130791) (lf 878301994572759086))) (node (node (node (lf 11476885643) (lf 1117024662070427760) (lf 11476885643) (lf 11476885643)) (node (lf 134702591025301) (lf 981902372551442516) (lf 134702591025301) (lf 134702591025301)) (node (lf 12765696388745191374922) (lf 8560118010396182773810) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 2023663)) (node (node (lf 14429642899) (lf 9298122862643030704144) (lf 14429642899) (lf 14429642899)) (node (lf 8389107771) (lf 1044909887320457224) (lf 8389107771) (lf 8389107771)) (node (lf 8929278100447367282850) (lf 1098999263142838332) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293509)) (node (node (lf 10551816850932691550222) (lf 98961684070440) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 15638143113) (lf 134148203708428) (lf 15638143113) (lf 15638143113)) (lf 16040943791) (lf 878307490117713936)) (node (node (lf 8633913991695749628042) (lf 1116991671688134708) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 630801) (lf 8560235087493820203028) (lf 630801) (lf 630801)) (lf 113643749955258445950812216) (lf 918841538447507508))))) (node (node (node (node (node (lf 155653) (lf 1116991674574110772) (lf 155653) (lf 155653)) (node (lf 7315218445) (lf 9150566944242804670516) (lf 7315218445) (lf 7315218445)) (node (lf 133605361377491) (lf 972858890620960788) (lf 133605361377491) (lf 133605361377491)) (lf 136905775554777)) (node (node (lf 1946296333) (lf 6862891436130552741904) (lf 1946296333) (lf 1946296333)) (node (lf 134152768102548) (lf 1135026961187029076) (lf 134152768102548) (lf 134152768102548)) (node (lf 138003542139091) (lf 1098976173398392882) (lf 138003542139091) (lf 138003542139091)) (lf 8658067577)) (node (node (lf 12416376981) (lf 9298275985030361579536) (lf 12416376981) (lf 12416376981)) (node (lf 4362575901) (lf 8117450172732132589576) (lf 4362575901) (lf 4362575901)) (node (lf 7315693637) (lf 7969885260326791331908) (lf 7315693637) (lf 7315693637)) (lf 3342663)) (node (node (lf 1269911) (lf 864791188308672552) (lf 1269911) (lf 1269911)) (node (lf 127557845942408) (lf 1098986069003108364) (lf 127557845942408) (lf 127557845942408)) (lf 1974385) (lf 89619862028304))) (node (node (node (lf 1597587) (lf 927843788759089210) (lf 1597587) (lf 1597587)) (node (lf 8781505959233624260750) (lf 9150449853951027707962) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158293) (lf 7231952430489609371686) (lf 64327135158293) (lf 64327135158293)) (lf 9445854496202495295672)) (node (node (lf 13892968591) (lf 1080943082922639376) (lf 13892968591) (lf 13892968591)) (node (lf 1515577) (lf 828737101985054728) (lf 1515577) (lf 1515577)) (node (lf 51133398294557) (lf 972878680487854136) (lf 51133398294557) (lf 51133398294557)) (lf 3195139)) (node (node (lf 972865490509791368) (lf 9297969746852769595420) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11806492703664705601592) (lf 9003001974662858768392) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638257831) (lf 990899677409542212) (lf 15638257831) (lf 15638257831)) (lf 3440993)) (node (node (lf 12953329821) (lf 927853678659469352) (lf 12953329821) (lf 12953329821)) (node (lf 8634058123378647646346) (lf 1098999263142838284) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16309182643) (lf 837759151358033948))) (node (node (node (lf 2617319431) (lf 112163272949836) (lf 2617319431) (lf 2617319431)) (node (lf 133602945179827) (lf 927847081992372288) (lf 133602945179827) (lf 133602945179827)) (node (lf 12618104419557713788998) (lf 9002956955159259398182) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 9298289549712696230074)) (node (node (lf 12013756563) (lf 9297978747454954586128) (lf 12013756563) (lf 12013756563)) (node (lf 12953526453) (lf 8559955857719852957704) (lf 12953526453) (lf 12953526453)) (node (lf 121510666272924) (lf 9002956965054864048184) (lf 121510666272924) (lf 121510666272924)) (lf 3408159)) (node (node (lf 14698111115) (lf 918820091528314908) (lf 14698111115) (lf 14698111115)) (node (lf 1613893) (lf 909818389160312844) (lf 1613893) (lf 1613893)) (node (lf 16175145189) (lf 9002983996548232970314) (lf 16175145189) (lf 16175145189)) (lf 3252619)) (node (node (lf 100617059360903) (lf 1135039055815114792) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241755149) (lf 8560090972305744085012) (lf 6241755149) (lf 6241755149)) (lf 1135043461982863588) (lf 112163272884264))) (node (node (node (lf 9740061023700435124228) (lf 1135020368882270286) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4094107701) (lf 1117004865827668044) (lf 4094107701) (lf 4094107701)) (node (lf 1777753) (lf 882798992701292586) (lf 1777753) (lf 1777753)) (lf 1007735)) (node (node (lf 12147925125) (lf 9150503874056812068880) (lf 12147925125) (lf 12147925125)) (node (lf 1126004372998078618) (lf 9002812823478508863496) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876163) (lf 972892974139195452) (lf 1876163) (lf 1876163)) (lf 3522875)) (node (node (lf 990879889489084564) (lf 9298140883638609985564) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14430036103) (lf 1044936275599491084) (lf 14430036103) (lf 14430036103)) (lf 8389501005) (lf 3506559)) (node (node (lf 57728185999369) (lf 7600977391653600460852) (lf 57728185999369) (lf 57728185999369)) (node (lf 1071978770998051014) (lf 7969876226739257507860) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16577781975) (lf 95668451049518)))) (node (node (node (node (lf 1106053) (lf 918841538581725238) (lf 1106053) (lf 1106053)) (node (lf 7315365901) (lf 9298276004821570879540) (lf 7315365901) (lf 7315365901)) (node (lf 981902380672499858) (lf 9003056024455457079316) (lf 981902380672499858) (lf 981902380672499858)) (lf 141303956283609)) (node (node (lf 1171471) (lf 702640712344371216) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 9298276037806919712880) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407790235) (lf 8117513246216660074546) (lf 138003407790235) (lf 138003407790235)) (lf 8658034801)) (node (node (lf 14564139159) (lf 864776894657396764) (lf 14564139159) (lf 14564139159)) (node (lf 8389107765) (lf 9002902895471056437256) (lf 8389107765) (lf 8389107765)) (node (lf 827461) (lf 8117477227315245695044) (lf 827461) (lf 827461)) (lf 3342673)) (node (node (lf 1237135) (lf 1116992771199516712) (lf 1237135) (lf 1237135)) (node (lf 99740291233316286277107722) (lf 990902974870536204) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16175194345) (lf 1080953530431176720))) (node (node (node (lf 73733) (lf 981891933633462330) (lf 73733) (lf 73733)) (node (lf 16174817425) (lf 9150512904345811009594) (lf 16174817425) (lf 16174817425)) (node (lf 64327403610181) (lf 9002839861568947552294) (lf 64327403610181) (lf 64327403610181)) (lf 8255332443)) (node (node (lf 10035172900632860393480) (lf 6862999522521609830416) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35737953558569) (lf 909801896485683208) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241820701) (lf 1098979471933276216) (lf 6241820701) (lf 6241820701)) (lf 3293449)) (node (node (lf 972878685320413320) (lf 7084387479601361141788) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12953526433) (lf 828743699054886924) (lf 12953526433) (lf 12953526433)) (node (lf 16577781927) (lf 1098986069003436100) (lf 16577781927) (lf 16577781927)) (lf 3539297)) (node (node (lf 1368227) (lf 1117004865827602472) (lf 1368227) (lf 1368227)) (node (lf 7315497035) (lf 6567788569145960087572) (lf 7315497035) (lf 7315497035)) (lf 68727597867061) (lf 927848736091652124))) (node (node (node (lf 10134560903) (lf 1117004870861127756) (lf 10134560903) (lf 10134560903)) (node (lf 133603213598867) (lf 1116998268757901376) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311441748167) (lf 8560280133385698639910) (lf 119311441748167) (lf 119311441748167)) (lf 114852675792889672658288700)) (node (node (lf 1220629) (lf 9150422809263519252496) (lf 1220629) (lf 1220629)) (node (lf 1116998273120780468) (lf 6789149491433807593480) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1827035) (lf 8560280143281303289912) (lf 1827035) (lf 1827035)) (lf 3309861)) (node (node (lf 33537050976269) (lf 9150503880653881835548) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940565910645915652) (lf 93462515236876) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 8117540285406610391122) (lf 1925227) (lf 1925227)) (lf 3506553)) (node (node (lf 1035923583015338118) (lf 9150404814656219037748) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551661581) (lf 7748461254658811691028) (lf 59928551661581) (lf 59928551661581)) (lf 1135041812513980596) (lf 117660831105064))) (node (node (node (lf 1122439) (lf 136352529055828) (lf 1122439) (lf 1122439)) (node (lf 4094074901) (lf 9150666036628746534988) (lf 4094074901) (lf 4094074901)) (node (lf 8120901717) (lf 972870985248866346) (lf 8120901717) (lf 8120901717)) (lf 2105591)) (node (node (lf 5838659591) (lf 9150512881256066826256) (lf 5838659591) (lf 5838659591)) (node (lf 4362575931) (lf 8117396129536604045320) (lf 4362575931) (lf 4362575931)) (node (lf 1892547) (lf 1098993765584617532) (lf 1892547) (lf 1892547)) (lf 3440961)) (node (node (lf 120957017759892) (lf 918829986595848232) (lf 120957017759892) (lf 120957017759892)) (node (lf 13356277897) (lf 108856349261836) (lf 13356277897) (lf 13356277897)) (lf 7584210991) (lf 89619861667856)) (node (node (lf 129205167055019) (lf 9298077846437966217268) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092016033906830) (lf 9002893894868871446548) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2039929) (lf 1080959579020197934)))) (node (node (node (node (lf 1597573) (lf 963870386754863158) (lf 1597573) (lf 1597573)) (node (lf 11745452199) (lf 9150449851752004452406) (lf 11745452199) (lf 11745452199)) (node (lf 48933972369477) (lf 8560054953404329705510) (lf 48933972369477) (lf 48933972369477)) (lf 141303956185305)) (node (node (lf 9731956875) (lf 9297861653864642740240) (lf 9731956875) (lf 9731956875)) (node (lf 101717107859607) (lf 860288695038050342) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 8560262125584258891826) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1056833)) (node (node (lf 12416360585) (lf 1116978477548240924) (lf 12416360585) (lf 12416360585)) (node (lf 516155) (lf 8117513223126915891208) (lf 516155) (lf 516155)) (node (lf 134155989721284) (lf 8117513256112264724548) (lf 134155989721284) (lf 134155989721284)) (lf 3424599)) (node (node (lf 2214830097) (lf 1116994970222805032) (lf 2214830097) (lf 2214830097)) (node (lf 129207314784459) (lf 972892974139195404) (lf 129207314784459) (lf 129207314784459)) (lf 16577896691) (lf 1134996725959720976))) (node (node (node (lf 4630618117) (lf 1135014320964337722) (lf 4630618117) (lf 4630618117)) (node (lf 131954281660560) (lf 8855419042361449857082) (lf 131954281660560) (lf 131954281660560)) (node (lf 51132995510293) (lf 91266713354278) (lf 51132995510293) (lf 51132995510293)) (lf 16980599019)) (node (node (lf 5570207763) (lf 810727103401459728) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023605) (lf 6789068426640514777096) (lf 66524816023605) (lf 66524816023605)) (node (lf 51132995575837) (lf 8560172056890246201400) (lf 51132995575837) (lf 51132995575837)) (lf 3457297)) (node (node (lf 6107389979) (lf 9150422815860589019164) (lf 6107389979) (lf 6107389979)) (node (lf 565315) (lf 990873288056143884) (lf 565315) (lf 565315)) (node (lf 13282160193960349040680) (lf 9002956972751445442630) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3178857)) (node (node (lf 335877) (lf 1117005965339246632) (lf 335877) (lf 335877)) (node (lf 42336231399437) (lf 8560036929110215540756) (lf 42336231399437) (lf 42336231399437)) (lf 112434528969722038816768052) (lf 1080971123422527516))) (node (node (node (lf 13355835527) (lf 963883580894396494) (lf 13355835527) (lf 13355835527)) (node (lf 8929061900174174208146) (lf 927853679062138956) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 119311441649815) (lf 7231952432688632627242) (lf 119311441649815) (lf 119311441649815)) (lf 139105067245789)) (node (node (lf 10182981046450943836164) (lf 864770298930003984) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 94905178124558541550665754) (lf 8560036922513145774088) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1585337443753328672) (lf 1098979471933669432) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3162419)) (node (node (lf 85837127537679366701088780) (lf 9150512887853136592924) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1026932878448541828) (lf 1044928579017981964) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040943819) (lf 1044950569519480914) (lf 16040943819) (lf 16040943819)) (lf 3375485)) (node (node (lf 2751782921) (lf 7527136372163099492404) (lf 2751782921) (lf 2751782921)) (node (lf 120960038027460) (lf 882786895388966932) (lf 120960038027460) (lf 120960038027460)) (lf 8121147447) (lf 138549404860456))) (node (node (node (lf 5033517067) (lf 1135024766928781398) (lf 5033517067) (lf 5033517067)) (node (lf 101716973740181) (lf 1117005965339295822) (lf 101716973740181) (lf 101716973740181)) (node (lf 2040025) (lf 828760191998033970) (lf 2040025) (lf 2040025)) (lf 2056439)) (node (node (lf 1499287) (lf 1116971880478834704) (lf 1499287) (lf 1499287)) (node (lf 33539064504349) (lf 882780298319200264) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925283) (lf 1098997064119550012) (lf 1925283) (lf 1925283)) (lf 3178821)) (node (node (lf 221199) (lf 864790088797028392) (lf 221199) (lf 221199)) (node (lf 15638143173) (lf 120952453562380) (lf 15638143173) (lf 15638143173)) (lf 16175194319) (lf 837759150552727568)) (node (node (lf 1053944579064422562) (lf 963869282075836468) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 647185) (lf 9002920916466635718676) (lf 647185) (lf 647185)) (lf 66527500640313) (lf 819754099167117364)))) (node (node (node (node (lf 1597575) (lf 1135007172595253302) (lf 1597575) (lf 1597575)) (node (lf 16040452263) (lf 1080963973643927606) (lf 16040452263) (lf 16040452263)) (node (lf 64327672045651) (lf 7748434242956652068902) (lf 64327672045651) (lf 64327672045651)) (lf 9445854497302812360888)) (node (node (lf 11745222795) (lf 864770297587630096) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925158) (lf 122610311331932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869901) (lf 9003001997752602951730) (lf 6241869901) (lf 6241869901)) (lf 17249018097)) (node (node (lf 14563942537) (lf 7084360458003596869660) (lf 14563942537) (lf 14563942537)) (node (lf 1564859) (lf 8560262102494514708488) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 8117540277710028996676) (lf 6912794663) (lf 6912794663)) (lf 3490139)) (node (node (lf 270353) (lf 105558753935400) (lf 270353) (lf 270353)) (node (lf 120410416439435) (lf 118754504278028) (lf 120410416439435) (lf 120410416439435)) (lf 16577880275) (lf 878297595318222876))) (node (node (node (lf 10000343173) (lf 1080971125838446656) (lf 10000343173) (lf 10000343173)) (node (lf 11289920813158069854226) (lf 918839882737614912) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 102762089264516544363790356) (lf 8560172046994641551398) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16846315707)) (node (node (lf 12013707411) (lf 9150395787665754980368) (lf 12013707411) (lf 12013707411)) (node (lf 12416639157) (lf 7453151213295266594824) (lf 12416639157) (lf 12416639157)) (node (lf 121510733389981) (lf 7969939296925250109496) (lf 121510733389981) (lf 121510733389981)) (lf 3391773)) (node (node (lf 14698127515) (lf 864776895999770652) (lf 14698127515) (lf 14698127515)) (node (lf 1614019) (lf 828753594659684364) (lf 1614019) (lf 1614019)) (node (lf 136905372803303) (lf 1044943972449714246) (lf 136905372803303) (lf 136905372803303)) (lf 3244397)) (node (node (lf 30239724216359) (lf 138546787287080) (lf 30239724216359) (lf 30239724216359)) (node (lf 6241755205) (lf 6789203541226405904404) (lf 6241755205) (lf 6241755205)) (lf 139104933028069) (lf 98966985670696))) (node (node (node (lf 7305658333200028598407) (lf 1080977173353726030) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339638579221) (lf 9298086866831360507980) (lf 31339638579221) (lf 31339638579221)) (node (lf 8191327264458147414166) (lf 990885382684377130) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140754468946140)) (node (node (lf 10537312403) (lf 7600977371862391160848) (lf 10537312403) (lf 10537312403)) (node (lf 138001260109979) (lf 765686710691774472) (lf 138001260109979) (lf 138001260109979)) (node (lf 13060808272824844976194) (lf 107759387836476) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3522871)) (node (node (lf 85837127663781805736230924) (lf 1080949679992766492) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14430101703) (lf 882806686598234124) (lf 14430101703) (lf 14430101703)) (node (lf 15772246187) (lf 9003056061838852423768) (lf 15772246187) (lf 15772246187)) (lf 3506557)) (node (node (lf 57727112241161) (lf 8043645206227906461748) (lf 57727112241161) (lf 57727112241161)) (node (lf 14765629636) (lf 1098959680723976212) (lf 14765629636) (lf 14765629636)) (lf 16712130775) (lf 837765199141748782))) (node (node (node (lf 13624369291) (lf 1135039060579942512) (lf 13624369291) (lf 13624369291)) (node (lf 101167217918100) (lf 1080981565829988436) (lf 101167217918100) (lf 101167217918100)) (node (lf 12765561280206010400794) (lf 9002839868166017318962) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 2023615)) (node (node (lf 12282159239) (lf 9150566924451595370512) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860061) (lf 74774038937608) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315726437) (lf 127550597431356) (lf 7315726437) (lf 7315726437)) (lf 3342661)) (node (node (lf 1319067) (lf 1080962874132037672) (lf 1319067) (lf 1319067)) (node (lf 127557845958852) (lf 909834881834975244) (lf 127557845958852) (lf 127557845958852)) (lf 16040911055) (lf 918823943845543952)) (node (node (lf 499755) (lf 1135006070466052148) (lf 499755) (lf 499755)) (node (lf 925713) (lf 945837292856688660) (lf 925713) (lf 925713)) (lf 113643491687329514818043960) (lf 927840490224205876))))) (node (node (node (node (node (lf 548869) (lf 1116999922052169780) (lf 548869) (lf 548869)) (node (lf 499725) (lf 9298140896832749518900) (lf 499725) (lf 499725)) (node (lf 120410953375891) (lf 9002983966861419020308) (lf 120410953375891) (lf 120410953375891)) (lf 136905775456473)) (node (node (lf 5167521805) (lf 7084252365015470014480) (lf 5167521805) (lf 5167521805)) (node (lf 1499191) (lf 1117024657037197396) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 9002893911361545863218) (lf 121510733439131) (lf 121510733439131)) (lf 8658067569)) (node (node (lf 14563860629) (lf 810733698323644444) (lf 14563860629) (lf 14563860629)) (node (lf 8389140541) (lf 882780301003620360) (lf 8389140541) (lf 8389140541)) (node (lf 893029) (lf 8117459212916736180292) (lf 893029) (lf 893029)) (lf 3162443)) (node (node (lf 1269903) (lf 918834384642424872) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 1044943972181000204) (lf 1663051) (lf 1663051)) (lf 62129856946281) (lf 107212048072720))) (node (node (node (lf 7158066364012550996100) (lf 927848738104918074) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12953444497) (lf 9298023806540972556346) (lf 12953444497) (lf 12953444497)) (node (lf 51133264076869) (lf 7969822193439333613606) (lf 51133264076869) (lf 51133264076869)) (lf 2056315)) (node (node (lf 7600842263877932630150) (lf 1116971880478474256) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35737953558581) (lf 74770817318920) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718605853) (lf 990893079265771576) (lf 68725718605853) (lf 68725718605853)) (lf 3219847)) (node (node (lf 972878685320429716) (lf 7084369465202851627036) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 96718788228421268288241696) (lf 1044909887589253128) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 9003002007648207601732) (lf 16040911047) (lf 16040911047)) (lf 3473761)) (node (node (lf 1319057) (lf 112155823800360) (lf 1319057) (lf 1319057)) (node (lf 8634058124478159274122) (lf 127550597431308) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 9224480056519836713138) (lf 878304192388087836))) (node (node (node (lf 4764803079) (lf 963882483530252364) (lf 4764803079) (lf 4764803079)) (node (lf 102816485367955) (lf 9150512907644345892928) (lf 102816485367955) (lf 102816485367955)) (node (lf 12617969311018801217558) (lf 8117540261217354580006) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 2072701)) (node (node (lf 14161240211) (lf 7084387473004291375120) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184565) (lf 666607518889443336) (lf 136902151184565) (lf 136902151184565)) (node (lf 138553297944732) (lf 8560262128882793775160) (lf 138553297944732) (lf 138553297944732)) (lf 3178789)) (node (node (lf 14698373275) (lf 7896125283639350624284) (lf 14698373275) (lf 14698373275)) (node (lf 11953940565911115702338) (lf 1044926379994693644) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16712016101) (lf 990902975944425546) (lf 16712016101) (lf 16712016101)) (lf 3375481)) (node (node (lf 127005338427527) (lf 1135043453861691432) (lf 127005338427527) (lf 127005338427527)) (node (lf 7315496973) (lf 9002812830075578630164) (lf 7315496973) (lf 7315496973)) (lf 9298276040563618513076) (lf 113260637044776))) (node (node (node (lf 1188972292462395396) (lf 117660831105108) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 33538930286613) (lf 1135019264605585484) (lf 33538930286613) (lf 33538930286613)) (node (lf 5973401685) (lf 891806191956049962) (lf 5973401685) (lf 5973401685)) (lf 1007727)) (node (node (lf 810733704834072708) (lf 9298077826646756917264) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1126004372998013082) (lf 828737102253850632) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876131) (lf 990907372917112892) (lf 1876131) (lf 1876131)) (lf 3350935)) (node (node (lf 990879889489084564) (lf 9150666010240467468316) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8486466157489704943750) (lf 101162317971468) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 110016824881924623630630988) (lf 3539327)) (node (node (lf 1400875) (lf 918833285667848244) (lf 1400875) (lf 1400875)) (node (lf 999912930287337614) (lf 8117450179329202356244) (lf 999912930287337614) (lf 999912930287337614)) (lf 16577781943) (lf 107214061338670)))) (node (node (node (node (lf 1138821) (lf 927841589735833654) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 8855274924974350483510) (lf 1433647) (lf 1433647)) (node (lf 1089988771729391762) (lf 1098959680724369428) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 136905641238745)) (node (node (lf 3154255887) (lf 7895909104260166680592) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957927) (lf 105014500835340) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675210) (lf 8560235103986494619698) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1056889)) (node (node (lf 10805747849) (lf 918820090991149084) (lf 10805747849) (lf 10805747849)) (node (lf 68723570810909) (lf 909801898767892488) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443580645) (lf 909834884116725828) (lf 16443580645) (lf 16443580645)) (lf 3424597)) (node (node (lf 1564823) (lf 1135007169977434152) (lf 1564823) (lf 1564823)) (node (lf 120410416455883) (lf 1044946171204288524) (lf 120410416455883) (lf 120410416455883)) (lf 17248952553) (lf 1080971122617221136))) (node (node (node (lf 4630585349) (lf 1080966176089964602) (lf 4630585349) (lf 4630585349)) (node (lf 12886327440) (lf 1080966172667183162) (lf 12886327440) (lf 12886327440)) (node (lf 48933972254741) (lf 972868784883204134) (lf 48933972254741) (lf 48933972254741)) (lf 8255266907)) (node (node (lf 87970662170760) (lf 7084360451406527102992) (lf 87970662170760) (lf 87970662170760)) (node (lf 66524816023607) (lf 990866690986311688) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369933) (lf 7748515317645549535288) (lf 8389369933) (lf 8389369933)) (lf 3326217)) (node (node (lf 1269787) (lf 7527109337371195686940) (lf 1269787) (lf 1269787)) (node (lf 17248559289) (lf 81367887151116) (lf 17248559289) (lf 17248559289)) (node (lf 15503777959) (lf 9002920943954426413126) (lf 15503777959) (lf 15503777959)) (lf 3162467)) (node (node (lf 1400995) (lf 1135019264605519912) (lf 1400995) (lf 1400995)) (node (lf 5167996941) (lf 7231871355800711905300) (lf 5167996941) (lf 5167996941)) (lf 66528306045013) (lf 107212853379100))) (node (node (node (lf 11208302727) (lf 1135019269370642508) (lf 11208302727) (lf 11208302727)) (node (lf 6863008549520194945170) (lf 1135012667535818816) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804250415315) (lf 1044926380263669798) (lf 135804250415315) (lf 135804250415315)) (lf 114852675792889672121417788)) (node (node (lf 46731190509587) (lf 9297996761853464100880) (lf 46731190509587) (lf 46731190509587)) (node (lf 1531963) (lf 747672308961034248) (lf 1531963) (lf 1531963)) (node (lf 1827031) (lf 9003002001051137835064) (lf 1827031) (lf 1827031)) (lf 3326245)) (node (node (lf 51129237020685) (lf 9298077833243826683932) (lf 51129237020685) (lf 51129237020685)) (node (lf 97926681115943859833552900) (lf 882798990016725004) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315742795) (lf 972892975481421906) (lf 7315742795) (lf 7315742795)) (lf 3539321)) (node (node (lf 1035927981061849222) (lf 7084387492795500675124) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59929625468941) (lf 8117396136133673811988) (lf 59929625468941) (lf 59929625468941)) (lf 1135043461982748852) (lf 119859854393384))) (node (node (node (lf 1122437) (lf 138551552344148) (lf 1122437) (lf 1122437)) (node (lf 7852236853) (lf 9298276018015710412876) (lf 7852236853) (lf 7852236853)) (node (lf 16711885015) (lf 990885383758381098) (lf 16711885015) (lf 16711885015)) (lf 2105583)) (node (node (lf 5838921751) (lf 963849490866536464) (lf 5838921751) (lf 5838921751)) (node (lf 35738222026781) (lf 8560117987306438590472) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892515) (lf 990910671452045372) (lf 1892515) (lf 1892515)) (lf 3506497)) (node (node (lf 270363) (lf 1116988373152940072) (lf 270363) (lf 270363)) (node (lf 15638143175) (lf 111055640952844) (lf 15638143175) (lf 15638143175)) (lf 7449731119) (lf 107212047712272)) (node (node (lf 129204361715851) (lf 927840484922605620) (lf 129204361715851) (lf 129204361715851)) (node (lf 647245) (lf 7748524305053594992660) (lf 647245) (lf 647245)) (lf 66528306077785) (lf 1080971124630487086)))) (node (node (node (node (lf 1138823) (lf 963877534855512118) (lf 1138823) (lf 1138823)) (node (lf 11745452175) (lf 918834385179476022) (lf 11745452175) (lf 11745452175)) (node (lf 64327403610195) (lf 765703203366191142) (lf 64327403610195) (lf 64327403610195)) (lf 141303956185273)) (node (node (lf 9731956871) (lf 810727101253877776) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669479) (lf 105014501408806) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 972875383295377458) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17249050873)) (node (node (lf 14563844233) (lf 1134992876326158364) (lf 14563844233) (lf 14563844233)) (node (lf 516151) (lf 8560235080896750436360) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 8560235113882099269700) (lf 1892455) (lf 1892455)) (lf 3490135)) (node (node (lf 4362346525) (lf 1135009369000722472) (lf 4362346525) (lf 4362346525)) (node (lf 120410282221707) (lf 990907372917112844) (lf 120410282221707) (lf 120410282221707)) (lf 16846332147) (lf 1135014318145765392))) (node (node (node (lf 172037) (lf 918841539252813888) (lf 172037) (lf 172037)) (node (lf 131954281660560) (lf 9298239979323086733370) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327672045589) (lf 1098969576328626214) (lf 64327672045589) (lf 64327672045589)) (lf 16980599003)) (node (node (lf 5570453523) (lf 7896017190651223769104) (lf 5570453523) (lf 5570453523)) (node (lf 66524279119913) (lf 666607515668217864) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718556701) (lf 882806689282687032) (lf 68725718556701) (lf 68725718556701)) (lf 3277077)) (node (node (lf 10537361555) (lf 9297996768450533867548) (lf 10537361555) (lf 10537361555)) (node (lf 581699) (lf 81371108376588) (lf 581699) (lf 581699)) (node (lf 13282196222757368004648) (lf 9002983994349209714758) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3211625)) (node (node (lf 827433) (lf 1135020364117164072) (lf 827433) (lf 827433)) (node (lf 59929625469003) (lf 9002758786880050085908) (lf 59929625469003) (lf 59929625469003)) (lf 139104933028083) (lf 1134996726765027356))) (node (node (node (lf 11208417415) (lf 963883583041880142) (lf 11208417415) (lf 11208417415)) (node (lf 8929061901273685835922) (lf 7896134317226884448332) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116164807) (lf 8560118005998136262698) (lf 135804116164807) (lf 135804116164807)) (lf 141304224719069)) (node (node (lf 10182981059645553156114) (lf 8855301925681393827856) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 94905178124558541550600218) (lf 747672312182259720) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843877) (lf 945863679390810172) (lf 843877) (lf 843877)) (lf 3375413)) (node (node (lf 85837127663781805736280084) (lf 9298086840443081441308) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 93465736462348) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 9003056058540317540434) (lf 16040943787) (lf 16040943787)) (lf 3391869)) (node (node (lf 7046766631) (lf 7600923348458071916596) (lf 7046766631) (lf 7046766631)) (node (lf 13758972100) (lf 972858889278554132) (lf 13758972100) (lf 13758972100)) (lf 7986667575) (lf 810743601377476654))) (node (node (node (lf 11476787339) (lf 1080983770423492698) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025331) (lf 9150548944137946316878) (lf 134702591025331) (lf 134702591025331)) (node (lf 1794139) (lf 7748461271151486107698) (lf 1794139) (lf 1794139)) (lf 2056431)) (node (node (lf 1761431) (lf 1134986279256752144) (lf 1761431) (lf 1761431)) (node (lf 68723570860085) (lf 945830694041911304) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990851) (lf 1044956066809086012) (lf 1990851) (lf 1990851)) (lf 3195205)) (node (node (lf 188431) (lf 918833285130780712) (lf 188431) (lf 188431)) (node (lf 14564237449) (lf 127550328635404) (lf 14564237449) (lf 14564237449)) (lf 16175194287) (lf 878304191582781456)) (node (node (lf 1053937981793255562) (lf 981883680853753908) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7583948817) (lf 7969939277134040809492) (lf 7583948817) (lf 7583948817)) (lf 113643749955258445950943320) (lf 837768497676632116)))) (node (node (node (node (lf 1204363) (lf 864793393975787578) (lf 1204363) (lf 1204363)) (node (lf 16040452239) (lf 7527136375461634375738) (lf 16040452239) (lf 16040452239)) (node (lf 51132995624981) (lf 7969795171841569341478) (lf 51132995624981) (lf 51132995624981)) (lf 9445854497302812229816)) (node (node (lf 13892706443) (lf 918813493921382416) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651925142) (lf 666607512983797768) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369947) (lf 9003056040948131495986) (lf 8389369947) (lf 8389369947)) (lf 17249018049)) (node (node (lf 14564139169) (lf 7527082315773431414812) (lf 14564139169) (lf 14564139169)) (node (lf 1564855) (lf 9002983960264349253640) (lf 1564855) (lf 1564855)) (node (lf 16040927463) (lf 8560262135479863541828) (lf 16040927463) (lf 16040927463)) (lf 3318163)) (node (node (lf 532513) (lf 963875879145439272) (lf 532513) (lf 532513)) (node (lf 8634058124478226456770) (lf 1098997064119549964) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16577880243) (lf 810737553593761820))) (node (node (node (lf 13221568645) (lf 1135012670153392192) (lf 13221568645) (lf 13221568645)) (node (lf 11289920815357227327506) (lf 8855355995265201438784) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 102762974726248130400632852) (lf 9002893904764476096550) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16846250203)) (node (node (lf 14161191059) (lf 9297969740255699828752) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 7748299118475156291592) (lf 12953526455) (lf 12953526455)) (node (lf 139103053766813) (lf 8117513249515194957880) (lf 139103053766813) (lf 139103053766813)) (lf 3490077)) (node (node (lf 12550627475) (lf 9150449837458353291292) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 91263491948556) (lf 1630403) (lf 1630403)) (node (lf 16175145191) (lf 8117513259410799607882) (lf 16175145191) (lf 16175145191)) (lf 3285391)) (node (node (lf 10847144912193109426215) (lf 1117010363385823272) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 7315497029) (lf 801722101559345172) (lf 7315497029) (lf 7315497029)) (lf 139104933028021) (lf 100066497314856))) (node (node (node (lf 1122313) (lf 1117005968225271886) (lf 1122313) (lf 1122313)) (node (lf 4094074931) (lf 963882476215369804) (lf 4094074931) (lf 4094074931)) (node (lf 9076798002144061571222) (lf 1044928579018129450) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 139105000128732)) (node (node (lf 12147925139) (lf 918813494458548240) (lf 12147925139) (lf 12147925139)) (node (lf 138001260044443) (lf 7748434226463977652232) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892581) (lf 1098986069003108412) (lf 1892581) (lf 1892581)) (lf 3359035)) (node (node (lf 121506572230805) (lf 1116978477548601372) (lf 121506572230805) (lf 121506572230805)) (node (lf 15503843527) (lf 909828284765110284) (lf 15503843527) (lf 15503843527)) (node (lf 1126030764498567338) (lf 1098997064119713880) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3539325)) (node (node (lf 3825541129) (lf 8855301945472603127860) (lf 3825541129) (lf 3825541129)) (node (lf 1695823) (lf 7305793440084505690132) (lf 1695823) (lf 1695823)) (lf 16712130743) (lf 864786796906020910))) (node (node (node (lf 13624500363) (lf 1135043458626453624) (lf 13624500363) (lf 13624500363)) (node (lf 134152768102578) (lf 1135024762163740756) (lf 134152768102578) (lf 134152768102578)) (node (lf 12765696388745191374874) (lf 972875381952970802) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 1958111)) (node (node (lf 14429642887) (lf 9298140877041540218896) (lf 14429642887) (lf 14429642887)) (node (lf 4362575925) (lf 1098953083654209544) (lf 4362575925) (lf 4362575925)) (node (lf 7852597349) (lf 1099005860212703292) (lf 7852597349) (lf 7852597349)) (lf 3162439)) (node (node (lf 1319063) (lf 1116991671687872552) (lf 1319063) (lf 1319063)) (node (lf 118760544960648) (lf 945863679390810124) (lf 118760544960648) (lf 118760544960648)) (lf 16040911023) (lf 918841536031588368)) (node (node (lf 352269) (lf 8855401024664405458996) (lf 352269) (lf 352269)) (node (lf 1513271052682756112) (lf 9002956945263654748180) (lf 1513271052682756112) (lf 1513271052682756112)) (lf 113643749955258445145505848) (lf 107214463991860))))))
set_option maxRecDepth 524288 in
private def p23508 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10461a1841088b7133c22d445d899e1172198c31b0661399e2ba8178892f133424b4493899a124a248c4cd0921125626684949ae70d046b94e59867e3962716c4711c590ede0d783b69b3b133c6ce4dab836236aa6d1c31f1b45364e0d68d929ccb01043844e63862e119423889fb14021a247318ab6839b14bc0e646c58d8a05ea5dbcbaf176e312c2178c3e8e2f1cac38b4e638bae03bc392828d0db71d2c36d4e6188ca394c4fd4e5f8276058a622c11502320e125d8cbb11889397610b807703ed396e0298e571b81088e34182230325396602d852f06cd395e050809d004d0d3619a834c9cab13b400e8dc098771a5426a48dd87f223725d9cbb3082e10c42168be298730bbc7294bb3976610942108be497672fdc21c8d12881f0d0c2074baf975e30ec21c8bb2975f10c42168bae976339545d88439187139562128421175d394e2568e249c5b03dc7164e51832e0bbc09881569c9f109468a4e4d8872109468b4e4b8d1e392420187190e361d8c3ac87210e2637940b884488d831a3c23684ad156e066439681570de61b02712c19f1c49392609a86311c8f100c23f4e4580e2390e0d381229c8318e41714e3f8ae615c427d4e3d863e03d414d4e3b833212b471cc68f1bca17dc71bc7250e931d2c3a44ab7833212b426a4a9f95f62ac40a68ac482a72adc71b815102a62a7a71bcac3029a2aba71ac5250a952ade55b8aa7029e2be2719cbed1a46106468d4e319816349c2118d529c5f19b433a86589bdb0cd401c80d91bda0d32207c5a5081d382e705893f05da24d2716c4cf0bca0d8c2304c45976e31142118c3e9c572f74676842319bd103e064840e9c531a646d78e1109f5389e5b88b2f08462daa712c69509aa36e41944e238266100c23e4e218682157427d42e5863a0b9270fc17d030a048a1aac3d106a9387670681a1030a059a70dc0bf082138667088e129c2f095c01381eb02860b9a70ac66f0cb9384e02781ce9c2314b429486829c1f10642118b029c1b06840914e0b85f20c145124e07868602fc2074e059c0a10d42118ce69c0b38147034e098c720b92703ccdb19ce0ddc20c8cee9c0b10ac20f815119ae0ddc6724daf8d3236ba701c69b066138061a1840e8e3f1ce4356c71f0d5937fe0d3812a9bfb03d41504d099a120f846884dfb835a14940e54df9863606a419842e7863a0b9a2bfc31d0c720b9a1e4c13b02d10ede2ae807f03f10ece2bf857b09f50d2619a834887630f241d88b8107662e8a1d8c3c9076e0ec45c143b7876e0f265c88b8d07922df26fbc6750cd6188a6fac6870c990ee607b845e876b0ee41da8d24869f00d41a74df382fa0614092434f8a0a0d3a37dc71f0df537c60be8185025537be2c7858d0d0537b637e86b98dce1ae2582cb15164a10845824deb9bd610dc20f8b189bd72c542128b249bd313a42758644942b14bc50a4de781a2055a0e3c6790cee071c1124de588da13526f1c69b0cb9378619a83bf0a0a0d2a6efcdc30d2e1a0a6eec6090c2e1a0a36ac7510da9376e0d38dd9813602ba096c1df03aa3092094c12902fe04b2145c3170515375e017834b00c6375631286f69b6b0c4c6da4dd3805e0d2a0e6c1ad00b608740e64dd1851e28526e7c13d02720e8246ec3fd07e623726e6c6e90da71d8c3694dcb830606440574dc98e461af63ac86bc9b8f06a46e2c0f70255370e31a863309f537060d681cc942b06b450a4dbf8a1e18442a54dbd8c6e12fc32e4dbb826612021f4c4d1014a0fa26dcc6ef0e531cac3944db7862e0ab46dac19f065536ce07a81a9057e04aa6d8c31d0c8236be2b886829b5b133418e86430d0536ae2d280c904a505b62ca84fb0bb6172a0b5c16b02fa05b26d4c50303711d4e0d380ae8d571b24312c7530d551886312866d0c41369e35186f49b4b0684093473d8e8a1cf2664ccc9041232926d1c5e902020a7a383c7070ea21bd26d0c10f0206064a6cfc5a30c8609526cec5e90202117a6cdc19902f6135436187630e411ade365873f0d6d3666301860b0d05365e2ff86d90ec61d1a003c3ad000d365630386150d05363e1a08d8e9b27149414a8057039d364608881050325363e2ae807f0745361e32082e2817302ec05c819287d316041f4466189a216041f6465f8cbe19ac3304d79836209e46bc4007800e000c6c34d8d81ea0af40914d8b89a20fa26c4c215046536163a887068dff0cf41aa46a38d461bfa384c33d1b091c0638087088e6f03dc0c94001800e000428c83588d4f1a9c39b47018d4e1c026c3c54f0715361628983549b0702f407346d18ea21b423a0c0bf01cd1ad63a086b49b0303ec07f80269aff03f407c80269afb03cc07880269af718dc09e8492942b016c0e74179899a0e3c1f4417582f205d431582d70c9e173e36f87630ea90ca618983288b9309d405e8252815b021405642a98b9e138c2e442a785520ad415382b313190aa66bd8a15055226826bdc2ab056e2612477c8f508d623ba6bcc0bd0b36094a6bbc17f030a05a26bac1a101ea04aa6b9c139027a0e926b8c181030e05a26b6c26f199d35a6219841b198931f663e8d6d1ad135be5ac826316f535b6135825b190931f61328c7c9ad7100c4234d699ad231f6137825f18f935a663a8263195919c633986711acf014c02b81929acb10542138bf89ac700b401b8033153d) (q (ReplayFast.packedGroup 6 0x65c74486e90da606ac25983090e4e2dd454a89f307e6282411589c901263b041028cf8835706ac6dbcdb713d506ae05689e112460c140d584990e4e39844914e75860a3b4a54ace810e4d06ae5068a95035627aa731c55d1b1506ae49180ad13c20c240d54db78e4e0fbc74089f2835715940d54a95924602b44f08197141a3a2437486d30dde1b9c18484990e4e38942328a95141227ec263807108ce28040d38dc50e4e02b411589c9015e0b340c38e971b3a079c0f484851d9d2a5624c83f313e6026c6db8e9b07cd27361fe8a090d323b62393c727117a02b44f083fd07ea28244f986990aea13442c88321063e14fc4e489cd059a072c4bf82ad037a2a52393ca0d117a248c05689e1032e3a2437786e70e520ff41fa83fb096630ec74e8a088d6b0d841f341ab81162de2056c0ad045a28240d586b387e61ac673f89f2815b22f449186b1015a2832358c31b07fa282435084d1900e20141fa89f309a215d42c8853f0a8a370c73a865a815b06a40428311015a12cc5ba40ad89320ff450482291392023c1888085032a0fd41fd868913e627ac2ba8e6300be02b435886b30d6a1c6435e87271b6e057426a83e506da2dac21789fa9cc70ff450486a1062202144bf822913920cc415282bf139a06f47318b3f1bf63b9e50a83829dcb03d40934ee389c213c42e54ea783ee07cc2ae8ea69dc306840b34edf8e2a1c9276ec36107d53b6e34c865c9db3197432f86770c66164476bc50f0b953b5638d87229da70ca40ac8ed18d7e1bba759ceb306993b3e17389d09d6f04c475b4ecd826e04e40134eb785fa3ada765c13b0afd3b2628985ca9d8f19b433a865c9d8b18e432e4ec38bc21a0a2cfc59f0d053b062b782109d7f14dc35386c89d7b19041734e178932127c70b81689d130c247444ebb8932128432e863714093ae60988eb78c560b5a39bc4cf0e6d3a7e0708e9e9d6b07a416b4eb38d9e1bf2240c18d02450e26318838909013ac632184969d5f132c24a4ead8bae03bc2254eab81ea0a7a126c63d027e09341744ea98e321aea753c14709291b1635e86c49d4b0e9c1eb4b5396a6082c6364dfd86ba37f47124ea3870e0e3c502862908f6193420b89fa9d43201c40283531d3f03740134e9d93d627cc2ba8db707ca3a6e1ae8dfc9b6f0e1c1c78db714093a660c0818d02493a5e046809b042215bc4f94e958a4a3a52749c4991d253a560278dc09d2718ac34484bd140a27ec09a82d70dc61b7c39486e70eaa135423f84170c993a460c681269d1f15dc2c84e8d8a4a3702745c2bf1bf53a2634583289d0f061c0574e858266129c741c62909013a060388dda9cff01c46ec4e7d871e0fa20bac62b0c9e05d43aa86d3042139ee1c781470c86125273cc35d07cd39de1ae83eb0cf6118273ac6831ce716542e54e718d2a0ca26e4cdc902b1398603881a7033212ec50289fb026639c4504822d13c21a541948e251cc21bbc23386bf1402055c07b80cd024939c61f98dd913e539be09480f5059939b609881589c8f04cc3148e469cb714947094e4b8c5211fa6ddca05070e36ea71dc715089138e60c6812a9c671cfc39146a586961bec3524e2987ba0f5c1c784c69bfb37f45004e198e5e1c8270bc13d14090136025804d032537f623389fa9bcb15d41f54dd78aea16426e9c35d08c136de3148dba9b5f1a2425984d48ecf03242d282548ecb003400c80e68ec706b471447618362385a111c32104451d662e98e4a8eaf11b471c4751863e37f23a5c1ad1c310cd619a8dd68e8b06b472d474388da38ea395cbb31c650eee3478de4815b065405643b587760ed21a7c3cd069d1c7631a8dae86ab0d041aa46f3866a374a1c5c6951b6d0cae189832a84230c64108435b866e0d6a146c3170519084e18c821286730ce41c54289862e0a22169c31505a50c9e1898326864b0c4c192434b866a0d2a1a3c335068d0d6619b83588de31bcc37846e58de61b9236ec6f30db91c4639587108d7f1cac35f46e78e561c72367c6e70d9d1abe37386ae8e1f1d2c38747158e961c5239fc7590ead1c6e3ac871a8e5f1d8c397417b8ec605ea38cc7630e311b7e3b186de8db31d8c36c47338e7e1d0a385c7450e151b0e3a886c28cd31d9c33447318eca19a2397c7610cd1137639884dc8d871cbc26e46a58e6613720bdc6c302f5002e352800a9cd7010437f42d5862a0b5216bc31505ad0e3619c838c9acb10bc6b24e5d835e397261dc19f1875390618e8e409c070c6c7014e158cee3852709c1ad1c250ee626783b89c4306bc7104e09863a382270dc3431c3539a61628df89ba314bc6e841c78d2a36d2050c0a1038d373e1a08dce9b3f06c46cf4d87863a361a6bdc4bf1af50896190822487db13441f641f3835e07ca0fbc1af03ed07d60d781f4891f133424743a786820e9a1d0c34107410e7e1a0839e8b9306c42e443e789a20f9a1f2c4d107c90fae26883ea853b0c7c14e42a1863e0a82151c31f0545102e1a1840a85d30c7417442e3863a0b8a170c31d05c1073e0d681ce839706b40e541d1835a07420fcc1af03f1093e0d8824e84a706c4129440d868610320e4c1ad0391118e267846288c3133c230445f899e117a14dc31f05350a7e18f829e84af06c412b42518362094212ac1b104a907ee0d781fa86cf0cfc1b343a386820e8a1d2c3410749) (ReplayFast.packedGroup 6 0x9a40dc4f6394e60fd44794f61803e0e9a7afc1e303713d760f081b89eb71b443544eb380763aca382c6af0e093b060228ec09eb3045c1c04f578b622a227aac3e114d9070628d804503ba07027a9c0e3098d2a6e105820715353d46135806a9e9f067c34a832b1b7230ea7a6ce59070129ee2358a7a9e9702f412a4f4988ea0aa26dac59b017a09e412a4a6d809214741ac43478dea0d1a1a7c07f0aba0e9a19dc59b04a900c601880b50676108c777834e81271a546da80930ade29b27a3c0bf08193d1613881b88ca71a243294f4380e208e27a0c961093e256a79fc643028e0b9a79ec4ab0b560eec71b85fa9e771a7431140ad815a14d2743c17d1d0d16d627f85b49e4314947904add83fe2b7279cc4f103f13cde34e861b1e6b19ec2c84f338c6e123a798c1f709d23702797c55d07493cb610a8dc09e57047c08681929e53130c09e84ca9e4f130c2658f25827a125a791c519008e0d62790c28f039d3c7e31c865a8a6f146429b4f1d851e094a78dc0f708b93c662e1865a9e2f01f403f82e69d0317a4740405186ce01441c24a0184f22802769c1971da53c5605980d29e27184c154474f8de21d3a788c74f0de20caa787c69106553bbe37e86b901a91b3627084f10b891b2617e8a2281b31bf435c80d88d8f0c8418d823687ef1b1c36686c90d461ab43538519008e14d403283f706b12a3e3408673151e3bba380c5190b1614d2003c0650e3e14d2000c3e1000e1c040004f0d8a3214d2785c70106713c262cc8e008df71bec0dc4f078b3213ea782c6fd0d5e019a781c0bd04ad3c06241840a9d673acc0dc4eff863a0c8475fc55d00fe07ea268c4d10a6d2a3e77f8a8e9b53140c75f8da88d571aac0334eff863e0c846fd4efd8a92186a37dc6cd0df60d2a0abced102ad3bee2888e6a94630bbc1848a308b6b17bc21885b49ddf0c8418d8eee9df30dd40924ef78b32171277ac0c90b4a095a779c59b04a13bc648e891b05e2249254bc519008e0d6a35bc03701b21adc0dc4a8f952e082c5474eef8b2208c2776c5991c353bae18f8321009e0722774c3150c561cba2cfc5a30b3d193e315864e9dbb03dc0924ed980f20f5a767c1a302d13b060338ebb8d5606e275cc1470c86124a4e4c68913913a8e04a8097004d3a862f382a2851b175c077828c9d3b0c440f48eb89d3712cc0ac4e97896626f2749c199026612846e4cdc909a927ce0cc89f29d17090c7554e818202118a73fc5d30bf539c609b8162879b0ec41da8d0d079a351a061c0c70186064a731c4af096212744b24e61895e12c425489609c670b1409148ed87f60fbc4764e17863a04ec0c94dfd814615d476e4dcd82760b9a6ddc13d072a125253aca7507ea23d26dbc8d907ea291a53cca7907ea23f26cfc1f70af2398a54ac581014a0faa536cdcd042128360cf8e70940b281448083f911c9282609d8e08940b0fec1fe8a6c9403166c2e549fb826612946f349f3826218c425086b385ae1acc0ac49eb8cea367c14f49e1817a093a4e8c10108c1273607b846093931354719864c82eb07a40ba497f86860d0424848bd872e051424a4805871e2012403c14103252016335866f0dd312540c38d8a8d671afc371467981ee374a313c13308fd13760c3849489a31a9c26e40ad8d4e1bda035c0ad0c4e1acc03584d1117a068c11689e105da19e2268c06b015a1ba450684d1034a25fa374c62713991346056862709a219e61e489d089a30bec035c4d1015a068c3138807100a05ac6b8816900d602ba268c6270d6622f43748a0d0d32134433c865c8dd322f405686e9030206944e489e08dd31ba445e49c98d66067473886eb0e7e1bbc37387290d120fd44f9857507f627ac7338d8b140a127c7518c3a8dd31acc056862707ea27cc2ba8807100a05ac6b881691c2e2dd41f58137027202ac1b08027007a2be2359ca0907fa1acc45e406b807a01ac7664627815a126431389eb0dd222f454a822d13c236dc4e48a0d097e28144fd83ef033e1a544f9809b0aea362c1f5838706ae0d74500840308ce135439287210e2a1c64222866508f536de54a86e9117a08b44f0862713d612641f789f3013615d46fe83ea952b189c4f583f914111ba631383fb13d5189e05684c1141a189c37486b314122726116897e8d6702b40d186b28dd3189c05684c1141a1ba44bfc30713c1248e01e804d004d1ba605686270982283445e83fd14120bec4e8813b034a1a84198822907ea27cc2ba8163022a25fc3508591040e082455981d5169204646d98dfa8c4f02b42608a0d0d1212f4502862913f6126431389e1033e389419484670dde1bac50086e70e7e133c07b81a10c9a105c23f847b025e04d41c389d1063a064c37488bd012a025c0b18ea107ad1ba61fe83f5141227cc2ba86b186ba0f92313c0ad09820aa44fd8627141208b435088bd07ea27cc35886e88e4f33d45eb843919b11ba62608a0d0c4e282411688bd07ea27cc2ba86a10b2206740d2833104522de41008e9313a204ec0b186e9022a2a9a374c97f03aa3a2c59f46b1815615d42c8820b1a022bf41bd837919e610b466e4627834a0ff41f986b1117906ae71984d4815b36dc05689e112460c143748a0d0356248c05689e1032e39c437786e70e4e282434c865d07b23aec31386371b751c9e1f98a9513e51ba649180ad13c2))) (q (ReplayFast.packedGroup 6 0x140c023806083b72ac40ed8aa0930f26b44cc82af130d2c9e81c8b2703b62b5a81cc1e503b2313a813d02703be074c56b502795e207546154c5996ce07fc62c4b1d8416409a568cb1d03ae2b42551c20b1545409e0ea902682bb05744d94b7d875a0f1c1df8b7ca0430fcc4d24c6da04231b25c5c3c7075a2e2a81bd037189e0754593503783c6075c56b5035926a37fa819c4190856354a818c4310852105c5fc4b3b840e07f459d4b198866106c58c4ad395a6075c590502f83aa2d1a489c49b122540960ef81d5185930a655081d715612ec60ea8bb0979b2f2c5e9842117992b56614902503c2074c56a5025a04a2bba614c1df03c60754614502d8a06141c2868d28a05714a46e0502583ae2b327cccf990872108c6624f99997210946574ac99f322ae455f842115913e667cc843908462c627cccb09084a2c02619c1d520492b6e1df8f9895972b6c0eb8aca959f30cc57d81d7159d30ce0ea81e318651c1e3838338a05319dc337865b1e333c642dd8e3e9da70bbc7694c1583c6075460a4aa384022a8a813c201167531ce0ff8c7295bb2b745595025808a01825a9c20116a50186016806098cb31940fe8cdca04735f40954dd58de600bc6ea502183fa33ca80ac5a5202901a6016806898ab080462a4dc588e2371280fc4a114c1406623689449da704c47694cbb96ce0ebc65d4ff399e6082c5b94fd584162dda630cb7903fe31822fec6910bfa0caa50fc2f9143d3cf6061840c94732fe42108be692d739047f98e08926b05fc0c680ae918f10b479e46e58ba6111236ec33f067a0dfa253c6290266129c23f46698cd20bc418489348cd325ac1778a38879f04bc7ea43cd910e236a1e5c3150baa0aac11d86690dba1b9416ac28b02e60b521dac5ab08da12ac4e443b187620f341da83cf0796343a2fec74f0bf9070e02481c2910f406444382fd118d407617a82f71281406e35c873aa0330bc41848884a02f1d3c73f4c759792098463a48d7a02e235a33cc4710cf1405e1fc88d0a02b0324208501381c638327fdc2411ff60b9251fc3fd07f628fa808c36100b906ae25981aaa01f149c1b3500d8b36094a805c09b07cd3e963488fa49f37155c0fd46639fca198a40ac691064e1bb43a48f9b0bfe174c40a42eb85d60c0418189369f3314147cc4f8f8aaa0e8a450cf8f11420fbc44f5009801a003c05350078aae07da802c381070a11c41b3500380f6064a800c47113993ffe2568db89f7b35f47de80269c771c942008e3a9b3711ac0778d9a9ffb09047048ffb830a0a7a41bc83707de20ea7fcc1011fc60a8a70cce191ef1366e25081331b353fde1a18eb910f13fd60ce8fa09fe3155c0fa49fb860227ea028c05106f93ef606f8122848b0af41224763856a3ef233fc6810cee19fc33d8e3f0ec606bc0d88ff081fb0a7c14e80fd1b813fce0a181f69fe33fc41514de782620bd46f34ff1830a0ba27f7c1ad03620a727f6c6770cde196a7f5c51f0a953dde2be8f769fd309241724fe78d0a16ac2fd4bfd97fa10545f54fe586860cfc22d4fe383620d0c2d284fa9fc30abc7cd4245848a3aaa7efc631026a11fa331cd8108c118062cc85ca8bfb180433185fc9fbb16ac3264fdb8332221a7ecc4bb09293f5e2d885ad13793f5620084969fa701dc0fb4a6f94de16c44f64fd18b6601aa327c5ad0b5625ea0d5c1ab0c9d3f3e260865c9f9b007c00c80a69f9704041514f8f87f63e3a329c1ab0ca53f2607784488e0b1c140324fc78d1212ac26a4fc589660c246dc462584823822005c0650c4a002a7e1c1991cdb0be47364fc1892a123c0a08e009d77174c22540619d7601827dfc5191b511c7e023871f1e193ef61808db89f77051c09f84109f7304041504fb7807606e26cbc02d00662aca146cd97051905761f789aa82b7056c0b7815c9e3319dc3378f189f6b034436049f193e20fd445d4fb389320f727d8c8a507e622827d7c057039d3eb63b382a29f5712ec32c4fa9828e0ba27d3c05b1b8137566ea8068852b015c14a45638ac2158c4d748eb91d60fbc4714fa5864e3e8e3a785fe9eaf16b47ab4fa18baa3baa7cfc6850b5a17ea14ac295039d3e7605e82529b7330ec6dc83248e3f1c7c0324e198c6238627cdc5d50bfd3e6601780651baa1bca4e2c9ab0aca27127cbc9a305f62642056c0ad069506fe14381be9f2b268c188890c9f27005c0fb4f3d8a023aca775c6851e793a6e0cc8e9a8eb311ac3ac474b9dd61d2a7bcc1991ef13dbe2508f6e9ebf140c7af4f65806e3d92380c4fd0e0138ce0d48e32871304d41c44e47894a391a711c4a51c453e462868f909b7712f46dd4e89832e3a22192c695064939a604d8de49af71a6c73444cd899a35ea7c8c03b06953e3e1fa89a49f1b120c1d24f8b8172039a7c4c393013e0f9a7aec50100763d724e8c5e913a13e1e28f85210d053e162cd82770b953cb62928f2c9e7b11b479e428b8baa0a2a7c1c555074d3e0602a81929eff09b412f8bc29efb068c04b81929ef7167c12a4f79894213527b5c46b1ed509ce11d82729eef15e427d4e7583321a5473a4f758b3617127b9c07d09120e92403c4cd100d3dc60d283309edf04cc7b6c19902b13dae3478e7e9ed309dc1294ded816609846f64f67857e049a4dcc46b13712a6e2cd85c69527140c29a4a9195362a441048a929ecb) (q (ReplayFast.packedGroup 6 0x12a44ad50b989760e9a783c33f06c63c1c84c50b79f8a22027fcc5e91ff142d62cc85cc9787301c1318bc2a16719ac2d350b18906131a28ac5c10a2926ce1fa89b2a15f03246ce50ad84d210bc75950ab8b321042854c07700f2157a853c67b0cde188a5eac3fb11751c9e39390a717aa10b45ee50a7885e10c466f50a58642027403e8192a14711b423389be9e3f1a6c78f50a1995e105c65c4d5f97da10a45f34c059abe30142168c0e9abf10bc21c8d5ea13f07dc0f9909d8ab60b9284dc36709d20e9a84cc5dd08bd34ae5f484311a55425e7ba827ca12b00e41a55093806a140428d80ac9133227415788989d67143475950918aea403a847c09b20d1423607b85dd08e6117a845c52520ad422626083dca0fb0ac44e5505781ea3eba7e5c5e91f9541362419014a03b06a482346e18dc2396280dc4890291400e03f855d03ed3fa682e84109fcb144c2e64fcf8d463c8a7dcc5991f3f120c2084bbf84c609bc1388bbe978f2f1c130826d19092f1e5ee825f178d16ce12c85b29f33177c82b446988d217fa7c9c69f20f93bc634d8fce9d7f07cc04f8ebe9d87138427885cc85d73bc4175901d1259274e4e982ed13c5133e2678ec29ddb167c12b4d9b843637026bbcd771ae2068470b8fb88f9320ec3e482b910c11ba61c784bb0aea1ba26a7c68f1b35350e31e8fe89a6f072c0e484e91f25035617b80d49a6307cc03b90029a330ae40e34bcd890a102a537cf991799193e327898093cf279c7e88a6e97070cf45be423d878a0f0c5c140b7816e08f2682c67b181a0a82643c1fd16ad319683d827e8b0f0efc2c34bfda02a3bb413f4bc19fca117c0c980bf1d452e2e5e08c8704c22fb25a7c3af1a952a765c58b9d075e350a54cc4e909c2152a139c2731a0913b627684e50a951d1e27784e70a951c1e0d7904c8dc3367450a46db84860a6a36ccecd02c51b5e5a78c648a6b146c29a4653863a0c7c13a824e8b0f0f041de8ba2879700f47c5815f1b410eae1d58c051a42108c6a743ab97fa10bc20c8d1885ab25142598a6685a70eac3838f9085172a641048a9c85131a2432942739a6e108469840eb8282032a06ac2ab047618ac34285ad05aa1d5432580d50dc2080416940d58b5a18ac342823b05560b543aa864b0c9a17543a385f909fa1b5c1398f9f006e1b6c144828b03ae146c07583cb0b0e10ac25980d5203614d216ac6d90dbe0b5238dc4b303322722313c4a50c4d1c4e38d87129b9306646e4507188e20ee20a2c14520e1421e2ee9000a10b03dc841c1a1024941fe0a38eb1081e41fa840c14720ff190c172507d859637e2194c75f0de20ca26e9c5dd08de374a385c37d0e160e0a83bc74f0bf11ac683b838f0d6141ee27384f90b8941e628785c4a0ef19ec33c5075880a117a82ac66f0cda4152839c35d0cf219ec1f250718282009a836c39520d93b4622e845b031a19ec1f543279da20c9a837c35f0afa0faa231c3e507ce19ec0c68462a0db12ec1e9506b8c6e125a26ec3e507ce19dc26e4eb1828e3ac231dc63b0c7e13ea834c5751b15419e29085e109f5419610a8a188e1700fc37f47038e161c0a831c69d0bba186a830c6ad00d13c1610782328e1b0194357870c8b273c141a5423d8b2608f2797c487082210342f089cc9d7f3fc475f8d8a9acf0c7c2ef86828a8701fc797453d8a8614f427d41d19ace07425e0c27104c62f0282fc5e508c121fe2cf82509017417c437887f0b62202a82fcfd110da16b43ff4fd18b563f4282ec5a10b3a1a0a82dc5e10d06168423149e794ce279c2d68a648b9f14940e742d78b9e0b5a2cbc70b0df116562cb85950d05405e0cd8691202e0caa0acc195062202140ac50598c720ba2665c5490b2132f62ed85d909f50b1e34f82c71ee132c665e8ccb084232c282bc2c30ea141561ae8dd3031a0faa829c5491e75412e052858120960fa2788c68f056a3c447b5505186ba2a520d1c09b1cd215d434c81a30b220dcc0574fd78bba1182295c52b0d0516ce7eb85b2a09f038406e83211cae064c09c8e9e8b6701ac4dd85b3138d41360d68224a0970edc112504983360ca2823c0f5024541160cd85fca0870d0419e83d296a72d4c6954fa39f460caa7dccfb903f141061628f709f5b19dc3358590820314fc2a28dc281b704044e88d9d14323eb206bc5430a7a370a002c0db000a035a7dcc07b02d12886178890a927724ec51082fd14913e9e48689a305fa2642489c4ad12251d6624d87589ebf00b47af42458bc609126ddc5e91f7128662978fa6942318fc6dd4987930e28645088a4094330ab415c8a1894230ac45084cc7998e075c6134b9183c2074c6244b5f878e0eb45af4b7d96fa2e4281fd03f077e0f1c5ae503f996e0f045b3503d8d1e135281dc1d7185931865a68c60969f082c1008b4e9a1f21cc43b840310d52d361048b4c98e731cc5d34b9197220ebc1e08d0e97232e0c1d58b90969b082c1008b4ca04330d40eb8cfc9ff33fe46ce45838212064a28fc51f0b0531b61ae89d0989b1cac5d9842f082a2ffa617ccf103ae30ba606c04f20551bee286803b0df52dfe2128b7e96a7355c2118c0c82bb05741fc9020953f2d4c636415382a6078c5678a9f205e05340ea8bb495a72b4c0f181d5189914a629481caa07309047204c4b975e312a58ecb1d15452ac61038b5680c3) (ReplayFast.packedGroup 6 0x33ea09ac34106860e2409a84c31e4a19ac3c984b9108a0c943bd80250ade03d482082bf13d515be1a08343071204d42618f250cd61e4c25c8845064a1dec40680d520821fea09ac499097a04d2192c62b033e430a09ad0d109721e4c3b981350b5613dc27283890b8a0cf41a18759102e0bec06a880101c638aa09ac79309721a14315831510da15ac434886710261ed409a88530e2e1bbc398856f0fce0fb417883248ee71e4c25c86850c560c54436833f06863a043b9856b10d2219c09a87b510a61c5c398856f0fce0fb41788e248e2f1ca438b86e709aa3a0c0b883e108951ed641e90d722011dce25c87930b560cfc1a18e81050e1a14315875910e204d417d83b50c9a067c3aa83ed0dbe3ad43ed475989721e4c17d87590ba616ac342862b076a19340ce819f0eaa1e2c1f68ee9107a1fac2b7885889730e243c9886f0ee612e443c4773871212c43dc897f0ee612f48714773871212c43dc834106863c9433b833f07c91d7e821884e89731d648688874864b0abc19244b1a1d612c225ac46310c912c61c484b10c562e0c42744b1871212c43af84b9096a21ba3afc84f096e2112258c3890f262e0c42788450d0a0bf42d5864d0eaa1d7c36f86f11d120fb474e87e0871312c41c4883b099b01c474344b187120d0c2668c4d09621eac1fd876a89630e2462690d909321e4c436877309621a3c0cc8ab70e461af46f387fb1af62182258c7930d1e21b42584773871231343da88448ad71e4c19f834310990e262b58389067a0d043b983d710911dce3b983fb0f151dce19f8e6907de21621c4c56b21d60e243bd822d0f2615ac875838907da1dec3f187591caa008c16784f303f60cfc1a187730fc2211c3e281e91d02204440647739caa008c16784f303f61dcc86887e88ee707a41fd876f0ee620460de8b3b18251f8e422822d0f6b0fec3c34389893a21b461d87210e321f8c1c490d70f691fbe68c87ca8fc712743c9886d067e0d0c4228759108e3a0443d880c893b126c24e88448f6b1e4c43688530eb220422b5c793067e0d041a190e5108215ac43588770eb2126c4398e8110361ed43f183ed0fde15bc231885c8fc721b415782ed1b711ed619f83430eb221cc740881b0baa0c544368e1921c21ed22b5c8410ad60fcc42c883d07fa1e2a3c1c4031f9115ae3c9886d07fa1e0c41e884b0ad615b442987e30eb2126c1f68811902221ee1578f4e909b174c2ea90c8909743941fe878307e620f418a879310da214c3ac88110baa386487087ac8f071e4c19f834106861e1c3ac878907e6118c3c14841909a210442583fd0efd21063c9833f06820d0c1f7884107f221ac43b875908c621ca430cc390ef5213641e884107de0fcc425484190ba0fe442047938f2643ac426833f10f639a41f788608f271e4c87583fb109921ee43d83fd0f260fcc41e886097bf0f8419e833f17e210845ef4bef867e0d041a18bf307c22fba4b5c4f7004a13cc4b591031c053de63478f78a21734643bd50ff85723f1287ac6a11ee1204619f834310223a0442b4773867e0d0c3b950ef9d6220d23edc33f06861f6c74087e8a143106468a504988262f8a436c86d21ea4124233886b21ea41242338465067a0cfc1bf807121fd21b6232833d067e43bc87a886d20913316850842d082a3312884c1a102c6441e0c2812690db119c4364091811a0242824c4652092215c36e807107ea1e2266fcced082a337a436c46b10d9441619e833f21dd440e15f8252a20321ac87fc3fd0f0d43f6182877aa1f710642178cd6a0930cfc1a0904920161e22824c3fd21ae21ca0abc157209143d623290f4a1f320ac7588870a1ef18a4345864ca1eb0cfc1a18f1a8317062c3414fb78a1a3eda879c3ed0fcd43c609d82e0980f09bc1368c06a1df15241be4c4983aa31220e1c51d038543b61918238a1b7301c2118d50a0d719d432d4ed5804613cc0fb8eca989b12ec86c483d867e0d04805483b86820d0c835483788ca31323bdc33d067e0d0441d877b20160f5c41b483b87fa0fd441e90d7107505d617d81749c8f12cc0cc868908ce391c76a84d4a1af0cfc1a087fe8f1f435c86d87b887db1e3c11383ed10761e3c11583f3107943ae19e834107ad438619e834109820f6a5dfcbbf178d43768708162a1a70a5c0e7478fa1a61e3c11483ed21b940be0f1902ea1d31a6c6fc4b8386822e0a3b9c7731d021e22873c17d06611e3e114878f07da0fcc3c150e58d1e1a4c43d50e390ca0fbc42750e18276095a86fc1a51c0543761fa83fd10b9436e2508878a1b30d041a18f32a1af12cc24f87b2a1ab12cc25587ae99971a7466550d38ef60fb41fa883aa1a30cfc1a190cf81ee11c422e44ed867a0cfc36e838108ea13b21f6c581067e0d0405283eca19b0cf41a190cb9a9a34742108d5a98df31bc67c820118b931be0fe820918dd25fe09e897ea18f19843d747ff8aea0f92330c7ff030e0cf419f834107ce214c1f783d31089024619f8341011e024433047ffa18e1ffc0b3c1a101c6059a864c8131d02219a330c8530cc21f9a863c1b30f95418e2a4846f20c53b961618ee4a18b068470b50c385e20ed2860cbdb04e234022cbc59707fd42fe4878fc5135d372615f8e3c896304c425882f90116372285ecda102c942ee15f8dba9d7712b46e4495b81d23aea254c49d0962)))) (q (q (ReplayFast.packedGroup 6 0x1cb437887210e321c9438a827303f6313409a879310da01cc41487a7105a1a3c31390d10cca18b4317882b088a08fc2d887f91af61dec68c87c2847f1d243878b830f2621b4199826680e71e4c039868f0e5a1bc439087190e4a09cc09a90d110ce0d1c3d886270cca18b4317823f0b620b464008d7b0ef634643e6423f90ce1d243878273170604d43c9886d06660cfc1a185f70bf610fc21d8501019e034401c8801069635ec37a877b0daa1b0c157823f0a32205c1208c8884cf17dc21f843b0a32099a039c86d0e4a1c543c985d3089203bc139863903f6313403988690f66206416885a90b62200c15e8ffd0cda196a168c27303f6313443487930e5a1bc4392870f10da10fc0688171900603b66bd910b0f9d01ce16883130e4a21b438a87930ba611240b987210e3211f423f8551087a10e42d7868f01da03bc0b880e9088a1c8c35e8749067a0cfc03982d308d214c47ac83d485a71e4c2f8833480e721b41a183e105a601cc5ca433586860cd41bd811717f50cd615282731706009400a833501ce35ec3c9877b05720f843b78273067e0d041fe87c921ae0f9c40d81870c490cd619f834106862fbc55f8123066a060405583e702aa1eb221ec7930d1e21b438a85d3089203a422287490e1e0cf419f83410686344c21e80cd07c20f542ff8d17054a0dec091818103520f9c3e443d58b520cf419f83430a6217c41c0812114dd0c4e3c383fd07ea21ac86b885285a31c8438c886d0e4a1c543c985d3089205cc23f862d08fa154434784450e922e0c19985f70a320c4c3d783d50a020b421eac27309ee139419e83431a36172c6bd90fd19ad0c4e43687930ba61c943a4868f0e2a11142fb85190e421c64224817308fe18b423e85510e1e2e0c199843f0876099e01c85010d4907ee5c181350f260d041a18823108a0c4c758849d21a2211c1ea81fb0efe06741dd872504ce1eac2628085172d07ee5c190d107aa211c189849d026a208c139886d08f2099c3928c3b03f5099e5c18135104604ec13987930ba60c4c24e868f108a21b427b84e506861c5438787490f06203431285cb0ff616c467685fb04ce10fa23ccb8300e202a43c990d1108e174c1ea8313093a1a3c1a18341026a208c758886d067a0cfc3d584c51ef234cc68a8b150e4a011c19a87490a1214042fb44639af625aa1eacb83108a35ac189434786820d0c87c4313970604d41a0834310463ac442442d7880611240b98e4a85a31b0c1a342cf86260c648794273970609cc875884484e70b5c23c842307aa0b4423182cf09ee13942e281350f2621b419e833f06820d0c2638eb10f4e15bc41383e104e62fc408b90d1070220ac29885d30e8511e61ea82d108c60b3c27b84e50b8a04d419f8341068634d41f084c71d62209c86b900b09710f5623187930b560d0c1a08135106a3ac426382d197061e4c19e834105a216ac1ea884e85a3118c27b84e50b8a11e41a182d11aa511e609a834106861e3c86a90ee85a30b5c16784f709ca171423c83e1026a0d041a1841b094a209c75882d0894b0cf41a18e3110da433408b90d709d911e619f834308f210cc2108d3288f30cfc1a18d35083634ea231cb8308f21d7c252897f059e13dc27285c5067e0d041a184ab1a76354c1f082d121ae402c2318d0f07fa410c3bf42d185a2100c42c44a588f204d43c985ab094a20d223cc47921d6130a23ccb83026a0d041a184b085af2e0c09a834106860b5c23c84b105ae0b3c27b84e50b8a1e4c19e833f068612d42d5880b10f2193468183e110ca20f486b879707fa21f2326c5ab067e0d041a18425080621d423180e317be219225ac4f709ca171419e83431a360d0419f8d090c9a100c25a90d705a112d6168833f06820d0c41e8463096a1e22326c33f06820d0c42c883d21ae118c3c584b587fa343a23cc2d7059e13dc27285c517060cf41a1897f0e2e12946938d1b08f2410c42444a58276059c40542d7859e13dc27285c50f260cf419f834106860b5c32687170e6216ac3dc8ff7094a3454683840307c212d443a4731867a0d0c6938d1b08f21ecc25b8ff68e2f13dc27285c5026a1e4c19e8835105a16ac2518d268c9b13dc27285c5026a1e4c19e833f06820d0c75884dd106a209c2d58d0885af13dc27285c5026a0cf419f834106860b5c68484c71d62209c2b7c83d21ae12e63bb83fd10610b5e09a879306820d0c2d588351d62131a167c4f709ca171409a8793067a0d041a182d71a1634442d5841d1016109441a82cf17c23ac47a944b1897a3ac441142d789ee13942e2834105ae0d0c6a0842317ea2e4c19f8d2f10da35145c18117162202ac02383898a1a0cd216bc2d706820d0c40584210872038c5f942d789ee13942e282d7096210cc1c444b185ae13dc27285c506820d0c6a0841b0713131c16742d789ee13942e281350f2621b419e833f06820d0c75888350f4e16ac25b8d411a8a108c5fa8199022e43441c0882b0a62174c3ab42d1a1a2215a167c33d06820d0c6868d3f084235220fdc3ed1da904d65c1813482df0ae43e74135826a12c43c984b90f5e16ac86a86850c5607ec17d83b50c9a05bc16b41fb89621e4c25c87af064a0fb40f4879c826b04d425890c712fe1e4c25c84f709ca0e242e282cf004a008c27985ab09560c943b983ed04ae07ec64e8c7105a2) (q (ReplayFast.packedGroup 6 0x83c11844d58412305a25cc201182512760bf833085eb06bc17a8c60888b06c40d68dc885eb127422282f4893b0b1c0d881ad035e43c417182e10cea061459d82a3093a1f540de881c893b0b1c24e8311037a1e8a25ac1b30fed11167c9844489631e940428774894b04f40b3449d836206bc18882fb0f8243c43cc44799722331a222c1b1058a35ec632438b87160bcc18587a487171fdc17c879e85eb0bd43fb82fb10110bd618682f310650b1e16382f5088a0e2c1fa876c888b0f5411587c707e61f421c5c3d50f8d0bd616384450aee0e2c66581ad04560f540d782290aee08940c68181030e0bd43ca822b04521de40cf87910572071c37787290f0a11b47e342f58ef21e4415c81c70dde1afc3c083ef0efa067c0d881af20b2118c3ba853105da11e417a8379004213d41eb90b907b90bd63bc81af0256049417a80cd0ed239442698a9e85eb130407184f90362139c0d685cb05ea0b321c5c1ad035e0b1c2228577044a063411483d5071511e60d881ad08ca11c440a8fa50ba20a8a234c53108c50e2e1fa838a88c71a642c8438b907206c40d6838b1f960a6c1518855054a177c42f846b202e0af43fe85b110a10e2e41c819d101e0e2c37686ef0e921ca4665880f10be175441c82ad0d2a21441dd846d1f4212642fd88630b52197a222c44508d20b1c1ea83fd08c511a6163844507aa1e341fa885a88c70fcc3c04445858e02643a982c7044e3d0a21fc2ed060a1e9221ec83f05f6207a209c37507ad0fb68178c2887ab02942c0870686971c4c7244347835e3182163c1af18c20b1c3ef82ed060e1f741a587f285eb38bc15142c7836206b41638dc90fb10b1e163843d07aa1f7417a82cb07da1f5c6bd843f0fe61e6c3158131088a3adc231877108261afc3ae8201068e1942231c3ed0fae35ec3f982f5059606b411687bb0fda15840389026888b0f543ee82f505960fb43eb843f0f3604c46bd87f30c560b1c21e86e30dbe1afc3aa84130ee208b43f686870ac2192a209c0851d350bd60d482f508261eea21fc1b101c609f2209c7f1035e0ac417b87ed0e8e14cc62b820119a10bde350833085eb0b1420942c787aa1f7416382f30fad0b1e16283d50fba06c417a87d704fe35ec3f982fd0f360b1c83d42f587aa1f7417a82f70f36437c3f9443d882616a40d882c504fd104e3eb83ed83661eea1eac1b1035e0f54170817d05c619ac162833087ab06c40d790f109f2139c3eb8e4105c20b8c3f9817d0cd60cc41ea83ed0b9a06c45e343ed8fe60f543cd87d7061e13e427381ad022a3e4c2e387bb186e075457f43d58fae16b416587f0869706c40d78e40868f12dc3f243438af608921a0c2cb058a0aa219fc6750cda439c172433d8b023e3a19ac50d18650cce302860d0d050c4e6d3834a860711b44dc42d3886a108c65f42d187fa22d2167c039016a3bbc1a6428b97661cac41b90da84e70c0c4a74267802a18f4320853c847f10b420b8d1483f710a421384131a35026e052809b045d05c624b84910c6e132a0b7d0551bad0566488899d1f8a26f20aacbb1159104d6165823881231a7477e40738bae1e0a00ac073002a024423a91050029024600a84750dba08cc1f683231e8501ce00a807108ea1b72012caa315b9008e34484d4803b023c3628158802b1e4c3478073004607ec13990e1189a21b419e833f00e20e042988025002a15ac04887250e9217fc15c87ca802b09cc0118073004a067c0fd833f067a01c41c0853121a21e4c34790e1189a04d4436801d02aa30ec39287230e921af47f08015068e1ec440b89fb01ea20041209039057a3cb414d401584e607ec626802321c205540398025033e0cfc19e8071070214c43c985d3002a1d5a012c1a707da118c3bd40158f26174c13981fb189a008c8708155067e0cf403883810a621a3c43685b1004a1c9400a8749100617fc6bd816f0ef500964368c3b156e1dec6bd87a0802b100c3c985d304e607ec6268023107a43840aa833f067a01c41c0853110da009400a87250e421c543a48719088a11242ff80e902e60a94722847d01ce35ec1f087c880e7008c0fd8273107a438462681350f2621b441487a7105a099c413868f156e4344392872110561c5438c85d3088a0f84711402384e607ec62681350f2621b401184f3067a0cfc1a0834300e613043308171105a1ddc13381f90d1e126c0ce90d11a7e34cc68a8c69077620ac2a987250e42174c38a8719089205cc23f862d047e16c421c87f901c62fe20b8c27303f601cc2608171051613cc1398d771d9505c613981fb00e6130401184f31d9607dc1f6819f0276198462681350f26126c8688167068e200c2d88f1080e709cc0fd8c4d00e6055443484a10f5d055624d84ad0f6501ce13981fb189a1e4c039809110da1a3c1dd8ab7033a1daa048c79310da21a47bc87ae80e709cc0fd8c4d0f261cb4378815500e60b3c43487870f5e02446a7881301da1fbc3bd40ed83520afc701407382aa01cc39686f104e607ec626879308061ecc07685b102e103b63c9827303f63134392874910da3dac15280ed10061d8c874877a81db1e4c13981fb189a1cb437880ec82ab04d4868834710ce1e4c39686f104e643443c487b10266055406882d082ab067439186bd010a0552133c27303f6313409a8829105a100c868882a80e7) (ReplayFast.packedGroup 6 0x1a3fdc10b023a064a3fccb6f07c22db23fbc5f116f50c4e1898f5488ff1afc0c94447817a009a011c62900461c9439087150e32111c0b9847e8777119c1dd8edf0dc91fd628990b48fe7140c2838ba68fe3061c0c680ca8fdf16b432c47ed8ad636923f5c24b03e2009a285c50b006e3d123f4c56708b91f9e33e86730c3d1f9603e80790f150a362ea828c8fc709c467a47e18b3e094a0ffc7e1171207fc63347e18402082c5a847df8916062a16fc2df03f11f7600a84948fb70c7413386828fb308243ebc20717391f56165869f0c3d1f465e1827104c23262059cc7901662f3a0a1c143027f04fc01347cf8c3e176412940f981f2032a146c1bd05620a32240c18109011f3618f80f503251f2e79f90148f93037c07282c68f8f069c04c81928f8b0af4809433f84820cfa3a3ce2107ad12de25b87468f870b1c11247c1842a400a02bc05700a6064a2bcc1871b9e35cc2bc83ea8f7f03242d28f1c8f7b10bc66e47bb8a1a37b23dcce3d1b76103a3dbc4611fae39ca3dac7b50f6e2ffc2198be28f6f106c20e8bec8f6b28e460547b3814a37923d8c07b03251c6e31582fd0e351ebe0d28e5e8bbb177423786228f5b0a9c4b8806b055e25d2383ca910e0d0d2e548834a8b072a442c1433395220cca3d5ca9110fd1ea654890a48f4f2a4485e47a595223fa23d1ca9121891e865488d948f3f2a44795479d952234c23cdca9117811e665488eec87972a441e5479795223cf23caca9120b51e4e5488f7a8cff2a4433f4791952241722caca910b29074654881d08f1f2a446b3478d95223e2a3c5ca911b411e265488f7c8f0f2a447c34785952237ba2cfca910b3d1e0e5488e1681872a44061462595221892026ca910099088e54882228e3b2a4438e474b95221d2a3c0ca911bb916be54885ae8eff2a446cc477d952236c23bdca911b2102e654880b88d072a443414779a14626ea3a3c6851fb90c9e0cb82ef064e3942386c2b908da3d3a26dc3e91b3d0d661f080470e1a0ffa1a4ce630e8d0ce670485c481b303641a4400989b6136419c800906b11dde4768a5b07ea23923bac46b13e91dce271854a80c302ac0304771805a0754760476f87ea266a3b6c2b90cd11dae0278f208ed300b402281d500cd148e29183668ec72564235895e8ec323541fa8a448ebf01b4013475b88d62a2a3acc8f1095623fa3aac7550956126c53547478e8e253c24f89488eab299c24f8a608e8f12842598a6a8e5f1cbc256901e8e5f252424d89448baf11b455b45c185420a8c15e825485af1d74373875b0e2a0b5a24ec5d71f910cfe15d833f1ff60a7c335849c8b131a246fa875b0eaa1d2439785890bed160e03d811b0b0516e62e085b909f51d167fc8a1913a114ee29d80fb08b91d0e287861115351cc60a386431e7e0b948018dab1d61199e10886671d691cb61388bbc8e5718dc7d54717980235945f347138ad604922e6c50f0b991c1e02c8f808de3051c3218eb9081e0b92371c47520a5059635f81648dbb068470f81628db738944cf46d984aa31f20c9ca9103251aae5488e108c770a5c2f545e18146009a25fc13d097e059a1dac19d076914ee22d89d10bc2094a29cc03b03be1aac7db452b8c6e196a293c67b0cde187226bc53b09ae14e21a5c5270a5501ce1a58072802b005431d46c5802a419a0a2c01502891b0e00a86d88d7f005476640d7802a035a352c015197919fe00a904e82030054080453d802a14f2330c0152045194e00a8f188ca30054814464d802a3ef2325c0151eed18be00a867e8c5b00547514627802a3a7a1d9c0150765189600a89228bf700543a245c7802a38fa2d8c0150ec116be00a8dde82db00540b645ad802a370a2b7c0151afd15ae00a8d7c8acf00546c04027802a009a27dc01509f515468538cca8a1315d466544f9894239d227bcc1703fe2d2227acc1515950e2e1c583d689e715242ee846f1e75062e0c4818a835706640d5423f885208fa277c5a11799139631b8fd889ab0afc80e44cd81f21b6a25ac0bd0ca50b1e00a820f058e395a0d5c689035501860f18060896310c481944458146404221ec6911fc10e2e1ee84bd074d0d1e2a48ed685eb14142b341a3868e06bc5a682f5087a06c472082c7099a068c11684b10889068e16384cd07160bd421e81b1035e390427281a309aa07a425a44d5904a0fbc41044cd87160bd421e84c1099a3b3a25ac1af169a13da222c82f07f2208221ec2c709e60bd41c5843d0d3212d422282f320821ef2222c38b05ea10f434c84b5058e06b40d78445037a07a426a444585e6410422287f4896b13d417a843d0d320e2c0d881af1c82410425a87c089cf35ec11b44b183d213da21fc25f175910f678282c6871710f40d78c61036206bc17a8e41058e07a43d28305071635ec40f443d836206bc17a8e41087e12c421e881e896306c40d782f51c82139c2588b4d16ad139e0d881af05ea390411687c109f20b1c0d681af182606f40d781ad1826139c277850903ae317c7c9854a8a1311143df443f836206bc17a8e41087a10fc3d4834709f335ec1c544f7835e2ac221fc1af05f2318221ec1b1035e0bd4720843f18c10bd61a384f705ea06c40d78307062210f487887a889ef0bd40d881af107e0d1c1768305106643c43db44f5858e13ce107822e89db03d415144e5858e))) (q (q (ReplayFast.packedGroup 6 0x42c8822b0b0a02a41a3902b002e401c0128a4518e50d1e1a389fb068e400c52284b8868f31cc801834686b301c403180010b2208ac2c280a906b207fc803801720560ffc27e820b168619c455543ff84162e1a1acc063045600042c880711d0e1a041ac902b034e015a1acc58500c608ac03880a907fe400c1ac43ff84161fcc49b8aa907fe24b45564937926e2b5e1d68b8e955324b45504a9f86062a7a1a3c347174d2986100820b16a924b6016892c8ce300b4003400180c608ac2c280a900e200043388c7303fe27ee52280248ce33a1c33980a913f634f458585031b2e001c3388c4093f702a44fd8ba7148a2aca4fdd0031d0e19cc0548671206e12e44fd83479a96313c1d7834689732b7425c400180e2018c1158585015200040ff8359804a0804283820b16aa078c1ac40019d0e0004530400783ba001a530c6730152141c1058aab170e00b40f18007168619c633881a710ed19c60d387cd0ce201dc79840018416400c054800093f7365c4fd462d81be01043164a458a06365c4964359840200b438f8b54800308245bb8b6f154e078c00083ad06b128ee6308207190d1f663ec8b729283137c27585c4926f2d1c1a38b8e925b078c38f4745874e12241ee459780fa05141d34553877e165c6f04539828e131225ccad716160d1c58743ff875a0d1a1c4c20909710d1e7aa83e107fd01d62a9807507c23c2c7aa4335808a075456d40638a92018a126c56b004e02e409341c38ab607d207cca3b126e24b417d894081b7315465b406381f208ac054807101b609340d380af012e3a341b781ff00c60dd436b4063804a011c143802f00c61aa435786d10dfa37841c483c1148a2d240d981c2849b036c07c8071004a08b411580a91bf60dbc0ff804706ea1b5c01780630d5e1bf46f0824d059a09641c483c106690936012804715160a9c29c40db81f201c474389350b1e08b411583131bb6069c6ff80af024a0af404a80971d1a14fc2a280db06ce0dfc02081a30c4e18b405e82a3049a19d42f1834718c2196c17540db8bd21d143be80da948b0f041df8335866a2d224b6ca8b03be0092189c935034e37fc0578125059a025404b81b781be03940dac1a3004d03e61159003211e079c0d7858f045a16140548a61063e01c449a8e87034e02bc3ce8077012e39743be8f2d09d213c42ad85e906ce06dc232841306ea2df418981b5204e0a9415e81190526010c31680f908163a9c24c81b30de73d3c4ea4313933226b404982b5054a29144bb41b7845601c40d380af1cba29842c78935063e1e743be855b1d0e04ac14982e4836b06d40db820b062607545a18b410de62d12189caa9155a2a841898aaa8de70f84379409393322694049896c8faf1f5c6794add95660ebc5874a6180e23a1c6e585450a7e06bc2c7858d045a08ac0d38a61015e217c72e867509e2296c2388dc51dba0b3413a82e495972d7c65d4ab7840e2d9a558c20904162d6a54dc1af020a02e4020819300ba2a4603d80268a57131429584ca8f5b1eb403582b920f9263e4c789a3055e271a545cc59041608045a54a6b959e082481b4a6183ea13a42ad868303ea1e7427880f70bd50bae51d82ea94b714842f54a45834e19347214023893e008a49bc2ed060e24da51dc30506220be45134a398d32196a4fdc5030e3d27d61d48dd493d716542cf8282937b0bfc185830d128126e62d1827e933f20dc14f497f831a0604240837b024d25c66c9812483a306a418d8db31be207424b5c55f09f5257e1c8855e92b301ec0fc49498f0e36fa346c68d0bfd248e41c8c0a83a314940e8464d81ca193247fd0af1b45217e18e86830efa217a478c67d031e1182476c0c10fc123ae3218fa88bbb1a7c2ee48e58f22380243fc3931b1521f60d8802690f72e6c2f88b9e90f3007c05347798b2a172c26f85ea86070c0c3bc487780ae072243acfc1081521ce41b868290e3014c0e7486f88e24212436c381070a11bc807486b81e601723b7c76f113921a615e8eaa90cf1aac0e74865852e1a0a29dcdab0a75218e21a87b490c31ed421c8e3090bf18f427d45e5899e179427d485d911a23547e288f690b70fec42cc3f514751d660ce83b50cca3baa033cf5b00cd0ba63ac849b093e23da126c24d05d2190427d485783521e3242ac3f311d1214e1eb84bd069d214621184391731213e3c8884d81863802425cb3116721084599484996c217bc5b248478812131a422ca95069d210626590b107ad20fe41f8435086e32e241fccb30872333a41ec433179d20ee21c84371a3920e621784310856349a41bc5e70bc613ea41ac145092920ce0fc84f104ad20be46e882e90631564341482f87f623aa416c7090c4120ae6028d208f4f06843d348298f56032a413c59f0b9120960c0818d0f92048a411c077014d207640e882319fe17cc67848238be217d467a48218342058a40fc1070226064a40eccad195217bc6524455870211541c2481b9b1e2df240cc1a30d32040432d48178a5a434a3fbc7f716ed20560b884c490271a5c32d46f38a0a0efc2cb86f29023101c263480f88ea17aa406c80d060e0c144b0480d949e0c4449e42d185a227e2381cf95060a0c1c48b43ff8e060ffa405c2690d6d20260d08736900732b41388bc8815b14040564801823604240c947fd84e22dea003c0450a36) (ReplayFast.packedGroup 6 0x8bc747823884e709cc4ea891f061227b2118c00104610c06216841719ad09ce1398a43061e24e2139c30104e52e66334893e972f150c1f44a919522064a3edc7db07ad2e56099847c97270d7c1c884fa96a306145a84a21828a125a431c0150925218601380c181822882339c67d0ce6188a3dac8610f6a10dc4314b918aaa0e7a5c7cb0b1d012e367c684f11f3d1f7e3ef894e970f40342cd8093818a0304049825094cf15541d2496192c23e42418c69b14cd15562aa8830970725741fe888c93e3101c84c49d99e9e2762471c4830819237646e88e307ea2962452c3fb07f22292459c9f107fa0fcc459497d92f20fcc4be48678f1e219a4f1c311060a278a4f4c9e907fa22c25b3c3c7075a2e32478cb67200521ce47885e4863f0c7c4394b73952a206a2f4c4e909c213c43a345e78bce17a441b839106cd2d9e54a8d8e96c7347c60184391ab9186e33a866b0c35169e33d86770b4e192a536c84107b925866d38a6c8ee713ac3b9441b8836354249ec8df07fa298a178c93112c20bc449e4b619e9e23524a9c95307ea22424d9cfb113660ff47d84b5f8c960faa4d5c9ab07fa227a5abccf517ae10dc6774b5596aa09b412f8bc496ab32041308bd896a305fc0b141d19d2a07423f5c1af0fd5170607a85c085af128c16b42cf88460b3a361c1a30d8519fe0d0867e8d5b0bfc356483b886220ea476c18f11d9264631e8990969706646d74b458b363da23e2c0f50f89175e34785d68e8709dc3a1401f89060f4427083a5003e138c20846ab83761aaa5a1c52d0d0500760ca801c82af06540ab40c7818e3cba328c1a30ca1216642c88d0968309b41378bd292473b64053481b8752206a213c4271245295652a83f511bd20e65a088391abd036601c80d896833474691843717c92cee5d78c3e92d7068c4b5458380ee160a59cc2bd0ea1248e2168922966734841e18d1c8e8b1d141eb4adb96fa261a4cfc59b15b515be14f8fef0add25de0d1862710410ade4cf81ad05350ad64bb82b7056a0acc4d642b793320adc520497792ee0acc4ea4863883e218c68d4b3189d22c3e00b8dc08dc30dc43704b0b8b4a3eec3b343c59c0e125a153c2a716160f145ae4a21818a064a4c8c24905c5187634e861c924f24fc15889269307037c093435981ee273433e8358921b288448642af9322260c157899496170a9c6594a219f4e0c241778996921b245c510890c95ff3dfc5eb826118fd2bee278855b14b61a0a576c56708bd25ae2e3896a95cf035c51c48619c62218472787b485ab398416a494f81861e9216ac2d5095612b44a74473a10e03dc239837302552b762e386828bcb179434145398d3218e451c865d04ee14e470441ab85fa06aa3e3d057034e015c3e38dc095b716640654ad18aee14a21d0c07d07412ab602b8dc09557151427d4aa98b2a3b5a551ca1907010ace15982b900d52a4e31c8a3894cf18dc3414a458b6e16f42e3859094471a647d6865c93f72b440f18c4892cb25944cdc1e103be2bea4b2cca903c62b9a49bc439084a335a497c0e501be009a496c3bf078e2daa492c5490aa124762ca8280825b04b457445278d3a16442b885730b72149a48dc1bb03961aae54786aa8efb13a427885eb0ef91f6e2c88dd71f05182634e858d0c121f6a014c38300520492488c0150f09242651182f9127921f661281dd15d121b674b89108f5b26f448e830712491e6e17c891c8e730bb4182892e8e5f090417046ad85da0c1448d4681a1ba0a0a338caed03c63332316c24110d112a6254872e8a2f1a4476944b987020d2c802446f8b2a1712144c4b305110d663ca905f09f50d1e61281d719690c4e0f081d318a10a9e1de83c116c50a8e4c482af133508b685f899882b3299c0ac8a3d128a43fc532422b898e0f72049c31d032501a615387ac80c7245448482af1219016633986810b2100b624d89648053016407b8366800f140c003400180e2018c034869d0b22375c2f680290456000450c8585015224d4049903718e6009426b87390d5a00b402284f6805b00b403240938ae206bc8038017201e11bc436834720c501a604981a70052018c1158001143216140548c7300e2372c7439037004a376c38380690d5e1cec11683670a2e2a4a116c063045608b40008a1900e2376c0d38e871b961c1c0f3893506c611c480281250626010415181b10f35024e0d3806303ce000411581af2006423c0388dcb1d0e24d4049870706c611c4802812500821e6a0f3c66d1e69024e7438dcb012602ba014c0630456000450c8585015200a403881e7163a2a8c53083590bda135c1ffd0610e710d6674389350aea15cc340867b00c608ac0008a19045a069c0578707012a403c80284710772049418980bf008221f47e543478a263c1a0f3c071045600a42b88fd30ea500a65a680711d0e24d403185910d3a19cc336822b0002286411681af2006423c014836903ce0d1c15181a70f9a0494383879d1cba01043f54347926a0b340d381250c5a02ba0f3c063045608b400085910cda19cc34e80712006423c0148369206900a680181e71d0e24d450c838507ae2df401481a70f3e11c4049c7071cba13a41b3402995aa0a844c380928003018c038835900021644115858501520d1c69e8b89161607fc0148503200e001c00b902b18810d1e031807106b2)) (q (ReplayFast.packedGroup 6 0x2b5240fc231103d2a9634c8a448bef1a3c2fb4aa180ee207a548c5ad0cb52676383819300ee009a4c9c3d715b523e62b5805c8f73038c36e47b1895a3d3a3b6c76d12450cd603b87b0853b2094112422b85ee163c2c681a30a8a04ac1b7822f046223e471e875101ea178c33a822b208e2a447a5829d044a061c173422b8346151447c8751106e19d409587b906de0bdc11782310b1e16340be8181034208942ae849713262aa451c822b16e60ad419a499382560dbc47c80f5030201740d185450ea220dc2c682f7045e2f8c26680270226010a28bc9bb1326145c4ce48f995420bdc0d1858d02560dbc117823111f2041c548806913892a463e480df01ca01745488224954323e4095836f05ee08bc54a823108e2151429f858f0b1a00040d18123090203c411288e516e62bec27d8595154201a40218a6f0ad601fc2098a54954308c42c6858f0a8a14fc0d1812b08e20bdc1178481044a2bec2b284fa91f304ac1b782f7045e2a5411884710a8a14fc2c7858d0002068c0be817f0302044c02e822515f613ec2cf87910196010c013807f082623e219ad03f13ce2da466a8cb915e630b405583348f2702f43c94a9f8d3a2916000830e80b3375c02c43b98d3a068c52242db85b60ee244fcb31121e021444f45278346149a4dcc9b90f2929de5608439163d20fe44e90b7115120f641f8bcb107a2f4a056c0ad16c90ef659983bd077e3562538ca7112763ecc4d24a719132076c1028ab6934b00042c2891d113d24ee0008585123a3d3c44e492387ea24ea48ec91d015a02ac5749093159902b65528b5d005e02b459e491d95de02ac5b240ad8a3602b2477c8ef130115962cf891c815b2d940568b5c895f15942578ba29223334c61681dd15e523fe4d283f5113d11565b58c5b040a337202cc5910ae20f5c02c807d0e8901661c08059000223fc38384551246064a429c85307b923fe2c883810e0e424214ec1ed063e20dc16d829c91f32a8445048ef8622241a469c18700b922665788c2b03ba334242cccc519611e9637f80110f49102e3c8840a9013165483c46458c8a23ba190ccf519b2108467242f185e211b4190479584fe3c0c142477591a621623a9c9d1177919a632285b987ea16e4236846714ed1916236846711f116e653a83f508d629c22a8c015098d1166035846d0ee90c863348320811711640458087111911664a2808511bd0ee62ad864486b31aac556418f88b22132095d035025608e47c9818e86871de4341418f82560d620c1c6a11bad04ae095818f0aa104ae095812901c6244444c81831be220241818d7521ea1112095ca3b0256063c000830f0d3208bc10a81e70ea2068c4888129070a0e0c1a1804107720d9405f802701ce07ac77a827f0a263bda095c1a9025603cc3508dc7031e27541c1441186d60f5a0c7c8990ea6063a0e8c1af15b216e42e6418f882208e47c981d08307060c0c7812a882315240e8c1d106b32f9c6e3891106870c0c3eb41d1846207442c68899173a08bc11285450b1e0d0c1ac8911153d0d6647f89d08687149482b81a31222173c50a800d00320dfc54f845d0f2a0d64208863f0abe0e5437f41d1868608540e8822e9133060471c47479132229a222c06919910d0e5ce822f042e151429f8001034624441a180f50ea22fb42f1805d088a0dac3a388a0868704a45ce822f0a8a14fc0d1858d0b1e08c45f283428edf38943b74bef86ca01721a1c9c500d2039406f827f0f32167c1a184fa97cb085c2a2853f034616342c78be50b2a03cc02e836515f613ea5cec58f1bf124465508b9d045e08544b648ff8a4a23fc4888d9c97db08bc09480f50ea238f46ff812b0cf6178c05e823903021514112883717c607b401380e51e952f9e81a823897cb143c29f858f0b1a165427d8be3125e172a5f1c1ef04492e765f18db317392f8e0d4812b01e636cc2e78aa1954227123bac77500d50bde0d482f697c31f7c0c94bdf87d6028c7464bb997722f2c2188cb897b32a544d94b478f0e13ea598c08b010e2202558c581014a08920edcab103b3076c0f281d9168d07d610a8bcd045e0cfc0fa8b3103e524462c6858f03461e9422b891090fb21f465a434383da0d0a5e6c2151a6d2f16341834b0bd52a8655090269787132c11e4aa183a6077c1058aa08a0b2a5411945018a0214146684bb9885a10bc5e94b2d97a22ee41028b2c95b3155c2ad877e956f315c56c81dd18212ac65b28aa503ba2cf24e2cab1156e27125e0c0c104ad286650c837e977b3ebc2304b95870e2e525d9c229143121264248b689763437c11c4bad8432401a5cfc0571d192e767738ad48b9b182c30185cc88bb367450a845b08ba14b47d745cd8b5e16542e64231863608c25cdc0851edd2e6634f869d04712e06060825494db1a7c7b849c596b6082c65545638ac62712529c64b07c9293e1fe88a6827f0b8c17281eb027d00b625684ab00590f061e08cdc86432e6451282fd14a508c6190822f846208ba38bcd650e2e10ac82447179aca428438b4427884e20e2518c3b707d11f661038ba68d933f5467e42f194620bc43648a4e8faf1f5c10587d88b0f0e2c536423d8b0e08f2518ca3105e1234e1fd83ef11a508f611e8d25078e2e021a1c2c70685290e2a48238875f0ebc6a34a3b969a28ea4f6c1d719ed27568488590861f) (ReplayFast.packedGroup 6 0x3060d380af012a24d472180970082111c6ec8ad5053600040548a8b018225f4155898b07e62622169ccb305a62f3a106c20d164d1236476867087ff12341d241e5963a409a060ca8b14c200940f280c083ff2e3c6d140c194c200940ff850307fe14da03dc07b01820b644194ae99e3e131a572cae5065e089c16582bf0462069c51d80af1fa6088427484f10ab61a0c23885ea95cb069c5664865843a219256dc07b05b23ce45c04ad9857e1d443368330937b0b643f149919b0e26423d6c9bd0f5926be4d7806a922f074c61e48ef922e23ba1d0c48907412b3e75c83b703f218fc2474991932213ea566c0af013208ba2d1c5a310f92ade51d8bcd14d529865308c729443063406585e091a7125c4698a2090bf217c3c94a199d2a286255ac1011f592abe8018a3a932f36b41499080925b0bb4183899689eb3d3c46843c1925a0f02101d03709ea080c56743c187822de24f1c68f1f4514ee4e8853a8f5b278c3d649e986ba294a3f0c9e90fc125e62e38232912f225c1fa8978955b3d3c45749ef93de0fd445a49b787ea26da0eec08503b92a9616282388bcb08c42f241dd954e077459f495792ae0fd444a491786160c3448b4aa39742078c557490b81c6132a439c30b05e6242a22dc7cb08b621ca389c06d0e25238623588e08d0b0da41f346498d0a1922474c9411dee02b2294c1cb0a5237a45a143ef87de0fec4744a9b8232249c0b549e587ea2792291c52306fd27b64f68c30884b33d4672842517ad2a361fa846b14ad27c684b828493bb0fec17748ed83be078459047f1844a1fc43e148c193ba0994460483186be2d7a38bc07916bd106e476841a884f119421346b588ca1c5a1e1c3c316cd028e05186b486370c6c4184857813a2f8a07dc0fb13e108862ab8220888f06c42234779822a2a6a1e2c01507890c663368778803b0c6400e42498636215a016c02d1e81048e82b8122827f092409f48559ec60ff442a4a718b02254e43f836186c227da040c185031a0202498c2ed1261222e4a983fd1116254a513c6bf02d10bfe17f82f3061a289a51fcbc9194e053c5ad424f817a093a48ecd691971093e7ce891d049d241e6bd82388d0339c434048d7972e2ac23cdca3f11ad15fe052823484a7241c17c897284a30a9c0f18ac8818b094c12880c50afd1ab6356879b139d08861108fd294573d2c7ce80f50f4523061358cfa900723045a088028ebf01bc3af47cb8cda1f2a50fcaa315a9281e0ce8fda93bb35b465348c184d209941358bdc8eb71d6c582488785720ac446047e38182093a1e6cc070fc50bbe1e68887119e0bbc44a49db95ee02ac5b8457d86be15f41f247e38fc62f5a325c64b1b15272e20c843119d901ce4e789dd139601cc4ed49fd9802356c2128d4c8b4311442278be088b7168422d49f78bc20faa4f4c31d049d244e0a280ac90ff009c2f0887e87970f2c0b1486d922621b2362c6c51399168e12785a305cd26be23589fe91f323e401349ab87fa0fd4515492191060ff449049a5938e12cc48a4999838a0b32180c30119bd21e63b2878d10f2039a4c9c40f047e0a0a49dcf2912ee132a46eca6508d6297a417c82f11b924ae0c3818102c50b76148829305ba062c0c9463b96520754628445d88ba18ea452c8a513551a4e34786890d262a322f0c09f0bc1222e1f9888a89db13b416648ff91fe2b3a493c4cb1e52249a092c5670249249e08c88208acf05840af8192810302042b3491d8b46373216ec19305ba2e02488c14d174123fe12f826f15ca078c64f423f8f22381a0fdc1fb047d1d6e58c8b01083a2c2220dc9fd093e27da0fdc1fb083610cc3ad441b83f6106c69148ed893612ac50348538342214a454d08d1b3a0b3244cc0f708be19b444c423fa19608fc69384151aa5226633a867b0bc921f62e4825301e20492425c84b2029214e0b583c91e9521467ce88ed0249212e79f87668f9719d433d867d0bc9024e04982528edf2a5450a8ab08eb71074689464f8f963bd22f9c3f913d116ce3ad8a7e87f30fe45ea45939cb628541be440d919a0bbc449402f805e0b7e23a812a854f2d4c7268bfb08422fa2115c07b05bd02b600a849680b316cc327806a805f08ac02c802f21be2a92018c2c7045d00be01782f7015900be02c840d01c600c411583dd054e0aa44f3891119aa32e46698c2d15e613f401780450b2510360188e1d00b10a76425885116fe2e12018c2f7006202b602c81a1045600040f3830f045e1d44337899300d2038c14e8e5f076d00c6018822b15aa1dba018c12b05ee126402c84bd045e161411583a9015a01640d08465029624ec53883d710fa22644298217076e00d41ef87830aa603c408380f70156103457580311569018e2f980628e731ce450f893880b308ac02c82f715491dbe81f89a48be7249c15c82ad12550a8e4cc89af121e269c1848e5283b70a8c4da40ad83b602b2257c5f30bea2ea202cc4af00b2247411584cb03ce08f43a88986895f1a8402c822b0996375c0008ad5113e23fc25783fb115101661ee822b155a01641eb849900020e1423284c7071e1c0c3b7491d959a08ac0008585155a247426582a7156d24760958465045600042c283a9123a20fa566c22b0002161456a8acd054e02b41ee889e959b132c1158059835208a43508058956f227c0564aad8456))))) (q (q (q (ReplayFast.packedGroup 6 0x2eac1048b7a83ef08c40fb47718462088443945078a0e1dc200fc3d1003d11362268f088e8708240fe8bba8c5f17841f3433b8526166c3a18b450676195c32a86830c5e2522422c46b207905467f68462829b053467d414f908a05440a78b76908b244467b483b926e38aa277c4ef051518960d28162896318942588437083e35420cbc1971e1d20a641c883b084e10d46ad414d82a205345d2442b96ae10c42158cfa86b70d6c2208f00904f0edc80190811089150e2a19081076d09162758245039d19f61478b44803f007c37f800f00222e322abc3c715ad06260c4867c863319ec18c44b5896a209a010c02115ed147e2ab851e904706bc4cc47e783522b621b0c0e31455006e00d8360831f05fc0c742938cf60a4a029c0531b3515ee2bd88568fbf068c0dd8a8f0d322b720cfc19f00e2281a2e6c50f0b991de60888778827f068c09f445d8a5a11722dcc1af133902a605485b88cfb05f43ef43198cfa0c621b0c00d06c11f560d18a90831f06340c741d18a1e074223dc629093e11ea3e7d0730cf20e443e5854503cd1d0627d839512d507de19a81f68e2f068c0d08a268d8f01043a0439f874a1c5c1cf4687883a2afa339c1e905f227ca0bac68702e9199655783d68cc306840b244dd8d3a27521afc13d071e1f741af84dc8c4b12c44fe45db86ea04aa2eccc0f04122f722bfc25b1441151e0c6829f10e11086210891d199d10862a38cbf084232ca2a3cd69083a32ba1e5cec71c2a16ba18ec239045e15dc11242ff84621892170c20916ed087e29d840e832306840d188211ce21d7c6f9413585fe274c17d8307139d013603881a3034211d4093812900de15ac07b804d0ce637dc31090a71dca00c411c82330d3e079431185950e96176c028851315ed02760d188a512a626ca026c071009a18445368238809b11d4038804d026a04a2026c04d0a82151c0d084751dca396c04e8071034611d43f381a100da01bc1268f430faa176457b8232813b01c40d1806f00da1afc0d081090d8e064a026c07112fe0b2c2bf81a1030e064423a8e99009a01c40d1806f00623b944bf82c905960274013818d06e63f5c30b85410a8e029c10f8781002a20a204ec09d046d0b7e2a488ec84cf085c1174031834200c472f41eb88ea3cda018c0dd01c207ac165810500621e8a127c077044219943c041eb863a04ec16f878b03d635c211ac1a30c4a19820f5c0e301ba11d409d81a31f261f3c133824f046a038407180dd02760c740d081a3058e07ac1e58660846b01c411a424f8276093c17047cf81c2037423a813b063a068403881a31f3235d43e68057058e17844118e951bee3732133c69d04ce0b946bc87ce84cf099c6fb4b2187ca08841f34b1f83c20d1a28fc2190a3d2c760eb8b188127167c0494b199632082c1048b3e963330d41038b4890c306c477f807f10c12c16401806a95f7073c2758bc082eb15b42b0817495ef13ec1d98856852f19d433686ab052d0a4e33682930fc12bc617b823295df1a4415c8fa295cf068c2df8ae690cf37dc853886695d31ddc3ba82b911412b960c08e90959b2f641194aa1857a384a05bc261016d29860e98f64946301c41194a21994208246424a1f8cda1a8427649f58a1e183c4be907886671a0c1998ee302d926661d98f9a93170f946c5836d06d23a624c4c66d20d5260e32b86550b7e1e1c2a5497d8cae19542ca8b468bf31a442fc49778346004400c81648f871f0c1194829881620a230dc6131f0914f629e861a92db063c0c943f3830e04ec1f942dd820619fa049c2dd0125253e242894e926b1614476c071047121f62328dfd0a6214fc1b7837b0bfe1ecc1528dc1005d148e291838490e7199434147fd835e15ac3fe483381c203740d780270d7e2a823fec1f903ee0b1c3d147c780e22a923c4c4c102d5012e02580a68eb7061c5104297852e072a36bc55b12b11ab6260865e8ce319b485946658ab607da228c7fd165d0b6e3328fe6834f0a4456d8192815f114442640978b3e0b6c341400b866e011c00540958c1e1932038c231012e01c449a8e870f12025c0388e87034e02bc04a89768c9b1dcc76b45a3933208ba04bc231012d14de72e8a3a8a1b03c44c1409780e2025a1f9c9590449089e162822e812f025c0958097034e2b3405789351d0e0b1415f822707e628ec274cfd3213a1e721ffcfcb1d420d9a1f9ce9910fa02f42788fd30b450f160ef875a8743131411e418b80fa0ffc0c54171880e05c215bc40f05010aae1d08b7c812f01c404b42539516078453041e594621dba060c7ad177e03020aec87304a5030672086ac81333cfc5744097834e02bc04c8dcb0002025c0608fd30442156c3d08a988183069c6ec80af012e2b9449a8e4306ea026404a8dcb1d0e000423a84710ee62a645cf8e0702ba0aac06083a302e1030605483a903ca0302155cea5098905761ee896d02b9030601286d70a1a375204bcae5126a390c0d380af0132025c04a8dd91d0e03040d78fd303e6400c32684e909c213c423a8471200a172c1e28e6b07b2131c78f8acc8183069c057809915ca376400080a9018240b450f80250dae27d40ae40c195ca069c0578099012e025449a8e431b963a1c1b48041088e03043e384df055503060d380af012a24d404b8e430182068c32642ab834e21dc3e384e9056d) (q (ReplayFast.packedGroup 6 0x68472e87cd170d02860508a0112562d443d180a10b360a7c34c83330b9606c42e386550b923e1450083b30772095c18f90df12561304117822503de0f2c384802700da00ba1e5cb5100de404a1dcc01100321b0a1d9c2990a5a073c00c877086673b146da816a853f02847c28bb0846b068c2e3416184323fc2050c03107721a5c2df85bd0b6e437c0508b5102d6195449581a300e2068441086dd22121e5c09c860506660a7c411874b063902861dc81a30b6e16f434b816100e2038405086550b920ecc4bc40a18342437c0d186970cba0f2c38b81690c6a2564050822e82c30ee40d185bd0cea19ec30286a51d8e05840af80dd01c208d485488290acd0b7616e822e877318441dc824e90530414081810702551ff6082867e8fdb00fc384478183420cd43fe456f8bc624da0e5c04f1b1a072a1acc4470add088e1118358893b396c4b843cf86f23be202bc057039d0c5e07a847e82f7109c41c882905223002077c0ef062e1c94390871502f60f3c24e409381262efa342c50f0b2a13ea2bcc2790b36214a215c06f00da189c3f644258a1e183c2a5436192920aa2187c8731396109217fc42b10e5059617f8165061e03740708efb06c239947f6807103460db44fb8463105d0d860718e6b09c613841b08f4b1cca3fb40af8efb01c203740d080710346118c41785f3013a17841f588ff0f9a28521b0c0e101ba2824765836100ee1ff2187c16503421e044b6837706d224ac0b185790d0a01c4450882f0d322adc26a830e92db197c01f806d0d8520ce52288ec8f030de41ba865f9be6208217fc2ff008205aa17fc1650e12197a0b2c1a100e2068c261883300da01bc1bc86bf02ca1e0406e82ff022a178403b8253114120ce51d896d01ba038473584e10ffa005c09c80770bbe20cc095496d898605aa31cc3e10c7125460cd8aee929f39bc8414713801a005c3894931a10601b403786c28323208409c81908fff068c070810308fd1e861b7837513320dec0174705854a0bda334c305126118e679180470e090ce630885111f0a0dac1a985a906f214c4152894f0932130425d83d10caa195c0d186390f4200043ff896d0b76194c13d84fb12d617242e887d712a211b42dd8df31af60ce411781ef0cd236da4a8c2a50fd229d40cb82c50ec11fa644683f512a11d5e0cf8756832f1a4483b81968cd33d3c0e3866914f21bbc3f486e708023f7c51683f51199253e288836b129d25f6326896d8b1a25224a7c3d90c223e1441349498c9a245e34c8936904f209c51d48e58b2a172a258c8e5096240c42ec472d978e098c39646879bd617643438ac291cb12c44fe85d9083a2fda1a3c347163e245a19dcec71c2a0f9418d8792846308c419d48018462200244cc231178121e61188afa846b08c411a43cb84620f2a3f2c2310fc921de118896c866b08c419a433384620cca433c231129d2196118897c90bf08c44fa484f8462260a426c23110cd1e9611887a4834f08c40d340938462024a419c231106513a611884e8868708c41a14809846226f203dc23100f5201e1188ada815f08c405747fb846221923f5c23110bd14a611885288b4308c42d0423f846208fa3f1c2311325159e11885668f5708c444c47a7846221e23d0c2311291102e118840a8f3f08c440445b9846216e22b2c2310ac9063e118818e86b308c41ac479d84622f122e6c2310b991e6611888e48f2f08c45c041d1846207423c9c23114cd1e46118884c8aab08c42aa478d84622e42237c23108dd1e2e11889ea897308c425c424d846209323c3c2310ff51e16118887680af08c402b470784621c1a1a5c2310695160e11885828f0708c43d5478184621e9a3bfc2310f411dee118879e8ef308c43ce477184621e62267c231099d1cde11887968e3b08c43c845958462165237dc231100d1b8e118878c8daf08c439b468384621e2a31cc2310f0d185e11887848b3f08c42cf40c38462030a304c2310e3916be11885ae8bc708c43bf45df84621dea05cc231017117261188682832708c40c944f9842e402210ec21d181913b644483f51285136e118884e895b04cc27c443384f2360a016c02d094212b42598a8485831bec6924291886a10ca062c0c51c81093e7c988ec835f1fac75e41259f26177c16186e311d9025e118822f042e06bc0388111020a08e40c980970f02182436b4097846201c411c822f042e044408282150232045404b82cd09da19d42f1824f05221e0c09283b71db63b5c2e48856852308c412782cd09da178c0828ea11f96044419a81190a8a388426d87650a45093e118836b0ef1025e14880970522086412740978462185c13a87810f2618e41188275017a0a4c25a8793132e025a148c275017a0a4c0888291058117265be83d713cd0b0613a85c9065e0b32148c2310522069c19a8e5d042e1dc42c78a98849f08c413a81af045e093c160832d00e21f8c30482328b93172425a858d0ee5234603888d0944f08c419a824c88ff08c40d0847e940f16a478f464b9726192a216c42d085e1762361c1a10d8527ce21c8ac493a71054759485390a6360a4e7ca95045d267654a9003164126662ba8a9517bd21ce5ed820b165d0a5e1188f2d042a005c14b8872926f08c455444338866176248ec5110dfd24460388d8890e30874746485790ae081c1058d0090af) (ReplayFast.packedGroup 6 0x1c445943559db201f603e8192866f17246fb81d10c3d0ca61e183af17450bfe1f78a54812311d4048425b8dde1b9c7ef42278aee15d47e641c98c1e41e20dcc68b065243da0a7c1a3156a378a09fccf904162dd2068c3e50c5e02f42d3400386ee0de409f80030a26188440e835106da01c451d899d0eed00264788a3a8007053c068813f06da0de401f86ff075206e40e4822716b6078400185f500120d542bc882680132db438087351b0a1a8c28c833709fa2dbc3fc854f00121342113cb79039306e40a780d1027e0db401f820b195633840f080330bea14646d4876f04b6340464184330af106e61bc8b7706f2082c67e414f86ee3fca068c873027e0db41bb807106f200fc0d180d105fe144c384814f039212ec1aa83ad044e06e41f5859b0b963fcc20c88550ca2118a1f5c37906da00fc0e48377027e0bfc289835501a21c240a784bb044e06e40d183ad10e601c413e877f13de10643eb42278a26180480a827c83930de41bb836d027e0bfc0688513029e089c70a81c8875b294c1f385990b361d6a113c03f06f204fc068837705fe089c1b688730a26053c76383ad02d6105a1d6c513029e1c240d1860104fa40542078637117a198a17fc2850759089e2898a23029f27c415440d186f20db409f837701a2429c665814f03932b941f5414f82d621cc038888b147e053c0f089b281a30ddc09f9109027e21cc068827d06da0ddc09f8379214e00fc310851306aa0f9466580710fae07240dc841910a90726843840e81a30db41bb813f06f2429c01f86210a260d541f28ccb00e20344459413f827e3e4c4768f9306f22a7a09fc06d03920bfc1bc803f022a0a0c2898227027e2a8410e8463128104fe162822f022a0a0c2bb84631dee171436687f11f5a04fc2c181f8844f1f1c17f41c985fe0af412c837706f200fc0d1827504ee21cc0368429061e089c6728cf119ea02d427f86b7039230ba113c36d007e01c417f82bd00da10a48678645044e2a540544227844e0bfa0e4c06d0236072410d88010e8e21e2214c1a30c9e03242c1802685ff0454084836d06ee0bfc28987b71f0a10a426b8afe88530bfc289836d06ee04243db860c85ff01b408a836d06ee01c41bc803f05fe14ec21481e7139a183622c87d68a772efc1e6853b09af06cc18142ff82a2135c5df85f311660b441a882ff06aa3fb44c544d7843e0c3c28288548853068c2f988b305a20d447c4830f05fe0d5401386c3108e294a20bc0711116381442a43ad903a188458241b983722dc21c6c39114a506e61058cea80072ddc5ad85f508ca2dec31080031ea1007e30686571ded000e12c8b7716b607844638b6b0b520a1427f87f70f0a10a420b8b7516e2007c5fe8b7916de11dc2a783ad0b16135c39a873b1b0a1b3c1c6800303711e165bb8b5b03c216a423286210fee26ea3bfc87304d231d2364c6c904121f623b7c26b0be23efa3a5c883117e22b47e8871a8e8f01b403781428e670cbc11c40878b6a021c322471791ae08543b7470585523f442ec45cd802a102a068c85501a2222a1b0c525035a17341b043af87860eba0a6c14d0bb110de2ab8d60883f107c6ab843717f5024e12c809310051b96038882e8db32c441f08b0c8d9709b413785d88cd319a4484457f84d615fa355c2590db118163a388870c09199e4968f968a531e1409e85288c0b229c46c82ad118517fe1eb8b7d037917763ff86c28bb70de42ed45c797a208245e4428d86da0a32279c471101d114e22984ca89db180c2aa8684883b195432b85c8865704c40f48666851b0da409541bd8b8e17fc27981bd128e0004444828d12720cac1fa8943038e1bb438a8f4f202e08bc3d983570dca10744a2428d8b8e0004350828d0a62375c276428d8352171c35085ff0d1e08a448c890f037a251c279828d12520afc19844f3837a17744a3432b8b8e0cac3828938865718142ff41bd8656243c0de81a909e637122ffc5c70bfe250c284894c8bff00041fa88888bbb119c4a2447381ae1dfa195c93900e2222407b832b121e0fd44a18dd3129a1c344a241bd921e01b42388e2d08e625342e38229123237042ff90bb12520ac40de9019184d11ce0d482cb08e617722ffc90f09e70b140d9891e8657243c19582a50572253427985c6865701c4444819b01ee0fd44a18dd30cf21a544a685d106561bb43a483fd09a6252c2ff853103cd181615c890e8b8f252c03883fd111116fe0be91068b6b2374236846714d10c4e189903b19a5159660c81d718f5105620a8e0f160210bc589441595722b0420a8abe8a1701c457844d9835203d47b340378bde00dc138850b1b521b2c26c87330b6910ce73280410b3610cc13c84c11fc914b65598209154d13de0d1887e88b713c422d42f58c8e0bd2229ce67098d107e20e841f0bb10ee648b82a887130ee409488190ca20e2429086990aca35ec28781a300de01b401383cb804208ba1c4c65107110ee61dc898914722a4c59c89b887732b9c32881a30a1e16ec1c48ec710ca148413c8e3d0bd6068c095867506e601b408790cf125e031c854887687131a640d181010b91069e13b81a7170d07f63a181fd084631aa199c38909ed0a7e40f878700850956229879c83e71aac6e04137842e07ca050c59b0142170c14f8255026e36d4410429f82763b2c05085c309c2))) (q (ReplayFast.packedGroup 6 0x146603883730a9d013602e804c8a17269c15c8a648a0b23d446a82b9114513a60988eba85570aac11e40958a1e025442783d4899f0174841422b8ab608aa261c07101521912190c46d08ce258a180c30106410ade78482b6897f396c426441b81f21cbc3d643d58c1e2504212434788e2103a179c58f0c2a38d2170c2e1174d0b1e05e805d01cd0a4e3258b5e83871cb413581c284eb1a94311422180ba3b820afd071219e0dac0f3413f8a92149a07fc275017a0a4c1ea40e380de197a070c46b1cfe38dc42240dd83461c4a04bc16b00bb0374070882900ba025c3d182c7097d025e41481a101ba038404b8193058e017425f409780ba03840d081a30d7e04fc28583310cda025c0e28750812f025c071813f1f260aa402e90f5027a057c41480dd01c2278463e806b083628ec4e280ff10ae1e042f88a990412358209fc09701c604d407fc13d02be025c02e882901c603740708a3b0f0213c476186ab083604fa04bc05d1052037407080710346437c1178239058e19fc0f986990ace005c76382f31475017604b832f057e20a407180dd01c2068402e82c71476061c11087e1068d017604b82bf099e28ec08a882901c2068c23f805d012e0afc2ef8139065e0b2c06e8781175a13c42ad80ff0f39025e07180dd01c201c40d1822f04720b1c3fe85770bbe130c2d1831d015e025c50f8e8e8987049426184cf979a28ea261c0e301ba038411782c700e208e42bb8b99063a025c74744bf8a1608ba256c4f114b61552253c39d0985123e49f808511b111e62ba84f6876719b41d940ff81fe2fba189c1e121590a8e3358312831715540c5418989be0a8a09bc187031101de03b813682ff163428f417d830e05f203dc18700f502be0c3817e8037063405740198032006a113c001044d063e2ce818e8887068c3a043eb86ea21f21d0c3a907410f560d887ea86bf167c4284171897a0d7a0a0c14102e10d1e2748192867f0fec546432ba0f623a2189c67710cd0c1e287886485db068c4c842a389d620c2146c5a109b509762ce887682fb05f4404407b82fa01ea0bfc17d100d02be0bf80ae848b0f54538423b87ea295a0e9c31303a610e41a341e98096064a0e9c5c703c2074c5da41c38bb2288412e872c83730aa412285c4811f2264141401d803a268415181b900020c1c4d6401d83d2271c0e18915051a270c00088a7010a0c444d2822912de023c00e89951f860cac35d401d867e0a344e18001114e0fd44da86a107f626b4114823b051a270c0f489c70386245400088a7010a0fd44da86a107f626b4114896f0aea0c4434489a50fa623ac4e081331ede3a4c00e86bb0e320bb4253863d099e110c4df433f851a270c00088a707ea26d435083fb135a08a42ba87d30b3e08ec176c5751bae135c320895e8477400c4ce84111bad06e60e181e9134a271c48a81b907d627020f4c2a30002229c0f48001114e0bb4000823b045225bc34c8dd70aea000445381c3122a02143e98ab50a8a172437489c1029e19cc4ca8a930a3216ec432833f072227a43be423b914e070c48a8085134208bc2568e7d1381070e3e981c308f2270c00088a707f60fd44d689b51bfa15d411d89c709821a64231822f1d8a2ad430b8545091d08ee23c89c30002229c1fd89ad038608ec4d04479838624d2183c3fb114d070e0388a4f1386070c87a42f3843207e431a85c8847726ec255830708f1070e00088a7038607a61fd89ac8387070c0f4822f054a268400088a7137608ec181905105db0fd44da423b9e9e0fd424c849b136a39ec4e041c383d208bc2bb89a1132a0bb44dd8479138e1a640e1849b138212fc39583b91d1d07a60f482290002229c16282bf13761cc44e0849b0a0907a611486a1058a0afc4ca806b131a08ec179896f03d2000445383f5136a15d475f878318a5141611481c3138e06744dd87d3058a0afc0358fd10e620c344e0862913920c0c1fa853883871a642608ec50a0a26841148de3038631ba23cc9bb095611e229cc7cf13690c1e2828307138d141623c86990fa62ad432e84c1060a245223cc4791c49123e0f287b30bce0fa223cc001114e0fd44da87d30f9e0c0a0dcc1330d2a0004453819d061206e47128157086226ea1f5c001114e0fac4e383091c4a0fd44da8575071e0f941ae830287d712ec31b8eda8547270c146c3fd00e2229a0f9ca09000202845494181800214e454980a1141103f6146800103020dd41bb81e71f5a0a8c33785730aea15dc4508ad503e62b441f5800d01fa1c24800840f02a23c9c247875509190a8e0c083750b221a8414689cf03020dd429d85910d420ddc00088a115d22b5411782151515060614680010bb60e0c1b681a30a7611e44d688a5114205bc6f28dd71bfa26a40c0818d013e1a8434c846b024e189c151447986da14ec28281e7200216d429d803f06da079c0d18cc908f208742c886a115d2261c15a8e8b13ed1416417836d0a09153e282882e8a77176c29d8377007e20b229dc4750c423994094452d8a5a082c1038afc8a3319d42b7898889ff332421785c689af14fc55544d197723322219c82b180a2fac2188d2c8853163434244178fca24ba03ec5e1004e01f46c543ef8b3221d21f5c5770ae615d45878f8e832f17440f38531032d0cae36986df06550ebe00085310a922ba42fe8776875b) (q (ReplayFast.packedGroup 6 0x356544862b00e223cc0ce8f5701aa272450e846509b106560b9895d00e223cc1fd80b1093207a4544849f150204f609e822082e705cc25984a1151207245404173832a3e4c54381f702e50656188830b03da2a220b9c07111e602147e18a2f07f602c442a81951eda2e6c0b9812f1502190c0d8838f14fa125c2e9884508d638ea0fbc6bd0e461aec38c807111e606541fd885501623e4c543903d108a119453e835d1da206c48398401172a2a020f6cd7b13f106c603881b083d301743c441c980e223cc1fd80b100e207241c78854839312ec799863700e223cc1fa8a730d6220141f7872a83631ac442a41ad80ba38320b2c05d0d850536175800281e7184c23740dd803e08ba068c6470e09032e2c78428816302c451e8071019608a449e40cb816228f40d48a310d42007c19840b1816201c4285832305fe032c06e8f4e819701c417f80cb0162299446f819b0a163c3c37687150646134c16a8755034204f41179051152a029452f835712b6064a065c071064608e40658a170162299403888df0336142c78786ed0e920bfc19180d101bb16d4069d051045d03462ba84690879032e0588a6500e2237c0cd850b1e1e1bb43a4869107fa298c065847114be0bfc2e9857507d6118a065c07105fe1a6453288df03363c3c3768749108631b42da8a5f1e9e3dac24c85a9156a1962058c32300e202c4059c07105fd02c62848238811701b403785dc80af0174437404387d208ba01cc21b0f9a015a014c0f10195007e00f805d011608a416281a900e200a473580410a22060c3d34029803e0174162808b00721a841658119070a14fc2a2858d126e1f54295823d13ce215a00fc08b00721a8416282cb0052010c00f853f0a8a163449b87d501621b0c29582d5047a279c0a681bc81631a841658229057e06a406e80f308e228ec3bc877d03ed00a604580290c4a04f40b24029811600e411486a1058a0afc16581a9003e163449b891d06ea2064295800f1be60d7c16a909f18dd007e01c82290d4206a40c185910ae215cc00f80288117022c01c82290d420b1415f82cb0352068c05881190eca02cc29f85450b1a24dc25a881901a20dfc1ee83d71c520d9c2638841072a1eaa068c54500e2068c1a9836b0d8e1e9c41380d08167022c11482c5035201c40c18c4506a61e9a058c03904521a840d480b1016616441c18571003f043400f40b380721a8416282bf059606a42c6893701660dd41af8edd177e1832059c2290cc902c601c822901620dac33240b18d4206a40c18fad0b220d2c2b8802908e20da44ea80170e8a1c1a045c03904521a8415f81a900ba18944958e5f0f1239c409e8df3027214a4045836906de1f6a045c05d034623e41a98042807304540848121126201c40d482cb058a08a408a810900de048401c808b0d4202c41e785910ae2007a058c3dd07ae38a42638489072e07a2045c2a909960b543eb80b1084e022c5d1820916e902c637f84e1003d00e608482c5059606a4350822903462ad432d8ee3003f07dc51d401b8d3e09d2002c6b9000a00e478a81b1085e006c63f8209192d006e0d686b9000a10e401c8f15036228840698423086a1b3c066801b06f60d148168fb7024215945308f5d1845006e1bd80b10392166478490ab0036113c00f8c9b1eba0484059401f890a121c08e81210f0e088c2a384df003d07261bd8c8f1eba048463b41ad8d72001421c80391e2a06c451080d30162108c21784350d9e1abc0f681c919162b7c0fe81ad1ebe323a0d6c1ad012a143c30785250b0a32446f083bf0df20bcc2c684290e7a11bc2a682f483fb2b7c3b48c1c83931abc36780390d723c5421a8005085e108c06980b1036210e451081ed0b323c248558fb9090a07f422781c9082a159a118c1a309ad072635c80050072034c05884391e2a06c451086cf085e1abc21a842303da16647dc90ab090a07f42268f09089e07241a283808393153c0e441fd95c23edc7af81df03aa32546648c1f0a1e14943088dbf0b9607d44b541ed99262b8c64685991e1242ac2278f5f0ed2326c61081c90a1e183c71a86370fbd06c601c86b901a602c40028423086a1b3c066851f0a4e08c40d881fd05a619f40f68fb70b363c24855844f0c6e14e4246854f8c1e143c3ef8e3485a7166c0e48257091a3eda12bc2771e2507f60d885270a3e1ae421a86cf03fa143c5698fb683fb1ae428f8231019a1b3c00284350846149c0d8861b068e07b61a28b1505a6077c7db41b184620d1c11885270a3e166c0d880390d72034c058800508461b3c0668555168a403412b855b1f6e153c3368675123607b44b281f5041207f20f6c67b10be07b451d455b868a156c56a8fb68aab0d142aa855b0acf29ac7db455b812a143c30d802e8aab166c14c828f0a9f3edc2a78aeb1eba105458b454f9ebe077c6608415812a072432a86168463149c28f80390d72034c0588005084610bc36780cd068a08c420a8fb703be0754664867d188508c6293851f00721ae406980b1000a10d4367842f0a9e3edc09582770f7e27ec28782308a9f2c6c7db81df03aa3324623853984ee1efa293c6b9000a10bc3eb83470d720014211842f0d9e0334293853906f604846618f5d1aa914e61a283aa8a4f0824672820906f604846518f5d19d1147e35c80050872215a21ac4350009) (ReplayFast.packedGroup 6 0x1260968049176e0dfc09b81e30276016c2978dd1142a0a54796805317660af439389310181014e0dd852f00a6073402d8817051605ec2e482a3065a23b209bc1c916122ae42188b02825b0124090828b176e08740278817025a14bc0298189037604dc40041bb80e21cca0c4c52f00a62a840278817043a0a2c5d98801026e1a6409a8726825b0124090812d031104ee5b1842d1a5503661458259043e0362096c071025a10b41b98c4b0a4a3a543b58aa10376036409d412d96761dac06c8373167604b40ddc17b009e149440b8e5b1d2a1d4c277858f0ff504b6038812d175e149474a8aa102772a54459412d987e348c0278525102e396c550875305861162024c049025a07b409081d5160e07541048af4825b01240dd812c809310b40eb81d5037604ec0e8803b052207540dd81d303da048430c81550ee601220e9c58d0b1e074c0f6c43304121c9a0e9c03b052207540dd812102aa1c74024c36f03a610e45638ac315760efc6f0851d0092258437a83e10d460d6c55e41d380762c345958b250a3a01241df8de112c21bd436c86a306b504ee0dd813a83a32d8c09089f30c7507262168a76825b074c268837b025904ee2e3843903a61344812837b15e504d63d6813b0269071e0f18ba683630f14210419780a61b8a0c4c12106f905fe4e285f50d91050616d84b6824f3c3438f873507e23f3a092c1a3014a289c55840e785520174087803d0dc6039c761853681cf017408781251af200f437180e7017628ec704807681b32e2c21687d08197286c1568a46804f009c04b85da804f009c06580d91af625f2013c0cb004e01c404b8095024e050406f817f071208e20bfc1a30b76025c04a850f0a4a38d42d68a19042a04ac4b5806d082d0506065897d024f032c06c410195f230c42838cf881b3068c06c40cb812e02542a085490c16180c03882331476086419b40278346025c04a850f025201b41bc80270a8215243058603009a146406584bf10e21e3c27685af0aa20f4a065c095012e04a401385490a321504037837300da2b9403881a3148606a4093824d01e23e24065817f1475032e0e887c2804f025404b812900de0dcc1bc806d15ca068c28780d9019606240cb858f0b1a14fc6f281010b2a1a141dc8e210c2e35ec1e5842b004e133440d85e914b602c44c38141095213fc2628cb2832f01c40d180d9120e19320c4c097012a04a403680cb00e2068c06c8ae50a1e06247f5864d044a139a0c4c097012a04a403680cb03460364572858d077208946bd822e8197068c06c80970a1e149471a85cf10e20d8479680cb207218241d9827c812f184404b80710ee62a9476b414f86421d8a04bc0970346053a0c0c9dd0e71025e0c482bd04f6007c0d180950ca606040d0849d045e025c18380e3126215ec2b54181831216ec0d182770a1e14fc26b819703020bb40e485e8832f184429f81890b760af403881a309ae18242f5827b003e0a9428785a90a62065c0d888d9038e0fec52041c7803e14c42d4850f012a0a94308818904f616ec0d184d70a7e0af430485eb032e06c449f8a25026229340cf81ed093212ec0e48a510c62382c0e341b180e2007c29885a90a1e0a94308818904f616ec0d184d70a7e0af430485eb032e17440f68499036213143e787570ec1071e43981c70f7a33ca0e4c0950671071e10582010d6506c60d184bb038e1dd20cbc6090ba207b403881a3032e12ec0e38777033e06c20e3c39b13d1065e2e8849900e2068c26287cf032e066c0d881c70dde1ca461d86e70d2a29e453a83f512aa28b419384191fbd06c62fc874f1e1d065e7a781b1032e223438688808363103447a88cd11fa21cc506841904b50626308853f03463b8c065414f8c220362079c4f1072227a206cc50f12821b34065854a813f1d0c439409586ea027c04a853f0346036427880ca81b30dd406c81a3013e17a426b40d9813e036404ac09507b903660d1860f0a7e16342c780cb0f3e07b4307858d0772163c3cf809f00e2068c29f80cb20da18d42af839906f603cc01780530c12165427987c520720524238840b1af6174412c83a908ca16a429884991516053c282866913b621cc22a80b501b1053e0a78e271c4a1d5c247414f8eae382a0a4c81f01be0522079c60f0b1a163c3cf81a30a7e032c304859507720dec08c811f1b1a13ca06ec5590b1e185c14c84ac813f037404f837516f903761b78008813f01c40e480f301ba053c34d81a306de10944178189013e0cea06ec1a301ba03cc1b7860f0a1e16a40fb84251fd62a643b9882f0a4206c20fbc37b06ea11943d0802f0eea422c1d781ad033d072606e860f08ca16a42988499012a1e8400082f70eee2ba40fb40f38c1e0f5429f81a30d9a032a06ec0dd07aa037421285210c1e1dcc54c850f1fd6068c1b78071039103761b7860f08ca16a4079849900020a9429880dd0eee007c0fbc4f5208a1dd206eca9501b903ce2c6853f0346163c342850f01e607b67638608839320bc0d8ca95046e0f9418d839e832b00bc84581ac811f0aec04740d581aa0654525419180ba06420cac07121d905ce07b8dd281ab01c447983fb016205cc4ae81e902e625740d889f9032a01747c98a8715120c3406a87af145d06c602e807111e60fec05888550352068c82082c50cde39c43dc806f12a5)))) (q (q (ReplayFast.packedGroup 6 0x1d941b7811706ea04640178525039e025408981971b8200e40ff812f028e003c04883d70e8a0d3c06e8a8b0afe00940ef83be825f0dd408b8119005e149402e8113032e1d946e080390022003c09783d720360f7201cc113007104be08c8113022e0dd4017852500ba1d946e08039022e0dd408c802f0a4a01743b28dc104520244066812f055602c40de87390d820ce2083c1190f4211c4048811706ea00bc292811300ba025423280df01ca17ec40f812f038e041c15580b1066e05240d887370f22122c2ce8616829301740de8339019a12644858d7b07de1ce418d83ed0d22055a083c81f0226041c02e83d707ba0d542448148838f051c5498f47098e0e841ee80b103620cda0cbc525032d049e177876d1219024604a8607012100361ba86c91cca0dd41b48377040e071c384800f1ac60034296858b0fe6078c5a68209001226745d68b6d0ff2118c0938a58838f1fcc6b18b3717122e9c5598b79038e09b41fb8f5e840f08741038006843b0dd436441a383461d7a038c071043904fe038813e81b701c406d40538346014a0c4c071031103ce0d180f2830301c40c0401b8346006a215c1a311f1105e0d18416871b068c1c6407d834601f2043c071010d10a6038874a884f068c3a344258346116a20cc1a308e5028603880a0882b01c453a440f80e21fa2206c07109f10fe6038889e87e3068c23f429383460a4a1f7c07115d1050e0d18142813b01c404e43ed80e213d21f5c1a30cc10c76038831c82e3068c0b843e1834614f21eac0711599012e038804a879f068c3f743c780e22ab21e2c07111c10f0e0d188d2877f01c444b43b980e2255a1d9c07113dd02060d18080875f068c41a43a980e21e6a1d2c07112410ba603882e8873f068c489439b834617821c5c0710be50e2603883f886c3068c3d5435b83461f2a1a6c071107d0d060388604815b068c056433b8346165a19cc0710eed0cde03888a085df01c4177432780e21d82191c07117050c7e0d1831e8643068c576431b80e21dd218bc1a30bc909360d1824c85a301c4168431383461f72186c1a3106d0c2e03889b2860f01c442e4015834600520a2c1a30289035e0d180d682db068c0b642ff834616b217ac1a30ad5029e03880a685e701c445a42ed80e222b216ec071117d0b6e03888ae85a701c445b42b980e22202156c07111390a8e03888ca853b01c4466429980e2233a14ac07111350a460d184fa850f01c4455427780e223da13ac0711191096e0388644847301c445d423780e222c2119c071118908b60388904844b01c444841e180e222120ebc071112506fe0388900837301c448141a780e2223a0a9c07111f502de03888b8816b00b42638c6e80c314b40f186c8808f1ec4058403b875200ea01fcb1d0d9100ee28985c50dfe00fc00786cd05520034732803b012e1c2c0388e991be60af41a08d43142a075a01dc6ff007e04a2009c3ed078e40da006c0130e12003c006893a80271c24009800f0a260ddc1b48e650076018477b86cd1282011c07e80b480cb019460440b580e2120470f8863074a0f9c41740478076018402381bd0a261c24006809506ee119473282a5068208b40dc815280cb082c59a40618c2614ea023ce6502d500ee732816b08ea0b541548259012a0ddc1b48009086e0f0c69c8ba300c22c8a019c52d006621cc01d86c9000633741898caa80771b2400180710a06337401d842f069a1bd437b86d10d4e011c61a90210a3614d4759858504b209841198c83041e06fc6d540478006337429c87bb190500ce43986c90a5a000c87d8ceb0066140c66e803b069a1bd437b86d50d4e1b240018cdd0a0601c40238c35204214d44e9858504c223b41198c83065a26cc05281a71561011e001837d1ba2285405b8c82806721cc29680030d9233ac05a90fb1956140c0f0880a800f082c0018afd0156078c0198a3b008e1aa4351800706d233844ce8639152e338c2208827001201fc2ae83d1074e103c5674007808e1aa4368800315fa02ac2988383147600cc8328b19000e07041078a30808f28ec0018afd0156078c0198065008a011c58c906519c1088e0d18ab48443007c874421d831229d43b0895116c107f600f82cc83f303d400081ac800f161400341c7838e2aca05bc287016d07de0388a04829701c444a40698236200416c8796800300044e2814b039a0bdc03441cd88ea24920a5c06f00da01740d1831712fe3eb40f381cd0ea2086c117413f94ba0fd447340db94920fd446d40058306273a000c13f03ee43d412c814b0002068c02e806d00de1afc0fe821d0752079c117875101b60c745588ae508ca08bc00080050c0a076e1fa81db0197032c15882b91425036e037806d0d7e085c3c381f8800b33242e383770f0e085c00280da843b07f40378001034601b435f805d027e43d412c814b03f20ddc1b88787045e1ecc10b8ae901b62cb481f80058a02001437e909483fb0dec0fcc05d221107de0d1804f21ea08bc10d81f7021601bc23f41f78346013c87a82dd221107b634c872a83af07e418e41d58d6a02c20e9c7a1025507460138818839b03d400f82290d4234142e441c98c5612da057c0a5156202bc3e641bb959202ac14e418993620fd4451413b83461b1426141378bd20e2a060c355074d016e41d887280a7163c30b85450b99) (q (ReplayFast.packedGroup 6 0x20f42c7852a826b00140978b7d15960fbc2a4892503ce003430e407980f2068a097c0051b1e28ea047c78b011d036e06d8fff077104b620a8189081e0c9c18389510ba643fc53f4129800a0cda04dc01d013611b4712402f86d2285401740a981520e02092c2b301ed03e62ab8b4f05c102a62388e5880d32efc401810902360964054821f0b4a1d9c80a80c910962c2c1b6864311da01a42dc8a391cbe10341f18e291d5d02a65df80f91b3a02a207cc80304b236ac45480a98d9602a412780f901530c3c1e6825b01520ff400280d482470e1404b828a822703f401741018202234203cc0791001040642d8005075103e62a48f3681ef0b6c1fa83fd13ae00144ef40f18ad2084a071cf4d005d01ce4ec8f4f00e5038606b8fed01c6038412740e39f26035c40986350c660f8447640e18832118a06bcf9301ae1a5c07085e3106503862db85bd046a093a06bc24f01ae3eb206cc68f01c1034e17e81c88187017436e40bf80ba208205dc01f05ed02e634d8dbc815f09542e440a5802a110a048c143035d021e271842480f70af40d0805d11da0a0c03d81f30d321944738877080f70174141834711da001416482bd00a60a9404880870136094406d84ab014a01ea04dc01d130a0ab47fa89a2810f026c0438465054a3d3a052c2bd034201741b48681125639c4410892709d604e41a986c30856072c10a8a3a80f70174141816700f631ba043c09100ba0a0c1a388ed000a0b2402982a50342126420f83c90d0e078c00e8667010d026e23282a51e9e126425282e8812323b4002846500ba0a94193816b09323d3a043c759136d014e476858f0b1a017402982bd012e06843c5868080a7025c02e805302420dcc1bc88ed000a021c03e81b30311021e15280d9025a0efa040c2a5016604b419b40538342017443788ed0a7e15142c6858f045e020402984db0f321c7433a821712d63c044bb408180ba0b7c4a788ed010200141ba8465012e0a943da849900b60cdc0d986f307f60f1a040c00500b602ca03ec3b3000a0b42038c849095e21ea026c1cd009901661b88a9480770d941908811036900de040907512d500d600283370b0e41c2002c035006e001407b847101a639dc0b7801f12fd00de2ba81d108c5001601a85090aea006400280370076079c7d6818300b204a42408de520d241bc1b4802f0f82048c0d084530252387c0e78eab05ce106c1a386c910e6124c0168ca719f2336c6738c5d133613f410284230a2e0b3a02cc03b0306001401b8059021a08bc3d980a50ef601c412c82bd142a07943d1814708a600b45698703020101c602c803b030608bc3d9811f1f5a15d42c88005006e00d42848f49059a01c4832828f05c61b242968bbf00d6078c4b9898112f60c944ba4071815e287a02cc0050fad00ee0028037006a14240e982a5003e025c01d8e991bca41a41b5805908a60ef40bd8e2902b100ee002803703a6007c1b789ce806f00d401b803b06e625fc6f240659e2e091c0d1403b830608bc3d983710fad00de09087d6800b15d400c803700de001427b80f100ca007c01d809b07e100ee01b800500ca007c4e7803700760012032c465006a2b940008de500770db47144005806e1424002803b0b6a00045e1403b806e00142ba806f006a006400f811b021201f404d86fb07e2030c264823d03a900161b68379000900de23280351d3241a46f2850900e20dac04880870b6a00ec170805908a60b545518065006e2e92048c465006a3a6483480710a1237941b5825b1be615d400c835106a605e4149839307a206d417a899f07d6053c016808500ca2e945d08aa3006d01c6284825b08ca00d474c9069070e04a400f82a50aea0e1404b8303009216cc02c814f08a62034038817901222e6c7548e84812329ec5414071847a16d202cc4cf01c605ac17a8393094d01062c7859e806b15d400c80910d32016405c80350a121a84020805d0cd60b54735891d09c601c40c0814305ca0b9c05e82c7048216c4801839b1b1501c65ba80070d91016601a850901221a64350804100ba19ac2ba801908f202ec06f80bf017a0aa433882e5029a0bac29680710d92001c0f1805916f500d6048869900ba38a40488699006a02e602e84ca806b142404886990d42010402e866b0aea00641ef823d037a03e405c803504e6060413c814305c902e62ba801901221a6402e823d037a03e428486a1008219b433c83df017200d207cc05d05a902e602e82730302037c0a186f101620e6c40f8f4703f500d62c28b7519b633e401a80850aa5010602e804101ca38a416a84cb055208f44f3827319f502462ba859100720064414809102560bdc01e8373021e08bc4cc81248123017441485750b22009c40c80390032044400f822f01a61ecc1f480a506d61ea42ef80b9036e04d43cc8e2907820c0405840718a8a08c41c683910821016e2c6858f012a2064238810d023e00e400f837506de151429f8619054a14c42328091002a185c2e8811309e228441ca8fc1071a110c83f849904ce01c407c828d00b5044e2a28231061a1e2c1664091803e02441ee410780e2174430b40919032131c11787b314760cd409b403982321e840838091022e0dd408c802f0a4a017404a8765039e37041b78229007204bc0ff81471e8e044c15582b501621314210411380ba) (ReplayFast.packedGroup 6 0x440244007800e00040068021098e42041e88eb120fe0d441a9801103ce38b480084711fc60d940488046800f00ec008804f0d92001c0248041809e2dec01c8011000200140c4801d0fee0102027c039004212640008005024e0bbc7a789228077003400880390002008426383d100760c0c83f82f10093000c030403b88ca00040068021098e0d441a9801103ce01246ce89d1080a101c01d906506c60a440f885c080931194023c001001a0084263835106a600440f38e2d02be4004202803b142a0f2a01bc0111f5a079c7168036808316ac06d403980222a7a014c01d0002018c4c782af08da1c6a010ca3b001a0f641a88005069e0edc2ae807f159e42043788e2d1fc5007e002834107ea032a00ac1eb002300540088545001a14fc00081d1098e00b41ec8e2118dd005600882310072152429f8545001a00541ca861707ae104c1a9836b06f2007c082802108ba0f0a010c53f0072151400882350b1e007c07f800d014a42040888231072a0f5c1b583d9002a185c20980c700ee097200fc00d002208c41ca83d706f20dac1a985450a7e005430b85d1014a104c01c858f046a000400f819f0a923a646f9804f012e0a942988021080e03243f18bbf00d603dc22c89e2802300e4006800509e2004408a837900da0424037811b07ae0cec1aa880100f20e9c2048227008200a2008c4f1007200342a4853f0a8a012400a804706a60dac2c7858d063e1c740fe804f030e0514008886a809f005424983d10159011e01c80970092011c02784f1003e003415285490a8a14c4000800507ae0f741bf884109120d8429187070222048c261812c809f00e402d800c809313c401c800d000a01241ba810d023e03041eb4049801a00e404b8001009201f41ec404989e200e400680970a7e151400283a7002e012434c8223079e0f44291858d062d0126002834f000202d201cc5db0a9214c4000800d000a0f5c1ee80bb009e119401c8471012a012403d84bb0906014a03dc0bb009e1194006803908e20254024858d0b1e0f7424c85490a62000400284c70816088c5378106809316342c7800d07ba0f5c29f85450002012403d807d9032131a03dc015072a0c7a029ca6f0259013e05d800d07ba0f5c2a4853f0a8a163c2c6812b06e601b4037804f0b3e41341188e211e3603741cc831d088e25fa027c04f001a04ac037806d01760f5c0008053021e040c3f28417032e0a6c126804900af085c5454053804e02ec2a480050502070c1df812509a201f2027c0bb045d01262a4800503b60d02000c0490002030a024c01f00a62914117866f0d3a1a6402481a100ba0aa4366816300220fca024c053001a291434e822f00ba01241a9819102420da403d81fd02ca24ac0e2886a8093013c0248053803e014a027c00d00920f5c00283dd097a0d3c0278081070a0e0400f81a100ae04341aa909b00aa0c72040c06f00da0592027c00d00920f5c0028081009e0684045810906aa086c0534081800a02a41c24049800204ac024838103f200ba024c0010329011e0f6800c8027012c400401183ea28ea006c12901fa011c15e8011156e03f402382bd001a119400980870b25004e00684650322044c07e801300223eb4036806f003e0404094812f037a132c1d78349060a27b2009c00501fa011c1648339025203f402382bd001a11940088049070628540094049825e2df43f68048808f03f400f822f008e020473280fd003e00342328011025e06440588df30166132c3d687f500c212441fc886d16e902ce2bb80470102144c34c80d711c902c604080878fda011a040c12f16fa001409481b30101011e0948011008e0182040c9e5046d011e07e800d08ca004408a8109000a011c1b681e71e6e118419c8049067e0f12024c00d002204bc07c85ef10ad011e002808101f90036097804716fa011c0978a9d002200340a880fd008e2a6c09784cb05aa0ca2023c0fd008e1a74059404781fa007c00882a500920fb424c8047027a291434c82e8808f03f400f8101054a011a024c0fd054a007c080800506720124238819b1e1e1bac39f86ed0e92044c09f8191010e06f2023c04703790126002823b01fa007c00280b1027e1a6402441138d3203f4059c01f009102c607e801f02020a9480b85ab0161021e18481410161012652280118a92004407e8087020a017408a81fd00923bec01c858f0b1a00142a2853f06fe132c17f80ff0eca185c40b83fe810f03f404b88190022242c024c0111df6012400880390b1e163407e8097000a02cc0fd871d0462386c31f861708ae04541bf4049802200e42c7858d01fa025c00280b3047e07ea008c1130b1e163407e812f00920dd448e8011026a021c3cc801f1be6014c40a40878092057c07e854900920dd41b5858d0b1e021c118891d026a126400280b306720cdc29f8511025e1e9431f84870c2e25ac0c7840d03260cb4386831a826b012400280b306ea1444089858f0b1a03f404b812f09621c743d282310c7e37cc24a4021852e08bc010842a809304bc07e8097054a001419b80b30092119400f805306361ec42ff411381fa025c1bc8005010103f605d81130002067c097813501fa17fc0808005039a0fbc19c8f0f0dde1ca42eb80b2822704d40958005039a0fbc08980fd000a11c472c80b30702422c04a8039035a))) (q (q (ReplayFast.packedGroup 6 0x16c51d404380620cbc1968093011e004a01dc217002100c64018285002500be1fe80288047175415885330d19005e39287151d5a0d5c1f383e5011a19dc0774013801a00440388017008e06740188a9507d24144009835700763e4c0358091004600bc00490e901160a9415f84a101b2281c0f24023808e06740118403000100c673e808080330b2c006401787fa0bcc00b806b0032038416e4019803202dc00b806b010201c41c780311ba6063473c40318102006405b8071071e00c483f82ec8063006405b808100e239f42558175050d006600b806b08ee128c038817305a6119c723808b009a00c415282cb058601ca00bc3fd010217b4179846d008a02dc24d8067068a0d4400b82dd0c523f4400c82d30ba6100c16b843b0c921c442c5874d0bed0066038808106ba03cc1ad9000802f17b400c807105e6022c2eb87210e3201641c38016803301c404080190012010a033c3fd00ce01d403e800905b901f603e806707fa0bcc2f6805d01a101f603a838700ce0ff402280b705e602042f6908905520b747e885610c52126c696864908461d74373847a80eb005c038406787fa0bcc02280b7093611b403e80710116175c0cc87250e421c54369871900b20e1c1f482870ada41cc16985d308060eec224835702ee0f94078807504210166099849b00e2388c23e82d308020d74867404587fa0bcc2368071010217b41c7804507a612f425d842920e641fa022c07101020e3c051857d08da17b41a2835306a205140b88313073e1394045849908020b742eb8fd10e4a1c3c21d40199de21304356863300123b241e9400f838201140334003801e0dec09083770032045c1b88011152a0f5c1ee847100de042c036811d00fe1ea40da82530006157472e886101d5003e0078060803301dc007c05900210026006869b0172002435689891fda1e343c98019001e0592004c00d21be00246f1863301420384844878904f63b22050cec71c2a1a6c0d2818b02d101fe2418f0111c613c47b04053858a003200bc3e9002100260048d7b0019002601380110cae002425d805307a201fc32a80d71dc60e1441980170b02165407680ae802f0e9c00b84b880ff014c00484bb0caa195c06b8011147601fc1a78bad0f8241442ca879d0fce0152029c0090976000c51d4009804e028406b80a71dc6195c244865501520e8c055841d0b2a05b4289800907c6014c00c835d14761e741db85430496265c0da817f053e1f5a055c33d002102a61ce8076814f195c32a85c30b7628ec478834b1c410286262805d0152131401380a10cae09f40068625014e373a054c0d71dc63dcc05f84c4814f20cc00882bb0e2d000600080d4814b000428c409d8002027204dc00107a902560008562812300044d7408b80020e92043c00113550206000838a80fb00041c4407b80021a4a03cc001064501de00086e480e300041d6406380021dca030c0010615016e000891080af000454c405580023d0a029c00103ed014600082a2809f0004499404b800228d2024c0011465011e000823880830004112403b800227fa01cc001037d00de00081b8806b0004507402f8002282a014c00112d100860008966803f00045144015800228da009c001140500460008a30801b000447640079e3e1a6c15f8782800b097c5104003933a0d3a000c01100021a641108a44800302ec006800307ba0f5c00084c709120e5c42080070022079c0029071002611d400f82a5002a00bc3c3821b0095007e0098001001a000c1ee88410022079c83883d7098e12241cb8005003e00bc3c380570095007e009847508ca0004006800307ba210400881e720e20f5c2638489072e001c00281210ef604641c08055014e086c1b3894102aa103c0968307101a0772009c001001a000c1ee88410022079c83883d7098e12241cb8007000a0e141be805100da1b8426f84eb09ba171400a801f0026200410b8a3a803f0044000800510b23324207841504b6021403840158022079c1528751003d001e0038015001a000c1ee83d70022079c00080051082131c0c48021072e00a41c2828b00de01b462281b706b21112014c001001a000c1ee88410022079c003801520e200140c4801d005200bc08b82a714de17c442b402f802200140714029800e00540018021000a00340c4800107ba21041528121023206ec1a64021801a0f5c00083dd098e0e5c1ca801103ce00d41814007801a000c1ee83d70022000400284c70912001c665857308ea24941c2805101f601e2003c005001a0624000800307ba131c42085a90022079c4a0907100a200a401080f5000d00a61548941001a000c1eb800107ba131c1cb8005031216a400881e700a200840038869057a0a841218e5903460e02010c2a9001a0f5c0088fad03ce18b4840825700ca00bc1c04007801a000c1ee849900022434014809a800700040cf800d0022079c0028351004212641e884c70072000c2d48ef706560aa47ba8eb1030a001c0c4801d121a00dc0af88690db600a406c40378022079c232845f0605001e00683510072000401084c707a2000c77b8eb1006d000e01c80010042131c0038f3f000600de01d82f1009d000e006835306a200841e88001098e001c01b8f3f007200140c4890d06060104001852d01560ae414a8c39055900de23880368077) (ReplayFast.packedGroup 5 0x57447784271c11000e00d8013003a0454011801900062bfc013805f10e600cc130802080330454001859b0032004400684d9003e3bcc06282a88047007408a80030036004c3658bbf218201a443984d9002209c4100801f18c5007600d8013138a09ac00e810f00aa380c07388568043082c5ac401d84ca011a00dc01b002e007200dc01b00ba00f412c801700da004402a84170f9235ec3418145098e0f6c1d882d5012a0b0200dc053002e006c00ec36d0135006e00189c50042005c011806f00da01540088ae50b7e09640d48d7b0dae14341268095003600740128eb3056e0eaa012cd210bea34a2011c055002e0044001806f035214341228060803728ec28a81ef0035008600b83730135005e00b800c803f085c0be8800802b005443940178366011400982c50352005c198866d0ea200fc16281a9066219ac7c980a5004e018c1eb804d00ca1e5200bc045000e00fa00ac2611835002e00682c500cd0026000812a800f0dd41b58511001a00447c98a9500ae04ec3eb4001801a11c40d48475000228ec4e2832f00220b1408c82bf042e0864009877b012608ac1a14001854a001c005804d0062002400090e908e21bc40168003017a28ec46082d90026207c07288250736400c1ec80768017001c00082a521d211c400484c7013201ac0a38217103e00c2003c2a50006009c003800b03520cc423a90e9055219bc07280df0139002e013800300221b241078058800f010c4cd4001800211c4022800308ea35ec0098007004e002c0088119057e083c779831916aa005420e81610406027c19980250056003a00ac0011af6001c23a801100b6378c3198ec907ba01da003c001001635ec0038012801743a400040079fda04640038bbe800311c4004800308ca11d403d8017001600a401b8001002a021417c84e88017000c2388475002e01ec232801f07fa08b40a9829904ee175c2e982f902621c9475d8fb50d821c543a480830112004c06680cf1c6613540748233089614b4011800a803f002401740178012119400b801f00f20ff425581e103ae069c18a862b05f616ac2e98588803f1584188819907fa06ac14482750b560a7200bc001095600845a587230e7e005c01c80d300a1005e5a587230d7a0664188808507f62e6c0ad8e6d010e007c02580cd00920e3c26a8017006900860278021008218ac17d83b4805f00bc0a5406b898e0264801907e80cf06cc0094043808a08340ec40098012000c16280c28013002451d8011042e086402e8f490f5e010a004c01100120fa40f4807680b701148254059808a14b46b1800f1631013613f8c7d0025011e1348872808b)) (q (ReplayFast.packedGroup 3 0x40018e65000b017400c800507f235ba001c003012e006c0034003800e000c00c8011041e0072003c05300250006004800d058a019c0068019058a004c0008097000a005c6b74001801a0b1400080130022083c6228045001d000600680130022083c00c8003000e0d4c0008191002a092400ec05916a9005601d8a3a801f00640018d6316aa00740078019002a09b421f40158032005200ec0030a59005e002801910ae082c00b4005803209bc002401b8d964304105845080330044001800d000204ac196832f058a0afc1af8219147500260018008802f098c6414003802e007400d8023003201b403781650006) (ReplayFast.packedGroup 0 0x240058007001a025c0008005000500360018c45000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23508 : (runProg 6 (evenMask 217) (s23508,get4 s23508 0) p23508).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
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
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h18 h22 h40 h48 h70 h76 h82 h84 h86 h88 h94 h100 h104 h106 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s23508 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4400,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 (R u18 Z1083 18) 22),Z5575,(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨Z2083,Z7163,Z2083,Z2083⟩,Z3097⟩,⟨⟨(R Z244 u70 70),(R Z4751 u84 84),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1338 u82 82),(R Z5844 u106 106),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R Z2319 u47 47),(R Z7585 u94 94),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z557 79),Z4901,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1512,Z6842,Z1512,Z1512⟩,⟨(R u49 Z2544 49),(R (R Z7732 u94 94) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3644⟩,⟨⟨(R u79 Z744 79),(R Z5234 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z6997 u70 70),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,(R u127 Z2852 127),Z4018⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4478,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1171,Z5655,Z1171,Z1171⟩,⟨Z2144,Z7328,Z2144,Z2144⟩,Z3121⟩,⟨⟨(R u79 Z343 79),(R Z4776 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1392,(R Z6715 u70 70),Z1392,Z1392⟩,⟨(R u48 Z2352 48),(R Z7632 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u76 Z611 76),Z5112,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6878,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2622 113),(R Z7761 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3758⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5266 u84 84),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1919,(R Z7031 u70 70),Z1919,Z1919⟩,(R u113 Z2955 113),Z4136⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4592,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1262,Z5723,Z1262,Z1262⟩,⟨Z2189,(R Z7368 u118 118),Z2189,Z2189⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z446 65),Z4827,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1427,Z6743,Z1427,Z1427⟩,⟨Z2394,Z7675,Z2394,Z2394⟩,Z3458⟩,⟨⟨(R u79 Z657 79),Z5147,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6922 u70 70),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2681 100),Z7807,(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3830⟩,⟨⟨(R Z940 u17 17),(R Z5305 u84 84),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u40 Z1937 40),Z7097,(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z3006,(R Z4206 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4644,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u18 Z1296 18),(R Z5797 u106 106),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2240,(R (R Z7442 u94 94) u118 118),Z2240,Z2240⟩,(R (R Z3229 u94 94) u118 118)⟩,⟨⟨(R u76 Z496 76),Z4870,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1494 u94 94),Z6813,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2526 113),(R (R Z7703 u94 94) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3593⟩,⟨⟨Z710,(R Z5177 u106 106),Z710,Z710⟩,⟨(R u100 Z1798 100),(R Z6977 u70 70),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u22 Z2768 22),(R Z7849 u118 118),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3880⟩,⟨⟨(R u18 Z985 18),Z5540,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u40 Z1978 40),Z7129,(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u127 Z3056 127),Z4336⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4418,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u22 (R u18 Z1094 18) 22),Z5584,(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨Z2128,(R Z7168 u118 118),Z2128,Z2128⟩,Z3106⟩,⟨⟨(R u22 Z264 22),Z4759,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨Z1363,(R Z5851 u106 106),Z1363,Z1363⟩,⟨Z2330,Z7599,Z2330,Z2330⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u76 Z599 76),(R Z5060 u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1516,Z6847,Z1516,Z1516⟩,⟨(R u49 Z2549 49),Z7740,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3663⟩,⟨⟨(R u79 Z749 79),(R Z5239 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1873,(R (R Z7007 u70 70) u118 118),Z1873,Z1873⟩,(R u40 Z2865 40),Z4028⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4488 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1217 88),Z5677,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2148,Z7340,Z2148,Z2148⟩,(R u63 Z3127 63)⟩,⟨⟨Z353,(R Z4783 u84 84),Z353,Z353⟩,⟨Z1396,(R Z6721 u70 70),Z1396,Z1396⟩,⟨(R u48 Z2359 48),(R Z7640 u94 94),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3351⟩,⟨⟨(R u76 Z615 76),Z5118,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R Z1630 u24 24),Z6882,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2633 113),(R Z7766 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3762⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5279 u84 84),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1924,(R Z7035 u70 70),Z1924,Z1924⟩,Z2965,Z4146⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4604,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1268,Z5731,Z1268,Z1268⟩,⟨(R Z2212 u47 47),Z7389,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3198⟩,⟨⟨(R u65 Z452 65),(R Z4842 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u76 Z1436 76),Z6747,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R Z2398 u112 112),(R Z7680 u118 118),(R Z2398 u112 112),(R Z2398 u112 112)⟩,Z3489⟩,⟨⟨Z669,Z5160,Z669,Z669⟩,⟨(R Z1734 u36 36),(R (R Z6930 u70 70) u118 118),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u100 Z2690 100),Z7814,(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3860⟩,⟨⟨(R Z964 u84 84),Z5429,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1941,(R Z7107 u94 94),Z1941,Z1941⟩,(R Z3014 u106 106),(R Z4224 u84 84)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R Z4656 u106 106),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R u18 Z1302 18),Z5805,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2245,Z7475,Z2245,Z2245⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨Z512,(R Z4876 u106 106),Z512,Z512⟩,⟨Z1499,Z6819,Z1499,Z1499⟩,⟨(R u113 Z2530 113),(R Z7720 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3614⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z5191,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u100 Z1846 100),(R Z6981 u70 70),(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2806,Z3978⟩,⟨⟨(R u22 Z1025 22),Z5556,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2027 u104 104),Z7134,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3063 127),Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4440,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1153 u24 24),Z5599,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2134 u106 106),Z7295,(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3112⟩,⟨⟨(R u15 Z309 15),Z4765,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1370,(R (R Z6060 u70 70) u94 94),Z1370,Z1370⟩,⟨Z2343,(R Z7621 u118 118),Z2343,Z2343⟩,(R u63 Z3271 63)⟩,⟨⟨(R u76 Z603 76),(R (R Z5066 u84 84) u106 106),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u22 Z1520 22),Z6862,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2570 113),Z7747,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3713⟩,⟨⟨(R u79 Z754 79),(R Z5247 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1900,(R (R Z7014 u70 70) u118 118),Z1900,Z1900⟩,(R (R Z2906 u104 104) u118 118),Z4042⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4504,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5692 u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2152,(R Z7349 u94 94),Z2152,Z2152⟩,(R u63 Z3140 63)⟩,⟨⟨Z406,Z4817,Z406,Z406⟩,⟨Z1403,(R Z6728 u70 70),Z1403,Z1403⟩,⟨(R u48 Z2363 48),Z7647,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3392⟩,⟨⟨(R u15 Z621 15),(R Z5131 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1655 u94 94),(R Z6891 u70 70),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2647,Z7782,Z2647,Z2647⟩,Z3767⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5285 u84 84) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1929,Z7062,Z1929,Z1929⟩,Z2981,Z4168⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4622 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1283,Z5745,Z1283,Z1283⟩,⟨Z2219,Z7396,Z2219,Z2219⟩,Z3202⟩,⟨⟨Z478,Z4850,Z478,Z478⟩,⟨Z1452,Z6774,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7685 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3498⟩,⟨⟨Z690,(R Z5165 u106 106),Z690,Z690⟩,⟨(R u100 Z1750 100),(R Z6937 u70 70),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2717 49),Z7836,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3866⟩,⟨⟨Z969,Z5530,Z969,Z969⟩,⟨Z1955,(R Z7116 u118 118),Z1955,Z1955⟩,Z3018,(R Z4242 u84 84)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4676,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u18 Z1308 18),(R Z5817 u106 106),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z7485,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4884 u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1504,(R Z6827 u118 118),Z1504,Z1504⟩,⟨(R u113 Z2534 113),(R Z7724 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3619⟩,⟨⟨(R u15 Z727 15),(R Z5222 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1853 100),(R (R Z6986 u70 70) u94 94),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u127 Z2834 127),Z3990⟩,⟨⟨Z1069,Z5563,Z1069,Z1069⟩,⟨(R u40 Z2034 40),Z7144,(R u40 Z2034 40),(R u40 Z2034 40)⟩,Z3086,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4452,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1159 88),Z5623,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2140,Z7320,Z2140,Z2140⟩,Z3117⟩,⟨⟨(R u79 Z334 79),(R Z4771 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1382,(R Z6520 u94 94),Z1382,Z1382⟩,⟨Z2348,Z7626,Z2348,Z2348⟩,(R u127 Z3292 127)⟩,⟨⟨(R u76 Z607 76),Z5093,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6873,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),(R Z7757 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3733⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5259 u84 84),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1907,(R Z7026 u70 70),Z1907,Z1907⟩,(R u113 Z2946 113),(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4522,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5707,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2156,Z7356,Z2156,Z2156⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z434 65),Z4821,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1412,Z6738,Z1412,Z1412⟩,⟨Z2368,Z7651,Z2368,Z2368⟩,Z3420⟩,⟨⟨(R u79 Z646 79),Z5139,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6900 u70 70),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2672 u36 36),(R Z7792 u118 118),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3799⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R (R Z5292 u84 84) u106 106),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1933,Z7070,Z1933,Z1933⟩,Z2995,Z4188⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4632,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1288,Z5793,Z1288,Z1288⟩,⟨Z2231,(R Z7432 u118 118),Z2231,Z2231⟩,(R Z3224 u118 118)⟩,⟨⟨(R Z483 u12 12),Z4857,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1490,Z6781,Z1490,Z1490⟩,⟨(R u49 Z2515 49),(R Z7692 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3572⟩,⟨⟨Z695,(R Z5172 u106 106),Z695,Z695⟩,⟨(R Z1788 u36 36),(R (R Z6960 u70 70) u94 94),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2743 113),(R Z7844 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3875⟩,⟨⟨Z978,(R Z5535 u106 106),Z978,Z978⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z7125 u94 94),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,(R u127 Z3045 127),Z4318⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4708,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1324,Z5830,Z1324,Z1324⟩,⟨Z2300,Z7574,Z2300,Z2300⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z550 79),Z4892,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u22 Z1508 22),(R Z6835 u94 94),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2538 113),(R (R Z7728 u94 94) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3635⟩,⟨⟨(R u15 Z738 15),(R Z5227 u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u100 Z1860 100),(R (R (R Z6990 u70 70) u94 94) u118 118),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u127 Z2846 127),Z4006⟩,⟨⟨(R Z1074 u86 86),(R Z5569 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u48 (R u40 Z2044 40) 48),Z7159,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,Z3093,Z4376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4404,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u22 Z1085 22),Z5578,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2084,Z7164,Z2084,Z2084⟩,Z3099⟩,⟨⟨(R u22 Z255 22),Z4754,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5845 u106 106),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2326,(R (R Z7586 u94 94) u118 118),Z2326,Z2326⟩,(R u127 Z3263 127)⟩,⟨⟨(R u76 Z593 76),Z4902,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1513,Z6843,Z1513,Z1513⟩,⟨(R u49 (R u18 Z2545 18) 49),Z7735,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3645⟩,⟨⟨(R u79 Z745 79),(R Z5235 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u100 Z1869 100) u104 104),(R (R Z6999 u70 70) u118 118),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,Z2855,Z4020⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4480,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1174,(R Z5656 u106 106),Z1174,Z1174⟩,⟨Z2145,Z7329,Z2145,Z2145⟩,Z3122⟩,⟨⟨(R u79 Z344 79),(R (R Z4777 u84 84) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1393,(R Z6716 u70 70),Z1393,Z1393⟩,⟨Z2354,(R Z7637 u94 94),Z2354,Z2354⟩,Z3318⟩,⟨⟨(R u76 Z612 76),Z5113,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1606,(R Z6879 u118 118),Z1606,Z1606⟩,⟨(R u113 Z2623 113),Z7762,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3759⟩,⟨⟨(R u79 Z786 79),(R Z5267 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1920,(R (R Z7032 u70 70) u118 118),Z1920,Z1920⟩,(R u113 Z2956 113),Z4138⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R Z4594 u106 106),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1264,Z5724,Z1264,Z1264⟩,⟨Z2193,Z7383,Z2193,Z2193⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z447 65),Z4836,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u76 Z1430 76),Z6744,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z7676 u118 118),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3460⟩,⟨⟨(R u79 Z658 79),Z5157,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6923 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2684,(R Z7810 u118 118),Z2684,Z2684⟩,Z3847⟩,⟨⟨(R Z941 u17 17),(R Z5310 u84 84),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u40 Z1938 40),Z7102,(R u40 Z1938 40),(R u40 Z1938 40)⟩,Z3009,(R Z4208 u84 84)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4646,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u18 Z1297 18),(R Z5799 u106 106),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2241,(R Z7443 u94 94),Z2241,Z2241⟩,(R u63 Z3233 63)⟩,⟨⟨(R u76 Z497 76),Z4873,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R Z1495 u94 94),Z6814,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2527 113),(R (R Z7710 u94 94) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3595⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z5181,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u100 Z1799 100),(R Z6978 u70 70),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u22 Z2769 22),Z3881⟩,⟨⟨(R u18 Z986 18),Z5541,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2016,Z7131,Z2016,Z2016⟩,(R u127 Z3057 127),Z4340⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4420,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u22 (R u18 Z1095 18) 22),Z5585,(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨(R Z2130 u106 106),Z7169,(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3108⟩,⟨⟨(R u22 Z267 22),Z4760,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1364,(R Z5852 u106 106),Z1364,Z1364⟩,⟨Z2340,Z7618,Z2340,Z2340⟩,(R u63 Z3268 63)⟩,⟨⟨(R u76 Z600 76),(R Z5061 u84 84),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u22 Z1517 22),(R Z6854 u118 118),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z7742,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3691⟩,⟨⟨(R u79 Z750 79),(R Z5244 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1894,(R Z7011 u70 70),Z1894,Z1894⟩,(R u40 Z2871 40),Z4032⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4492,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1218 88),Z5684,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2149,(R Z7341 u118 118),Z2149,Z2149⟩,(R u63 Z3128 63)⟩,⟨⟨(R u40 Z366 40),Z4799,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1398,(R Z6722 u70 70),Z1398,Z1398⟩,⟨(R u48 Z2360 48),(R (R Z7641 u94 94) u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3352⟩,⟨⟨(R u76 Z616 76),Z5125,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R Z1631 u24 24),(R Z6883 u118 118),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2634 113),Z7767,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3763⟩,⟨⟨(R u79 Z792 79),(R Z5282 u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u40 Z1925 40),(R (R Z7036 u70 70) u118 118),(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z2977,Z4156⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4612,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1273,(R Z5735 u106 106),Z1273,Z1273⟩,⟨(R Z2214 u47 47),Z7391,(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3199⟩,⟨⟨Z455,Z4846,Z455,Z455⟩,⟨(R u76 Z1439 76),Z6764,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2400 u106 106) u112 112),Z7681,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3493⟩,⟨⟨Z671,Z5162,Z671,Z671⟩,⟨(R Z1735 u36 36),(R Z6934 u70 70),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2695 u84 84),(R Z7815 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3861⟩,⟨⟨(R Z965 u84 84),Z5510,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1942,Z7108,Z1942,Z1942⟩,(R Z3015 u106 106),(R (R Z4228 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4664 u106 106),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u18 Z1303 18),Z5810,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u48 Z2248 48),(R Z7477 u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z524 15),Z4880,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1501,Z6823,Z1501,Z1501⟩,⟨(R u113 Z2531 113),(R (R Z7721 u94 94) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3615⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z5192,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u100 Z1847 100),(R (R Z6982 u70 70) u94 94),(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u63 Z2814 63),Z3980⟩,⟨⟨Z1063,Z5557,Z1063,Z1063⟩,⟨(R Z2028 u104 104),(R Z7135 u118 118),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3068,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4444 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1154 u24 24),Z5600,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2137,(R Z7296 u94 94),Z2137,Z2137⟩,Z3113⟩,⟨⟨(R u15 Z320 15),Z4766,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1371,(R (R Z6096 u70 70) u118 118),Z1371,Z1371⟩,⟨Z2344,Z7623,Z2344,Z2344⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u76 Z604 76),(R Z5068 u84 84),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6869,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2575 113),Z7754,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3718⟩,⟨⟨(R u79 Z757 79),(R (R Z5251 u84 84) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1901,(R Z7015 u70 70),Z1901,Z1901⟩,(R u49 Z2932 49),Z4044⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4510,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5695,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2153,(R Z7350 u94 94),Z2153,Z2153⟩,(R u127 Z3151 127)⟩,⟨⟨(R u1 Z414 1),Z4818,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1405,(R (R Z6729 u70 70) u118 118),Z1405,Z1405⟩,⟨(R u48 Z2364 48),Z7648,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3393⟩,⟨⟨(R u15 Z622 15),Z5135,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1659,(R Z6895 u70 70),Z1659,Z1659⟩,⟨Z2665,Z7783,Z2665,Z2665⟩,Z3773⟩,⟨⟨(R u22 (R u18 Z875 18) 22),(R Z5289 u84 84),(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨Z1930,Z7063,Z1930,Z1930⟩,Z2984,Z4172⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4624 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1285,Z5752,Z1285,Z1285⟩,⟨Z2223,(R Z7412 u94 94),Z2223,Z2223⟩,Z3203⟩,⟨⟨(R Z480 u12 12),Z4851,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1469,Z6775,Z1469,Z1469⟩,⟨(R u48 (R u40 Z2465 40) 48),Z7686,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,Z3536⟩,⟨⟨Z691,Z5169,Z691,Z691⟩,⟨(R u100 Z1751 100),(R Z6941 u70 70),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2719 49),Z7839,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3868⟩,⟨⟨(R u18 Z972 18),Z5531,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R (R Z1971 u104 104) u118 118),Z7117,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u63 Z3024 63),(R Z4246 u84 84)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4684,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1311,(R Z5820 u106 106),Z1311,Z1311⟩,⟨(R u76 Z2278 76),(R Z7486 u118 118),(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4886 u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u22 Z1505 22),Z6828,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2535 113),(R (R Z7725 u94 94) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3620⟩,⟨⟨(R u15 Z731 15),(R Z5223 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1854 100),(R (R Z6987 u70 70) u94 94),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u127 Z2837 127),Z4000⟩,⟨⟨(R Z1070 u86 86),Z5564,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z7146,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,Z3087,Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4460,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1161 88),Z5630,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2141,(R Z7321 u94 94),Z2141,Z2141⟩,Z3118⟩,⟨⟨(R u79 Z335 79),(R Z4772 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1388,(R (R Z6528 u94 94) u118 118),Z1388,Z1388⟩,⟨(R u48 Z2349 48),Z7627,(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u76 Z608 76),Z5103,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6874,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2598 49),Z7758,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3735⟩,⟨⟨(R u15 Z766 15),(R Z5260 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1911,(R Z7028 u70 70),Z1911,Z1911⟩,(R u113 Z2947 113),Z4130⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4524,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1236,Z5717,Z1236,Z1236⟩,⟨Z2157,Z7357,Z2157,Z2157⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z437 65),Z4823,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1421,Z6739,Z1421,Z1421⟩,⟨Z2382,(R Z7665 u118 118),Z2382,Z2382⟩,Z3451⟩,⟨⟨(R u79 Z647 79),Z5140,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6917 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2673 u36 36),Z7793,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3800⟩,⟨⟨Z917,(R (R Z5296 u84 84) u106 106),Z917,Z917⟩,⟨Z1934,(R Z7080 u118 118),Z1934,Z1934⟩,Z2998,(R Z4194 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4638,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u18 Z1290 18),Z5794,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2236,(R Z7434 u94 94),Z2236,Z2236⟩,(R (R Z3225 u94 94) u118 118)⟩,⟨⟨(R Z485 u12 12),Z4858,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1491,Z6790,Z1491,Z1491⟩,⟨(R u49 Z2518 49),(R Z7693 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3575⟩,⟨⟨Z696,(R Z5173 u106 106),Z696,Z696⟩,⟨(R Z1789 u36 36),(R (R Z6971 u70 70) u94 94),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2744 113),Z7845,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3876⟩,⟨⟨Z979,Z5536,Z979,Z979⟩,⟨(R (R Z1975 u70 70) u118 118),(R (R Z7126 u94 94) u118 118),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,(R u127 Z3049 127),Z4320⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4724,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1330,(R Z5838 u106 106),Z1330,Z1330⟩,⟨(R Z2316 u47 47),Z7575,(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z551 79),Z4893,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u22 Z1509 22),(R Z6836 u94 94),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2540 113),(R Z7729 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3639⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z5228 u84 84) u106 106),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u100 Z1864 100),(R (R Z6991 u70 70) u94 94),(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R u127 Z2847 127),Z4008⟩,⟨⟨Z1075,(R Z5570 u106 106),Z1075,Z1075⟩,⟨(R u48 (R u40 Z2045 40) 48),Z7160,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,Z3094,Z4388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4414,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u22 Z1086 22),Z5579,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2121,(R Z7165 u118 118),Z2121,Z2121⟩,Z3100⟩,⟨⟨(R u22 Z261 22),Z4756,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5846 u106 106),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2327,(R Z7587 u94 94),Z2327,Z2327⟩,(R u63 Z3265 63)⟩,⟨⟨(R u76 Z594 76),Z4903,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u22 Z1514 22),Z6844,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2547 49),Z7736,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3651⟩,⟨⟨(R u79 Z747 79),(R Z5236 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z7000 u70 70),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,Z2859,(R Z4022 u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4482,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1181,Z5661,Z1181,Z1181⟩,⟨Z2146,Z7333,Z2146,Z2146⟩,Z3123⟩,⟨⟨(R u79 Z346 79),(R Z4781 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1394,(R Z6719 u70 70),Z1394,Z1394⟩,⟨Z2355,(R Z7638 u94 94),Z2355,Z2355⟩,Z3319⟩,⟨⟨(R u76 Z613 76),Z5114,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R Z1628 u24 24),Z6880,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2624 113),(R Z7764 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3760⟩,⟨⟨(R u79 Z787 79),(R Z5277 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1922,(R Z7033 u70 70),Z1922,Z1922⟩,(R u113 Z2958 113),Z4142⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4596 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1265,(R Z5725 u106 106),Z1265,Z1265⟩,⟨(R Z2210 u47 47),Z7387,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3175⟩,⟨⟨(R u65 Z449 65),Z4837,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u76 Z1432 76),Z6745,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R (R Z2396 u106 106) u112 112),Z7677,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3462⟩,⟨⟨(R u79 Z659 79),(R Z5158 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1712,(R Z6924 u70 70),Z1712,Z1712⟩,⟨(R u100 Z2685 100),Z7811,(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3854⟩,⟨⟨Z960,(R Z5311 u84 84),Z960,Z960⟩,⟨(R u40 Z1939 40),Z7104,(R u40 Z1939 40),(R u40 Z1939 40)⟩,(R Z3012 u106 106),(R Z4220 u84 84)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4648,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u18 Z1299 18),(R Z5800 u106 106),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2242,(R Z7451 u118 118),Z2242,Z2242⟩,(R u63 Z3237 63)⟩,⟨⟨(R u76 Z499 76),Z4874,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1496 u94 94),Z6817,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2528 113),(R Z7718 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3596⟩,⟨⟨(R Z719 u70 70),Z5186,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u100 Z1800 100),(R Z6979 u70 70),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u22 Z2773 22),Z3885⟩,⟨⟨Z990,Z5551,Z990,Z990⟩,⟨(R Z2024 u104 104),Z7132,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3061 127),(R Z4342 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4436,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1096 22),Z5586,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2131 u106 106),Z7171,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3109⟩,⟨⟨Z300,(R Z4761 u106 106),Z300,Z300⟩,⟨Z1366,Z5872,Z1366,Z1366⟩,⟨Z2341,Z7619,Z2341,Z2341⟩,(R u63 Z3269 63)⟩,⟨⟨(R u76 Z601 76),(R Z5062 u84 84),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u22 Z1518 22),Z6855,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z7744,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3696⟩,⟨⟨(R u79 Z751 79),(R Z5245 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1896,(R Z7012 u70 70),Z1896,Z1896⟩,(R u88 Z2892 88),Z4038⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4496,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u88 Z1228 88),Z5685,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2150,Z7342,Z2150,Z2150⟩,(R u63 Z3136 63)⟩,⟨⟨(R Z374 u24 24),Z4814,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1399,(R Z6723 u70 70),Z1399,Z1399⟩,⟨(R u48 Z2361 48),(R Z7642 u94 94),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3357⟩,⟨⟨(R u76 Z617 76),Z5127,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u88 Z1649 88),(R Z6889 u70 70),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2635 113),(R Z7768 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3764⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5283 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1927 40),Z7055,(R u40 Z1927 40),(R u40 Z1927 40)⟩,Z2978,Z4160⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4616,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1280,(R Z5736 u106 106),Z1280,Z1280⟩,⟨Z2217,Z7392,Z2217,Z2217⟩,Z3200⟩,⟨⟨Z459,Z4847,Z459,Z459⟩,⟨(R Z1442 u84 84),Z6767,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7682,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3495⟩,⟨⟨Z688,Z5163,Z688,Z688⟩,⟨(R Z1736 u36 36),(R (R Z6935 u70 70) u94 94),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2700,Z7833,Z2700,Z2700⟩,Z3863⟩,⟨⟨(R Z966 u84 84),Z5519,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1943,Z7112,Z1943,Z1943⟩,(R Z3016 u106 106),(R Z4232 u84 84)⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),(R Z4668 u106 106),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u18 Z1305 18),Z5814,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u48 Z2254 48),(R Z7481 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z530 15),Z4881,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u22 Z1502 22),Z6825,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2532 113),(R Z7722 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3616⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z5213 u84 84),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u100 Z1848 100),(R (R Z6983 u70 70) u94 94),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u63 Z2815 63),(R Z3982 u84 84)⟩,⟨⟨Z1064,Z5558,Z1064,Z1064⟩,⟨Z2029,Z7136,Z2029,Z2029⟩,Z3071,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4446,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1156 88),Z5606,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2138,Z7304,Z2138,Z2138⟩,Z3114⟩,⟨⟨(R u79 Z328 79),Z4767,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1375,Z6246,Z1375,Z1375⟩,⟨Z2345,Z7624,Z2345,Z2345⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u76 Z605 76),(R Z5071 u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6870,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2593 u82 82) u118 118),Z7755,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3719⟩,⟨⟨(R u15 Z760 15),(R Z5256 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1905,(R Z7022 u70 70),Z1905,Z1905⟩,(R u113 Z2940 113),Z4046⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4512,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5699,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2154,(R (R Z7351 u94 94) u118 118),Z2154,Z2154⟩,(R u127 Z3152 127)⟩,⟨⟨(R u1 Z415 1),(R Z4819 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1407,Z6736,Z1407,Z1407⟩,⟨Z2366,Z7649,Z2366,Z2366⟩,Z3395⟩,⟨⟨(R u15 Z634 15),Z5136,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6897 u70 70),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2670 u36 36),Z7786,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3793⟩,⟨⟨(R u22 (R u18 Z876 18) 22),(R Z5290 u84 84),(R u22 (R u18 Z876 18) 22),(R u22 (R u18 Z876 18) 22)⟩,⟨Z1931,Z7065,Z1931,Z1931⟩,Z2989,Z4180⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4626,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1286,(R Z5789 u106 106),Z1286,Z1286⟩,⟨Z2224,Z7424,Z2224,Z2224⟩,Z3209⟩,⟨⟨(R Z481 u12 12),(R Z4852 u106 106),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1470,Z6776,Z1470,Z1470⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z7687 u118 118),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3553⟩,⟨⟨Z693,Z5170,Z693,Z693⟩,⟨(R Z1763 u106 106),(R Z6943 u70 70),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2738 113),(R Z7840 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3873⟩,⟨⟨(R u18 Z973 18),Z5533,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z7118 u94 94),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,(R u63 Z3025 63),(R Z4250 u84 84)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4692,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1317,(R Z5821 u106 106),Z1317,Z1317⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z7567 u94 94),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4887 u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1506,(R Z6829 u94 94),Z1506,Z1506⟩,⟨(R u113 Z2536 113),(R Z7726 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3632⟩,⟨⟨(R u15 Z732 15),(R Z5224 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1858 100),(R (R Z6988 u70 70) u94 94),(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u127 Z2840 127),Z4002⟩,⟨⟨(R Z1071 u86 86),(R Z5566 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u48 (R u40 Z2039 40) 48),Z7151,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,Z3091,Z4370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4466,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1162 88),(R Z5635 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2142,Z7326,Z2142,Z2142⟩,Z3119⟩,⟨⟨(R u79 Z340 79),(R Z4773 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1389,(R Z6696 u118 118),Z1389,Z1389⟩,⟨(R u48 Z2350 48),Z7629,(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u76 Z609 76),Z5104,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6875,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),Z7759,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3739⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R (R Z5261 u84 84) u106 106),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1912,(R (R Z7029 u70 70) u118 118),Z1912,Z1912⟩,(R u113 Z2952 113),Z4132⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4544,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1259 u17 17),(R Z5718 u106 106),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2158,Z7359,Z2158,Z2158⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z440 65),Z4824,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u76 Z1423 76),Z6740,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2383,Z7673,Z2383,Z2383⟩,Z3452⟩,⟨⟨(R u79 Z648 79),(R Z5141 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6920 u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2678,(R Z7794 u118 118),Z2678,Z2678⟩,Z3813⟩,⟨⟨Z922,(R (R Z5297 u84 84) u106 106),Z922,Z922⟩,⟨(R u40 Z1935 40),Z7095,(R u40 Z1935 40),(R u40 Z1935 40)⟩,Z3002,(R Z4198 u84 84)⟩⟩,⟨⟨⟨Z139,Z4640,Z139,Z139⟩,⟨Z1291,Z5795,Z1291,Z1291⟩,⟨Z2237,(R Z7440 u94 94),Z2237,Z2237⟩,(R (R Z3227 u94 94) u118 118)⟩,⟨⟨(R u76 Z486 76),Z4868,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1492,(R Z6791 u118 118),Z1492,Z1492⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R Z7695 u94 94) u118 118),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3579⟩,⟨⟨Z697,(R Z5175 u106 106),Z697,Z697⟩,⟨(R u100 Z1796 100),(R Z6972 u70 70),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2745 113),Z7847,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3878⟩,⟨⟨Z980,Z5537,Z980,Z980⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z7127 u94 94),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,(R u127 Z3050 127),Z4322⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4728,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5840 u106 106),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R Z2317 u47 47),Z7577,(R Z2317 u47 47),(R Z2317 u47 47)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z555 79),Z4896,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1510,(R (R Z6837 u94 94) u118 118),Z1510,Z1510⟩,⟨(R u49 Z2542 49),(R (R Z7730 u94 94) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3641⟩,⟨⟨(R u79 Z742 79),(R Z5232 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u100 Z1865 100) u104 104),(R Z6993 u70 70),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,(R u127 Z2849 127),Z4014⟩,⟨⟨(R u22 (R u18 Z1081 18) 22),(R Z5571 u106 106),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z7161 u118 118),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,Z3095,Z4390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4416,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u22 (R u18 Z1093 18) 22),Z5580,(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨Z2122,Z7166,Z2122,Z2122⟩,Z3105⟩,⟨⟨(R u22 Z263 22),Z4757,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1341,(R Z5850 u106 106),Z1341,Z1341⟩,⟨Z2328,Z7596,Z2328,Z2328⟩,(R u63 Z3266 63)⟩,⟨⟨(R u76 Z595 76),(R Z5059 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u22 Z1515 22),(R Z6846 u118 118),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z7737,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3661⟩,⟨⟨(R u79 Z748 79),(R Z5238 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,(R Z7006 u70 70),Z1871,Z1871⟩,Z2860,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4484,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1216 88),Z5662,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2147,Z7338,Z2147,Z2147⟩,Z3124⟩,⟨⟨Z349,(R Z4782 u84 84),Z349,Z349⟩,⟨Z1395,(R (R Z6720 u70 70) u94 94),Z1395,Z1395⟩,⟨Z2358,(R Z7639 u94 94),Z2358,Z2358⟩,Z3320⟩,⟨⟨(R u76 Z614 76),Z5116,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1629,(R Z6881 u118 118),Z1629,Z1629⟩,⟨(R u113 Z2632 113),Z7765,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3761⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5278 u84 84) u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1923,(R (R Z7034 u70 70) u118 118),Z1923,Z1923⟩,Z2961,Z4144⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4600,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1267,Z5730,Z1267,Z1267⟩,⟨(R Z2211 u47 47),Z7388,(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3177⟩,⟨⟨(R u65 Z450 65),Z4838,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1433,(R Z6746 u118 118),Z1433,Z1433⟩,⟨(R (R Z2397 u106 106) u112 112),Z7679,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3488⟩,⟨⟨(R u79 Z660 79),Z5159,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1733 u36 36),(R Z6929 u70 70),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u100 Z2687 100),(R Z7813 u118 118),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3858⟩,⟨⟨Z962,(R Z5312 u84 84),Z962,Z962⟩,⟨(R u40 Z1940 40),Z7106,(R u40 Z1940 40),(R u40 Z1940 40)⟩,Z3013,(R Z4222 u84 84)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4652 u106 106),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1300,(R Z5801 u106 106),Z1300,Z1300⟩,⟨(R u48 Z2243 48),(R Z7459 u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u63 Z3238 63)⟩,⟨⟨(R Z510 u106 106),Z4875,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1497 u94 94),(R Z6818 u94 94),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2529 113),(R Z7719 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3613⟩,⟨⟨(R Z720 u94 94),Z5190,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1817,(R (R Z6980 u70 70) u118 118),Z1817,Z1817⟩,Z2774,Z3886⟩,⟨⟨Z1023,(R Z5552 u106 106),Z1023,Z1023⟩,⟨(R Z2025 u104 104),Z7133,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3062 127),(R Z4344 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4438,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1129,Z5595,Z1129,Z1129⟩,⟨(R Z2133 u106 106),(R Z7172 u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3111⟩,⟨⟨(R u15 Z308 15),Z4762,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1369,(R Z6038 u70 70),Z1369,Z1369⟩,⟨Z2342,Z7620,Z2342,Z2342⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u76 Z602 76),(R Z5064 u84 84),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1519,(R Z6861 u118 118),Z1519,Z1519⟩,⟨(R u113 Z2569 113),(R Z7746 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3710⟩,⟨⟨(R u79 Z752 79),(R Z5246 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1899,(R Z7013 u70 70),Z1899,Z1899⟩,(R u88 Z2903 88),Z4040⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4502,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5690 u106 106),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2151,(R Z7348 u94 94),Z2151,Z2151⟩,(R u63 Z3138 63)⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4815,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1401,(R Z6727 u70 70),Z1401,Z1401⟩,⟨(R u48 Z2362 48),Z7646,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3359⟩,⟨⟨Z618,Z5129,Z618,Z618⟩,⟨(R u88 Z1650 88),(R (R Z6890 u70 70) u94 94),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2636 113),Z7775,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3765⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5284 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1928 40),Z7058,(R u40 Z1928 40),(R u40 Z1928 40)⟩,Z2979,(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4620,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1282,(R Z5737 u106 106),Z1282,Z1282⟩,⟨Z2218,(R Z7395 u118 118),Z2218,Z2218⟩,Z3201⟩,⟨⟨Z466,Z4848,Z466,Z466⟩,⟨Z1447,(R Z6768 u94 94),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7684,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3496⟩,⟨⟨Z689,Z5164,Z689,Z689⟩,⟨Z1737,(R Z6936 u70 70),Z1737,Z1737⟩,⟨(R u49 Z2706 49),(R Z7835 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3864⟩,⟨⟨(R Z967 u84 84),Z5521,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1944,Z7114,Z1944,Z1944⟩,(R Z3017 u106 106),(R Z4236 u84 84)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4672 u106 106),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u18 Z1306 18),Z5816,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u100 Z2276 100),(R Z7484 u118 118),(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z531 15),(R Z4883 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1503,Z6826,Z1503,Z1503⟩,⟨(R u113 Z2533 113),(R Z7723 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3618⟩,⟨⟨(R u15 Z726 15),(R Z5220 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1852 100),(R (R Z6984 u70 70) u94 94),(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R u63 Z2826 63),(R Z3984 u84 84)⟩,⟨⟨Z1065,(R Z5559 u106 106),Z1065,Z1065⟩,⟨(R u48 (R u40 Z2032 40) 48),Z7139,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,Z3085,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4448,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1158 88),(R Z5618 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2139,(R Z7305 u118 118),Z2139,Z2139⟩,Z3115⟩,⟨⟨(R u79 Z331 79),(R Z4770 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1376,(R Z6286 u118 118),Z1376,Z1376⟩,⟨Z2347,(R Z7625 u118 118),Z2347,Z2347⟩,(R u127 Z3291 127)⟩,⟨⟨(R u76 Z606 76),(R Z5072 u84 84),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6871,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,Z7756,Z2594,Z2594⟩,Z3722⟩,⟨⟨(R u15 Z761 15),(R Z5257 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1906,(R Z7023 u70 70),Z1906,Z1906⟩,(R u113 Z2943 113),Z4048⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4520,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5706,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2155,(R Z7352 u94 94),Z2155,Z2155⟩,(R u127 Z3153 127)⟩,⟨⟨(R u1 Z426 1),Z4820,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1409,(R Z6737 u94 94),Z1409,Z1409⟩,⟨Z2367,(R Z7650 u118 118),Z2367,Z2367⟩,Z3417⟩,⟨⟨(R u79 Z645 79),Z5137,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6899 u70 70) u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2671 u36 36),Z7790,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3794⟩,⟨⟨(R u22 (R u18 Z877 18) 22),(R Z5291 u84 84),(R u22 (R u18 Z877 18) 22),(R u22 (R u18 Z877 18) 22)⟩,⟨Z1932,Z7067,Z1932,Z1932⟩,Z2992,Z4186⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4628,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1287,Z5790,Z1287,Z1287⟩,⟨Z2229,Z7431,Z2229,Z2229⟩,Z3215⟩,⟨⟨(R Z482 u12 12),Z4856,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1471,(R Z6777 u118 118),Z1471,Z1471⟩,⟨(R u49 Z2509 49),(R Z7691 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3563⟩,⟨⟨Z694,Z5171,Z694,Z694⟩,⟨Z1765,(R (R Z6944 u70 70) u118 118),Z1765,Z1765⟩,⟨(R u113 Z2739 113),Z7841,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3874⟩,⟨⟨(R u18 Z974 18),Z5534,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z7123 u94 94),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,(R u63 Z3037 63),Z4314⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4700,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1318,Z5826,Z1318,Z1318⟩,⟨Z2295,Z7572,Z2295,Z2295⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4888 u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1507,(R Z6833 u94 94),Z1507,Z1507⟩,⟨(R u113 Z2537 113),(R Z7727 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3633⟩,⟨⟨(R u15 Z735 15),(R Z5226 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1859 100),(R (R Z6989 u70 70) u94 94),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u127 Z2841 127),Z4004⟩,⟨⟨(R Z1072 u86 86),(R Z5567 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 Z2040 40),Z7158,(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z3092,Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4470,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1165 88),Z5654,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2143,Z7327,Z2143,Z2143⟩,Z3120⟩,⟨⟨(R u79 Z341 79),(R Z4775 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1390,(R Z6713 u70 70),Z1390,Z1390⟩,⟨(R u48 Z2351 48),Z7631,(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u76 Z610 76),Z5106,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6877,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2621 113),Z7760,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3756⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5262 u84 84),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1918,(R Z7030 u70 70),Z1918,Z1918⟩,(R u113 Z2953 113),Z4134⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4550,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1261 u17 17),Z5722,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2159,Z7361,Z2159,Z2159⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z441 65),Z4825,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u76 Z1426 76),Z6742,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2384,Z7674,Z2384,Z2384⟩,Z3456⟩,⟨⟨(R u79 Z656 79),Z5146,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6921 u70 70) u94 94),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2679 100),Z7804,(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3823⟩,⟨⟨(R Z939 u17 17),(R Z5301 u84 84),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R u40 Z1936 40),(R Z7096 u94 94),(R u40 Z1936 40),(R u40 Z1936 40)⟩,Z3004,(R Z4202 u84 84)⟩⟩,⟨⟨⟨Z141,Z4642,Z141,Z141⟩,⟨(R u18 Z1293 18),(R Z5796 u106 106),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2238,(R Z7441 u94 94),Z2238,Z2238⟩,(R (R Z3228 u94 94) u118 118)⟩,⟨⟨(R u76 Z488 76),(R Z4869 u106 106),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1493,Z6812,Z1493,Z1493⟩,⟨(R u113 Z2525 113),(R Z7696 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3589⟩,⟨⟨Z704,(R Z5176 u106 106),Z704,Z704⟩,⟨(R u100 Z1797 100),(R Z6974 u70 70),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2750 u118 118),(R Z7848 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3879⟩,⟨⟨(R u18 Z984 18),Z5539,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1977,Z7128,Z1977,Z1977⟩,(R u127 Z3051 127),Z4326⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4732,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5842 u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2318 u47 47),(R Z7583 u94 94),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z556 79),Z4897,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u22 Z1511 22),(R Z6838 u94 94),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2543 49),(R Z7731 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3642⟩,⟨⟨(R u79 Z743 79),(R Z5233 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z6995 u70 70),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,(R u127 Z2850 127),Z4016⟩,⟨⟨(R u22 (R u18 Z1082 18) 22),Z5574,(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨(R u40 (R Z2053 u36 36) 40),Z7162,(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,Z3096,(R Z4396 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23508 ok23508)
