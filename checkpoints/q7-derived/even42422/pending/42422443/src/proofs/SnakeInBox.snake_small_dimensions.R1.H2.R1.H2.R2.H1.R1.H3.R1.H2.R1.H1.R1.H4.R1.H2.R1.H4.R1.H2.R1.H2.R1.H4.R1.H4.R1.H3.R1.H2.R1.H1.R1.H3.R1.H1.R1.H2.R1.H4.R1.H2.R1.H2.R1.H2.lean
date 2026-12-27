import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s18272 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 891787497708224520) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1071961176664227982) (lf 909828285167910968) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1008927827197329564) (lf 981880382318559256)) (node (node (lf 5301739535) (lf 846758097832935444) (lf 5301739535) (lf 5301739535)) (lf 466969) (lf 16846119099) (lf 8855446054063609479208)) (node (node (lf 12550627467) (lf 93465468026916) (lf 12550627467) (lf 12550627467)) (lf 4765294601) (lf 3457325) (lf 8855401025763917086774)) (node (node (lf 10773096719422698307588) (lf 846770193803214890) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 64327135158341) (lf 1080943082922508304) (lf 891817741525762098))) (node (node (node (lf 10000343173) (lf 828739301008506892) (lf 10000343173) (lf 10000343173)) (node (lf 12215279762) (lf 108857020432452) (lf 12215279762) (lf 12215279762)) (lf 1153045214564941984) (lf 7822176177757792567324)) (node (node (lf 79724123619464) (lf 81369229557780) (lf 79724123619464) (lf 79724123619464)) (lf 103916399583387) (lf 2105591) (lf 1135007169977434156)) (node (node (lf 121506840682645) (lf 97864319909924) (lf 121506840682645) (lf 121506840682645)) (lf 14631395466) (lf 3547567) (lf 105012755988492)) (node (node (lf 22542605918217) (lf 990893079265738800) (lf 22542605918217) (lf 22542605918217)) (lf 14430036119) (lf 783705503087034384) (lf 108864469893190))) (node (node (node (lf 2751602697) (lf 846753699786522636) (lf 2751602697) (lf 2751602697)) (node (lf 7852204069) (lf 990902974870585418) (lf 7852204069) (lf 7852204069)) (lf 131957436039342) (lf 8855274910680699322396)) (node (node (lf 46731190542357) (lf 828743703081713684) (lf 46731190542357) (lf 46731190542357)) (lf 499757) (lf 8658034785) (lf 1135023662652096556)) (node (node (lf 221207) (lf 120952453627940) (lf 221207) (lf 221207)) (lf 113813078204559) (lf 3359067) (lf 1004413777510744084)) (node (node (lf 57728185999369) (lf 7785185328) (lf 57728185999369) (lf 57728185999369)) (lf 121510733439179) (lf 9150368766067990708240) (lf 6567707497755597504520))) (node (node (node (lf 13624270987) (lf 846753702739410956) (lf 13624270987) (lf 13624270987)) (lf 100617327796375) (lf 16712130775) (lf 6715398561528040243240)) (node (node (lf 14429642899) (lf 8117513229723985657876) (lf 14429642899) (lf 14429642899)) (lf 1441184869865881632) (lf 3490065) (lf 7822347324439237607470)) (node (node (lf 270365) (lf 91267250126886) (lf 270365) (lf 270365)) (lf 925777) (lf 3375481) (lf 14965932068)) (node (node (lf 26941055131661) (lf 846774594265645106) (lf 26941055131661) (lf 26941055131661)) (lf 6510321693) (lf 927833887449874456) (lf 765686710423339016)))) (node (node (node (node (lf 1138823) (lf 891787499989942280) (lf 1138823) (lf 1138823)) (node (lf 7583703087) (lf 101162855039032) (lf 7583703087) (lf 7583703087)) (lf 778327) (lf 1135002771930857496)) (node (node (lf 11745239183) (lf 945837291111481364) (lf 11745239183) (lf 11745239183)) (lf 8120639529) (lf 114852675792889672658288700) (lf 927837185984806956)) (node (node (lf 33537050976269) (lf 4563796004) (lf 33537050976269) (lf 33537050976269)) (lf 7047094341) (lf 3424567) (lf 9150666037728258162766)) (node (node (lf 88859811120682653817520134) (lf 93465468239914) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 51132995510293) (lf 8855139796094808195088) (lf 105015709040696))) (node (node (node (lf 4765048839) (lf 76971182948364) (lf 4765048839) (lf 4765048839)) (node (lf 3825623077) (lf 990902974870536260) (lf 3825623077) (lf 3825623077)) (lf 7584161833) (lf 837755296490553372)) (node (node (lf 5570207763) (lf 81371645476884) (lf 5570207763) (lf 5570207763)) (lf 138001260109979) (lf 2056431) (lf 1008908577555300396)) (node (node (lf 103914386137229) (lf 101160438923300) (lf 103914386137229) (lf 103914386137229)) (lf 5436432397) (lf 3539273) (lf 1004406080392364044)) (node (node (lf 57727649128487) (lf 891816085010481200) (lf 57727649128487) (lf 57727649128487)) (lf 15101255893) (lf 954842291477250064) (lf 122609103339594))) (node (node (node (lf 756683911430455428) (lf 990868890009862156) (lf 756683911430455428) (lf 756683911430455428)) (lf 7852236821) (lf 13577380161132323209296) (lf 8855446047466539712540)) (node (node (lf 117108525670533) (lf 846758101591228436) (lf 117108525670533) (lf 117108525670533)) (lf 8389107757) (lf 1056865) (lf 1135024762163740716)) (node (node (lf 1319063) (lf 108858631045156) (lf 1319063) (lf 1319063)) (lf 1071978770998050958) (lf 3440993) (lf 105014500835364)) (node (node (lf 101166412513416) (lf 990902974870536240) (lf 101166412513416) (lf 101166412513416)) (lf 120410684874907) (lf 8855364976076177129488) (lf 801715503818375176))) (node (node (node (lf 1155085) (lf 990868890010025996) (lf 1155085) (lf 1155085)) (lf 9076653869361651925142) (lf 13872528070710259515448) (lf 8855220874082240544808)) (node (node (lf 963870385950048390) (lf 91262686642212) (lf 963870385950048390) (lf 963870385950048390)) (lf 680003) (lf 3473689) (lf 7896161322331974303790)) (node (node (lf 6509830169) (lf 909818391173873702) (lf 6509830169) (lf 6509830169)) (lf 7583965201) (lf 3539321) (lf 860285396503117862)) (node (node (lf 33538393350181) (lf 97864320352306) (lf 33538393350181) (lf 33538393350181)) (lf 68725718556701) (lf 95660598984728) (lf 74771354484744)))) (node (node (node (node (lf 872488965) (lf 666609713886167052) (lf 872488965) (lf 872488965)) (node (lf 3288670225) (lf 103361072889916) (lf 3288670225) (lf 3288670225)) (lf 1827031) (lf 1008919572671741976)) (node (node (lf 11745222791) (lf 747678905225494548) (lf 11745222791) (lf 11745222791)) (lf 136351858475176) (lf 17249050845) (lf 1080959575597105196)) (node (node (lf 86322065875085) (lf 6979715108) (lf 86322065875085) (lf 86322065875085)) (lf 1477224662940811272) (lf 3391803) (lf 9298239993616737894484)) (node (node (lf 100617059360903) (lf 97861098684464) (lf 100617059360903) (lf 100617059360903)) (lf 14832804051) (lf 6715371526736136437776) (lf 105015977869372))) (node (node (node (lf 13355786375) (lf 6789167508031340363788) (lf 13355786375) (lf 13355786375)) (node (lf 7852236851) (lf 990907372917112900) (lf 7852236851) (lf 7852236851)) (lf 2064624) (lf 1008892084880769052)) (node (node (lf 14161191059) (lf 801722102901522452) (lf 14161191059) (lf 14161191059)) (lf 9224227824150619963546) (lf 1958111) (lf 1080977167783411756)) (node (node (lf 6936696433977169445004) (lf 909830483788398628) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 6241787973) (lf 3457359) (lf 105013292859412)) (node (node (lf 26940786647049) (lf 103361072824368) (lf 26940786647049) (lf 26940786647049)) (lf 136354475983060) (lf 1080943082922672144) (lf 12818743400))) (node (node (node (lf 92368641532038) (lf 828739301813977100) (lf 92368641532038) (lf 92368641532038)) (lf 11437512781245968695318) (lf 68727597867093) (lf 927833887449907240)) (node (node (lf 954848892909928580) (lf 990873288056537108) (lf 954848892909928580) (lf 954848892909928580)) (lf 139100906021021) (lf 17249018097) (lf 1080987063388209196)) (node (node (lf 1269903) (lf 120952453726244) (lf 1269903) (lf 1269903)) (lf 7583965263) (lf 3539297) (lf 105015708942372)) (node (node (lf 102816082649227) (lf 990907372917112880) (lf 102816082649227) (lf 102816082649227)) (lf 1810525) (lf 9150666003643397701648) (lf 74772159692808))) (node (node (node (lf 86321394720907) (lf 909804095912099852) (lf 86321394720907) (lf 86321394720907)) (lf 466999) (lf 16712130745) (lf 8855256902879259574312)) (node (node (lf 10330428900450345582600) (lf 91264834125860) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 6912860231) (lf 3490077) (lf 8855419035764380090414)) (node (node (lf 10805813393) (lf 93463052156970) (lf 10805813393) (lf 10805813393)) (lf 62128917192721) (lf 3416479) (lf 891817740988891178)) (node (node (lf 11068316686594672508940) (lf 909828284765208632) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 139103053766869) (lf 117653515894808) (lf 801715508247674888)))) (node (node (node (node (lf 2483134469) (lf 666609718449569804) (lf 2483134469) (lf 2483134469)) (node (lf 3959873587) (lf 891816088097570876) (lf 3959873587) (lf 3959873587)) (lf 12986944728738600452128) (lf 1080987063388209176)) (node (node (lf 79724190736521) (lf 801722100888240148) (lf 79724190736521) (lf 79724190736521)) (lf 33539064487979) (lf 1056887) (lf 963870381587218476)) (node (node (lf 121506572230797) (lf 97861098684452) (lf 121506572230797) (lf 121506572230797)) (lf 6107553867) (lf 3440961) (lf 9298240000213807661152)) (node (node (lf 100067236438150) (lf 846777889042399280) (lf 100067236438150) (lf 100067236438150)) (lf 12618104422856248573974) (lf 8264898028930557345808) (lf 122610311200836))) (node (node (node (lf 13355901063) (lf 765688909446594572) (lf 13355901063) (lf 13355901063)) (node (lf 4094107685) (lf 909835981749305414) (lf 4094107685) (lf 4094107685)) (lf 7449731119) (lf 8855220867485170778140)) (node (node (lf 14161240211) (lf 828743699860488212) (lf 14161240211) (lf 14161240211)) (lf 4094124077) (lf 8658067577) (lf 981901273039798316)) (node (node (lf 8117414155484147122316) (lf 108856349327396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1495245659191148556) (lf 3424599) (lf 1004406080929234964)) (node (node (lf 57727112224777) (lf 5369266224) (lf 57727112224777) (lf 57727112224777)) (lf 16644833494) (lf 7822203192758487072784) (lf 630578719186059272))) (node (node (node (lf 10403029131) (lf 8117396131735627300876) (lf 10403029131) (lf 10403029131)) (lf 135802102669491) (lf 2023543) (lf 1008898681950535720)) (node (node (lf 3691192343) (lf 891794097059708948) (lf 3691192343) (lf 3691192343)) (lf 1564859) (lf 3219847) (lf 1135039055815114796)) (node (node (lf 1564815) (lf 7785480228) (lf 1564815) (lf 1564815)) (lf 62128917192783) (lf 3457393) (lf 14965833764)) (node (node (lf 12483649674) (lf 6936804531906789441586) (lf 12483649674) (lf 12483649674)) (lf 8389369947) (lf 1080949679992307736) (lf 6789149491433807593480))) (node (node (node (lf 85771370446980) (lf 76973599227916) (lf 85771370446980) (lf 85771370446980)) (lf 3825655833) (lf 8389615675) (lf 8265096200508301541416)) (node (node (lf 10537361547) (lf 846770192460890148) (lf 10537361547) (lf 10537361547)) (lf 13826056326) (lf 3195173) (lf 9150666020136072118318)) (node (node (lf 303139) (lf 828755794488393770) (lf 303139) (lf 303139)) (lf 119861130453138) (lf 79167790186512) (lf 12818645040)) (node (node (lf 131403384971431) (lf 101162049634360) (lf 131403384971431) (lf 131403384971431)) (lf 123709890928797) (lf 138546786959384) (lf 846751501300236296))))) (node (node (node (node (node (lf 1106053) (lf 74772159954952) (lf 1106053) (lf 1106053)) (node (lf 3288719405) (lf 8117477220718175928376) (lf 3288719405) (lf 3288719405)) (lf 1135030266232520860) (lf 1008901980485435416)) (node (node (lf 5301985295) (lf 81368424153108) (lf 5301985295) (lf 5301985295)) (lf 991289) (lf 2072701) (lf 9150666016837537234984)) (node (node (lf 14698111115) (lf 97859890708516) (lf 14698111115) (lf 14698111115)) (lf 7047094343) (lf 3359023) (lf 8855446061760190873654)) (node (node (lf 1368103) (lf 846770195413827626) (lf 1368103) (lf 1368103)) (lf 46734814781461) (lf 1116971880478343184) (lf 105015306682418))) (node (node (node (lf 10000375941) (lf 846753699786424332) (lf 10000375941) (lf 10000375941)) (node (lf 12483715218) (lf 108858631045188) (lf 12483715218) (lf 12483715218)) (lf 876647) (lf 8855193845887406506012)) (node (node (lf 87970662170764) (lf 945837291111579668) (lf 87970662170764) (lf 87970662170764)) (lf 138001394393259) (lf 2105583) (lf 927843783054671916)) (node (node (lf 103914654638221) (lf 846777889042399268) (lf 103914654638221) (lf 103914654638221)) (lf 119860593516682) (lf 3424585) (lf 122604942032908)) (node (node (lf 57727112241189) (lf 101162049536048) (lf 57727112241189) (lf 57727112241189)) (lf 16577650839) (lf 819734300642869264) (lf 122608835002438))) (node (node (node (lf 2751668233) (lf 76970377740300) (lf 2751668233) (lf 2751668233)) (node (lf 7852204053) (lf 120953259130960) (lf 7852204053) (lf 7852204053)) (lf 1974385) (lf 8855364982673246896156)) (node (node (lf 5704458261) (lf 846758098370002964) (lf 5704458261) (lf 5704458261)) (lf 499741) (lf 1056889) (lf 1008923970718318636)) (node (node (lf 188431) (lf 6979878948) (lf 188431) (lf 188431)) (lf 131405532717199) (lf 3490139) (lf 105013293416468)) (node (node (lf 101716168335497) (lf 108857020432432) (lf 101716168335497) (lf 101716168335497)) (lf 138003542139083) (lf 9297942718657935556624) (lf 666607519426314248))) (node (node (node (lf 11476885643) (lf 891789696731480076) (lf 11476885643) (lf 11476885643)) (lf 135801968418983) (lf 16712130743) (lf 7600842277067709333544)) (node (node (lf 12282159239) (lf 945837293393559572) (lf 12282159239) (lf 12282159239)) (lf 1441222253529727008) (lf 3375385) (lf 8265069182209072152622)) (node (node (lf 6509830173) (lf 828753597881057318) (lf 6509830173) (lf 6509830173)) (lf 663569) (lf 3424633) (lf 12818645028)) (node (node (lf 33538124898341) (lf 97864320057394) (lf 33538124898341) (lf 33538124898341)) (lf 68725987057693) (lf 1008898681950502936) (lf 801715503818473480)))) (node (node (node (node (lf 1204359) (lf 74773770665992) (lf 1204359) (lf 1204359)) (node (lf 3288703017) (lf 945857084602859576) (lf 3288703017) (lf 3288703017)) (lf 778319) (lf 1080963973643681816)) (node (node (lf 13892722831) (lf 990873288056274964) (lf 13892722831) (lf 13892722831)) (lf 8120639513) (lf 14020102025498824769596) (lf 954858784151683116)) (node (node (lf 85837127663781805736280084) (lf 5369102372) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 5436383241) (lf 3506487) (lf 8855419056655101018196)) (node (node (lf 100617059377319) (lf 891806190077001770) (lf 100617059377319) (lf 100617059377319)) (lf 64327672045589) (lf 9150287701274697891856) (lf 891817741928415288))) (node (node (node (lf 9597689991) (lf 76972793561100) (lf 9597689991) (lf 9597689991)) (node (lf 7852204083) (lf 120952453726276) (lf 7852204083) (lf 7852204083)) (lf 8121032745) (lf 927827290380140572)) (node (node (lf 10134659219) (lf 6936777493816350752788) (lf 10134659219) (lf 10134659219)) (lf 7010609527555859234970) (lf 2056383) (lf 1080966172666970156)) (node (node (lf 121506572181645) (lf 101162049536036) (lf 121506572181645) (lf 121506572181645)) (lf 6241738821) (lf 3391821) (lf 1004423672578670604)) (node (node (lf 57728185999399) (lf 909830483788398640) (lf 57728185999399) (lf 57728185999399)) (lf 16711868629) (lf 963849490866208784) (lf 122610311200848))) (node (node (node (lf 79174032212100) (lf 76972793659404) (lf 79174032212100) (lf 79174032212100)) (lf 7852040213) (lf 13577380161132323012656) (lf 783718697226567720)) (node (node (lf 85771907383428) (lf 891794094777991188) (lf 85771907383428) (lf 85771907383428)) (lf 8389107741) (lf 17249050873) (lf 1080983764853276716)) (node (node (lf 1319055) (lf 108859436351524) (lf 1319055) (lf 1319055)) (lf 1071978770998018190) (lf 3473761) (lf 12818186276)) (node (node (lf 12349415560) (lf 120952453726256) (lf 12349415560) (lf 12349415560)) (lf 9224371956933029675162) (lf 8855391997673941401616) (lf 828737101985251336))) (node (node (node (lf 1946296333) (lf 76972793823244) (lf 1946296333) (lf 1946296333)) (lf 9076653869361651826838) (lf 13872496543863466164280) (lf 9150368779262130241576)) (node (node (lf 10330428900450345598996) (lf 828753594659684388) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 696389) (lf 3490073) (lf 8265096203806836424750)) (node (node (lf 270353) (lf 91266445082662) (lf 270353) (lf 270353)) (lf 7584096337) (lf 3187075) (lf 105014501474342)) (node (node (lf 26941055082509) (lf 846777890384609336) (lf 26941055082509) (lf 26941055082509)) (lf 8389369885) (lf 100059182366744) (lf 74772159791112)))) (node (node (node (node (lf 1409359877) (lf 6936642381429482881036) (lf 1409359877) (lf 1409359877)) (node (lf 7583703081) (lf 103361878196284) (lf 7583703081) (lf 7583703081)) (lf 1827023) (lf 1080977167783411736)) (node (node (lf 13892968591) (lf 765693303735009300) (lf 13892968591) (lf 13892968591)) (lf 16644513974) (lf 17249050813) (lf 1116988373152940076)) (node (node (lf 103914386186389) (lf 7785021476) (lf 103914386186389) (lf 103914386186389)) (lf 1477237857751449608) (lf 3506491) (lf 8855446079352376918102)) (node (node (lf 100067236446375) (lf 97861903990832) (lf 100067236446375) (lf 100067236446375)) (lf 14295916693) (lf 7600815242275805528080) (lf 122608163913788))) (node (node (node (lf 11208351879) (lf 6936741460621285212172) (lf 11208351879) (lf 11208351879)) (node (lf 3422855189) (lf 115456506216516) (lf 3422855189) (lf 3422855189)) (lf 1957999) (lf 1080949679992438812)) (node (node (lf 12013723795) (lf 801722104512135188) (lf 12013723795) (lf 12013723795)) (lf 9224227823600260169882) (lf 1958079) (lf 1117005965339246636)) (node (node (lf 8117288054694580748428) (lf 103359462211620) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 5436383245) (lf 3539279) (lf 122605478903828)) (node (node (lf 57727649128485) (lf 103361878130736) (lf 57727649128485) (lf 57727649128485)) (lf 15034138836) (lf 1116971880478507024) (lf 5460866824533992112136))) (node (node (node (lf 92368641532036) (lf 7305739392490930634764) (lf 92368641532036) (lf 92368641532036)) (lf 11437512781245968597014) (lf 8389599349) (lf 954855485616783400)) (node (node (lf 116558702747780) (lf 81370840334356) (lf 116558702747780) (lf 116558702747780)) (lf 12685099164) (lf 17249018081) (lf 1117015860944044076)) (node (node (lf 1564827) (lf 6979977252) (lf 1564827) (lf 1564827)) (lf 6510223439) (lf 3178857) (lf 105015977410596)) (node (node (lf 102266259726474) (lf 115456506216496) (lf 102266259726474) (lf 102266259726474)) (lf 6510321755) (lf 9298239956233342550032) (lf 74773770305544))) (node (node (node (lf 86321394720901) (lf 8117477196528920117260) (lf 86321394720901) (lf 86321394720901)) (lf 3825655833) (lf 17249018041) (lf 9150404808059149271080)) (node (node (lf 6107144219) (lf 91266444738596) (lf 6107144219) (lf 6107144219)) (lf 5302181895) (lf 3522845) (lf 8855446057362144362542)) (node (node (lf 15100813469) (lf 93463857463338) (lf 15100813469) (lf 15100813469)) (lf 1728595) (lf 3383707) (lf 105014769811498)) (node (node (lf 26941189349415) (lf 101160439021624) (lf 26941189349415) (lf 26941189349415)) (lf 121510733455517) (lf 123151745122328) (lf 828737102790721544)))) (node (node (node (node (lf 2483200005) (lf 747674506507878412) (lf 2483200005) (lf 2483200005)) (node (lf 102816619585683) (lf 103361072988220) (lf 102816619585683) (lf 102816619585683)) (lf 12987084341976450695200) (lf 1117015860944044056)) (node (node (lf 88520417976457) (lf 828743699055116308) (lf 88520417976457) (lf 88520417976457)) (lf 11585104750433446281242) (lf 1007735) (lf 1008906378532012076)) (node (node (lf 121508719730843) (lf 891810587452260388) (lf 121508719730843) (lf 121508719730843)) (lf 14631420107) (lf 3473729) (lf 1004384089891045384)) (node (node (lf 1384489) (lf 101159633616944) (lf 1384489) (lf 1384489)) (lf 14430134471) (lf 8855193839290336739344) (lf 14966128708))) (node (node (node (lf 13356032135) (lf 765688910251900940) (lf 13356032135) (lf 13356032135)) (node (lf 4094107669) (lf 108858631127110) (lf 4094107669) (lf 4094107669)) (lf 16175194319) (lf 8855256896282189807644)) (node (node (lf 14161436819) (lf 828743700665794580) (lf 14161436819) (lf 14161436819)) (lf 4094124061) (lf 8658067553) (lf 1008922871206674476)) (node (node (lf 8117414157133615890572) (lf 111055641018404) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 100949364644900102929465358) (lf 3473751) (lf 105013293121556)) (node (node (lf 31339370061833) (lf 115454224400432) (lf 31339370061833) (lf 31339370061833)) (lf 16644833492) (lf 7895990169053459496976) (lf 7305541231908302716936))) (node (node (node (lf 11476770955) (lf 828739304229896204) (lf 11476770955) (lf 11476770955)) (lf 101717107859607) (lf 8121147479) (lf 1080956277062205480)) (node (node (lf 5838675991) (lf 891794097865015316) (lf 5838675991) (lf 5838675991)) (lf 1564855) (lf 3375377) (lf 1135043453861691436)) (node (node (lf 8191210140627507527822) (lf 828753594659766310) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 53331750412305) (lf 3482023) (lf 108864469516324)) (node (node (lf 102266259726474) (lf 828760193340211250) (lf 102266259726474) (lf 102266259726474)) (lf 6510321749) (lf 92361929850904) (lf 747672311913824264))) (node (node (node (lf 85771571798148) (lf 81367081975828) (lf 85771571798148) (lf 85771571798148)) (lf 8120639543) (lf 8255135803) (lf 8855392010868080934952)) (node (node (lf 12550643867) (lf 93463052107812) (lf 12550643867) (lf 12550643867)) (lf 14362927238) (lf 3162407) (lf 9298276001523035996206)) (node (node (lf 319523) (lf 828755795293700138) (lf 319523) (lf 319523)) (lf 51132995625029) (lf 783705503086870544) (lf 860290894866645042)) (node (node (lf 855780147877691534) (lf 101162854940728) (lf 855780147877691534) (lf 855780147877691534)) (lf 139103322218653) (lf 927837185984806936) (lf 7305757404690416893960))))) (node (node (node (node (node (lf 1138821) (lf 74773770567688) (lf 1138821) (lf 1138821)) (node (lf 3288719401) (lf 990893079265935416) (lf 3288719401) (lf 3288719401)) (lf 794719) (lf 1080959575597105176)) (node (node (lf 9731956875) (lf 891794094777729044) (lf 9731956875) (lf 9731956875)) (lf 8120639513) (lf 68727329235005) (lf 819750793317302316)) (node (node (lf 14698373275) (lf 101158828245028) (lf 14698373275) (lf 14698373275)) (lf 5436399625) (lf 3424565) (lf 9150666024534118629430)) (node (node (lf 30239724216359) (lf 891806189405896746) (lf 30239724216359) (lf 30239724216359)) (lf 64327135158293) (lf 702640709660016656) (lf 105015306780722))) (node (node (node (lf 2617319431) (lf 76970377641996) (lf 2617319431) (lf 2617319431)) (node (lf 102266796662930) (lf 108859436351556) (lf 102266796662930) (lf 102266796662930)) (lf 7047274535) (lf 783712100156801052)) (node (node (lf 87970662170760) (lf 990873288056373268) (lf 87970662170760) (lf 87970662170760)) (lf 102816351084699) (lf 2105535) (lf 954865381221548076)) (node (node (lf 121506840682637) (lf 101159633616932) (lf 121506840682637) (lf 121506840682637)) (lf 5436432453) (lf 3457353) (lf 105012756086796)) (node (node (lf 31339370061863) (lf 101162854842416) (lf 31339370061863) (lf 31339370061863)) (lf 135804116164807) (lf 837748699420786704) (lf 122609103142986))) (node (node (node (lf 92918464454791) (lf 909804095509233676) (lf 92918464454791) (lf 92918464454791)) (node (lf 4093943829) (lf 7785480272) (lf 4093943829) (lf 4093943829)) (lf 70926084153393) (lf 8855392004271011168284)) (node (node (lf 5704491029) (lf 846758099175309332) (lf 5704491029) (lf 5704491029)) (lf 1024061) (lf 8657969249) (lf 1080981565829988396)) (node (node (lf 10551960966120767406094) (lf 7785185316) (lf 10551960966120767406094) (lf 10551960966120767406094)) (lf 1071978770998051014) (lf 3375457) (lf 105013293514772)) (node (node (lf 12349415590) (lf 108858631045168) (lf 12349415590) (lf 12349415590)) (lf 121510733373595) (lf 8855256889685120040976) (lf 747672307484622856))) (node (node (node (lf 13624369291) (lf 909804095509397516) (lf 13624369291) (lf 13624369291)) (lf 135801968320663) (lf 16577650871) (lf 7822203205952626606120)) (node (node (lf 14429642887) (lf 990873289667346452) (lf 14429642887) (lf 14429642887)) (lf 1441222253529661472) (lf 3408153) (lf 9150512897748741242926)) (node (node (lf 2214797329) (lf 91264834371622) (lf 2214797329) (lf 2214797329)) (lf 7584096337) (lf 3449251) (lf 12818743332)) (node (node (lf 24741897609229) (lf 891810590539431986) (lf 24741897609229) (lf 24741897609229)) (lf 8389369941) (lf 1080956277062172696) (lf 828737101985349640)))) (node (node (node (node (lf 1204363) (lf 666609713080860684) (lf 1204363) (lf 1204363)) (node (lf 3288702993) (lf 891816085010546748) (lf 3288702993) (lf 3288702993)) (lf 1843423) (lf 1116992771199516696)) (node (node (lf 11745222795) (lf 81370840072212) (lf 11745222795) (lf 11745222795)) (lf 136901614297257) (lf 16980599005) (lf 963865983540641836)) (node (node (lf 85837127663781805736280076) (lf 115454224236580) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 7046995977) (lf 3522871) (lf 8855446078252865290324)) (node (node (lf 96218610196615) (lf 891806191687614506) (lf 96218610196615) (lf 96218610196615)) (lf 64327135043605) (lf 756683905188560912) (lf 105015709139000))) (node (node (node (lf 10134560903) (lf 747674510937079820) (lf 10134560903) (lf 10134560903)) (node (lf 4094058533) (lf 6979977284) (lf 4094058533) (lf 4094058533)) (lf 13282196226605860044840) (lf 954848888547016732)) (node (node (lf 10403094675) (lf 801722102096216084) (lf 10403094675) (lf 10403094675)) (lf 9224227824150620029098) (lf 2023663) (lf 1135009369000722476)) (node (node (lf 121508719730837) (lf 101162854842404) (lf 121508719730837) (lf 121508719730837)) (lf 5033730061) (lf 3359055) (lf 105012756545548)) (node (node (lf 57727112241161) (lf 103359462211632) (lf 57727112241161) (lf 57727112241161)) (lf 16711950551) (lf 981863889644126224) (lf 14966128720))) (node (node (node (lf 756683911430455428) (lf 76973598965772) (lf 756683911430455428) (lf 756683911430455428)) (lf 11363716799950966112276) (lf 111225898279995991730552880) (lf 819747494782402600)) (node (node (lf 116558702747794) (lf 81369229721620) (lf 116558702747794) (lf 116558702747794)) (lf 8389107757) (lf 17249050865) (lf 1117012562409111596)) (node (node (lf 1564833) (lf 111056043720740) (lf 1564833) (lf 1564833)) (lf 663631) (lf 3490145) (lf 105015306240036)) (node (node (lf 1400875) (lf 6979977264) (lf 1400875) (lf 1400875)) (lf 9224371956933029609626) (lf 8855401004873196158992) (lf 74771354386440))) (node (node (node (lf 3020038157) (lf 891789697402585100) (lf 3020038157) (lf 3020038157)) (lf 9076653868811560468630) (lf 13872528070710259417144) (lf 9297942731852075089960)) (node (node (lf 10330428896601853558792) (lf 91264028819492) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1630279) (lf 3522841) (lf 9150539919346505515054)) (node (node (lf 6509830161) (lf 828755793683021866) (lf 6509830161) (lf 6509830161)) (lf 6510223377) (lf 3219847) (lf 105014769352746)) (node (node (lf 33538393350157) (lf 846777892800528440) (lf 33538393350157) (lf 33538393350157)) (lf 123709890978005) (lf 113254932512792) (lf 74773770403848)))) (node (node (node (node (lf 2483101701) (lf 666609716033650700) (lf 2483101701) (lf 2483101701)) (node (lf 7583703057) (lf 891816085681651772) (lf 7583703057) (lf 7583703057)) (lf 1843297) (lf 1080980466318344216)) (node (node (lf 82209907356971112272592904) (lf 765693305882492948) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 136351858475176) (lf 16980353213) (lf 1135002771930857516)) (node (node (lf 121506572230805) (lf 828760191729549348) (lf 121506572230805) (lf 121506572230805)) (lf 1477237857751433224) (lf 3375425) (lf 9150666042126304673878)) (node (node (lf 95668787273862) (lf 990889780730806320) (lf 95668787273862) (lf 95668787273862)) (lf 14832803989) (lf 7822176171160722800656) (lf 122609103093828))) (node (node (node (lf 13355835527) (lf 765688907030675468) (lf 13355835527) (lf 13355835527)) (node (lf 7852154917) (lf 120954064437316) (lf 7852154917) (lf 7852154917)) (lf 7584211023) (lf 1116978477548273692)) (node (node (lf 14161207443) (lf 801722105317441556) (lf 14161207443) (lf 14161207443)) (lf 1548349) (lf 9445859000902036996286) (lf 1135020364117164076)) (node (node (lf 8117414157133615939732) (lf 103361072824356) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 6241787917) (lf 3424597) (lf 860285395295158292)) (node (node (lf 31338833158153) (lf 108856349327408) (lf 31338833158153) (lf 31338833158153)) (lf 136354475983060) (lf 1134986279256424464) (lf 630578717038575624))) (node (node (node (lf 2885787659) (lf 7453313345080875483148) (lf 2885787659) (lf 2885787659)) (lf 101717107957927) (lf 8121131093) (lf 963862685005742120)) (node (node (lf 1237015) (lf 81371645640724) (lf 1237015) (lf 1237015)) (lf 16912982202) (lf 17248952545) (lf 1135030259721961516)) (node (node (lf 1826971) (lf 7785283620) (lf 1826971) (lf 1826971)) (lf 7583965263) (lf 3211625) (lf 122608163455012)) (node (node (lf 12483674283) (lf 120954064437296) (lf 12483674283) (lf 12483674283)) (lf 53332555816989) (lf 85764859985944) (lf 74774575611912))) (node (node (node (lf 79174300680324) (lf 990868890010124300) (lf 79174300680324) (lf 79174300680324)) (lf 8120639543) (lf 140754200477880) (lf 8265069178910537269288)) (node (node (lf 6107389979) (lf 93461709930532) (lf 6107389979) (lf 6107389979)) (lf 14362984647) (lf 3522847) (lf 9150593962542034059310)) (node (node (lf 15100813457) (lf 93465468076074) (lf 15100813457) (lf 15100813457)) (lf 120410953392339) (lf 702640708586242064) (lf 105015708942384)) (node (node (lf 11142328842871013425166) (lf 945857082321043512) (lf 11142328842871013425166) (lf 11142328842871013425166)) (lf 139103053766813) (lf 131948911886360) (lf 828737103596027912)))) (node (node (node (node (lf 4630814725) (lf 765688905285795852) (lf 4630814725) (lf 4630814725)) (node (lf 102266796662930) (lf 103361878294588) (lf 102266796662930) (lf 102266796662930)) (lf 106390194929471084095471648) (lf 1117024657037197336)) (node (node (lf 720655664502898824) (lf 846758097833033748) (lf 720655664502898824) (lf 720655664502898824)) (lf 103916399648939) (lf 974959) (lf 1080963973643681836)) (node (node (lf 88521223348365) (lf 97861903990820) (lf 88521223348365) (lf 88521223348365)) (lf 119860593516682) (lf 3506497) (lf 122604673597448)) (node (node (lf 26940786663461) (lf 909828284765110320) (lf 26940786663461) (lf 26940786663461)) (lf 16577650899) (lf 9150341744470226436112) (lf 12818743364))) (node (node (node (lf 1122313) (lf 801717702841729036) (lf 1122313) (lf 1122313)) (node (lf 7852236857) (lf 108859436433478) (lf 7852236857) (lf 7852236857)) (lf 16175194287) (lf 7600896313666168111132)) (node (node (lf 1220629) (lf 7748461254658811691028) (lf 1220629) (lf 1220629)) (lf 8389107771) (lf 1056893) (lf 1080980466318344236)) (node (node (lf 270359) (lf 5369266212) (lf 270359) (lf 270359)) (lf 100949364644900102929432590) (lf 3490135) (lf 122605479165972)) (node (node (lf 57728186064937) (lf 120952453627952) (lf 57728186064937) (lf 57728186064937)) (lf 104576584825608357357961242) (lf 8264925050528321617936) (lf 630578721601978376))) (node (node (node (lf 13624254603) (lf 846753700323491852) (lf 13624254603) (lf 13624254603)) (lf 135802102669479) (lf 8121147447) (lf 1116985074618040360)) (node (node (lf 5838921751) (lf 81370840432660) (lf 5838921751) (lf 5838921751)) (lf 1564847) (lf 3440913) (lf 8264961095818015064110)) (node (node (lf 1318945) (lf 91264834207782) (lf 1318945) (lf 1318945)) (lf 62127843434513) (lf 3506545) (lf 122608834625572)) (node (node (lf 26941055131685) (lf 828760195756130354) (lf 26941055131685) (lf 26941055131685)) (lf 53332555767837) (lf 783718697226534936) (lf 765686708007419912))) (node (node (node (lf 1171471) (lf 801722100888141844) (lf 1171471) (lf 1171471)) (lf 66524279136281) (lf 16980599003) (lf 9298113868637915480104)) (node (node (lf 14698127515) (lf 891806189405683748) (lf 14698127515) (lf 14698127515)) (lf 5436399685) (lf 3211559) (lf 8855274924974350483510)) (node (node (lf 352291) (lf 846770192997908522) (lf 352291) (lf 352291)) (lf 64327672045651) (lf 954842291477086224) (lf 1004406082942500914)) (node (node (lf 1071961176664260774) (lf 891813886658396216) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 139103053717661) (lf 954858784151683096) (lf 846751502105542664))))) (node (node (node (node (node (lf 1204357) (lf 891787498379329544) (lf 1204357) (lf 1204357)) (node (lf 3288719377) (lf 101162049732664) (lf 3288719377) (lf 3288719377)) (lf 778331) (lf 1116988373152940056)) (node (node (lf 9731956871) (lf 81369229459476) (lf 9731956871) (lf 9731956871)) (lf 3825541145) (lf 14020102025499227619388) (lf 837765192095219756)) (node (node (lf 1286173) (lf 103358119936036) (lf 1286173) (lf 1286173)) (lf 7047012361) (lf 3359031) (lf 8855446074954330406990)) (node (node (lf 88859811084653856798556166) (lf 93463857627178) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 64327672045637) (lf 7822122127965194256400) (lf 122607492825138))) (node (node (node (lf 2617434119) (lf 909804095509135372) (lf 2617434119) (lf 2617434119)) (node (lf 4094107699) (lf 111056043720772) (lf 4094107699) (lf 4094107699)) (lf 8121098345) (lf 819740897712635932)) (node (node (lf 87970662154376) (lf 81370840170516) (lf 87970662154376) (lf 87970662154376)) (lf 138001260109995) (lf 2056439) (lf 963872580610506796)) (node (node (lf 121508719763613) (lf 891813885987192868) (lf 121508719763613) (lf 121508719763613)) (lf 6241787979) (lf 3490121) (lf 860288693293219852)) (node (node (lf 26940786663433) (lf 103358656905264) (lf 26940786663433) (lf 26940786663433)) (lf 9076798001593970114710) (lf 927820693310373904) (lf 1004423676739420234))) (node (node (node (lf 92918464454789) (lf 76971183046668) (lf 92918464454789) (lf 92918464454789)) (node (lf 7852236837) (lf 990907374527807570) (lf 7852236837) (lf 7852236837)) (lf 62129454063665) (lf 8855419025868775440412)) (node (node (lf 117108525670547) (lf 846758100785922068) (lf 117108525670547) (lf 117108525670547)) (lf 4094009373) (lf 1056881) (lf 1117010363385823276)) (node (node (lf 1319067) (lf 108857020432420) (lf 1319067) (lf 1319067)) (lf 999912930287337614) (lf 3408225) (lf 122605479559188)) (node (node (lf 11342758024) (lf 111056043720752) (lf 11342758024) (lf 11342758024)) (lf 138003407855819) (lf 8265069165716397735952) (lf 74770012209160))) (node (node (node (lf 13624500363) (lf 76971183210508) (lf 13624500363) (lf 13624500363)) (lf 9076653869361651925158) (lf 2039929) (lf 8264925063722461151272)) (node (node (lf 14429905047) (lf 81371645935636) (lf 14429905047) (lf 14429905047)) (lf 1441222253261226016) (lf 3424537) (lf 9298086850338686091310)) (node (node (lf 270361) (lf 91266444984358) (lf 270361) (lf 270361)) (lf 6510223377) (lf 3506553) (lf 14966226980)) (node (node (lf 33538124898317) (lf 97864320155698) (lf 33538124898317) (lf 33538124898317)) (lf 6241820701) (lf 1116985074618007576) (lf 846751500763267080)))) (node (node (node (node (lf 80273610948740) (lf 6272559594774731063308) (lf 80273610948740) (lf 80273610948740)) (node (lf 7583703085) (lf 103359462277180) (lf 7583703085) (lf 7583703085)) (lf 1827035) (lf 1080966172666970136)) (node (node (lf 13892706443) (lf 81371645378580) (lf 13892706443) (lf 13892706443)) (lf 12416630952) (lf 16980598973) (lf 1008901980485435436)) (node (node (lf 85837127663781805736230924) (lf 120952453464100) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 7047094281) (lf 3359035) (lf 9150666041026793046100)) (node (node (lf 100616656707719) (lf 93465468338218) (lf 100616656707719) (lf 100616656707719)) (lf 12544308438262509764628) (lf 6420223621556246741008) (lf 105015977771068))) (node (node (node (lf 11208302727) (lf 765688905688498188) (lf 11208302727) (lf 11208302727)) (node (lf 4094058517) (lf 7785283652) (lf 4094058517) (lf 4094058517)) (lf 2072817) (lf 963856087935975452)) (node (node (lf 12013707411) (lf 7305712375291212873748) (lf 12013707411) (lf 12013707411)) (lf 9224227824150620029082) (lf 2023615) (lf 1008919572671741996)) (node (node (lf 121508719730829) (lf 103358656905252) (lf 121508719730829) (lf 121508719730829)) (lf 6241738765) (lf 3440975) (lf 122604942688268)) (node (node (lf 31339370061861) (lf 990895278289027120) (lf 31339370061861) (lf 31339370061861)) (lf 16711950549) (lf 1008885487811002384) (lf 120959097700444))) (node (node (node (lf 92368171745412) (lf 6936804511016068513804) (lf 92368171745412) (lf 92368171745412)) (lf 1499191) (lf 17181843694) (lf 837761893560320040)) (node (node (lf 116558232961156) (lf 945837291111743508) (lf 116558232961156) (lf 116558232961156)) (lf 8389107741) (lf 17249050849) (lf 1135026961187029036)) (node (node (lf 1269911) (lf 111057654333476) (lf 1269911) (lf 1269911)) (lf 6510223439) (lf 3514795) (lf 122607492284452)) (node (node (lf 90068884478223274941366282) (lf 7785283632) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 9224371956382669815962) (lf 8855446040869469945872) (lf 891787497707962376))) (node (node (node (lf 3020136461) (lf 891789699013197836) (lf 3020136461) (lf 3020136461)) (lf 1515577) (lf 13872528070710125199416) (lf 7600878305864728363048)) (node (node (lf 10330428900450345598984) (lf 909818389160312868) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 5839118407) (lf 3391773) (lf 8265105211006091182126)) (node (node (lf 794657) (lf 846770192460939306) (lf 794657) (lf 794657)) (lf 7583965201) (lf 3391869) (lf 860288695306485802)) (node (node (lf 33538124849165) (lf 891813885987291192) (lf 33538124849165) (lf 33538124849165)) (lf 139103322218715) (lf 116553870049304) (lf 74774575710216)))) (node (node (node (node (lf 1409392645) (lf 8117234002149041668108) (lf 1409392645) (lf 1409392645)) (node (lf 1466419) (lf 891816087292264508) (lf 1466419) (lf 1466419)) (lf 12987084341976450695248) (lf 1080981565829988376)) (node (node (lf 82209907429036952849072136) (lf 8117333085738890510356) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16644513960) (lf 1153060609606779068) (lf 954863182198259756)) (node (node (lf 103914386186381) (lf 846774590507466788) (lf 103914386186381) (lf 103914386186381)) (lf 1663051) (lf 3408193) (lf 9150666047623862812768)) (node (node (lf 100066833784966) (lf 97864319909936) (lf 100066833784966) (lf 100066833784966)) (lf 120960574963860) (lf 7895963147455695224848) (lf 14965932100))) (node (node (node (lf 11208417415) (lf 765688907835981836) (lf 11208417415) (lf 11208417415)) (node (lf 7852154901) (lf 7785480260) (lf 7852154901) (lf 7852154901)) (lf 7584210991) (lf 1134992876326191132)) (node (node (lf 12013756563) (lf 6936804515414115024916) (lf 12013756563) (lf 12013756563)) (lf 499771) (lf 2105473) (lf 963886874261880876)) (node (node (lf 8117414157133615939724) (lf 103361878130724) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 6241689613) (lf 3359063) (lf 1004400583371014164)) (node (node (lf 57728185999397) (lf 111055641018416) (lf 57728185999397) (lf 57728185999397)) (lf 16644751572) (lf 7600842263873569800208) (lf 630578717843881992))) (node (node (node (lf 9597722763) (lf 828739302619283468) (lf 9597722763) (lf 9597722763)) (lf 101717107957911) (lf 8389566549) (lf 981877083783659560)) (node (node (lf 1677910023) (lf 891794095449096212) (lf 1677910023) (lf 1677910023)) (lf 16912982172) (lf 3195139) (lf 1117024657037197356)) (node (node (lf 1237135) (lf 990907372917112868) (lf 1237135) (lf 1237135)) (lf 5436465169) (lf 3441009) (lf 12818350116)) (node (node (lf 11678343306) (lf 7785480240) (lf 11678343306) (lf 11678343306)) (lf 51133398294557) (lf 1008892084880637976) (lf 747672308155727880))) (node (node (node (lf 85771571798154) (lf 76972793921548) (lf 85771571798154) (lf 85771571798154)) (lf 3825655849) (lf 2056315) (lf 8855364989270316662824)) (node (node (lf 10537361555) (lf 828755793682972708) (lf 10537361555) (lf 10537361555)) (lf 117661570228358) (lf 3178789) (lf 9298167915131978907694)) (node (node (lf 123156108116112) (lf 93466273382442) (lf 123156108116112) (lf 123156108116112)) (lf 119860996235410) (lf 756683904919994384) (lf 12818448432)) (node (node (lf 96218744414351) (lf 990893079265837112) (lf 96218744414351) (lf 96218744414351)) (lf 139103322218709) (lf 136347495268376) (lf 828737105206640648)))) (node (node (node (node (lf 9463472261) (lf 76969035464716) (lf 9463472261) (lf 9463472261)) (node (lf 12483739827) (lf 103361878491196) (lf 12483739827) (lf 12483739827)) (lf 12987084341976450596896) (lf 756690502258327580)) (node (node (lf 720655664502898824) (lf 81368424251412) (lf 720655664502898824) (lf 720655664502898824)) (lf 138001394393267) (lf 2105595) (lf 1116992771199516716)) (node (node (lf 103914654638229) (lf 97863514603556) (lf 103914654638229) (lf 103914654638229)) (lf 13826089098) (lf 3522881) (lf 122604674252808)) (node (node (lf 31338833174565) (lf 101160438923312) (lf 31338833174565) (lf 31338833174565)) (lf 16577650887) (lf 9297915697060171284496) (lf 14966227012))) (node (node (node (lf 1677860873) (lf 828739301008605196) (lf 1677860873) (lf 1677860873)) (node (lf 3825508373) (lf 108859436630086) (lf 3825508373) (lf 3825508373)) (lf 16040714415) (lf 8264979100320919928860)) (node (node (lf 1946361877) (lf 828743702276407316) (lf 1946361877) (lf 1946361877)) (lf 8389107771) (lf 8658034801) (lf 1117009263874179116)) (node (node (lf 270351) (lf 115454224400420) (lf 270351) (lf 270351)) (lf 131405532717255) (lf 3539287) (lf 1004411578487455764)) (node (node (lf 57727649128457) (lf 6979878960) (lf 57727649128457) (lf 57727649128457)) (lf 104576584825608357357895706) (lf 8855220860888101011472) (lf 666607514057605128))) (node (node (node (lf 11476787339) (lf 846753701128798220) (lf 11476787339) (lf 11476787339)) (lf 135802102669463) (lf 7986667575) (lf 1134999473395957800)) (node (node (lf 12282159251) (lf 81371645739028) (lf 12282159251) (lf 12282159251)) (lf 4094107697) (lf 3457297) (lf 8855256906177794457646)) (node (node (lf 2214830105) (lf 91266444820518) (lf 2214830105) (lf 2214830105)) (lf 794705) (lf 3539313) (lf 12818448420)) (node (node (lf 33538393350187) (lf 846774591849726002) (lf 33538393350187) (lf 33538393350187)) (lf 8389402717) (lf 819747494782369816) (lf 7305676339897124077576))) (node (node (node (lf 3154255887) (lf 828743699055018004) (lf 3154255887) (lf 3154255887)) (lf 466985) (lf 16980598971) (lf 8855401018067335692328)) (node (node (lf 12550627475) (lf 93463857414180) (lf 12550627475) (lf 12550627475)) (lf 7047012421) (lf 3162411) (lf 8855364996966898057270)) (node (node (lf 3020234789) (lf 7453331375972059414570) (lf 3020234789) (lf 3020234789)) (lf 51132995624981) (lf 1008885487810838544) (lf 105015306387506)) (node (node (lf 1071961176664260750) (lf 891813888269008952) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1135030266232520916) (lf 963865983540641816) (lf 846751503716155400))))))
set_option maxRecDepth 524288 in
private def p18272 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12221bcc379072d2c865488200963f024c1004adf88be09424a8c34915022a82299c00b019514be56f852e828b0514299454190ea07ac4a845138a82144a58dc18b03fa07ec2568b1a963b062c1008b1b82ae09aa550c09315412c6601e818303912b9e0b98ae695a712f456982e6962f02ac0674b15804215bc0074b13949a106a588c15101492c3e273851905cd2c360ba8abe961702bc0674b0989e21472583c1910436003a582c0f701f22772581c071160301cc5394aff81ee03e40074afd81fe056a57dc0d901dd2b5e56b809695f303ec5424af781ee031c09a4af5883e2a5c0784af3890610c2424c84910860cac4224af186322bbe21c833a95db2bb419b832f136d2bb64de832d13912bae16584bd05c92ba625482b095cf1354210483783d620da572c16f0992107a571c52d0a2d2b860c5826b02ae15aa56fc53707312a9e2678aa695bb107c54b80ee95b7133c0ba849508412b660ec81fa95af139c26e4ad585c62b4e55480ee95a3020c19e4acf88be03741cc4acd905220dc0ee8846959705d41dfc08b014903d607a83be959303540ad4ac7805e0652562c0db01dd2a9621d844e88972a942254ac3820a12041e64ac18a3a153420f4abf8116028a55ec4e10a392aee04481fe954f0fec5534a6d89920b92086ca6d02192ae60448aa2956f299c2024ab589be025a559c53908992ac64de833310912abe02e8078955b10d4177833c955705d42104aa5954a107a554c4eb0a392a9e0b9842094730c641778a3886270bbc1894aa58a9a1572551c43d03fd2a8621f81fe953f0cb449e4a4d8a5a151a2b9c1ad122115c628e854d151d15be015802d02b515b621d834a8093002402440818102025a2b2c3e30835156e1c0889e8ab310f40fe454f8176088a068c003001603422a1c52d0915148627380ee81a709f40694103881e040a20ec14d0ad9073e265849682fb05f40e7440782d62932202c405083906260bd8188830f05ec0c343bf880e0efa19dc40b0675051629081448a3f148428f450d8a421432276c52109d913c62a784f08a83153c2a144e18a9e1382293c54f0a4d13ae2a784ea8a73156c2ac45318ab614c2292c55b0a4914062ad85008a6b159429a45058aca141229bc5650a71148e2b285228a5b15c42b7452b8ae214aa288c5710a21143e2b985408a0f15cc29b44f58ae614b226bc5730a1d10262b98506828b13d40a2400189ae00021dec40707790e662048398867b102c19e441b880a106a20bc405082d10662028418951f05bc547493f85b224fa066c40f0199222e16c888a88f7132423d456b85ba15aa527c3f5149d07f616e81fc868f104c1a3434588260d121a5c4130695099e16d826684d70b6c135426d85b609b2159c2d905650ab616c82ac85570b6415543a788220e9a134c2db04d10f3e20783ce8797103c1e543cd881e0f32210c40d0841297616d8a5c953b10f42274a9b814a00cc0ca4a9981d62a5e2a484e78aca139a54ac0b101a114f62a7853c8a1315942844a93872a014a548c091011a003a547c4050992106a546c47d07ea125a518c2dd011215aa4a0c3851461040e081808502b513ce2a8810b0a4213ca49fc47f05592226444893f11060dfc4a0441f880a107a545c5490ac715942b14a47880a058c1ee841a946b239451a8383148d2a264e088a90706274a157c2d9055d0896112800f03a204041584957805e065a445c47f055d22264ab888906f6222a4abc3890706255a543c021009d07d603f81f485630b641584a8585b211fc1584a8381f604da540c06703b129fe25c84530911080616e820094530cd41998329145129f6062810a94f702240514a79897a0b8a053c17512b90286053814b014129de12a8a4a94eb017418e4a738822294400780f702b529c628a85038ae6140a537c14d02b2027a536c54709df15c4277495d8112029203dc90b12ba06843f5407780ee001403d4a6b80ba0c7a1a4c41301260d22534c05d0641299e28e854d8a9e153223dc16f05cd0a6e23d80f5053504ee05d8220827304e40a3813a94cb11fc25a4a63825e01e2530c5370ae6138a52fc2a102b5297623280e704d1296e06d845b01de29662368a5789d6153c2b3456d8296052410084ad04d515ae21e820081a7036422e825308da141c2b98560819b11f41e5405381a6001c066405180a6000c02845538156032a056c067063d02ae05680ab02b513ee2a984fa869310fc1a441ff85ba07fa2aac4130691154e2b5855289ff15ac27f44d989b2155227ec56d09f907ee16e81fa94ab15ac27d4a538a96137e2ad84de94a30384072800e81bf038c06f800e949f11f407e83ca949b01fc1038096949700ec0cb4a03815e08824eec045008e003a339c28304e209fc339460d850609c4140860c93b305240a78136901b20344fb832d14052036197833713e11ed607c80fd0641089e0a58151026d060612a829282f305e40c0401b844e006c406893704522782113c7b5047a089c11c89208f671ecc11e823912252456252849f01f60aba406c22b0482245a00dc01b0f6b1ed4118824712291ed6496822d13b91ece48282471349006e49189d9046a27b200bc35f06c60d342e34015806600dc0ad401380460342008c013002e004400a880c802f004c3df80190f65004e009801700361ed2524c16f05c5) (ReplayFast.packedGroup 6 0x1aee06d80d90d320eb434d46b78d760ebc1d6869715be1ada35dc69b0d762b7c1d586c2984305c40ba8630983f2a6420f4c1d88be306e1778398983308542bc464b8412084c3254b518306062c5a84c1782de303a60ac1570139304e0528c1181161102547ca8f14ce2922607c4c915822922606c2130cb9302e10a85b298131b0422986be980f082410a85a0980b08542da4a8b9516107a601c18b04d53006061862c97ff11742364bfd842a084c2c64bfb889211b42b1855697f302240fd4bf78a9614e42244bf585060a0430e4bf3851617925f8c2c50db12fbe14085f497db114c14189ec97d7083c3414be983f21102356c2c5056e1ab25f3c2810bed2f96044817101492f8e161863297c3016c03a4bcf89522f3c12a8221001603fc0cc81f905611aae15b86aa97bf00240254bdd88ae115436d4bdb816608825ecc01f00e92f5e0b8813097ab0b1432f4bd380620be25e8c08902e202725e7c4a9055a0abc0fc806303ad2bd60b48af4979b12a459b480382d6200a57dc16515f51f0616c87c095e3020c5784aad86aa2ab20e0c0e303812bae0b08aea94931324524456d811615b2527c40f149d2f2e0a3815101452f260f481dd13012f1e1818309127129c616a8a4585ae03ec1594a3f8c8606bc0de87d2947b0084067480987e62022128c45d04a128ee02d805703fd20261ba80fd0795171e40485c706ae0dbc38345c79012171c1aa85ce90130db41b583530b91201e01a815a900b0d7c1b183610b9d07060c7826a836b06ec0e081b49007081c1708a7103e920060b8808702b50c16400880310120c1c18248039002201c401830310092006400880914760c12400c807100128ee404830f14410c161828a2c90130c2c404494785fe0c244a349e593ca0bfc17e8a4493cb28fc1848a3c916322c4119824b13cd22c646f8235116122be45782350466236a457c8af04962792459ca3b13d2092c4594a3b846a08cc4734809861a0c0451d4305861e0c1451148079012202c17f880690130c2417e8808978b104c045815a9787059c0754bc182de059c30d4bbf80ce0fd41904bbd8332071a44ac1dd165e22525ddc05b03b12ee60ba80a2976f083c10a85ae8e9f092c11b874e8ac3141c2b04bb586a219d25d9c49505ad2ec61688496975f1a041a98676881b070c4ab440182561034207839508012eb60968052975708841594ba985022e8e075874195520b8a19dcb930675104605780ca86770cec3a08395082115c60b784c90ae20b9a3a0c741065a1cf219dc7ad066e2e8a0a2c14506752e9e2718ba58a0e0e625d1c32f0f292e8601081c3173f00bc02747ad8f4e0cb43cc47a9815e088a3cdc79b17261ea419287ac8823103420883b295172a2c2364b9d8822104c5c84b9b86ca184a571cae3090d2e6614e82d4972f09b41494ab385ce2acc28d4b9583e6061a1ffc39507fd2e4e207841306350ffe206840f092a0ffa5c8c03105ed2e3e25d848a971b116c06d84c305160b9c28c84e70a6e158c0778aed87320c1c236484995da21225c5c3df08d22a2c20d4b8980760bea532ca8b08d11f062668a648f7f1f0411a82370f7d1f063e0824b0f912e1e1dd8b8309a212d25c2c0fd079d2e0e1dd8461076513f61688222800313f40004b8184aa08825a6c46516991e1600680788ecb06740bc474d89860b8c3a2c73108d11cd63908b650e8a1cd412587848e8b08d411987448e63147c2b4472196ca1c843a9874d04621d92390cb650e9a1c8416c8b8116fe1cc25c0c2370ec92dfe09482d296fb29540c34b7b800e003403a4b77801201d25bac159029a028a39dc24b0e751d263ad874896e7081c32547818a6214ea3adcb650eb62dd43ce475b96e61e043b182ff0eb51e063c08b7696f3000c00580ce96ef2dcc3d082ff0f611e065b28b73046a1e0417f878296c70b6c5b14b758eae1dfe11a877e96e70b6c16e8b71807606625b7c39b16db00c417d4b6985b20b745b44b6b84f21a7a3b4c2d905ba07523a4c7690e911dae00680ce8ed32d943b482350ed5004e095801296d3016c0e94b678162033a5b2c2d905b6087a5b1c291094a0b6c257828f08e92d861628a7896bf102428a48fd91f60bfc47e4b5d91762824125892896b713545554aef81062bba5acc45b01b60e62240c10509020f2a526c4bb14992d5e0428087001d2af655e82e696ab13245a9c16d06da107a3e5c45f01ba094a0dac1b51221190e32187cb125606c44d147cb837e06e448246438fca1fdc0d987ca8a1b107c5a7850d0aa1058e1b583530c8504360b180f307aa043420d4b4184fa2d025a8c69d169f09f406c845d04a52d3607383a6969705a45624b4988b611a25a3c0d901b61a625a0c0d9168102d605c80b502b52d1609b8a8301f207625a1c0050012013a5a0c4c115bb05a456e4b3f8006002403c4b3d82ce0b1425e828105c52cee16c80fb02b52ce607d82b0966f127c2274afb807e2bea59ac43f01260d2a599c1e50e9525be483884103ca25ba56fc0dd15bd2cc608f80aa8a23144428b4b2f80b6075a596c1d700be016c0514af985a22be2536c16f14d92cae1b2834f0e1129f607d888a87af03cc1eb8a7c832302440c88200965300940c44b1f887e2c7a593c03f01dd1fbe11a87ee964b008402540f781ee031c0994b23815e0872526c41b149a)) (q (ReplayFast.packedGroup 6 0x195406183ab0ca50c4e10783390ace10fc109865106aa029c263803d0866303464984270626196422486550aae148c18a82eb0752194a290c1711606028a189c355097e109c224852706250ce6053803d094612b429083390a5610fc107821518ce157c6058475051a0eb413787bf0b5613b460c455f867214ac053803d098e10cc21f820f0f86109c224855f0a3e155c2b184e7183230dc0b380ed08de0924171452b988a301a19cc521014e128c256804717821104218833908ea13960e18c0e8673083c61784c717a610cc2568361067217b42fb84270892155c2918563007a0c4c5ff85f116be17aa19cc03d1592128c0ba8167098e12a421986970d661a7c27680d90d8e246c07783a9056a139435f84970a560bac1e8833900d229ea34bc42717f6296c224845d0d32155c1d485230d2e0bac18a4ac9808e062c6074aad896612c415a8c2b1592246a276c0d905de117c1cc853b0a7e14c42768aad027e03ba607c17514f62a9c611807892f3071449281f903ba25e25fbc3f7076d2f060ba84b30116028c63b8079176f2a9c2184521841e14825afc18b18fa07124c5c94703ba262c17f89868a43029c01e8521180e10fc2518433095a005c2638bb71926302c23a828d04de1efc61a8c188a43082429083650d1e10fc1aa86ae8a43029c01e84c7008a12cc25484a3095a2f0423a828d04de2d7c0448bf70be614841628741056a1b546108631092e028c1fe8b0307652fde21f8bd304de10cc0b78c0f17ee251c1238c6d93ca28ba4a3c94712792d7e263803d16be31cc63d852115ea09244aa4bc1814e00f42638433095a31b421f8bd3192a17dc5e086d30d662fdc457854509ea30bc56e814301b2036c19e869f0d8e0bfc0c589f318fb31f45fc4c2f84de30bc0e24c95814e325c2198c6d011201142598c95184218c40518b030771325e263803d192a17cc1458740992b10cc6494c6d98e6324c6144bf381b6322a405c4a3095a09bc5f9847517d51f4640581bf03661f42053cc6d014e10fc64a8bfd17ca02841828c2300f2000c17c480b92a606c44054c9598da317c1824c93884e05bc5fb45898952128c15a82c7092e0fec2c44c918e06323e1608c16956f132455b8a48991b2aa45e14c8b85de116c1cc463b8c161c0c31d82c7184d14360b4850c915f131420f488d91662232442c8af11092fee25f8bfa9913062c34e8b510a1613ac57d43cd87de0f3263ac1c703160a4c0e54c6d814e071c0c6843f0d570be418240a78ace029c325cc45180e31b22b3c5671896192c1028690821b0c341838938814f11040e386ab014e022c25480a1060a02940348b89067e051c0b8839b079e083c31c820305820432638c7d1127a0c344a946ab8882072c0e380a701421aac5978c70900717a410485f48d57110405386d1099217d4137808b060a029401d8171033218cc14686ab1006305c3a0830b061e2842638c26f011612a463a80a5028e05c41048c708c0b083c1018604990f0d4c60b4c85815603a25fbc4c517ee107a641c3e5091532062648adc8e83059c05f82c30e8203b263fc0b702b531de0458c768a87150c28b45298a5203ba63dc4c7041231ea52bca5701dd31f60e18b4d01ce09b405d854f03a2277263dc03d16be1a3c1b58c17048a2bd263cc4c506d62b7263bc05900ba2f143788346985f30bc5af85f7031630b25e7c4c912351aae15a8bcf0d5530be1458c2e98eb0d541b586af087e31ce104868e8a5313b42944c718d1e18940b78c0f056a0aec158868698df03bc52b846898db16c4103869098d7039c1354c69872a2eb25becb7d09ed1576005804a8a4f149c2ae4c67842a169a632c0c30d791f0e1b783550b4d1efe10a85a28acf312c325865a827b1efc3e182330fe103c6237856709d603b6078813d01d9318e1d48654821705040854c43875e014a5fecc4317fa196c10885b098c30be404881fa98bf312401d843f05f12b5653d8ad487230eec1dc8391074d317607f89dc98b704bc16b4c4d803e313400f8be103f531660de81a511e5315e261891a8d070a2c34145938b36164c62ac3590b3131161078c44982300dc0cb47d998221fdc0d487d8982306fc0d389628ce309c43384beb84162faa56acc110145252e30b82ef0c25246e0b38ad4910b252c44282371235314e02e807498a308342e84c43841e310a627c01f1861313604680749897083c10582030cd1312601d81948f8b1f140d487d294b3117452c8afa984702346114c478f7e1f525a7c4c302ce2d3a380c0db01b21c02532c45314ca107a615c151185607ea378c03907420bea31cc2030de5043631c86f109920432622c20d040616fa621c20d0416166a128c4e70a12158c12880eb046e11a2620c4b908a611a261fc4c1187b05a420f4803830609bc15a84a908660a4c0c0818b08821a4440185b1011602840528b2f028e05c461dc2b305a530e61a78c2684572554115891c986f0a0460c4c3581b22b7235bc16705c6303c28c86bb09ce1424075823701861ada619c03b05f130c602c811700f12f7e0028bde96bf08242f44b4f969e2d7c1714c2f841209e4349818b0d3d30b613d85ea985308243494c1398521942053c175014e304a615c2a100c62b62614c2ef0ca9309e0b38c0e984b084c2ed452182ce0b8c60785190d761482611c05b03f5) (ReplayFast.packedGroup 6 0x10f429d855f040612122afc43d0abe155c1408c8e8abf080c2de4557840615ea29dc43b0af216bc22a853a8a7f1324202c167080914ee1408c27058a14c621785b48a4b0834053843d090e13941b385250a5f10bc27d452582da12ec202c3df080a14862a8851f1679143e01f852689f7081c34a44e5840e17a2243c2070d1d12162db834f0b7911562d3834f0b5d112614e81d488831304166845307be122a20cca99083110ae2158441041608142d0444188561634101858e885708441068b7287f7039c13643bd8b52030c175845707ca0e3a1b9c0ed01de030c06d868b07521a3219ecb13171d0c561128885060e04f2189c0bf01861912188c88f03d62062179c81503d6221a178c0bf180109ee01e81c681bb06fc0d880dc844b22cc06ec88d01ba25620b1c8b112aa221c11b891c827b04f462340fd890e126c23440f181e220840ee883081e307ac0f088f681c3078441240dd846e092c48f40b985fa250a053c0dd014e0c4c05c820b0bc902e605383130be9029e06e8567087e2ff40448313014e00f45e9816701c2082c33b880b01e205d41a680b9075e0eb433d867f05d6036c17784488173082c405816717d6149c33f84c30416059c25984b1095a0ea418a867b18ae0b8c06a851902b60e9c27380b901da0ddc06080fd0c4503c633b8681058230e2070c43f007a196c35880e101e20ebc1d686bd0d8a0bac17789390366288a078c34d050e059c01e86d70856149c36283a90d7a0bac51640e1850e059c36884c906a630e46408af501aa050406c80db0d3a1b145a680e107563192070c3730da2107c2a2850f0a92158c15a84a9094612b436b83bb072210ac2378375092e2a2c36586d9093612141de40dd81e20c4c05384a3095a0384302843f01ba11d413781c30c260b041068581008e321c112861881bb03c4070831301ba061a09fc52f06790376053831301e203840b1861d17ea029c070831301e21814261827b0c16117405380f101c2181421f83130c260d345e98433062a0bc44a5861701ba0e6429d853f0a62147c19e813f05c50bc605380e1062603c43028431008e0ea430a82eb09ca25e213dcac90861058e0b18187841a16020b1c605087e2f4c21986130c3a1864261816f06a6107c2a485450a6e13d40b1894b0c2e0cf422d81431835058e0b784c3087e184c1a9841f0a92158c0448047008a12cc2568b5f0c1609ec5ff8c1705720b1c0f481df0c1e176447e81d102e229ca070c0f10626029c01e84a3095a08340b380e108ea0a3413781c302c60eb438080ef09c6141c0c3843f05e217242e28c1d0b990bc60238225981e10c20c3c0f1014e110462280471781058e25684a308ea09bc146803d0966061c21f8bd302c60114137818701120bc406c82250582059c07784e70a32138c2838a4912361c1c3898499183508961d5822485e31c0c37f835319210896137816701de139c28c82c104de2924383870d018614841a682eb00a623320c3c2030c721b7c16080d9179d03860b380f1041a0c4c053803d095a03846228c51087e2fd45e985c90a4e17340b1818718ae03642e283a908aa172a0c3c2c90b12174a0b1c20d0b92173c2e38315187103860788313014e00f425484a30aae02240b18175086203845fa818717ee125a0c3c43f02ce0ad40c387090e2a036c17780ef1236138c24c8ba4830f0ad42618c57155a062c38040e1887e2f4c2568b5f07520fec0ba843f17a60224023804502ce080c0cd803d0abe03540a780e1044a246c62b80ef09321c24382870f09c613a41a682eb08121494516831104a60bc4179818709f610b21fdc28b04f21c12112c4a909460ad415c82c7092e08941fd82af0c81157e25984b1095a0e9c05a89dd02060dda18ac1e90a45058e2ab80f10626029c21f8bd30112011401e84ad07760ee45af81630e2e2cac382827901b232020b1c163051612a4251870301b2315c15a82c9058e1c6418a864882c70a2c25984b10abe0d4c29086ff02c603641638c568abf0a2c6138c8116820ae406a863b0dfa05c459d4557814e011c078831308822f0431c82030df20a2c160835f184d1156622818b01ce2d341368455018602ec51e88db11aa0bfc473452985de2fcc293853b027e14c419e4523928e254a19cc35f168103c618980a70a4616c41038691087e2f4c2fa843f0d6200f425184ad067210540788475051a0eb4137869d0d761b1457d82ef08be2e9a078c43f0d6205ac01e84ad0dae130c1458c89038a0a4c29380f10d89149e06d8bf314c203ba078c3a90d7a00f40738b4d04da02ec0618455147a03c446a82ff11b50ce61ab84a3095a1b445aa854909ce0ce423a828d04de2bec34e43398da21b5c19c83ba8a4700f425184ad008e17d40b385230dae11d4146826f0d3a036407784e30a0e149c36883ad17821b1460e86b08a4f0d7c64045238bea011c01e84ad0a461b445e0844117a610c429385f501b2036c34e8b5f0d89149e145816701de138c2048b51181d148e14584c306be2bd419c8c6487c70f8c1658a8e86730a2c26181670952128c20f8c270aa20ad428f8b3d0e821b64319831587fa125a189c20f0672159c21f82130ca2131c053803d094612b41aa831308ea09bc6128167062a0ebc1d686531826195417580db089314a4188431584de196456e8af501b6))) (q (q (ReplayFast.packedGroup 6 0x105e0b384168833062c1468c6a882f02fc1618ba288170a2c5b543ed831610721edc50d16322d0209ec11900f1037606e813c877b007c027437382d2030454c8a4686a725241808942867b0bc42f780c50ba90c5e237849908d50c4622d846c837728fc0dd864285e716cc1038692859b121c2d742c988a21222053c415014d03ce24d8a7e814f0d9c22a40838592020c07980a7087a10bc10186088593020c07980a7085e17e2041c0a7085e020a0bfc05f03ad020e053843d01e604fc1b9843b010605fc0ba8b2d04061b9c298834d17a606c64c5852303ba263a0bfc0a7087a04fc21d8203094612b437386f7036214c45e9852303d2110464386fb04de11d2041c0a7087a03cc09f83730876128c21984ad0d2a1ad4298834d17a605fc0ba8b2d05921b6c23a83ad051a020a164c03d02ce0d3414585290a4e070c36483a90d820bac4b281f3130d05fe0b386b5069a128c21984ad0daa132420f854509ea2b4417786c9059211d414683ab04de05fa164c6b5069a0b241dd413f827e080c105866c827f1a54102865e81071ad45a386a10d92020c09f42c9895210cc25686db0daa1ad42608169083e15242a2853709ea2fcc5788ad115de1b2436782ed062e0dd41e7814f074d05fe36086d50d420f6c0bf41b18dce0d4c37b417f818605a406c841881e703cc101817f014e0dcc1648b5b01e610ec21e85fb082e14c41a68bd303620bac2fe83a907da17fc18d8a390c0106c649e81dd03d6261c597886682ff03cc10180a706e60b245ad83d101e6120c21d843d094612b40bf81b1075e11d41d6828d04de0bd42a3803d059a0cf41de82d7175a04bc18880c305e50ef650c8a1f05fe284a19ec2cd08ae0bce37484bd01b6246a0d8c0a708760dcc16480f316b60f440bf8175090610f40d882f305ae0cf41fc83b685e70b34179433d895212b416a82d701f604bc05080a3008e2f4c0ab808516ae0e9c0eb80bb05650bce50e8543067906c6053843b087a06c41d482f5014e10ec21e8453067a0bca0d8c45308ae1bb20bfc43b087a06c41d783ad05ea05fc24241b18a860ef20bfc43b05ea10f420581b108ae05fc37486e1178e0bbc4a4440b88ae199219ec34d0dc90bce053843d18da148c22b824b0dda0e5444a82f2859303cc053843b087a128c256833d0a7e14d4205847504de0b2229ac203069e17ea205c0f30406029c079833d087a102c29f42c98592305a19ec0f3014e10ec21e84a3095a0cf423a826f0b4e155c10185348a8f02845de85470b6f000c004817100f1169e25684a308ea09bc21e85810aaf05a425d83df0836154428f82c905c50cf607980a7087a0cf410186f509860b240b3828b01fa155a2c0c2030416199a19ec0f3014e080c21d843d059a0cf437282811871155e164828b14f112162428c6c8a8f02940438bbc867b114c19e453f8406180a29ac4a3095a1b8c25e82c9167a146428b85370a5a122c37583ab08ea1bbc14680db183a1b72245c3e508ae122a07ec5190a2e158c29680fc88830a2c61344178416080c2ee440b8c0e0f7c25d84170a8e14b4220413f85de117c09f43bd8416080c33541458772155c1dd40f386e6029c21d83bd0a7e051407985f70b4e14c41d78bd30bde115c63640f388762d6c20a84a3095a03cc23a826f051a1aec25e8531007a0b1448d40f3887610f421986930d66020c298834d17a603cc63684570d7d0516053853f077a10ec21e85b7075e0eb40a285810a690516053843b05ea06c43298c1305d62882079c40b07520fb41fc86c70d9a18d406d831901e6057c0a2453f877a128c256853f0bee17cc23a83df04de0b14547453f814e10ec2dc85a1094612b429f847504de0a342988bd318da12f416286b68a7f029c1de843b0b4214fa2dcc0a7087616840d885b90bb506c621e81b1158e1f4229fc53f0da516e629f86588b6f197410286928b5706cc0ce87da8b4f0d342f6454389722cf416284530a8516861af834d0d5d14a650389fd05fe27ca1dec0a7077a10ec294843b0a622f4c2298c6c8b130b2c31845298a622f4c229848593ca28dc1818a24877b0dcc053843b087a0ef40ba8525090a14a40d88581840a0d343444529887610cc2ed8535051614a422882eb145d0ef6053843b087a0ef229ac34d0ca106c60d885348a53176c3288653069a14a463143bd8b020ef42bd86590a5f081434743bd8a5e08141de45818bb608142f4457b85160b14613455f89720f7c0b48a4d09362e2a2abc375169914d64a9819d12d50cf625c833c8a5f19641a786508a4b2b1c54d4485814e10ec01e80a5010e1aaa19ec3df02d20cf21dec689069e1a3a0d8c1b3035223c20d3c1bf034e06c44794373814e10f41b983bd0aae14bc1de80a7087a0dcc2928485040617041d785b9167a115c06183e505d60e3e28c8535071d14be1de8373014e10f42978557840610bc2e1452f877a029c21e83730a4a121421d84b902ce080c14582c90b6e0b8c28c85170a6e14b45f9852f0b760ea42dc4531860a30cc0e3452f8972114464143bd86e6029c2988373014e10f42928485097a0a0459e82c50a32145c29a85630a5a03f42d983af077903f622980fc86e708340538485087a1394053843d0a5e2cf428c84e70502029c21e820702ca00fc1b9453b805e012a292c5570af1121629280a70876) (ReplayFast.packedGroup 6 0x1cee642815a8e57269c420833313591926324885110ae0c9442a46498c9227cc19489f08c930ccc324457f8f0a278c11988d4849b0a0c16284530499086616d82dd04321a1227fc00d000a032a211c7570f3a1cec16c82db16461dfa209c16702d615fa207c3650d5d05f63cc841302fa103c2118a750f4d108e19287aa82fb1cac5c987ac81fb12f414180fd14f105e602a8179109613dc21184ff02f9212e5be81788c47179405f862290633124413c0931865107e20f8a670e2d2066061816901d51f6e00f87da879f0d141a08554821f0a04087434182a20d041e7481584fa2962405c43b0aa91ff6045834a80cb019419047ed82e2028a3eec12b15251f6e02e800e8faf016c007405780ae01742aa47d18162003a3e7c16f156d1f1616d846309691efe21e86fe8f7b019c19047bb88c211d23c4c083089d005600a81988f0b1e14125823511590d4e4c28989060e1f72086c789021a0d4a3c4c7d30f9a0bfc3e74785910608dc48c408d801202340cb856a8e8b0c7c056808d03fd1d060e180508e6311fc1594499818e032454842538932094a23dc4c702de0dac23d414385ce050c28c84e70e1d1c661e88420812f05ac55e80968e2f085433d471588761c4e26a844e8e1f0594593449d955219ea20fc4c5083d113624e844c883f05b41b8841e8def05c45eb8495026519a6266844e8b371e3439383330f11163e09980690e6906de14087408357163c33482070b35068e0d186f7036e06ac474458f842a08242c7470b9712080421f82f48e13003c548802f0401199e0ce81af12c5174633388dc8b5316a410a820d0d79172e2e8820d0dad16a62e5820f0b511b7636e89bd13aa0e344524707809a00ac018834a8347268c0d189048e0b05bc23d4703852e09a237fc4d1089d199e46682ff11ad069e0d386668d13212c0f289748a5314a434489f905fa27fa346c4cf0d190f3623e83cc8833118c20c443988722b4237ec46518d51bee1688a7c8df3216c42982ff10a11bd600f86f48def257c0cf89108347068c4ad46f5954e01e2377c3370662215a359c0070016013a0d8c6b303611bb61988327136d1bae10586de87ab191438683d50e151ba61b086808dcf0bf41848a168dcb0d841af834d0e0d0cfe19f8bd28dc70cac43846bb90520c94413455b8d76156c54446e1866a0cdc4dc46df975e0d945da46dd8dba22a41c3889e8dbb0e2c1c489c0834f081410986f28343069c0d041ad8fca268c0d6895a8d9b176c145865c8c9b193432c85db1682197204fc089013d1b264d1899b061a1f92363c04301dd1ad660b86588b571eec17f87bc8ae7059c5c64383925e0cb449841a7834e16ac3e24381917223041c088bc837306e41c68383141506e64fd838513e906860d087ed0d6a1f1a0d0c1a10ae623a20d0c1b90342257a360c7ed036e1f1a35dca89070a0e344dd46b7800e1e1235ac1b903461f5a331c2030cc51ace1af85808ccf1a0410486668d5325d44d881e312211a7e5a683b88d2f1a5c3f589cd0d330c344dc46978d2e0c2418787e88d2f1fb418589be8d2b14340a380a5178a00d2348c9f30fea0c34503468d87ee1082345c68b0ffe1fe418487fc8d171a2c187830d141d1a2e508830b143502a60fc81d6800302a4000466d8d1619b44df82fd13891a2e4dc89c305fe2732205c40b185a17da344c52906120c0c4f7467f91c20e04468467b898e0b9a2adc55b114519b61818309136911ee560847a8cd70c04437444b898a112a31fc66b0c7e0ae4318466b858e0aec354450f927e143c44545d782de059c0b085d68ccb09bc60b4649865a2802320c64116c1191e2608a64862f114c59e8731062d19063988c408c7700fc076463981b6295c5a4455f858a157a2b2c4b90ac918a61fb8496821f02fc087425b8396096c0e3461d88a61212079c0f31881185e12288de896312c4007453b803e14ea30ac0bb06ed160e14082830b050e9e01a83a68c27007c025460f826e0e54098460985fe2212258c4b3096202cc63f460782023172301c1c3172d18061dc80e7052517fe4f3822d12a917f649989df046a28722fdc08b068d17c61f083d30c8d15160a48c148a1b0524286441781b6105a087c2c30a8a2c2408745d9858a2fb22e9c2c3056e19022e7c05900ae056a2e6c4b3096207540bf8a5e806b00d417c413d80b204f22e3c06302b5170e0888078828f051c58845c1979224cc0ef88fe883712e41ef841a8b7b0fdc5ad44f5829213d22ddc3df151d13c614584f081830a2c060452b888614aa2dcc00901222b622d3c1eb109d155e13e81690982094416085191491094606c845d04a10f5e16183d68a8f132457a454582c20b0c17144fb82ce130c5b083e5058a13cc28b849b0a5a29fa278c0db08b6059c26182cb14f2246c28c85370ac62bb21f4c68b040e16a2085c4fb0b690306060816705960fa453c85190a3a139c278810a8a870ea4362414189920a040a0453f85020f8a29ac2c3056e18a2298c2c307c22a3a293c3e30c4d143e08081d68a1b055c05244f582ae028a279c28b167a114c3a244e589ca15e20a0c2c302811226103862487b713041ed4487952e106a237c0230195042e08580ea87bb0824312437384121a2a0a0c169017e0dcc1ee8a47028213ca235c1650a1d114631982cb0db1107625c845108d1)) (q (ReplayFast.packedGroup 6 0x1e5e19583270f2d16de0018b7687870f0c4704317850a0c5a2b2c8ef01b2060c13d856487d70fbc5554049800a01220cac5250b6e0652087c4bd07d601ac08748f987be1f3a44cc1c500a120f64c989cf046a242a3f7c81f107a08d442647e38f8e1fbc3f14807875e033a2c7c8a9113208d443d415382a605342c740398072201a47bc06703ad170e49b8237122d0d761ae8c5480b301642e148f3895a128c23a483b81860a0406d8c8d05c119061418640906f20ec0ee8836907723fc0f08828901f203c125883a87030e044814765852a19cc078415582a605521e3c2b5078d007600e8764882f130c20b421b81fe086a38bc43d0f55104e0b7841284eb05ac38b425184ea094220bc28b082d043e0b3810e89e712f427944fb850a13ea478cbc7128d15961458c5682bf057c2b2427d84fa2bea1ebc16107ad23be13c8b4e905f022c2aa4479905e078c40f43d98e620b4a18cc3fb076d03d623c83d9063203d2419c82303c223e23ffc1dd03d620ca277c4ef0a2e0b823fcc17307f204ca203c40716a9086e10d82b28ac30e6c5c44311862215845ac46ed887a1dfa33ec67d0dda272419289bc8cfb271c4e5832b137116fe21d86fe835716fc0d546218cf218841f1867c8c13039c2328390898f131c559449d893a1fe41838a10893b0c0417f87fe883f059c24e8bc282db05b420f42258afe1824112470589921c12476c4d108e912a6254849690430c344c6440794a6101a3e8c80d10b11eb625384968f4f133c1fb8aaa8e8305a460f470387fa0e5a333c28509ce158c075824908d103c6078896d120a079441f441b82d2106a21cc0890f550bbe14483e282f30bbc21c415582aa12d200cc01902f1068e33381a28bb310f4389452f8fa21eb2288c25d032d112e4ca89d5046a243a21ac43508950b7e21d8344837b144414d404f973a14bc16e804f0f0a17643a0852f037a013c3c2805114621c4c619844f11ba133455f817105be169e36688bc85bf14bc027878500a20a9c3818a31149630cc46e89510b4e0a5c52e829d0f4e07b416f88208f4f208c4998333125d17664588bd314962c7a2d3c52f0062169c4564599841a16622d3c5a7037a1b3429782a71496013c3c28703168623740f481d904de2974583829d004208fc3d345a78a5e292c15385a714ee18422d3c04f0f0a14bc16e8b9d149622c45e684b5099a30cc46e81bd0e060a9c52e8951053a17640f485a68bb3197c2ec865c906320c42ec85f911d706dc31b48318da61f5e36d83e30c6906f6297804f0f0a0b745ce81bd110a1d062688bcd09691c0e2ac883103fd06f629782a717a62c7c5508a4b1162039c5a181d90e0614bc0278bd311ba2a845a181d90fae06cc0de88eb0e822082475c7d7037a06cc027852f17a62a845a181d917a6237458f8a4b00a22f2c5e682af04aa24a419989248faf23ac3eb89530666250a475c8dd0fae20aa46ec03107791f5e2978bd3163e292c4588aa1054e2d0c0ec80e70fae1c0e14e87028faf06bc0d9852f17a62a8458f8a4b054e013c5a181d90e82076452e821b0fae216a3a0cbd3163e29dc0188741077a2f2c5e682ae91b728244aa823914390a9e5c48b1f1721013e2978031115a01441538a770062013c010887d82c60894184857e878f0f1c12387ac878f0f1c447823110f90f1e117824912410a9e62f8c331712292c29782dd00622e7455088b1077a2c3402780210d660e6c2188a5d11ba0eec11182a711b612d21bbc4b5078e0dda473c491091a12d246ec4cb0f75236e2488396911b2234492485b90b627e2456cb1f05f114be0288bd31686075c62488e711b6020c297841500620ef455f84f5089e05c425084cd04d619cc14a80f1115922c62328b6c8a5f00c41de88b105f22c342c0852e916300c41de8bd3161a2372456c13f0ce622f4102862507c61a3a455c3ad172122162308b6c8ccf199c62c8884905b2d0c18f481b916222b4196881b033a22aa40dc82d0366206a473c56709a21e1422748e1878e0e5a3c2c43b17a515fe3c2857e91b7236c2b348dd8b02196246dcbfd11af020c4294711887a19a2386c1f715fa07622cec59d041616ca322c6450e1a0f8c38848d195fe05c40ad80a300e2037a466c20b041e1a0245ec6590c3e0f8c32f48b3836622ca1adc67706b61a02305c2710c15172e2e5820f181522d658f80ac8c170a0430547d78062007c3eb48b1916223b40d48942916306cc0ce8966915b22b40d9819d12d122b64a781a911dd22ae0d4882a8b7f084c10282110b7d22560458085063d216e503833310b5223641083331251221633388eb035224aa333c1b30ccd220e51d807890e31284437c4ad089d017e0ec81d500be0802429c0890401213e045880a808301042c680430af10106020803f0bb50fee23283fa9097265c11988a88aff15fc4a248138f7a2a8418e47d1846a091c12588aa8f5b1eb4119824513c11eb6464822d11691eae0c582008f4f204c44e81eb1101186616c8b7e8c23039c2328a5d04da062c14b453982e204d2236c0210fa1113625f85190a36158c29c844d08d9171e2e3861906a218422e3c34f17350e0611b891283a7074c02f85c6837306e41c046158c2a2d32135c29704d51e760b38b0e8f331e6454f894c8f330ca4199893a8eff12b4563826a8eaf284450783031419) (q (ReplayFast.packedGroup 6 0x2214112455583f60634309804b00421fe41dc88090f7a049421e8349186615522dcc43d0e2610f416e84b48aab113c26a853b802e0e9624285d10496148a1cec089024a004c16b81fb02e2011c16a81d10aaa17643df83b8873712842688602854f2e0c1cb839d077107ee00981c70396062c0928293087a0b7421782d5054612720f0c81703c2225a0c3c555077105660238078824b16e409281fb038a06340c5879f0a76012c0c38021074a0a9c1cd83ab02b1170639e85c103ba07ac41c83091069170647887568b731e7c0fd8083002610c40e2818b008e049424987bb171216e40c383a48b732aec04d8a3b17761e1c03c43a5874a07ac37c43a5924a24ac17f8926824b07ec0e2818b03060e942e585c502490e9600981fb01062aec2c381c50f3e06340c58431091e124c24a860d05ba06ec55d8529054e1c341d280cd0f790876436886705fe21da0fdc79f0386004c3d18795051a10c424a821d005600c42dc81fb05a20a742998224843b2c7c009804b0c26001c0108bd3044a04ec10e85c1053a1c223d1c79f0386020c0fe80130f2e0a7415182010122214c16e804b004210c424981bb052622c4112479f838e06340e58c7505ba004c3cf87a28f372a84619879a8f4710c4247849c8f3f07e421f82f90f3704340ee81ec8f2f017c0fe47958386235a3c8c00d01d11d5e48081e110551cfe49481dd12f51c260ee81eb101d171600982b5041a083c2e2455585ba076452885548dcf100408f81130e7d161e150806303b11556150815a894f123c24981ba893b11c423981ba837329741dc4159837216a20a6c14d02b202921a9c6fd07710c063ab86e714360bfc50a41ed86a607b441087de83db0bfc18087e083d312742c38a0c83bf15546198304830f083c3054125841e061a005c00b0e11004e0f681df0026235c6268124826b05440a58134802707b40ef8125002610f451d8bd91572026c3bd4013824a07b40ef80831476004c5ec40ff894e127c23a40139476007c38482dd01362aec5dd801301fe02cc4458430824b07a463881250f9a0c3c4a1412586120c2c3e94119824a04640ad478781120b7403980fb0df60ffc583803714a21d022e0c8890b811dee21e8a3b003e1c2416e8bbb002603fc0598b37055d1d9e35788868ebb00c461988ac83db07a43ae81ed0f2220aa3aec1e90ef624d239fc0e902b5171647785c48b0f285c18687fa83d3161c3b38bbb03be1cfc21e844f0942127c26881e9146215ac0a88157055e2f8400f81c716f609ac11041e98e7e077c21e844f0b0e1d9c5dd81e905ba07dc3ae868a8efb27b412588b68ebb016c00f802f17c201e404d8b010e3624543a083fe8e7f077c39f80890eba1d9c2c38bbb03be1cfc04481e90efa10c43c38147014a072c44581710f271adc5c0478780b62eec16e809b0c0e277400980b311151df6345802f07791d7604182008e771cec50e473f8b0e07a43b3875d0d1517061cb85a88b0f07740f481df15421ffc4be8a6b12fe0c944c0438381062aea0efc383165e17042c387870e7e077c18489008e7f0e0c59785c10b0e1cfc3c343838b0e1df42c3838303da1e46414830910490e0e2c383831066077c0f6881c8cc7082c3314787925e077c47d477d926a07b4415477b92660c2449745878ece07740f48b2f0b0d1d9e0f481eb10c2217c0f481eb061221723b0c25516e10e0e41188f707051d7600f8be08eb32f7c0eb4243848624da39fc3091269161e4c1897d06121702158cbcd056115f62e780748aeb02bc00743818e7e0e02062c57d018603142ba457d8afa02fc2c34755847e090c4894455847e242a053c0a708a91d1e485884703de26b23a0c0b301d11abe11f824312a9029e05383570d5d1cfe125884a8e7b2b340348837121607944b9473b8496231239cc245048e22a2399c1010e5f03fc00747298aa62cfa194c84313720ca44db47238cda2f4c34b471f86da1c12383ca450559170e0b883fe8a5f14bc2e188808cff1ff43834037806e00cc0ad440f854a056a1a8c351081d0e1e3c882350ef50df633f837b11c60e1c467437b86f60df446a467f8cfe2392119c09b013208cc0ad470d895a20bc17c401380261c321bbc01306ed1c7600988e68e37004c46846c180261cea33ac013162d074e00981d28b9f004c2e74015802600522b7c0130f89154e009880089df004c3e044b580262e1a200c01316610ffe0098b3a816b004c05a43d780262c521b8c0130add02ae00980aa8377004c25a415b8026056a0dac26f036a06ec36042c989720b2219dc161058613bc1eb4233802604442a94039802600e417c417d86e219d2009c0130f2a05f4634833b04661e6c1818760846708cc3cd82ff067710041ff8b9d0f360cec186823288031d745ce879b0e3a0c343ac43ff8e7e092c3d1433b8e3e092c38d42338f3e092c39e401387fe1d9c3c9824504661e1c3a380af0f2a05f41ca801306761cba1ffc3ff0eaa092c39c879502fa0cec3ee872887ff1e540be824704921ccc19d84010e4508ce119822d04621d9a119c2170e820ffc1194533800614ca3a0c7410ea90ffe3ca83ff02f91d3e01080ca8e831d043c9822d0f0d1d0611a82470ef905be0b7845b0c811cde06d8740846708cc3a38733046a1cda119c74f0f0e08cc3b3479597261e5c3ca83310f49) (ReplayFast.packedGroup 6 0x2c3a341538526054a0f3c00b03da08cc0f781e711e908ce005847882a703dc0a941ed801625ba0a9c60d0016266441f81ef120903de07b81530b7e29ac1194153814203dc2df8153030f002c33640f783da03dc0c38ab90396071c0a3850d179a10bc0c187490e52066412a8a708467002c0f8867c83db011c07b8c31030e08cc04c809b008a07c45ad825b089e12940f6425b83e22d6c04c809b096618040ad42338132026c0238045038a060c3a48c3102b6060c3a48bcd1572066438d8261187507c60978bb281ef02840c3800b0e7a03dc5dc8895039903de07b843b157e113c0b8830c81ef08cc0c3829309ea07c402380450772119421782d701ee1c6a119c1c5030e2ae40f8820f0016080a107c047008a15b40458b71085e1c6c16b4203986619b20f8c00b0eda2ccc39241cd86520ccc1928844830f0ad400581cd040601a459781f10bb2140428d8187041e09bc04482b5001602940ae82e0841f080c59785d90396061e597808900b6011c04d81868407028410181c31462112427a8293073621bc13642038142080c0448711014605c416b4203808a071422484f5033221c413441fb81121c5c14941b184b60a4a02cc09b00b104363b386af0482237a070c129073902ae627814680b3026405589dc809b008c02c401387721bf4306400b8016038421580e10016312c009810d009a007c0708b4314c62d6c070804d021a002c597804f03610436070800b009a013c5a181d70b810386086804d01c207ae00f8bdf00e906e62998b2481c30434026800b0eb20382086c1b901060134022810d002607ac04d8099089e129426a81ed899a0ee458182d683d7020c086866900260b5c0dc804d008e04340f58171157e128426a84f5014603de1dd817116ae2f4c1c880f683d71e2408641e1864a21ca0dcc10d02df13443c44153808a0be2086c00b0c96002c0dc82330372054c146816f02ea2c34026801300160eb45c885c1021a1da40f5849c82df06e4146815304de083c0b783ab040505be5e5800b02de05c4051817f01c307b439e830901c105be0058605041e004c02982d702de21f424a848f027611241e581fb07aa07820a9c153001606e412f8233809a08cc009420380161814380804d007a002c00982b504062f3c3794233808a10c4249848f11e615bc0cc81c482a706e412f828d009a004c04c809b008a007c23884730466098c16a82d3092a123c038812902a606ec258887c84c7011416c860702b61b043a0887c8467026404d8045003e0eac11982d505a61254038812902a629ca119c0990136007c16c82330cea0034110887c84bf002c62242338c0e29440ad41b98016192c12f80130862124c2478495046601340228b751556020c0dd800b038a066413181b884bf004c218848f092a124c041829305b606ec2328aab077102e6478852301722522119c00b009a011404180130c0a08cc2188493091e07143ad8281037614a44588198846701340238083002610c4249848f05260b6c0dd88b104be09641198224841b173c03c404d8522002c026842a83d7075c2e681dd80121e42070c0e103ba07ac41a410d85460752026c20d085e004c16b82d501f6002c0e381cb009a0834086825501062f3415988f702fe077a0f6c75703ba07ac41c404d8016004c0e381cb03061d240f6804d053a048c08b801483db071c0e5800b165e083400982d705aa045c0f68761179a0aca148c0a1041a0c540b883bf002604bc052838316b601cc0058b2f0cc616045ab842f179a004c3c482d509a2086c1488673069e1cfa1c1c013062a045c039800b165e01c40b8820d038e072c0c18749006e003c0c187490016004c5e68015009a086c16a43158026083421782d6861b133416b429d967e002c00981c703960b5c0268198841b08340058c4b038e072c0268430841b002c106810d1895082e0b88132821b002c0e38b71021a07ac105420d8016312c21881c703960834026c04d002508360058b7103db002c08681dd165e07b2026c48f092601320b7c605041e0c4a026c1830e92097404181ba8017002c106829d02de2ae421e8003009a007c02785c0841b083414ec16f00160e0c5fe420d82de1e6c2ac40038012000a105c38d0b560c343354191899615ba0b7c16f0e22004c0058bfd011206441698bbb0fd906460058bfd0112020c100801302de123c24982dd037612542c3829d03a20b440c8846304190646105800b17fa022410082dd037608340c8826502b605d44668bfd00260ad418a839d0142013c2368b35019a1bac2068540873b1adc23743158afe058c19883650bca1a0c547420d92ae292c0cb8533062905be105800b0026161c16b82d503a210c42ab829d00160e74218843d0e26002c2cc8a9d09a21554308820d0b2e05bc2ce455785ba02240b88a3102b600dc0cb80df00e613d22aac20d0aee16742ab8590881b083c2f8439d841a167a1c6c86310d60c1c3dc40e181c223ea1c4c38906f904961be838d1469002e092800b0ab2062c1ce840d154600cc55c861301e21efc306439d824a002c2ac818b03960a863df829283f7030c1be400b824a1c440fd40038006002a0fdc01305aa0a740fd8125087a0a842b581c502ae0e6c22742a180260b5415182a1053a0b5c1ce81fb024a062c0c6840d009600842dc855511da))))) (q (q (q (ReplayFast.packedGroup 6 0x83c0b8883084ef06541318047007a064c0c781fb03061d2406a80ab0b42022c21d820f0e36113c25b8830832b098c13b8195014109de56382628327098c06a81930396098c0c980450331098e06a81c503f6010c05585db0cbe09dc32e41fb89a211b406ac0d502bb13342a040d582ba03543df81fa81ab03540ae81c301422f340a380ab165e15540c082b314e21ab4345415d81aa010c05582910cb2057432f80d503061d243888ac704c50a460ba85d90a49057605580430bb609bc1f1861f02e211e432882c5187103d605e838081ab03540ae80f505b6098e2668449014103d606a81c7052e2f3402180ab0cbe057407a861f059e09bc268856f052a0b5c0418263135903d60ae80d5038e010c055865f008602ac0b883bf0ca228c4050850d179a21c40528073165e29ac1368b57042e086c05d864f170a0afc32b80f50a260a6a0aec0d501fb071c14740d581aa05740ba81710aaa10bc01e826f015603f415b829081fb1b4c07e86d4856f0f543eb80fd11d50a8e2f9829187621402130c29106be098206ac42f01a909de0b380fd858a03f206ac2770aaa09bc1518045008e09ac06a84d50a35035617c8871179a02ac2d082e3056e0f5406a42b78da6187436a40d5807a28c40558af515ba02f406a80db04da0bbc0428b5703ae086c05d82d5169a068c15b86a685df0b6c051871b04190b8e2fc85f3058a11ba135c26b157d0a8e2aa8296852b010c055865f0156010c2ed8b3d0a2e14b428c84e7097a0b142458653075e0eac15142918522036434d85270d410a4607784e70a320f5464083d905c509de2aa829284d7011c022843b089e129414842618da61a6c1ec856480f701ec619419d8eea06743a8413f853e087a03dc291157d010e130813f099a155402182db0336143413b84ad087a01ec0ba83eb0b7a149434a83b70c2a09b203dc19b04c2028409f82770156020c21e84cd154a065403d42618aaa010c0cd826b003e09dc256843d158e098213bc669027d09ae2aa819b008604fc26684f5089e0a5c376420580e201cc00741a38e7624ca09fc555027e066c207413f8156155412f819b179a010c5a1813f03462b1c5cf8ab90042007c0ec8bcb055e09540c2804f0a51068e0cd8555052e068a09fc04310e215540cd830d003e13d41358ac7011204fa0c2c7b313321d5444e413f85ae170c16a407b8b4201ea046c0e51605010e0cd813f052a010c0cd8711011904fe0cd855703360a3c0d140438336155414a83ff0336155414a8043015609dc0c28559027e066c1778a30827f08140cd813e8ab30614055855503360a5413b835f133d0bbe4ab8642827f04fc34982ef0c4906162aa804301560f640c242cb8596305a2abc4d1153a064a2aac4d10a83113c04184b188761c8a021c19b0a820a5402183ff8bb202360c981a28087066c0b884790a8202ac1ea82770b4212c4102808d0d1e1a142f48043186902360b88ab9011228c40468c1107fe0762258c27709621c140b3869b0daa010c06c8ad28a8313440b8819b08f2146e22780830e4511e655f856d11ba0efa13bc28704ee17aa0c2c0ab0be61b4c34d88ef03060614518868e88df11bc23c87ce8a0311bc54744b18be611bc2b84479869e17b2237c3df0bf10f662c486d487ab130c25e86da876317e416585d4861f0b141618636854719642ed8b4b0ca90a261ec82d684d311941d8425f85120a1c2fb420387f631245a641ed82ce20ea0a6ca2b145221a2055c14d0156002c16082a2829b07b4134825f029a007c00582030cda00c4148426983da02ac00586a9135a0c244d341ed829a026c0558b2f04d228c20a6c2c10156002c4d381ed00160ccc42040f78f320f5441240ab81ee0c3c268814d015603da236c87108e903de07b80a0864f0cd4193833110c903de18784d1089e10ec07b8a9d00162d0c0eb831f039a1cf20a6c14d0893051c286844f0e5210ec35541b5836a190a207c1b5052e190a187c30f081b002c34b43d58f321aea1e5c6ef140a0ccc42c439b9336267419589a0871b213448981e512ed0c3e055838d09ea10f407b8ac7095a2d0c0eb830e871b113c26684f5179621c407b8b43071a09ac563855705ad0e3607b876512ae28c40eb40ab813603dc055801f00d22d0c1de807906e204a439a43839212270411a8990864b0b640ad430f84d61d92185c691064a0c3c18589f8864b1fcc18487f6862b18241dc430d973e09865a180df04d5054e16d815283df0a0c2f3415381ce103c52e40f78582054c0e381ef01ee002c483830d001630cc21d83bf00ae05c403c802304c10c364d887e7060e26a2151c9ad0fce098e18589a683df02840a9c0f70016054c0f785bf14d6098a0f7c0f703ce07bc0e18a3111ee07b400581cc853b241c130c9b3049622720f7c15303c723cc37f4153808e011407b800b02a602640f781c314622cbc354829305b61c6c557826104660c244b881e312110a4604c809b0ada213c5b68b03155d07be0a980990136011c02280f7001607140c1874904d20a4438d8aaf03dd0a4655c819884d31dec5974263858209864d689a7064a26aa12fc00b0eda078c3a5425b801624140f1896c8467002c48581e312e5054e07b81e702a6070c51888f7109e080e0058bd30cd9054e07b81e702a6002c0e2818b11ee07be427820283db) (ReplayFast.packedGroup 6 0xe0a1edc11f02260dc21ecc021100d0bf618482fc87af001c2ae434d86c20d341b185c8853f096414f81ba87ab117406c8c6e8797073419883ef06410e861d083b88793071c14b43c3899e2aaa17bcaa107850246385809101260bda1e3c3ad05250f0e6198c6086f30ea41bc43c1939e091c48540dd8342095406e80f4877b130423443b180a6053a1d2c181029d034608a80d08713095410f43878316071a198c3311562272a198c6e110860cc442342a9838e0a3400a406180c20c7a06fc005019e037c057826c82ab095c12c82a902aa056a1bec13b14060e5a019c03306950db60a087a902410d7625184a886b712843d641a3870e1d4a090c1a30bf90456090811502b50016002876a8553056c15482ae866b113415f42318faa08c43e441a3866a17fa0cac195044105060d1814112aa09244434359823a15f21a9c5af00d618c217ac35f06c616ba009c01303920c2c26a844f08760c1417a8325075a19ca1a7c99b107e0cdc4d0416f86c6211a009c34f02de004a1a7c01309a20d3c2318474869f07240c786c886870b045ea432b8baa09e431341ad8e0a1962009c013039206b41a1804306a60caa1a1c00b0d910cfe2bc85b30b5e0f6c2d1432b865619641b6858c865f0184190432b80821932194c06102b50a0e14082830c35063e13f818e864b30cc1924235846a276a159c7b3052a0acc4d943258dfa0bd2171c04300ed0afe0b3867a857b091c4f54235941208d449442b78efa248a159c241120d0abe0598222855b09fc1ae42958f6626620c9c193079627ca104c31f07920d0c0ad41e5855a0abc0e8872e829b0e545554141848e185a028c141029a0144197419d86b210d20a7c3c70a5d014619b86e28093053c0f2400380920ef40188051003e000c259867f05b60b7402182b3052a067415f82090f190ace02483bd0062014400f8003096619fc16d80430eee0a540ce87750ce20d5415b429596c6000a135c35f0dd1000e02880430092026c1de8371003e2d0c001813d00f21ed433e41e18086235c2b341db91e62aea0d7c1af10f506961a786b0816702cc0d24125824a0df41c581da834f20343e882e3065621520cac0b701660c9410f40f7870209aa024c0f7032a07bc1378295034e013c024833f105906ce2658474809301241e0831e832b069c02781950a4606540d3804f0a52014427a8bcb051e0b6c242832906b5069e02880f7112a028c0b88195108e1b844e5890b15260c3a0cac0f700a20ec40d98195009e014427a82b3052a078459a87fd034e1dfc1b2860a83c306cc14a82bc8367065402882b301ee0a5401e819307a2223444a8bb9014605c442d8447036617943408623099203b20cac051056603dc0ca889517720d7c0f0433f91e61ff2159c0f7052a014441683b10566013c59a835f034d0ace02880f7051e0b6c14b8471105a13d45e58bc502e22d0c35982b306420ec4336829707120a3c16d826f067e12741e1847d074a18821e0c04f166a06aa1c4c3890db90efe0418abb0acd0ec644a8bb8874b0a54322842906190ace16d82b287130f042ad432f90ce0cbc51343818eaa21ec12088a8835f092448940f780a22dd45e584f5065203dc0e6804f017206bc11f85d0835f073407b804f017206bc02885fb052a0afa1aec2810bb5000e04180030acd03de14a81cd009e01445ba8bcb09ea0ca407b83a486b7092c2e840f781ee1922194c6b30652014207bc28f0bf603da17ec2fd11b103de07b82be866b08c4123891c81db03b40b4848681ef206c07b825511650cb622a88a086532a1c2a9874e861b0c3448842b397420acc1364327861e242a0f7c27f050207ba159c02105661042187c8a10496273a186c8a70496275a07ac0f50b1d02b605688f685df211c4e3832f13950b8e4068850857f0d841a686768413082433842bd8b8e0a1c36f40ad966a02b2031c0fb00c50826104866104f2177215bc5e104f219ba159c17107ad05f62c9835b0b260d740be42379326273c11b88a0852b010c02841e5829204c200cc1e500310a461608534833f0b04187419d833e067200ec00b003909de0b38ba884e3010c56a426b9136241412589a484c721ec44981e5102108461088704839b0734130c329138e0cb44234245848a091c460425f84be1b32107c9c11212092c44f41fb86da101a086c10d16b90786140827f0bc50506193814083b70dfc1c48a3283270f2c0c9833510a1069605b815a833f1d240cf81a50e9506760ce8748829b05040a64101801a04045d541ad8fb206b20cac99b066620fa0c9c3cb13ed063e13882810bbd054e25e8ae314f1053643a8a41065a28aa031c06303b5049651a812512820df20a0c14d1452078206ac28317cd010e21780428157187c0a0865280f71334236404380f628c402180ab031e0354205818b0d9903560c7807b146202242ec8ab901aa010c05581930316176c32f865d0cb222f41af841b11f205c42a482bd08f214dc327865117e6054c32a419380f628c406a8193186614a20c9c18f00f6176406a83b907762f345188ab90156213c2b687bd149620240e585d7054600f4130418f8f7e01ee0ca80d50396065403d817509aa09ac28d407b80f60a040fd80ab050617da03dc19504c6011c01e8193031e07ec0c1874901aa02ac13b899f0f1212dc2948c3300f6)) (q (ReplayFast.packedGroup 6 0x16dc592427d81120e9213ac0fb14060aaa128c091166908be026829684470d940d64213809a072a07fc0b3044603fc3998ae884231ccc542420784b208820c4c5cf04ae280a019cb89166a00ca06bc0d7031107d623181b2832b279c0ca89e8835f070c00141958612278a0bcc29d0e7206ba0b6caa7077505a602087e482ab2eec2c38132828f0714001408d811a27620a1c19b000606d209dcb05000503fe0aa819481df04ec240821e81a710fc1a487bd03fd02060c18b1e80ff175403f863101a618dc25d80810c660dac202408181de18d404086fe81df01fc31880d305160fec0cf8c1681a701fc31880ef0c3e0fec069804302861612069c0ef0c3e01fc31883fb02d218cc26288af0aa2147c06940ef81fe03bc31a828100fe18c4264816915ca1c1460b8549028e18bc0b682510c4d05b60408465052213bc0b6843906e5051e5728549182e13240b480db08b6199a077c28101de132c1d5862f01fe051c3138463051a11d20a3c07f0c6213245728c170e6e1524284822f15bd03be03f80ef085e0a040b64143850e084207fc07f083903be316807f0c620fec03f8631008618cc2628c3d0aa2147c2a484e702d2034c30f80ef050211ea077c07f0c62010c040837310a6062c313832b01b22062069c213050e0b9a04bc0db0e1d01fe04b80ef076e034c03f858500860dcc03f8585008618cc26980970c5e02040bc814301fe11d42b78627065613b431587fd110a0c2a0a1c17909a6050c03f858502ce05e40698625008618cc21b84d3012e18bc06d82bf0a3214dc0fa84c7060e051c23a41f580860d820bcc07f0b0a010c31980970c5e03bc06d841e80ff025c31780d30c4a036c0b2807f091205e413781f50c6600fc387836f15ad07d6069848901de18b404b862f03da10bc0cf417981a61224312807f02ca025c31780db007e05e42698143810203fc2b7832a81df03bc0a1858501a6189410380970ae618ba0bcc70f09d20d8c55a414381a6189404b862f01b602040218633075e18d421384bf028618ac3fe82ed05160c420a1cc8b06aa1e040bc40ef875e18d2069c281012e18bc069858501b6020438784e309ce141c28c82750c66024437f8b350c6a2fcc31540d382ce025c31780430c66034c30f828704260afc28c84e701b61b1a069c167012e18bc06d808110a6062c0c186270656117c3e5850b0a7a13ac60d80ef0c5600f45654097812e0eb431a4097812e02040a18633097e109c1b982150426161430f88530306062c069862682871354040844e812f025c1b0804306c6161204bc143012e16120a1c0430c66109c1458334812f059401f84c30516050c04b40818866020c1f3863506ae10543198043087610f42c2862b0c4a1754214803f02ca020426e84db09ce14dc281827d17e607d4313862f03061bf413783a905e218ea20ac3e70c6a109c1ab8083086617540b3828b098d0f9e20a835786ae18ac21d836186c218ca1abc35706aa0f9a20fc26f05e2107a20ac4150c620ebc2ea808305e2014c4504415882a1754214c63107f6020c1408704883b18c41fdc36506ce0f9e31980430b090f8e26084bb0db50f7600180a0874b000c0524399961a22aa0c9c1930b361c721c4c495057905660ac800285d306ec12c821e8553020c18281df104e2dc2019cb71006606620fdc68503f6168a0e9c031164902a660b86d0813b151404e808903a5013605080a9009a0a341ce81710222257400a81c6809b013405040e18d7a109c35f404d81c202a4021839d009a10c40b8812b078614340e38bc50302010c372812081c3038405441a5801631cc368414788b20e62054c0a9014100061748000815302a41648aa702e2010c0e381470a1a2f945e283890552010c0d28429038d0e2655382d107120f7407a40a9874a0a3405486b707c50e9605483a5038d02a60548793038d02a61f382c905a611fc0a3873100b6071c054849c87cf0b240a381c705a60a4c0c0873103162cba164c04308610b1e164849b08390ae61af83610da1097612e8471052508c61fd80e70462056a152c63307ce1af20cec5d3054a067431f42a5854a0b1c15c863c88bb010c372437380160dca22ac00b0086200a15dc00b0575069600581a502810f7600581a502c50efe02183be86e70f7431942bb86e61af2157c28905550a9631582bb0d4508c615282ae845b08c411682470fe10d4624081d8834b0d440d286d0889b1a2448842f380160bca224c0830f56192a223c18b163d10d6041864b05ba06ea214c18101e90f4e1e986ce819f2dec06743e980160fa21acc07700460d62067c023019d098e005826288371ca42db4411899e18a2207c2c10d590da60388786868f301436c401b8476104400d413795fe04da07cc00501f2183a063c0c9018e003a0b6c6310c6605b42c2432981061e5c32542b78a1e0752124c5af042a1b42119c233135909161f58960816f088410f80b71509090e45a88f680cb01941948320847b08f41b283670b6108f62d783690da108ee12283470476090c440423b847a08ec4474245856e0914496824910fd0af615e88db047a090449944078e3a033215ec8db057a24a21a3c23f0472090446442fb85f60d1a1ffc80502810fae448824b11d10e164e888a5070a275218cc31905250e4e1c9869e87c708840a74383866e) (ReplayFast.packedGroup 6 0x2e0c0d5408782e201cc051808507ba02840238bcb034213d40638b67149e084a039c0a5010e01cc17c80a501320c12052c171074a029403880b513ba02cc02c816280e705c403940b582e22a9c11d824700e7022c1d280a504b6045c0978045011601c4039817113ba067405a82fb019a29a212dc045011601c4039817100b22c140ce853905f60fd45344247954e117211dc0a301161172118c83d12161ea4187422f80160e32114c49f099a29c2111c28d044103962da803f0bf102c60588023152a044408e820516ae03940ad4219836610c2109c06500a1083e1af87048417020c105420d85860b0403f420b801a2aea019c38500660dec45141ff810607fc3254033870a0dfc1c589d28033006401940f9803203e207fc01901fd046e00c811a8413006411741f98032083a0f9c01907b5023600c808c809b006402641e580320ba20f0c019053d019600c806481a300640684115803204520efc019041102ce00c80b283a3006425341c98032083200ac019002900de00c80368377006420d41ad80320dda0d5c0190e3906a600c86748347006420040b5803202d2081c0190205068600c8370833b0064539419b803206ea0adc01902b5050e0a1819b033a13543c486c8833b010c0a1842f033a002c2c6865f0cb20d9c1a188f8833b266416081430b1a19641b381ac833710c4553819b001a04644cc825b0cb2088c32d419b97fa1b220cbc157074d02de05b893e82b31f2c285853d09d62b3c1838ac481230244372413f80b2000a079c3d101e504f600c849c81fb00642be40d78336000c0d0404f8fd20ccc3f5402984522312013c32d133d00763ce8bc280330064211813d06121dda00cc01900d2068c39a40198ed21d240c182db003203f4211801d0e420ccc3af401d80320b6c1498749027a1094211801d09f2136418484f714aa00f401481a90956129425782dd08ce0bfc2168443088a10d422a80270732069463c8c3501ad009e3a487710f422e54123802712350066014813d0e9206a40c181c5027e1dbc3938751009e07cc00c402984de056200cc01900521e2a0acc7490306051c09fc74903060b740e4801314de06aa09ec13d0f1e0b6425987490306017c16e87790ee6002c0f9868705322d943c1413d884604fc09e833718d21eba09fc7b10ec6092c3a1413d8ef2002c3a482d905ba2d94396878316d21dcc0f982190d0d04ee34583ab16da0c0208cc00d077d03e6146813f093901660d1805881a7068c1ac40ad851a000a006c043001902ae2238292813f11fc1fe82d1039d0246021801680b72fa40e4404985260e1c14b4033809a0a3a006c431006605d4006827d001a00cc04482dd04262ee402d86f4806710c40488033001a0b740508083177611fc024804d093a0a5a024c431012202845dd800d011200cc04182010016012404f81430cb202ac0ef83050f7a15841f88480815702ac2ed409f839602462188033001600340018089010608040d78049008e027c04880ad11060ae41c48050813f000c0448083040206bc0c58045008e002c16e871d094e06cc1dd840b0a521d745b7834912a20e5c033847f0aea0792048c39f012100ce024803300b6056434b4033801a01242eb803303a2254422e819d05a626b2019c0a1001a0f745e5843101120b7404f843f166a111c58f803301a62dbc1cf8406813f0c7c0e6409d935e210419b89a6801b00342184063952608ea006c00d11ee2cbc028400d809200345498495056e23dc5978063000602740e1823a813b0b6c0a382590e3a020c0e64063965e0282006c1d7001a125411082b6809305c42188049165e018c0eb81d50dee0b445418395000901262188769154e012404e848d07fa027c38e819104d1027e0448aa702e207e411883b2813b012404484310ed22a9c0b880f9091e161c168815b1776039c1dc8191013a000c14688f2809310c4024809f01f20b44147818f15020764004819703c20e6a07cc089086205c45a2835d17760da4100409f813e05c45dd836905a20d74429409f81121da40b8809f168a04ec023804502b6082c373867507460eac253829303f2051a024c08908621da45538171092a0ff408c8213008e011458283b302b62c0c53980f900910466218849501121da41308bbb00e6046409e8bdb111509860018bd08453230c18488c6841f133c38e842083ef22640e4419588622dec27e8076824f08a40ca411b887612d201cc03900860e5408d83af0dfe10ec3c2853a823700e41ca811b0016070c13783d10086020c149844f09aa0c545e98b1f059a0bd40a082b5151d046e01c8275085e010c099866d08e613540e980310c260e840bc820f061a0b5c093830907e601941304039885e00e45d9819f0d1500e61fc83f3085e09d45e6826f00860c1434b8083089e00e415a840f122a2ce43de81c703be07dc3b0403980160c14378868b024e046c032803906920b3417a8c1684eb1294259844e8313020c19841338962113a03ac151029604ca02ec077072a01745538ae7086101760118075072a2f84094805d15f20d7402b801706d90176011807500ba068c1ac815717c204a4218880b002e062413a836c8313068c1ac8157004601d402e84311016005c378811d02520e4c23188ed031204820d1c7dd0c321294255849716ca0b6420781a2850f))) (q (q (ReplayFast.packedGroup 6 0x11c0568057092a0df4144405780020844148813a8067009c043804308620004001804700f2026c0e48033015a0eac0ee4033808610c40008003008e026c0e48601004f010c2188001001a000c0228047038a022c0198199004e0164047807900ae2f4c294408f808610c41dc8465032501660138003038a022c0218431001a0a0c06a835f0016000439e8233073a07c415381d0804f010c00181c5001a10c404580010106016414180d506be1cf41ce802680b3020c4cf804300060034218808300020ae407b80f109fe0162019c0030086062c55d80330c1a14a2045c043001a000c022808a810f010c0068003008a021c0e283bb0117022c0ed8198811707d42184087877600340d78bf9008610c400080ad010b021410f82d30761021602184310002014c0068003008a011c05b847f0202125403c873313ba0abc05d80ef024a0c8415d81cc80f70c4c029802880e70904093406587be0f4a030c00b09c9017e45c88bf061222ea02dc11900b62ff4215800b0bb20bd202dcbfd0856020c00585d90dfe1c4412f8003052e281c3fa81bf0d6a169c15a8142809f000402d804f04de035416a800b0565013e07d805f00b6013c137800110e22f340e08ae101aa002c03082b10436010c2c180d500da002c13781cb00ca010c2c187db02dd01960e68c5b0cf9018659788f70399017e306805b84de078a027c26f03de063c23188ec808310841d9403782e22bdc1028139019204da016c02b005a0342019c43f05ee2f4c02d402582d61d3200ac3f3079e0d040bb83c502b500460108b2503e6032a002c181079100060128073000210bc3254001800200440968005056500460008025000a01cc008864b092a0612008c00500f600041fe816c800310bc000800500e6009432580f68003009421780050002004401981130252047c0e2801503ea017c01b8aa708ca09940ad808f018e0ed2019c35d00220014000807300660d2c1a282270046314a019c1c5039600ec592401180e60094217864b154e00cc57c8b2f11ee0042019caa7085e01cc012864b002e08c2012c025000a000401984ad09460d74027804116360fb40c581550f52099a020c033000a020c21f8073154e23cc3068017133d00ce020842f0065013e23f8bb0808300940028001163a062c1ad82d10f2d00ce002800100e62a9c01982b505a201043068951002e267c005833f042a02a2020c03305a200140008073043e07443cb8461031a2e240e58b25044900ce012835b000a01cc55381b30c1a0a54005823d057900960128349092a00140398aa7002e0af2012c3f5177e2a8418d400580660104168800500e62a9c012848f092612b4027402580660104012805f891e01cc249843500ab12541984041800a01cc55383ff004a001409c84910f1205e2012c033004a0014000807300aa0104249813502f21124149405580e600cc0028aa7092a0ffa020c073006600140208135092e2a3423f8a69177607fc33e404180e600cc0028aa705a2123c020804f83ca20140b1404180e600cc0418005154e06544028236806701cc2668005154e113c041843b002e0c9a012caa700e600040128033051a00140a0816305a2087a019c0830016132c227823c804b00140398aa70aaa20141934011802e0bba002c00100e62a9c002801105a2047c0898493091e068c0ad80250362056c012828d1646071c01b801501d21efc2308805086a20f2008c0010022071c019801100e62a9c5928b79085e04ec04f880506520f02019c073000200440e381d3154e0f5c1498393147900960168b24802300440398aa703021bec217880506d900460008073154e0a342178a03100a0482002c07302ae034c00284cd089e020c21d8054800b055c03980d302960014030806501260fd43258330800b2a9c039880502ae034c028812d091a12440e68435024202bc103400180e60004002815701a600440198003004a01cc020804f0f6d015603081cc806701cc5fe80830dfe0a5a008c025055a01cc042802500e6017a002c00100e600cc0398085000a00940008073051e0a5c2318055002207440434055851e000c08a825700a9021e14b8003039e11fc3d4805580821f8a008c01106b9001601282ad00e6001402a802500bf000c0b4405597fa2a8c215400580e60014168808505650016012800103b22a04156800507fa069a019c023023a01740d4402580061032008c0010226047c0ad828f04ae04b409487ef0706112a000c0330142022c005808705a201cc55380a5000200440ea842f004a10fc0be8326804b0764004848f03a2064402f851103de0d3a008c495010d000605280330142022c005844d0006021c0458263045e093c00582d1002203d4051824b07d6153c40f88f50f8e05ec212890d00aa00940008b28814b0284045800b0146035a019c08b001602845538073010e0b440978033014703d412a80f68067035c00580f50702153c01983970b2a1c7c33c40a18116002c14780f6811701cc04280f5010e0b442a7855b154e01cc04382b505a2085c2a78a4f014205ac051851509ae1c0c04540a385c229b413f8658814316bc2d285ad037a29b2045c2d10d4a0ad410b854f0536293c35c408780e605e4042c42f17f901ce0398bcb0dee05c403980a3010a022c553808707ea0ff418e81cd0106) (ReplayFast.packedGroup 6 0xe441ba832300a100b618280b904de00f40058083005a010c2278713096e13341498145090a0184015824b00ca03b2016c64b003b003418240158776158400a839680230f5c008401b8082006c36285f5003a041c016820d03d900b635e802d075e00ce01986d6805b0174368401d97de17d401986d700361b1406d8041006e1b6425e802d0da20ebc35e80c3003900de03f8041154e083c368402d87be00b2019c01b0d8a17d40208572803717d400d80330da200fc01b40338752006c55386d90d7a0b14019801b154e1b6425e804102ce0b9428b852d0a32158c1d686d705160b1a019c01b154e0f9436c401b80661b5c1d5801b08a20b5c03d403380361b6403f804115d614742a6815f01820204368401b80361b4403f82810a61006e1d480330d3a09cc1e3801a80672f8c03d80e708ca014c35e84cf00fe02fc02082d3050211fc19d819b0d960fbc08283cd0902017c2d8807700660a9440b405f82ea040c0ef40418106017436880630bea0104362846500be083403e84cf033611fc16983a900f501062fa816700e21b5c22d84170c820102038c05d0da2016c03185f5051a0a0401286d9075e2a9c00d406380ba1b4403e8aa700c601c42fa820d027601ea038c29300e1018e02e86d100fa2a9c169847f00e2018c149408187521af203ec6d9004a17d2038c5f500be1a7413c801b00ba1b4403f854300ba1b440b083af0dae13c436c87a7098609e42d8864b102a11ac0ac80810d61017e2fa8001004a1b6202ec5f5050200b402e83e100fd017600083df0db1010601b807e805b2a3c0168bf0806f000436c402d951e00041064023846a017c11540198032008c095811d005a11cc020402d805a2edc1da402d8aaa0eda00cc05d025204ac088803700e204fc0dd80e30031008e01183ab00ba01c409f8208804704a40958111023a008c58580cf005a02c4038813f02b601340448203003101e60a080f902c501ce4028046801f003c0c68b2080df014c062820d005101a622980250bed01860348060805b0524016406984161152022c0dd036900b60ab808c8057002c16640098012000c592802f038900260d78b25001200ac01682870a6607cc000826f086215ac0228715063e015c424404583ae079c05e803d008a0184166835f0a8d012601985b300de162a010c091008d001e02d802103960134010805b0396002c00380c900fe01a4024864b085e016c0e5804905e60184005802501ca130c0db40698042016c0e581c7000e03241d783ab171201a4217806d80d6192a034c19f05ae07a2003c0830016008400380bd00d209bc0398053000201e409e847700da15e42f785f902d6115c162815280db016c111828d038e060c137800b02ce01b435080d901d60394271822d0812094c13b4079809201841f482f30002002c27d810a80e701a402d8021009901a601081cb00b5017e0398234807f0a0416285ba804b01a422982850abe017c034828508a612e4036800b00fa16bc0b2803f07aa18e434d86c308ca039c166805b0016300c22380a70049017e0218069001601f403c86d100be15ea03cc07900d101f6036800b00d2015c042807d07520c5c27d80e0810b01a422d84f280fb1b1403cc427062d01a6036806900161b5c2e5820b185101b603c84d300da05cc38c80830dfe01f403c83af0b52115c06182eb071e2cf203ec04315e501e624180790592020c0058281058a305c37f823c80f3016c0058281167a146427380790b5e0b3404b8afb0d86106434d40798086082c0d2406d801601fc087807900da002c03f853f0b5d01e6005807f00da010c105853f034901b6005807f017e0b3c24182d7188600a2034c00b008616cc24180570da60f8c2908b5280af020c3894025804a002c369826f182e01b416286da804b01ac137820b00b6020c005829303161c5c0fe815700da015c36a85af0be6114c1628b3d0a32141401282171732093403480bf00fd00961368459004901a600580570be6016c149806d0daa2cf428b852d0a3a138428c8563058a082c2d7806b0e2e01f40c5841304de01a4079822680af082c209826f00f2015c2b4851f16c1015e005826f00f20b2c03f808300b60a4c0c581fd00da082c209806b0e2e055c0428b9900ae04d41e882c50f9d021613684590c8d015e02d87170316002c24c8057077a116406f8021038d01e602d829300da01ac38b807d0316082c209800b0bf216d42208c3f056a067c2a584df00f201a6034827b012901e60a58151026212641dd406d8e2201ae105800b047a082c005806b05860b1403f800100b101ae105866500160922031c0830279017e02182b880b3002c1a3405797ba3022025c0a30489011e4e680470d321faa023c327001a0084025802d008b0a1c198402d872a00b2019c06b00da01fa013c001092a018a00dc33d00a6017a006c003008e010c2188001004e003456d801a801b010c2188001004e133c0198adb001900ce0a68052801b010c218802700660a4c0a78003008a003402384cf02ea03fc12c809904e207e2019c00d035e2fe401380430862000405683af0109009e0218431001a000c02280470066009c10881e705720db2013c057004e00cc1498bcb001a010c218800105a6125424982890312078202bc0331796009c0438043086200040068003008a)) (q (ReplayFast.packedGroup 5 0x340394029801a0d32012c00d0091008600683d6803f0034402401d801a0d4a00cc00d0371005e006852a802b00345ef400f80ee0036007800d0d2d004e009800510ad004e414824110f1004621880038012010c0028003186622640094003800e010c0f58005085e001c0218031164a000c2b086f10e2a10ec5e686ff02362f7c00a83970642100c02786488007001c0018043000a07da003c00700b61a5a007c00d00b6001e0e58005803e001c007801d003200140bc4007800e007400080110086002c03080250215003e01082f90011001e0148011087a003c1008035000d003e0148011002e070c0c5843d0e8a2a74154800e8053005c22382a100210086008843b0dfe005c0558011008600845ef801f164a10ec37f8017179a1c5400e83bb07722024190880b007201d2010c0110052005c21d844f179a1c5400f801d0002071c0cc8255004100a647b817f1015008602182290e0e079c17a836c803f007c00b81c70076002200fc03100110076008815d0022007400f82d7033e1cac0cf82d7008609bc005800900fe1a2c0e982a3017e00a200fc2e30021007600887130106007a008c011004201b4039401188620084008802b075e0072015c43100220084553806f00a60d8c0a0401188622a9c01080770022020c02a401188620744008801704ba071a008c43103a2008400b81c308e20f5c00882070631008600b800d009900460088aa707ee1a340a581ff00ee0cc2008c017003a2a9c1fb82d30486071c56183d700220de200ec41108fe0fdc1ae8aa7002e01dc00e82930042062c3cb40218c96027200fc4d502650076148847f033d005e02d80030d2d001602381f101ea03dc0028431032a003402683c3051e01141354005808615545bd80770246088412b80fd003e0012007c4d5004100260038b35003a0c1401e803f05be10ec1a58009065e061c33687150dfe00ac1798145067207ea004c007166a018433640078cda00dc04186ff000e14a402780370106113c2668305003a0024007800b00ae005c016807f02120b5c1804037806e00fe00e864b0cd900de0208305017200dc0e1803f0a5100b6016821c806f010400e83050cda0714005800707ae020c01b806b07b201e2020c05b0cd900fe00e8305047208fc1808011001d00de3e1801a800f001c336400f8ba20bf4007402d803a07ac182400f8ba2232c18188d2800f00b41058083005a0c140d7820102962f7c00183d7001e001c01b8b350016010403587c30ba200fc02c8069090900fe00580010d1a0cf201bc02d166a0c1400181af0086020c43885d90ad60f5c5ef800f07760ee40ab8197003e) (q (ReplayFast.packedGroup 2 0x600880010016003400781cd06620f2c24a806703cd000e001801a8027001401340098012000c0144009802600140868a03064a0022009c005004500360088003000a0004015800d003e003c0058013006601fc00e802507c2109c0138a428057001401581c5000608642308b89001100ae001805b001b) (ReplayFast.packedGroup 1 0x68011000e008400a8aa70032133c0028013001200040a38003030600bc005801700960662005caa104a20d2459a843f10260d441d4839f0359))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18272 : (runProg 6 (evenMask 217) (s18272,get4 s18272 0) p18272).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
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
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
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
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h26 h32 h36 h38 h76 h86 h88 h90 h96 h100 h102 h104 h108 h114 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u118 (R u114 (R u113 Z2568 113) 114) 118)
  have u122 := (R u118 (R u114 (R u113 Z2572 113) 114) 118)
  have u98 := (R u118 (R u114 (R u113 Z2573 113) 114) 118)
  have u82 := (R u118 (R u114 (R u113 Z2574 113) 114) 118)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s18272 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6839 u98 98),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1180 u88 88),(R Z7660 u104 104),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R Z2396 u102 102),(R Z4961 u76 76)⟩,⟨⟨(R u15 Z309 15),(R Z7042 u82 82),(R u15 Z309 15),(R u15 Z309 15)⟩,(R u32 (R u26 Z1406 26) 32),(R u127 Z3166 127),Z5307⟩,⟨⟨(R u79 Z658 79),(R (R Z7199 u82 82) u116 116),(R u79 Z658 79),(R u79 Z658 79)⟩,(R u36 Z1822 36),Z3531,Z5640⟩,⟨⟨(R Z887 u50 50),(R Z7437 u104 104),(R Z887 u50 50),(R Z887 u50 50)⟩,Z2144,(R Z4748 u76 76),Z6414⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6905 u82 82),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1285 u81 81) u90 90) u121 121),(R (R Z7734 u98 98) u104 104),(R (R (R Z1285 u81 81) u90 90) u121 121),(R (R (R Z1285 u81 81) u90 90) u121 121)⟩,(R Z2504 u104 104),Z5066⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z7088 u88 88) u104 104),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,Z1481,(R u127 Z3249 127),(R Z5351 u86 86)⟩,⟨⟨Z710,(R (R Z7226 u82 82) u122 122),Z710,Z710⟩,(R (R (R Z1922 u97 97) u102 102) u117 117),Z3620,(R Z6034 u82 82)⟩,⟨⟨Z973,(R Z7508 u88 88),Z973,Z973⟩,(R u108 Z2224 108),(R Z4784 u86 86),(R Z6598 u122 122)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z6948 u88 88),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u26 Z1303 26),(R Z7799 u104 104),(R u26 Z1303 26),(R u26 Z1303 26)⟩,(R (R Z2855 u115 115) u117 117),Z5135⟩,⟨⟨Z472,(R Z7117 u122 122),Z472,Z472⟩,(R u32 (R u26 Z1511 26) 32),(R u63 Z3270 63),(R Z5402 u86 86)⟩,⟨⟨(R u15 Z731 15),(R (R Z7253 u82 82) u98 98),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2016,Z3733,Z6140⟩,⟨⟨Z990,(R (R (R Z7530 u88 88) u98 98) u122 122),Z990,Z990⟩,Z2326,Z4811,Z6735⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6989 u116 116),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1381,(R u127 Z3050 127),Z5209⟩,⟨⟨(R u79 Z551 79),Z7159,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u32 (R Z1627 u31 31) 32),Z3397,Z5481⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R Z7319 u88 88) u122 122),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,(R u38 (R u36 Z2042 36) 38),Z3858,(R (R Z6208 u82 82) u104 104)⟩,⟨⟨Z1079,(R Z7587 u122 122),Z1079,Z1079⟩,(R u38 Z2363 38),(R Z4929 u76 76),(R Z6790 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6853 u116 116),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u32 Z1191 32),(R (R Z7672 u104 104) u122 122),(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R u63 (R u15 Z2420 15) 63),(R Z4965 u76 76)⟩,⟨⟨(R u79 Z334 79),(R Z7047 u82 82),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u32 Z1412 32),Z3200,(R Z5319 u86 86)⟩,⟨⟨Z688,(R (R (R Z7205 u82 82) u88 88) u98 98),Z688,Z688⟩,(R u36 Z1830 36),Z3575,Z5835⟩,⟨⟨Z941,(R (R Z7450 u98 98) u116 116),Z941,Z941⟩,Z2154,Z4765,(R Z6454 u98 98)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6910 u82 82) u104 104),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 Z1290 26),(R Z7744 u98 98),(R u26 Z1290 26),(R u26 Z1290 26)⟩,(R u36 Z2666 36),(R Z5076 u86 86)⟩,⟨⟨(R u1 Z415 1),(R (R Z7094 u88 88) u122 122),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1492,(R u127 Z3254 127),(R Z5359 u86 86)⟩,⟨⟨Z714,(R (R Z7231 u82 82) u104 104),Z714,Z714⟩,(R u38 Z1928 38),Z3660,Z6060⟩,⟨⟨Z977,(R Z7513 u88 88),Z977,Z977⟩,(R u108 Z2269 108),(R Z4792 u86 86),(R Z6620 u116 116)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z6955 u88 88),(R Z188 u76 76),(R Z188 u76 76)⟩,(R u26 Z1307 26),(R Z2880 u54 54),Z5187⟩,⟨⟨Z503,(R Z7127 u122 122),Z503,Z503⟩,(R u32 Z1515 32),(R u63 (R u32 Z3274 32) 63),(R Z5407 u86 86)⟩,⟨⟨(R u79 Z743 79),(R (R Z7262 u82 82) u116 116),(R u79 Z743 79),(R u79 Z743 79)⟩,(R Z2027 u104 104),Z3760,(R Z6170 u82 82)⟩,⟨⟨(R (R Z1021 u88 88) u116 116),(R Z7542 u88 88),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,Z2339,Z4880,(R Z6751 u82 82)⟩⟩,⟨⟨⟨Z247,(R Z6997 u98 98),Z247,Z247⟩,Z1390,(R Z3094 u44 44),Z5219⟩,⟨⟨(R Z562 u76 76),(R (R Z7174 u82 82) u88 88),(R Z562 u76 76),(R Z562 u76 76)⟩,(R u49 (R u1 Z1679 1) 49),Z3436,Z5488⟩,⟨⟨(R u15 Z765 15),(R Z7374 u116 116),(R u15 Z765 15),(R u15 Z765 15)⟩,(R u38 Z2046 38),Z3864,Z6242⟩,⟨⟨Z1087,(R (R Z7631 u116 116) u122 122),Z1087,Z1087⟩,Z2367,(R (R Z4937 u76 76) u86 86),(R (R Z6796 u88 88) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6887 u88 88),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1199 32),(R (R Z7694 u98 98) u116 116),(R u32 Z1199 32),(R u32 Z1199 32)⟩,(R u127 (R u79 Z2446 79) 127),(R Z5032 u76 76)⟩,⟨⟨(R u79 Z343 79),(R Z7054 u88 88),(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1442 u90 90) u96 96),(R u118 Z3217 118),(R Z5324 u86 86)⟩,⟨⟨Z702,(R (R (R Z7212 u82 82) u88 88) u116 116),Z702,Z702⟩,(R (R u36 Z1840 36) u44 44),Z3591,Z5851⟩,⟨⟨Z960,(R (R Z7491 u88 88) u98 98),Z960,Z960⟩,(R u108 Z2163 108),Z4771,(R Z6530 u122 122)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6934,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1295 26),(R Z7755 u98 98),(R u26 Z1295 26),(R u26 Z1295 26)⟩,(R u118 (R (R (R Z2803 u86 86) u102 102) u117 117) 118),(R Z5084 u86 86)⟩,⟨⟨(R u65 Z441 65),(R Z7100 u104 104),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1497,(R u127 Z3260 127),(R Z5394 u86 86)⟩,⟨⟨Z718,(R Z7240 u82 82),Z718,Z718⟩,(R u38 Z1935 38),Z3684,(R Z6102 u82 82)⟩,⟨⟨Z982,(R (R Z7519 u88 88) u116 116),Z982,Z982⟩,(R u108 (R Z2289 u100 100) 108),(R Z4796 u86 86),(R (R Z6706 u116 116) u122 122)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z6972 u98 98),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R Z1364 u31 31),Z2977,(R Z5200 u86 86)⟩,⟨⟨(R Z510 u90 90),(R Z7133 u98 98),(R Z510 u90 90),(R Z510 u90 90)⟩,Z1536,(R u127 Z3295 127),(R Z5412 u86 86)⟩,⟨⟨(R u79 Z748 79),(R (R Z7274 u82 82) u104 104),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u38 Z2033 38),Z3764,(R Z6186 u82 82)⟩,⟨⟨Z1063,(R Z7553 u88 88),Z1063,Z1063⟩,Z2348,Z4901,(R (R Z6757 u82 82) u104 104)⟩⟩,⟨⟨⟨Z275,(R Z7009 u104 104),Z275,Z275⟩,(R u32 (R u26 Z1395 26) 32),(R u108 Z3107 108),Z5244⟩,⟨⟨(R Z591 u44 44),(R (R Z7181 u82 82) u104 104),(R Z591 u44 44),(R Z591 u44 44)⟩,(R u36 Z1771 36),Z3456,Z5500⟩,⟨⟨(R u79 Z786 79),(R (R Z7401 u88 88) u98 98),(R u79 Z786 79),(R u79 Z786 79)⟩,Z2050,Z3875,Z6314⟩,⟨⟨(R Z1100 u54 54),(R Z7644 u98 98),(R Z1100 u54 54),(R Z1100 u54 54)⟩,Z2380,(R (R Z4946 u76 76) u86 86),(R Z6817 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6900 u122 122),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z1236 26),(R Z7704 u122 122),(R u26 Z1236 26),(R u26 Z1236 26)⟩,(R Z2476 u44 44),(R Z5051 u76 76)⟩,⟨⟨Z380,(R Z7082 u88 88),Z380,Z380⟩,Z1452,(R u63 Z3233 63),(R Z5346 u86 86)⟩,⟨⟨Z706,(R (R Z7217 u82 82) u98 98),Z706,Z706⟩,(R u38 Z1873 38),Z3616,Z5870⟩,⟨⟨(R (R Z969 u81 81) u115 115),(R Z7501 u88 88),(R (R Z969 u81 81) u115 115),(R (R Z969 u81 81) u115 115)⟩,(R Z2214 u44 44),Z4780,(R Z6556 u98 98)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6943 u116 116),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 Z1299 26),(R Z7769 u104 104),(R u26 Z1299 26),(R u26 Z1299 26)⟩,(R u63 Z2826 63),Z5099⟩,⟨⟨(R u65 Z450 65),(R Z7108 u98 98),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1502 32),(R u63 Z3265 63),(R Z5398 u86 86)⟩,⟨⟨Z722,(R (R Z7248 u82 82) u98 98),Z722,Z722⟩,(R (R u38 Z1950 38) u54 54),Z3719,Z6128⟩,⟨⟨Z986,(R (R (R Z7524 u88 88) u98 98) u104 104),Z986,Z986⟩,(R u108 (R (R Z2293 u76 76) u100 100) 108),Z4806,(R Z6721 u98 98)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6978,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1371,Z3018,(R Z5204 u86 86)⟩,⟨⟨(R u15 Z518 15),(R Z7142 u116 116),(R u15 Z518 15),(R u15 Z518 15)⟩,(R u127 (R u79 Z1595 79) 127),Z3320,(R Z5416 u86 86)⟩,⟨⟨(R u79 Z754 79),(R (R (R Z7291 u82 82) u116 116) u122 122),(R u79 Z754 79),(R u79 Z754 79)⟩,Z2038,Z3829,(R (R Z6196 u82 82) u98 98)⟩,⟨⟨(R (R (R Z1074 u81 81) u86 86) u117 117),Z7567,(R (R (R Z1074 u81 81) u86 86) u117 117),(R (R (R Z1074 u81 81) u86 86) u117 117)⟩,(R u38 Z2356 38),(R Z4918 u76 76),Z6767⟩⟩,⟨⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z7021 u104 104) u122 122),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,(R u32 Z1400 32),(R u63 Z3128 63),Z5294⟩,⟨⟨(R u79 Z646 79),(R Z7191 u82 82),(R u79 Z646 79),(R u79 Z646 79)⟩,(R (R (R Z1814 u97 97) u100 100) u115 115),Z3489,Z5506⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z7424 u98 98),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R (R Z2135 u97 97) u121 121),(R (R Z4735 u76 76) u86 86),(R (R Z6390 u88 88) u116 116)⟩,⟨⟨Z1168,(R (R Z7649 u98 98) u116 116),Z1168,Z1168⟩,Z2387,(R (R Z4951 u76 76) u86 86),(R Z6829 u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6841 u98 98) u104 104),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u32 Z1184 32),Z7663,(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R Z2398 u102 102),(R Z4962 u76 76)⟩,⟨⟨(R u15 Z320 15),(R (R Z7043 u82 82) u98 98),(R u15 Z320 15),(R u15 Z320 15)⟩,(R u32 (R u26 Z1407 26) 32),Z3177,Z5310⟩,⟨⟨(R u79 Z659 79),(R (R Z7202 u82 82) u88 88),(R u79 Z659 79),(R u79 Z659 79)⟩,(R u36 Z1824 36),Z3536,Z5647⟩,⟨⟨Z917,(R Z7441 u116 116),Z917,Z917⟩,Z2145,(R Z4749 u76 76),(R Z6438 u116 116)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6906 u82 82),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1286 u81 81) u90 90) u121 121),(R (R Z7738 u98 98) u116 116),(R (R (R Z1286 u81 81) u90 90) u121 121),(R (R (R Z1286 u81 81) u90 90) u121 121)⟩,(R u49 Z2514 49),Z5070⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z7089 u88 88),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,Z1482,(R u127 Z3250 127),(R Z5355 u86 86)⟩,⟨⟨Z711,(R Z7227 u82 82),Z711,Z711⟩,(R (R Z1923 u97 97) u117 117),Z3654,(R Z6036 u82 82)⟩,⟨⟨Z974,(R (R Z7509 u88 88) u116 116),Z974,Z974⟩,(R u108 Z2225 108),(R Z4786 u86 86),(R Z6600 u122 122)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z6949 u88 88) u98 98),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u26 Z1304 26),(R (R Z7827 u104 104) u116 116),(R u26 Z1304 26),(R u26 Z1304 26)⟩,Z2859,Z5169⟩,⟨⟨(R u26 Z475 26),(R Z7118 u98 98),(R u26 Z475 26),(R u26 Z475 26)⟩,(R u32 (R u26 Z1512 26) 32),(R u63 (R u32 Z3271 32) 63),(R Z5404 u86 86)⟩,⟨⟨(R u15 Z735 15),(R (R (R Z7254 u82 82) u98 98) u116 116),(R u15 Z735 15),(R u15 Z735 15)⟩,Z2019,Z3739,(R Z6158 u116 116)⟩,⟨⟨Z1004,(R (R Z7532 u88 88) u104 104),Z1004,Z1004⟩,Z2329,Z4812,(R Z6747 u122 122)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6992 u98 98),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1382,(R u127 Z3051 127),Z5214⟩,⟨⟨(R u79 Z555 79),(R Z7162 u122 122),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u32 (R Z1629 u31 31) 32),Z3432,Z5484⟩,⟨⟨(R u15 Z762 15),(R Z7340 u116 116),(R u15 Z762 15),(R u15 Z762 15)⟩,(R u38 (R u36 Z2043 36) 38),Z3860,(R (R Z6222 u82 82) u116 116)⟩,⟨⟨Z1081,(R (R Z7596 u98 98) u122 122),Z1081,Z1081⟩,Z2364,(R Z4933 u76 76),(R Z6793 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6866 u104 104) u116 116),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 Z1193 32),(R Z7677 u122 122),(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R u63 (R u15 Z2421 15) 63),(R Z4988 u76 76)⟩,⟨⟨(R u79 Z335 79),(R Z7049 u82 82),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u32 Z1413 32),(R Z3203 u54 54),(R Z5320 u86 86)⟩,⟨⟨Z694,(R (R (R Z7208 u82 82) u88 88) u104 104),Z694,Z694⟩,(R u36 Z1831 36),Z3578,Z5844⟩,⟨⟨Z948,(R Z7454 u104 104),Z948,Z948⟩,Z2155,Z4766,Z6458⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6914 u82 82) u116 116),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1292 26),(R (R Z7750 u98 98) u104 104),(R u26 Z1292 26),(R u26 Z1292 26)⟩,(R u36 Z2667 36),(R Z5080 u86 86)⟩,⟨⟨(R u65 Z434 65),Z7096,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1494,(R u127 Z3256 127),(R Z5360 u86 86)⟩,⟨⟨Z715,(R (R Z7235 u82 82) u116 116),Z715,Z715⟩,(R u38 Z1929 38),Z3672,Z6088⟩,⟨⟨Z979,(R Z7514 u88 88),Z979,Z979⟩,(R u108 Z2271 108),(R Z4793 u86 86),(R Z6640 u104 104)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z6956 u88 88) u116 116),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u26 Z1308 26),(R Z2883 u54 54),(R Z5193 u86 86)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z7128 u98 98),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,(R u32 Z1516 32),(R u127 Z3291 127),(R Z5409 u86 86)⟩,⟨⟨(R u79 Z744 79),(R (R Z7264 u82 82) u122 122),(R u79 Z744 79),(R u79 Z744 79)⟩,(R Z2028 u104 104),Z3761,(R (R Z6178 u82 82) u88 88)⟩,⟨⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R Z7548 u88 88) u104 104),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,Z2344,Z4886,(R Z6752 u82 82)⟩⟩,⟨⟨⟨(R u38 Z262 38),(R (R Z6998 u98 98) u116 116),(R u38 Z262 38),(R u38 Z262 38)⟩,Z1392,(R Z3095 u44 44),Z5220⟩,⟨⟨(R Z588 u44 44),(R Z7176 u82 82),(R Z588 u44 44),(R Z588 u44 44)⟩,(R u38 (R u36 Z1723 36) 38),Z3437,Z5490⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z7380 u104 104) u116 116),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,(R u36 Z2047 36),Z3866,(R Z6290 u122 122)⟩,⟨⟨Z1088,(R Z7636 u104 104),Z1088,Z1088⟩,(R u38 Z2368 38),(R (R Z4939 u76 76) u86 86),(R (R Z6799 u88 88) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6890,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u32 Z1200 32),(R (R Z7696 u98 98) u122 122),(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u127 (R u79 Z2447 79) 127),(R Z5033 u76 76)⟩,⟨⟨(R u79 Z346 79),(R Z7068 u88 88),(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R (R Z1443 u76 76) u90 90) u96 96),(R u118 Z3218 118),(R Z5325 u86 86)⟩,⟨⟨Z703,(R (R (R Z7214 u82 82) u88 88) u122 122),Z703,Z703⟩,(R (R u36 Z1843 36) u44 44),Z3595,Z5857⟩,⟨⟨(R (R Z965 u81 81) u115 115),(R (R Z7494 u88 88) u104 104),(R (R Z965 u81 81) u115 115),(R (R Z965 u81 81) u115 115)⟩,(R u108 Z2166 108),Z4776,(R Z6532 u122 122)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6935,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1296 26),(R (R Z7758 u98 98) u122 122),(R u26 Z1296 26),(R u26 Z1296 26)⟩,Z2806,(R Z5085 u86 86)⟩,⟨⟨(R u65 Z446 65),(R Z7104 u116 116),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1499,(R u127 Z3261 127),(R Z5395 u86 86)⟩,⟨⟨Z719,(R (R Z7241 u82 82) u104 104),Z719,Z719⟩,(R u38 Z1937 38),Z3688,(R Z6104 u82 82)⟩,⟨⟨Z983,(R (R Z7521 u88 88) u122 122),Z983,Z983⟩,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z4797 u86 86),Z6713⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z6973,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,(R Z1366 u31 31),(R u26 Z2978 26),(R Z5201 u86 86)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z7134 u98 98) u116 116),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,(R (R (R Z1547 u86 86) u90 90) u96 96),(R u127 Z3296 127),(R Z5413 u86 86)⟩,⟨⟨(R u79 Z749 79),(R (R (R Z7275 u82 82) u104 104) u116 116),(R u79 Z749 79),(R u79 Z749 79)⟩,(R u36 Z2035 36),Z3793,(R Z6190 u82 82)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R (R Z7556 u88 88) u122 122),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,(R u38 Z2350 38),Z4902,(R (R Z6761 u82 82) u116 116)⟩⟩,⟨⟨⟨Z284,Z7012,Z284,Z284⟩,(R u26 Z1397 26),(R u108 Z3116 108),Z5245⟩,⟨⟨(R u15 Z622 15),(R (R Z7185 u82 82) u116 116),(R u15 Z622 15),(R u15 Z622 15)⟩,(R u36 Z1772 36),Z3458,Z5503⟩,⟨⟨(R u79 Z788 79),(R (R Z7404 u88 88) u104 104),(R u79 Z788 79),(R u79 Z788 79)⟩,Z2083,Z3881,(R Z6338 u116 116)⟩,⟨⟨Z1130,(R (R Z7645 u98 98) u104 104),Z1130,Z1130⟩,Z2381,(R (R Z4948 u76 76) u86 86),(R Z6819 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z6901 u82 82),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1273,(R (R Z7715 u104 104) u116 116),Z1273,Z1273⟩,(R Z2477 u44 44),(R Z5052 u76 76)⟩,⟨⟨Z390,(R Z7083 u88 88),Z390,Z390⟩,(R Z1470 u31 31),(R u63 Z3237 63),(R Z5348 u86 86)⟩,⟨⟨Z707,(R Z7218 u82 82),Z707,Z707⟩,(R (R (R Z1918 u97 97) u102 102) u117 117),Z3617,Z5960⟩,⟨⟨Z970,(R (R Z7502 u88 88) u98 98),Z970,Z970⟩,(R u108 Z2217 108),Z4781,(R (R Z6560 u98 98) u116 116)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6945 u122 122),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1300 26),(R (R Z7779 u104 104) u116 116),(R u26 Z1300 26),(R u26 Z1300 26)⟩,(R u127 Z2840 127),Z5124⟩,⟨⟨(R u65 Z452 65),(R Z7111 u104 104),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u32 Z1503 32),(R u63 Z3267 63),(R Z5399 u86 86)⟩,⟨⟨Z723,(R (R Z7249 u82 82) u98 98),Z723,Z723⟩,Z2001,Z3721,(R Z6130 u98 98)⟩,⟨⟨Z987,(R (R Z7525 u88 88) u98 98),Z987,Z987⟩,(R u108 (R (R Z2294 u76 76) u100 100) 108),Z4807,Z6722⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6979 u116 116),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1375,(R u63 Z3024 63),(R Z5205 u86 86)⟩,⟨⟨(R u15 Z519 15),(R Z7144 u122 122),(R u15 Z519 15),(R u15 Z519 15)⟩,(R u127 (R u79 Z1598 79) 127),Z3392,(R Z5417 u86 86)⟩,⟨⟨(R u79 Z757 79),(R Z7308 u88 88),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2039,Z3830,(R Z6198 u82 82)⟩,⟨⟨(R (R Z1075 u81 81) u117 117),(R Z7571 u104 104),(R (R Z1075 u81 81) u117 117),(R (R Z1075 u81 81) u117 117)⟩,(R u38 Z2359 38),(R (R Z4921 u76 76) u86 86),(R Z6776 u116 116)⟩⟩,⟨⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z7039 u82 82) u88 88),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,(R u32 Z1401 32),(R u63 Z3140 63),Z5295⟩,⟨⟨(R u79 Z647 79),(R (R Z7192 u82 82) u98 98),(R u79 Z647 79),(R u79 Z647 79)⟩,(R (R (R Z1815 u97 97) u100 100) u115 115),Z3498,Z5508⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z7427 u104 104),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2141,(R Z4736 u76 76),Z6406⟩,⟨⟨(R Z1176 u88 88),(R (R Z7651 u98 98) u122 122),(R Z1176 u88 88),(R Z1176 u88 88)⟩,Z2390,(R Z4958 u76 76),Z6830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6845 u98 98) u116 116),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1187 32),(R Z7669 u104 104),(R u32 Z1187 32),(R u32 Z1187 32)⟩,(R u63 (R u15 Z2411 15) 63),(R Z4963 u76 76)⟩,⟨⟨(R u79 Z328 79),(R Z7044 u82 82),(R u79 Z328 79),(R u79 Z328 79)⟩,(R u26 Z1410 26),Z3196,(R Z5314 u86 86)⟩,⟨⟨(R u79 Z660 79),(R (R Z7203 u82 82) u88 88),(R u79 Z660 79),(R u79 Z660 79)⟩,(R u36 Z1825 36),Z3566,Z5650⟩,⟨⟨Z922,(R Z7444 u98 98),Z922,Z922⟩,Z2146,(R Z4752 u86 86),(R Z6446 u122 122)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6907 u82 82) u98 98),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1287 u81 81) u121 121),(R (R Z7740 u98 98) u122 122),(R (R Z1287 u81 81) u121 121),(R (R Z1287 u81 81) u121 121)⟩,(R u49 Z2598 49),(R Z5073 u86 86)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z7091 u88 88),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,Z1490,(R u127 Z3252 127),(R Z5356 u86 86)⟩,⟨⟨Z712,(R (R Z7228 u82 82) u98 98),Z712,Z712⟩,(R u38 Z1925 38),Z3656,(R Z6046 u88 88)⟩,⟨⟨Z975,(R (R Z7511 u88 88) u122 122),Z975,Z975⟩,Z2229,(R Z4787 u86 86),(R Z6604 u104 104)⟩⟩,⟨⟨⟨Z173,(R Z6951 u88 88),Z173,Z173⟩,⟨(R u26 Z1305 26),(R (R (R Z7831 u104 104) u116 116) u122 122),(R u26 Z1305 26),(R u26 Z1305 26)⟩,Z2877,Z5175⟩,⟨⟨(R u26 Z478 26),(R Z7121 u104 104),(R u26 Z478 26),(R u26 Z478 26)⟩,(R u32 (R u26 Z1513 26) 32),(R u63 Z3272 63),(R Z5405 u86 86)⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R (R Z7256 u82 82) u98 98) u122 122),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,(R Z2024 u104 104),Z3758,(R Z6166 u122 122)⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R Z7536 u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,Z2330,Z4835,(R Z6748 u82 82)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6993 u98 98),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1387,(R u127 Z3063 127),Z5215⟩,⟨⟨(R u79 Z556 79),(R Z7169 u122 122),(R u79 Z556 79),(R u79 Z556 79)⟩,(R u32 (R Z1630 u31 31) 32),Z3433,Z5486⟩,⟨⟨(R u15 Z763 15),(R (R Z7355 u98 98) u104 104),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u38 Z2044 38),Z3861,(R (R Z6230 u82 82) u122 122)⟩,⟨⟨Z1082,(R Z7604 u122 122),Z1082,Z1082⟩,(R u38 Z2365 38),(R Z4934 u76 76),(R Z6794 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6884 u82 82),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1196 32),(R Z7688 u98 98),(R u32 Z1196 32),(R u32 Z1196 32)⟩,(R u127 (R u79 Z2437 79) 127),(R Z4989 u76 76)⟩,⟨⟨(R u79 Z340 79),(R (R Z7050 u82 82) u116 116),(R u79 Z340 79),(R u79 Z340 79)⟩,Z1429,(R u118 Z3211 118),(R Z5321 u86 86)⟩,⟨⟨Z695,(R (R Z7209 u82 82) u88 88),Z695,Z695⟩,(R u36 Z1834 36),Z3579,Z5847⟩,⟨⟨Z949,(R Z7458 u116 116),Z949,Z949⟩,Z2156,(R Z4768 u86 86),(R Z6466 u104 104)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6929 u116 116),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1293 26),(R (R (R Z7751 u98 98) u104 104) u116 116),(R u26 Z1293 26),(R u26 Z1293 26)⟩,(R Z2669 u50 50),(R Z5081 u86 86)⟩,⟨⟨(R u65 Z437 65),(R Z7097 u98 98),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1495,(R u127 Z3257 127),(R Z5362 u86 86)⟩,⟨⟨Z716,(R (R Z7237 u82 82) u122 122),Z716,Z716⟩,(R u38 Z1931 38),Z3680,(R Z6090 u116 116)⟩,⟨⟨Z980,(R (R Z7515 u88 88) u104 104),Z980,Z980⟩,(R u108 Z2274 108),(R Z4794 u86 86),(R (R Z6644 u104 104) u116 116)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z6958 u88 88) u122 122),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u26 Z1311 26),Z2884,(R Z5195 u86 86)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z7130 u98 98) u104 104),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,(R u26 Z1518 26),(R u127 Z3292 127),(R Z5410 u86 86)⟩,⟨⟨(R u79 Z745 79),(R (R Z7265 u82 82) u104 104),(R u79 Z745 79),(R u79 Z745 79)⟩,(R u38 (R u36 Z2031 36) 38),Z3762,(R Z6182 u82 82)⟩,⟨⟨Z1023,(R (R (R Z7549 u88 88) u104 104) u116 116),Z1023,Z1023⟩,Z2345,Z4891,(R (R Z6754 u82 82) u98 98)⟩⟩,⟨⟨⟨(R u38 Z263 38),(R Z7002 u104 104),(R u38 Z263 38),(R u38 Z263 38)⟩,Z1393,(R Z3096 u44 44),Z5221⟩,⟨⟨(R Z589 u44 44),(R (R Z7178 u82 82) u98 98),(R Z589 u44 44),(R Z589 u44 44)⟩,Z1765,Z3439,Z5492⟩,⟨⟨(R u15 Z767 15),(R Z7399 u88 88),(R u15 Z767 15),(R u15 Z767 15)⟩,(R u36 Z2048 36),Z3868,(R Z6294 u88 88)⟩,⟨⟨Z1090,(R Z7642 u122 122),Z1090,Z1090⟩,Z2375,(R (R Z4944 u76 76) u86 86),(R (R Z6803 u88 88) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6894 u104 104),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1202 32),(R Z7698 u104 104),(R u32 Z1202 32),(R u32 Z1202 32)⟩,Z2454,(R Z5039 u76 76)⟩,⟨⟨Z375,(R Z7075 u104 104),Z375,Z375⟩,(R (R Z1445 u76 76) u96 96),(R u118 Z3223 118),(R Z5326 u86 86)⟩,⟨⟨Z704,(R Z7215 u82 82),Z704,Z704⟩,(R (R u36 Z1844 36) u44 44),Z3614,Z5860⟩,⟨⟨(R (R Z966 u81 81) u115 115),(R Z7497 u88 88),(R (R Z966 u81 81) u115 115),(R (R Z966 u81 81) u115 115)⟩,(R u108 Z2175 108),Z4777,(R Z6540 u98 98)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6936 u98 98),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1297 26),(R (R Z7765 u98 98) u122 122),(R u26 Z1297 26),(R u26 Z1297 26)⟩,(R u63 Z2814 63),(R Z5086 u86 86)⟩,⟨⟨(R u65 Z447 65),(R Z7106 u122 122),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1500,(R u127 Z3263 127),(R Z5396 u86 86)⟩,⟨⟨Z720,(R (R Z7245 u82 82) u116 116),Z720,Z720⟩,(R u38 Z1939 38),Z3710,Z6118⟩,⟨⟨Z984,(R (R Z7522 u88 88) u98 98),Z984,Z984⟩,(R u108 (R Z2291 u76 76) 108),(R Z4798 u86 86),(R Z6714 u82 82)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6974,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1369,(R u26 Z2981 26),(R Z5202 u86 86)⟩,⟨⟨Z512,(R (R Z7136 u98 98) u122 122),Z512,Z512⟩,(R (R (R Z1548 u86 86) u90 90) u96 96),(R u127 Z3298 127),(R Z5414 u86 86)⟩,⟨⟨(R u79 Z750 79),(R (R (R Z7277 u82 82) u104 104) u122 122),(R u79 Z750 79),(R u79 Z750 79)⟩,(R u36 Z2036 36),Z3794,(R Z6192 u82 82)⟩,⟨⟨(R (R (R Z1071 u81 81) u86 86) u117 117),(R (R Z7563 u88 88) u122 122),(R (R (R Z1071 u81 81) u86 86) u117 117),(R (R (R Z1071 u81 81) u86 86) u117 117)⟩,Z2352,(R (R Z4905 u76 76) u86 86),(R (R Z6763 u82 82) u122 122)⟩⟩,⟨⟨⟨(R (R Z296 u86 86) u102 102),(R Z7018 u104 104),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,(R u26 Z1398 26),(R (R Z3119 u116 116) u122 122),Z5288⟩,⟨⟨(R u15 Z634 15),(R (R Z7188 u82 82) u88 88),(R u15 Z634 15),(R u15 Z634 15)⟩,(R (R (R Z1812 u97 97) u100 100) u115 115),Z3467,Z5504⟩,⟨⟨(R u79 Z793 79),(R (R Z7408 u88 88) u116 116),(R u79 Z793 79),(R u79 Z793 79)⟩,Z2110,(R Z4733 u76 76),(R Z6354 u88 88)⟩,⟨⟨(R Z1154 u31 31),(R Z7646 u98 98),(R Z1154 u31 31),(R Z1154 u31 31)⟩,Z2384,(R (R Z4949 u76 76) u86 86),(R Z6822 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z6902 u82 82),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z7717 u104 104) u122 122),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,Z2478,(R Z5054 u76 76)⟩,⟨⟨(R Z400 u88 88),(R Z7084 u88 88),(R Z400 u88 88),(R Z400 u88 88)⟩,Z1478,(R u63 Z3241 63),(R Z5349 u86 86)⟩,⟨⟨Z708,(R (R Z7220 u82 82) u104 104),Z708,Z708⟩,(R (R Z1919 u97 97) u102 102),Z3618,(R Z5964 u82 82)⟩,⟨⟨Z971,(R Z7504 u88 88),Z971,Z971⟩,(R u108 Z2218 108),Z4782,(R (R Z6566 u98 98) u122 122)⟩⟩,⟨⟨⟨Z141,(R Z6946 u88 88),Z141,Z141⟩,⟨(R u26 Z1301 26),(R (R Z7781 u104 104) u122 122),(R u26 Z1301 26),(R u26 Z1301 26)⟩,(R u127 Z2841 127),Z5130⟩,⟨⟨Z459,Z7112,Z459,Z459⟩,(R u32 Z1504 32),(R u63 (R u32 Z3268 32) 63),(R Z5400 u86 86)⟩,⟨⟨(R u15 Z727 15),(R (R (R Z7250 u82 82) u98 98) u104 104),(R u15 Z727 15),(R u15 Z727 15)⟩,Z2002,Z3722,(R Z6132 u98 98)⟩,⟨⟨Z988,(R (R Z7527 u88 88) u98 98),Z988,Z988⟩,Z2318,Z4809,(R Z6728 u116 116)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6982 u98 98),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1376,(R u63 Z3025 63),(R Z5206 u86 86)⟩,⟨⟨(R u15 Z531 15),(R (R Z7155 u104 104) u116 116),(R u15 Z531 15),(R u15 Z531 15)⟩,(R u127 (R u79 Z1599 79) 127),Z3394,Z5439⟩,⟨⟨Z758,(R (R Z7313 u88 88) u104 104),Z758,Z758⟩,Z2040,Z3831,(R Z6200 u82 82)⟩,⟨⟨Z1077,(R Z7577 u122 122),Z1077,Z1077⟩,Z2361,(R Z4922 u76 76),(R Z6783 u98 98)⟩⟩,⟨⟨⟨Z300,(R Z7040 u82 82),Z300,Z300⟩,Z1404,(R u127 Z3153 127),Z5297⟩,⟨⟨(R u79 Z648 79),(R Z7193 u82 82),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u36 Z1819 36),Z3500,Z5595⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z7434 u98 98),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2142,(R Z4744 u76 76),Z6408⟩,⟨⟨(R Z1177 u88 88),(R Z7653 u104 104),(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2393,(R Z4959 u76 76),(R Z6832 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6849 u104 104),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1190 32),(R (R Z7670 u104 104) u116 116),(R u32 Z1190 32),(R u32 Z1190 32)⟩,(R u63 (R u15 Z2417 15) 63),(R Z4964 u76 76)⟩,⟨⟨(R u79 Z331 79),(R (R Z7046 u82 82) u104 104),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u32 Z1411 32),(R Z3199 u54 54),(R Z5315 u86 86)⟩,⟨⟨Z671,(R (R Z7204 u82 82) u88 88),Z671,Z671⟩,(R u36 Z1828 36),Z3572,Z5832⟩,⟨⟨Z940,(R (R Z7446 u98 98) u104 104),Z940,Z940⟩,Z2153,Z4761,(R Z6448 u122 122)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z6909 u82 82),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u26 Z1289 26),(R (R Z7741 u98 98) u104 104),(R u26 Z1289 26),(R u26 Z1289 26)⟩,(R u36 Z2664 36),(R Z5075 u86 86)⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z7092 u88 88) u116 116),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,Z1491,(R u127 Z3253 127),(R Z5357 u86 86)⟩,⟨⟨Z713,(R Z7229 u82 82),Z713,Z713⟩,(R u38 Z1926 38),Z3658,Z6054⟩,⟨⟨Z976,(R (R Z7512 u88 88) u98 98),Z976,Z976⟩,Z2241,(R Z4791 u86 86),Z6616⟩⟩,⟨⟨⟨Z179,(R (R Z6952 u88 88) u104 104),Z179,Z179⟩,⟨(R u26 Z1306 26),(R Z7839 u122 122),(R u26 Z1306 26),(R u26 Z1306 26)⟩,Z2878,Z5184⟩,⟨⟨Z492,(R Z7125 u116 116),Z492,Z492⟩,(R u32 Z1514 32),(R u63 (R u32 Z3273 32) 63),(R Z5406 u86 86)⟩,⟨⟨(R u79 Z742 79),(R (R Z7258 u82 82) u104 104),(R u79 Z742 79),(R u79 Z742 79)⟩,(R Z2025 u104 104),Z3759,(R Z6168 u122 122)⟩,⟨⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R Z7539 u88 88) u104 104),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,Z2338,Z4879,(R (R Z6750 u82 82) u88 88)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z6994 u98 98) u104 104),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1389,Z3071,Z5218⟩,⟨⟨(R u79 Z557 79),(R (R Z7171 u116 116) u122 122),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u32 (R Z1631 u31 31) 32),Z3434,Z5487⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z7359 u98 98) u116 116),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,(R u38 Z2045 38),Z3863,(R (R Z6232 u82 82) u122 122)⟩,⟨⟨Z1084,(R (R Z7617 u104 104) u122 122),Z1084,Z1084⟩,(R u38 Z2366 38),(R Z4935 u76 76),(R Z6795 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6886,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u32 Z1197 32),(R (R Z7690 u98 98) u104 104),(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u127 (R u79 Z2443 79) 127),(R Z4999 u76 76)⟩,⟨⟨(R u79 Z341 79),(R (R Z7052 u82 82) u122 122),(R u79 Z341 79),(R u79 Z341 79)⟩,(R (R (R Z1441 u76 76) u90 90) u96 96),(R u118 Z3212 118),(R Z5323 u86 86)⟩,⟨⟨Z697,(R (R Z7211 u82 82) u88 88),Z697,Z697⟩,(R u36 Z1837 36),Z3589,Z5850⟩,⟨⟨Z951,(R (R Z7471 u104 104) u116 116),Z951,Z951⟩,(R Z2162 u44 44),Z4769,(R Z6522 u116 116)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6932 u88 88),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1294 26),(R (R (R Z7753 u98 98) u104 104) u122 122),(R u26 Z1294 26),(R u26 Z1294 26)⟩,(R u118 (R u114 Z2790 114) 118),(R Z5082 u86 86)⟩,⟨⟨(R u65 Z440 65),Z7098,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1496,(R u127 Z3259 127),(R Z5393 u86 86)⟩,⟨⟨Z717,(R (R Z7238 u82 82) u98 98),Z717,Z717⟩,(R u38 Z1933 38),Z3683,(R Z6100 u122 122)⟩,⟨⟨Z981,(R Z7518 u88 88),Z981,Z981⟩,(R u108 Z2280 108),(R Z4795 u86 86),(R Z6690 u116 116)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z6971,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1341,(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z5196 u86 86)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z7131 u98 98),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,(R u26 Z1519 26),(R u127 Z3293 127),(R Z5411 u86 86)⟩,⟨⟨(R u79 Z747 79),(R (R Z7269 u82 82) u116 116),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u38 Z2032 38),Z3763,(R Z6184 u82 82)⟩,⟨⟨Z1046,(R (R (R Z7551 u88 88) u104 104) u122 122),Z1046,Z1046⟩,Z2347,Z4898,(R Z6755 u82 82)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z7006 u116 116),(R u38 Z267 38),(R u38 Z267 38)⟩,Z1394,(R Z3097 u44 44),Z5239⟩,⟨⟨(R Z590 u44 44),(R Z7180 u82 82),(R Z590 u44 44),(R Z590 u44 44)⟩,(R u36 Z1770 36),Z3452,Z5495⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z7400 u88 88),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,(R u36 Z2049 36),Z3874,Z6302⟩,⟨⟨Z1093,(R Z7643 u98 98),Z1093,Z1093⟩,Z2377,(R (R Z4945 u76 76) u86 86),(R (R Z6805 u88 88) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6897,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1235,(R Z7702 u116 116),Z1235,Z1235⟩,(R Z2475 u44 44),(R Z5044 u76 76)⟩,⟨⟨Z378,Z7078,Z378,Z378⟩,(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z3226 u122 122),(R Z5345 u86 86)⟩,⟨⟨Z705,(R Z7216 u82 82),Z705,Z705⟩,Z1871,Z3615,Z5869⟩,⟨⟨(R (R Z967 u81 81) u115 115),(R (R Z7500 u88 88) u122 122),(R (R Z967 u81 81) u115 115),(R (R Z967 u81 81) u115 115)⟩,(R (R Z2187 u98 98) u122 122),Z4778,(R (R Z6544 u98 98) u104 104)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6939 u104 104),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1298 26),(R (R (R Z7767 u98 98) u116 116) u122 122),(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u63 Z2815 63),(R Z5087 u86 86)⟩,⟨⟨(R u65 Z449 65),Z7107,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 (R u26 Z1501 26) 32),Z3264,(R Z5397 u86 86)⟩,⟨⟨Z721,(R (R Z7247 u82 82) u122 122),Z721,Z721⟩,(R u38 Z1942 38),Z3716,Z6120⟩,⟨⟨Z985,(R (R Z7523 u88 88) u98 98),Z985,Z985⟩,(R u108 (R (R Z2292 u76 76) u100 100) 108),Z4805,(R Z6717 u88 88)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6975 u104 104),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1370,(R u26 Z2984 26),(R Z5203 u86 86)⟩,⟨⟨(R u15 Z517 15),(R Z7138 u104 104),(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R (R Z1552 u86 86) u90 90) u96 96),Z3319,(R Z5415 u86 86)⟩,⟨⟨(R u79 Z751 79),(R Z7279 u82 82),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u36 Z2037 36),Z3828,(R (R Z6194 u82 82) u98 98)⟩,⟨⟨(R (R (R Z1072 u81 81) u86 86) u117 117),(R (R (R Z7565 u88 88) u116 116) u122 122),(R (R (R Z1072 u81 81) u86 86) u117 117),(R (R (R Z1072 u81 81) u86 86) u117 117)⟩,Z2355,(R Z4917 u76 76),(R Z6765 u88 88)⟩⟩,⟨⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z7019 u104 104) u116 116),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,(R u32 Z1399 32),Z3124,Z5289⟩,⟨⟨(R u79 Z645 79),(R Z7190 u82 82),(R u79 Z645 79),(R u79 Z645 79)⟩,(R (R Z1813 u97 97) u100 100),Z3488,Z5505⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z7410 u88 88) u122 122),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,(R (R Z2134 u97 97) u121 121),(R Z4734 u76 76),(R (R Z6374 u88 88) u104 104)⟩,⟨⟨Z1167,(R Z7648 u98 98),Z1167,Z1167⟩,Z2386,(R (R Z4950 u76 76) u86 86),(R Z6826 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z6903 u82 82) u88 88),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R Z7731 u116 116) u122 122),(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R (R Z1283 u81 81) u90 90) u121 121)⟩,(R Z2479 u44 44),(R Z5057 u86 86)⟩,⟨⟨(R Z401 u104 104),(R (R Z7085 u88 88) u98 98),(R Z401 u104 104),(R Z401 u104 104)⟩,Z1480,(R u127 Z3248 127),(R Z5350 u86 86)⟩,⟨⟨Z709,(R (R Z7224 u82 82) u116 116),Z709,Z709⟩,(R (R (R Z1920 u97 97) u102 102) u117 117),Z3619,(R Z6028 u122 122)⟩,⟨⟨Z972,(R (R Z7505 u88 88) u104 104),Z972,Z972⟩,(R u108 Z2223 108),Z4783,(R (R Z6568 u98 98) u122 122)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z6947 u88 88),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u26 Z1302 26),(R (R Z7795 u116 116) u122 122),(R u26 Z1302 26),(R u26 Z1302 26)⟩,(R u127 Z2852 127),Z5134⟩,⟨⟨(R u26 Z471 26),(R Z7115 u116 116),(R u26 Z471 26),(R u26 Z471 26)⟩,(R u26 Z1507 26),(R u63 Z3269 63),(R Z5401 u86 86)⟩,⟨⟨(R u15 Z728 15),(R (R Z7251 u82 82) u98 98),(R u15 Z728 15),(R u15 Z728 15)⟩,Z2015,Z3724,Z6136⟩,⟨⟨Z989,(R (R (R Z7528 u88 88) u98 98) u116 116),Z989,Z989⟩,Z2319,Z4810,(R Z6731 u82 82)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6985 u104 104),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1377,(R u63 Z3037 63),(R Z5207 u86 86)⟩,⟨⟨(R u79 Z550 79),(R (R Z7157 u104 104) u122 122),(R u79 Z550 79),(R u79 Z550 79)⟩,(R u32 Z1617 32),Z3395,Z5440⟩,⟨⟨(R u15 Z759 15),(R (R Z7317 u88 88) u116 116),(R u15 Z759 15),(R u15 Z759 15)⟩,(R u38 (R u36 Z2041 36) 38),Z3832,(R (R Z6206 u82 82) u104 104)⟩,⟨⟨Z1078,(R Z7581 u104 104),Z1078,Z1078⟩,(R u38 Z2362 38),(R Z4924 u76 76),Z6784⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z7041 u82 82),(R u15 Z308 15),(R u15 Z308 15)⟩,(R u32 (R u26 Z1405 26) 32),(R u127 Z3154 127),Z5300⟩,⟨⟨(R u79 Z656 79),(R (R Z7195 u82 82) u104 104),(R u79 Z656 79),(R u79 Z656 79)⟩,(R u36 Z1821 36),Z3517,Z5629⟩,⟨⟨(R u26 Z875 26),Z7436,(R u26 Z875 26),(R u26 Z875 26)⟩,Z2143,(R Z4747 u76 76),(R Z6410 u98 98)⟩,⟨⟨(R Z1179 u88 88),(R Z7657 u116 116),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R Z2395 u102 102),(R Z4960 u76 76),(R Z6836 u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18272 ok18272)
