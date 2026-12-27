import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s31589 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375433) (lf 990900776921169990) (lf 90117)) (node (lf 127005338443943) (lf 837765192095219728) (lf 127005338443943) (lf 127005338443943)) (node (lf 1695823) (lf 7822284278442500816950) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 7305757404690416893960) (lf 16040911055) (lf 16040911055))) (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 963864888726962204) (lf 1433647) (lf 1433647)) (node (lf 9003002017000365523092) (lf 9150666041026793046100) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880279) (lf 134149814779916) (lf 16577880279) (lf 16577880279))) (node (node (lf 14295408787) (lf 864783491928686632) (lf 14295408787) (lf 14295408787)) (node (lf 66524816023593) (lf 9297942731852075089960) (lf 66524816023593) (lf 66524816023593)) (node (lf 778327) (lf 107764957872164) (lf 778327) (lf 778327)) (node (lf 1056887) (lf 990899676335603748) (lf 1056887) (lf 1056887))) (node (node (lf 121508719730829) (lf 963877535526600768) (lf 121508719730829) (lf 121508719730829)) (node (lf 1597507) (lf 954868685662224448) (lf 1597507) (lf 1597507)) (node (lf 15638257863) (lf 13288333382) (lf 15638257863) (lf 15638257863)) (node (lf 3178773) (lf 1044942872669356088) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204363) (lf 3227987) (lf 134155988795496) (lf 1204363)) (node (lf 57727112241189) (lf 864793387331960848) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 7896134307331279798330) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 9127690248) (lf 7718199347) (lf 7718199347))) (node (node (lf 1206980094170578948) (lf 3383707) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 7583686673) (lf 7084369465202851627036) (lf 7583686673) (lf 7583686673)) (node (lf 51133398278219) (lf 882810539452432392) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283625) (lf 9932570644) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12282159251) (lf 102266125443130) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393259) (lf 8265006128515753967656) (lf 138001394393259) (lf 138001394393259)) (node (lf 876645) (lf 11140849702) (lf 876645) (lf 876645)) (node (lf 2056415) (lf 1099005860212703268) (lf 2056415) (lf 2056415))) (node (node (lf 1319063) (lf 1008922877850550356) (lf 1319063) (lf 1319063)) (node (lf 1026937276495052932) (lf 1008926174841929818) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751488355205487820840) (lf 990907373118521426) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3260709) (lf 14764703800) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9463472261) (lf 3244381) (lf 9463472261) (lf 9463472261)) (node (lf 11342758024) (lf 1008919572671741968) (lf 11342758024) (lf 11342758024)) (node (lf 133605361377491) (lf 8855392024062220468288) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936103172250681428) (lf 990868890009763852) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 13892706443) (lf 107214597963792) (lf 13892706443) (lf 13892706443)) (node (lf 16308920467) (lf 8043735265026314502172) (lf 16308920467) (lf 16308920467)) (node (lf 68725987057755) (lf 909832137485139980) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980598971) (lf 120956211920916) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107144219) (lf 131952939393136) (lf 6107144219) (lf 6107144219)) (node (lf 106115557187741) (lf 8855419032465845207080) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892547) (lf 115461539381304) (lf 1892547) (lf 1892547)) (node (lf 8657969249) (lf 115459861659686) (lf 8657969249) (lf 8657969249))) (node (node (lf 4362346525) (lf 954848888546885648) (lf 4362346525) (lf 4362346525)) (node (lf 7047012361) (lf 7600896323561772761134) (lf 7047012361) (lf 7047012361)) (node (lf 7315742795) (lf 127556167499880) (lf 7315742795) (lf 7315742795)) (node (lf 3244337) (lf 120958896275516) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355835527) (lf 3178861) (lf 13355835527) (lf 13355835527)) (node (lf 102816082649227) (lf 6420223628153316507676) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045589) (lf 8855392031758801862734) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980549861) (lf 8117414146134136815628) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013707411) (lf 138551552344080) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508531) (lf 927836092513239080) (lf 65424767508531) (lf 65424767508531)) (node (lf 139103053766869) (lf 891794096455729172) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852675792889672658288700) (lf 103358120001572) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569869) (lf 1008913530592428078) (lf 51131384569869) (lf 51131384569869)) (node (lf 516155) (lf 1080959579624177710) (lf 516155) (lf 516155)) (node (lf 7852564517) (lf 909834889686761540) (lf 7852564517) (lf 7852564517)) (node (lf 3219847) (lf 127554758180906) (lf 3219847) (lf 3219847))) (node (node (lf 1368227) (lf 1080956277062172688) (lf 1368227) (lf 1368227)) (node (lf 15772278987) (lf 8265096203806836424750) (lf 15772278987) (lf 15772278987)) (node (lf 1639378441399517284) (lf 1044909887320260616) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3473723) (lf 120959433146436) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 155659) (lf 3162443) (lf 13556875338) (lf 155659)) (node (lf 100617059360903) (lf 981880382318559248) (lf 100617059360903) (lf 100617059360903)) (node (lf 12322920488879339945998) (lf 8265096208204882935862) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974385) (lf 7453367386077380771848) (lf 1974385) (lf 1974385))) (node (node (lf 11476787339) (lf 3449251) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 1116987276057837596) (lf 96218744414351) (lf 96218744414351)) (node (lf 47834326425623) (lf 8855446081551400173658) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577650871) (lf 765693303332306964) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220741) (lf 954855485616971816) (lf 1220741) (lf 1220741)) (node (lf 1405189058732695592) (lf 8264961092519480180776) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 1827031) (lf 111057050353700) (lf 1827031) (lf 1827031)) (node (lf 1007727) (lf 13288128548) (lf 1007727) (lf 1007727))) (node (node (lf 8117414157133615939724) (lf 1080969471201902627) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 680003) (lf 1080969475228827712) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 945866985240674378) (lf 16577781959) (lf 16577781959)) (node (lf 3375389) (lf 13288128568) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 1116994970222805008) (lf 31338833174537) (lf 31338833174537)) (node (lf 50033483997203) (lf 9150593969139103825978) (lf 50033483997203) (lf 50033483997203)) (node (lf 16443662515) (lf 1098953083654602760) (lf 16443662515) (lf 16443662515))) (node (node (lf 11610988683) (lf 3506559) (lf 11610988683) (lf 11610988683)) (node (lf 7583834129) (lf 7822257242551085383708) (lf 7583834129) (lf 7583834129)) (node (lf 104576584825608357357895706) (lf 14966390792) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140754200477928) (lf 107762072190996) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 14429905047) (lf 105564659540032) (lf 14429905047) (lf 14429905047)) (node (lf 7010609527555859234970) (lf 7822347321140702724136) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942187) (lf 882798991828877354) (lf 942187) (lf 942187)) (node (lf 2023615) (lf 909818389160460326) (lf 2023615) (lf 2023615))) (node (node (lf 1269911) (lf 981902379597906006) (lf 1269911) (lf 1269911)) (node (lf 5302181895) (lf 1117015864433901664) (lf 5302181895) (lf 5302181895)) (node (lf 136905372803301) (lf 14764728412) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211559) (lf 120953527566392) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 13221601413) (lf 13221601413)) (node (lf 15570641032) (lf 1117009263874179088) (lf 15570641032) (lf 15570641032)) (node (lf 8929188018558074372242) (lf 9298122889031309770816) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028083) (lf 91268860657676) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 927837190347636870) (lf 105557613084688) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 16443220147) (lf 9298113862040845713436) (lf 16443220147) (lf 16443220147)) (node (lf 68725718605853) (lf 14966423564) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250171) (lf 990873289130475540) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550643867) (lf 136350985551939) (lf 12550643867) (lf 12550643867)) (node (lf 139100906021037) (lf 9298167911833444024360) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990851) (lf 127556167467064) (lf 1990851) (lf 1990851)) (node (lf 17249050865) (lf 1098969576329019430) (lf 17249050865) (lf 17249050865))) (node (node (lf 6510092321) (lf 1116978477548142608) (lf 6510092321) (lf 6510092321)) (node (lf 180326886850568) (lf 8855274920576303972398) (lf 180326886850568) (lf 180326886850568)) (node (lf 7181262891) (lf 7231754255613330292744) (lf 7181262891) (lf 7181262891)) (node (lf 3195187) (lf 8560280145480326545468) (lf 3195187) (lf 3195187)))) (node (node (node (lf 7305658333200028598407) (lf 3342701) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6862972516324592599178) (lf 7822176177757792567324) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510330785941) (lf 8855401038958056620110) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023543) (lf 8560172032700990390284) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 864780749122306076) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 1008900885806055464) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305045) (lf 12819005460) (lf 15101305045) (lf 15101305045)) (node (lf 139105067245757) (lf 458788) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127663781805736280076) (lf 1080971124630487086) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564859) (lf 927841590339813430) (lf 1564859) (lf 1564859)) (node (lf 16443547845) (lf 945863680263340100) (lf 16443547845) (lf 16443547845)) (node (lf 3293443) (lf 7748515314347014651954) (lf 3293443) (lf 3293443))) (node (node (lf 1315106069458231330) (lf 100067101294608) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 129207314800843) (lf 8855401021365870575662) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211023) (lf 93467615510536) (lf 7584211023) (lf 7584211023)) (node (lf 3375425) (lf 8560280149878373056580) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 14093746258) (lf 1138821)) (node (lf 6715398561535624495238) (lf 1135002771930857488) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16040714439) (lf 9150593966940080570422) (lf 16040714439) (lf 16040714439)) (node (lf 13577380161132323242088) (lf 108860778528776) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624500363) (lf 3187075) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260750) (lf 7084333436405832597532) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116164807) (lf 9298240000213807661152) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440295481) (lf 945837291111481364) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1237015) (lf 1116985074618007587) (lf 1237015) (lf 1237015)) (node (lf 94902964506261946789871642) (lf 7822257249148155150376) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1585320401457348640) (lf 1826852) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 115457138689183988937637950) (lf 14093533220) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270351) (lf 1116998268757737507) (lf 270351) (lf 270351)) (node (lf 1728707) (lf 1008919577772163150) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 14966931530) (lf 1908841) (lf 1908841)) (node (lf 3359007) (lf 1098987168514752568) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483101701) (lf 3473751) (lf 2483101701) (lf 2483101701)) (node (lf 7046766629) (lf 981890277923356688) (lf 7046766629) (lf 7046766629)) (node (lf 102157552558725185994768402) (lf 7822347334334842257472) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315699) (lf 81373255860236) (lf 16846315699) (lf 16846315699))) (node (node (lf 11611119757) (lf 89620666875920) (lf 11611119757) (lf 11611119757)) (node (lf 11289920815357227327522) (lf 7822284264148849655836) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 138003542139035) (lf 860268902083624972) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389615723) (lf 9002893894868871446548) (lf 8389615723) (lf 8389615723))) (node (node (lf 87970997764232) (lf 116559776604244) (lf 87970997764232) (lf 87970997764232)) (node (lf 9224227823600260169882) (lf 9150512894450206359592) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 1098983323848310826) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 103365233573926) (lf 2105473) (lf 2105473))) (node (node (lf 1237135) (lf 1117012567442522202) (lf 1237135) (lf 1237135)) (node (lf 127008023109831) (lf 1135043457082949752) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664621465828) (lf 1564780) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244331) (lf 107764756545596) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 2617319431) (lf 2617319431)) (node (lf 10994736874783047434250) (lf 1135026961187029008) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51132995625029) (lf 8855446067257749012544) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980549875) (lf 8560054939110678544396) (lf 16980549875) (lf 16980549875))) (node (node (lf 1204243) (lf 117660831105040) (lf 1204243) (lf 1204243)) (node (lf 16376103090) (lf 9150593952646429409308) (lf 16376103090) (lf 16376103090)) (node (lf 68725718556701) (lf 105012756578316) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727732084845) (lf 882796790993436708) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550627467) (lf 864786790262095907) (lf 12550627467) (lf 12550627467)) (node (lf 106115557073053) (lf 819750801236213806) (lf 106115557073053) (lf 106115557073053)) (node (lf 7315726437) (lf 909830485197799484) (lf 7315726437) (lf 7315726437)) (node (lf 17249018081) (lf 1044928579018096682) (lf 17249018081) (lf 17249018081))) (node (node (lf 1581217) (lf 819747494782369808) (lf 1581217) (lf 1581217)) (node (lf 50033081278475) (lf 7822284274044454305838) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846250155) (lf 630578721870413832) (lf 16846250155) (lf 16846250155)) (node (lf 3359031) (lf 8117459212916736180292) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11342520455) (lf 3457393) (lf 11342520455) (lf 11342520455)) (node (lf 8633913991695749628042) (lf 9150341751067296202780) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134705007206597) (lf 9298167932724164952142) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121147447) (lf 891789699281633292) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 1008913529384468508) (lf 1220629) (lf 1220629)) (node (lf 855784546461073558) (lf 6715398561528040243240) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101304989) (lf 990873288258060308) (lf 15101304989) (lf 15101304989)) (node (lf 141304224522429) (lf 134148203675684) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121506572230797) (lf 1135002774548742190) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362575929) (lf 1080963977670688822) (lf 4362575929) (lf 4362575929)) (node (lf 7047274567) (lf 990899676537126980) (lf 7047274567) (lf 7047274567)) (node (lf 3178765) (lf 120958225186866) (lf 3178765) (lf 3178765))) (node (node (lf 1368103) (lf 116559775957008) (lf 1368103) (lf 1368103)) (node (lf 1663117) (lf 9298167915131978907694) (lf 1663117) (lf 1663117)) (node (lf 7449927727) (lf 846751500763332616) (lf 7449927727) (lf 7449927727)) (node (lf 3522881) (lf 1098986069003436100) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 127558113624156) (lf 1138823)) (node (lf 8486322024707295297670) (lf 1008906378532012048) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1974479) (lf 8043645209526441345082) (lf 1974479) (lf 1974479)) (node (lf 1990771) (lf 909801898767892488) (lf 1990771) (lf 1990771))) (node (node (lf 15944059559941) (lf 3416479) (lf 15944059559941) (lf 15944059559941)) (node (lf 3154452497) (lf 8855220867485170778140) (lf 3154452497) (lf 3154452497)) (node (lf 1108007568553951382) (lf 127556167467103) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872496543863466164280) (lf 81371108507668) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1237139) (lf 95669055676462) (lf 1237139) (lf 1237139)) (node (lf 94905178124557991190806554) (lf 7600923341861002149928) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17248821469) (lf 127550328922148) (lf 17248821469) (lf 17248821469)) (node (lf 2105567) (lf 884772) (lf 2105567) (lf 2105567))) (node (node (lf 778267) (lf 1135014321366990912) (lf 778267) (lf 778267)) (node (lf 11953940565910645915652) (lf 1117009267364134996) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121098345) (lf 14094426194) (lf 8121098345) (lf 8121098345)) (node (lf 3522847) (lf 1098989367538040888) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 4630618117) (lf 4630618117)) (node (lf 7046897705) (lf 1135012667535654928) (lf 7046897705) (lf 7046897705)) (node (lf 120410953392339) (lf 9298086860234290741312) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867123) (lf 882782497342259212) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3154255887) (lf 13087637520) (lf 3154255887) (lf 3154255887)) (node (lf 12282388627) (lf 9150449837458353291292) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029609626) (lf 105012756152332) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255135803) (lf 111060607123476) (lf 8255135803) (lf 8255135803))) (node (node (lf 10738630792) (lf 119859855065178) (lf 10738630792) (lf 10738630792)) (node (lf 68723570860061) (lf 9298113868637915480104) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 11946156082) (lf 1876163) (lf 1876163)) (node (lf 8658067521) (lf 8560172046994641551398) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826959) (lf 94568469200912) (lf 1826959) (lf 1826959)) (node (lf 1035941177349128326) (lf 8264961095818015064110) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117024664621449384) (lf 16375513183) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3408175) (lf 8560181066288524214332) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10134560903) (lf 3260771) (lf 10134560903) (lf 10134560903)) (node (lf 129204361732267) (lf 1117024657037197328) (lf 129204361732267) (lf 129204361732267)) (node (lf 46734814781461) (lf 9298239982621621616704) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641205973) (lf 1044912086343680012) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3422773267) (lf 131952334995472) (lf 3422773267) (lf 3422773267)) (node (lf 16376103060) (lf 783720904437121064) (lf 16376103060) (lf 16376103060)) (node (lf 15101305051) (lf 81370236092436) (lf 15101305051) (lf 15101305051)) (node (lf 68727329366077) (lf 91266713174052) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1286173) (lf 927848737299611694) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 954858790057574446) (lf 16980091037) (lf 16980091037)) (node (lf 7852630117) (lf 1044940129527726140) (lf 7852630117) (lf 7852630117)) (node (lf 17248821441) (lf 8560181056392919564330) (lf 17248821441) (lf 17248821441))) (node (node (lf 303139) (lf 954855485616750608) (lf 303139) (lf 303139)) (node (lf 12175328513094792527882) (lf 8855301942174068244526) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727060930661) (lf 81372987424776) (lf 68727060930661) (lf 68727060930661)) (node (lf 3277113) (lf 115461874925636) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2885787659) (lf 3228021) (lf 2885787659) (lf 2885787659)) (node (lf 11611226252) (lf 837764099160358940) (lf 11611226252) (lf 11611226252)) (node (lf 1098999269653364932) (lf 9298140914424935563348) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712130803) (lf 115458116829196) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182981046450943836164) (lf 107213927809064) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 7895990182247599030312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353181) (lf 1098983322371915796) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345000124) (lf 103361341259812) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103914654638221) (lf 878307492936286266) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115624304800) (lf 1008908582655885370) (lf 106115624304800) (lf 106115624304800)) (node (lf 7986798631) (lf 1098986074036666436) (lf 7986798631) (lf 7986798631)) (node (lf 3326221) (lf 1044938474622779448) (lf 3326221) (lf 3326221))) (node (node (lf 88859811084653856798556166) (lf 131952938975248) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613965) (lf 7084387493895012302902) (lf 1613965) (lf 1613965)) (node (lf 16175194319) (lf 1044909887320424456) (lf 16175194319) (lf 16175194319)) (node (lf 3260741) (lf 127556637229126) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3424585) (lf 115462277578826) (lf 155653)) (node (lf 100616656707719) (lf 864786790262095888) (lf 100616656707719) (lf 100616656707719)) (node (lf 61028197556295) (lf 8265006136212335362102) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911023) (lf 103363220307976) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403029131) (lf 3375481) (lf 10403029131) (lf 10403029131)) (node (lf 3154468903) (lf 981879287236476956) (lf 3154468903) (lf 3154468903)) (node (lf 1098999269653250196) (lf 9298239993616737894484) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880247) (lf 1044912086612508684) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312389) (lf 878307491728326696) (lf 10537312389) (lf 10537312389)) (node (lf 1405158271937331240) (lf 6863008542915004121128) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 778319) (lf 107758515421220) (lf 778319) (lf 778319)) (node (lf 1056879) (lf 1044942872669356068) (lf 1056879) (lf 1056879))) (node (node (lf 6936696433977169445004) (lf 981891934036115520) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 565315) (lf 963875884916981824) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 14966898758) (lf 15638257831) (lf 15638257831)) (node (lf 3277077) (lf 107759387836472) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335435) (lf 3277139) (lf 16375513196) (lf 1335435)) (node (lf 3825541159) (lf 927843783054671888) (lf 3825541159) (lf 3825541159)) (node (lf 50033618231379) (lf 8855392020763685584954) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577896691) (lf 134149546344456) (lf 16577896691) (lf 16577896691))) (node (node (lf 1206980094371930116) (lf 3408255) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 4362412049) (lf 7822239228152575868956) (lf 4362412049) (lf 4362412049)) (node (lf 50033349713947) (lf 909801897895477256) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153058410315284712) (lf 103364025614356) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429642899) (lf 107214867365946) (lf 14429642899) (lf 14429642899)) (node (lf 102816351084699) (lf 8855301938875533361192) (lf 102816351084699) (lf 102816351084699)) (node (lf 942181) (lf 14966636582) (lf 942181) (lf 942181)) (node (lf 2056383) (lf 134148204101668) (lf 2056383) (lf 2056383))) (node (node (lf 1319055) (lf 1080980466318344227) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 1080983768879988826) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 1044950575089516626) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309861) (lf 15570108472) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3277149) (lf 10000343173) (lf 10000343173)) (node (lf 15570641062) (lf 1135020364117164048) (lf 15570641062) (lf 15570641062)) (node (lf 120410953375891) (lf 9150539929242110165056) (lf 120410953375891) (lf 120410953375891)) (node (lf 13724918087124272316500) (lf 1044912086343516172) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11745222791) (lf 102265520603152) (lf 11745222791) (lf 11745222791)) (node (lf 102816619585683) (lf 8265096193911231774748) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332555816989) (lf 945860934504169484) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315739) (lf 127553281785876) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107389979) (lf 131952938975299) (lf 6107389979) (lf 6107389979)) (node (lf 12685107373) (lf 9298140890235679752232) (lf 12685107373) (lf 12685107373)) (node (lf 1892515) (lf 1564728) (lf 1892515) (lf 1892515)) (node (lf 8657969217) (lf 120957419880486) (lf 8657969217) (lf 8657969217))) (node (node (lf 6509830173) (lf 981870486713761808) (lf 6509830173) (lf 6509830173)) (node (lf 7046995977) (lf 7822257252446690033710) (lf 7046995977) (lf 7046995977)) (node (lf 7315742763) (lf 1099005865245966440) (lf 7315742763) (lf 7315742763)) (node (lf 3309873) (lf 127555966140476) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11208417415) (lf 3195245) (lf 11208417415) (lf 11208417415)) (node (lf 129205167055019) (lf 6715371533333206204444) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327135043605) (lf 9298113889528636407886) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549845) (lf 846753703007846412) (lf 16980549845) (lf 16980549845))) (node (node (lf 14161191059) (lf 94568940011548) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 954857690277511208) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980353243) (lf 909808494965243924) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672121417788) (lf 107756703383588) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85835946946058649289785356) (lf 1080959575597105187) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516151) (lf 1116988376643207214) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 909834883244310596) (lf 6778560549) (lf 6778560549)) (node (lf 3252619) (lf 1044928579286925354) (lf 3252619) (lf 3252619))) (node (node (lf 1400995) (lf 1116985074618007568) (lf 1400995) (lf 1400995)) (node (lf 13893197963) (lf 8855392014166615818286) (lf 13893197963) (lf 13893197963)) (node (lf 1639378441600868452) (lf 91268592222216) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3506491) (lf 127556503011396) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548875) (lf 3244363) (lf 134153975529546) (lf 548875)) (node (lf 127005875364007) (lf 1008901980485435408) (lf 127005875364007) (lf 127005875364007)) (node (lf 12322920488879339913230) (lf 8855392018564662329398) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584211053) (lf 107761266884616) (lf 7584211053) (lf 7584211053))) (node (node (lf 13624270987) (lf 3473785) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971431) (lf 1135001674567352348) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426781003799) (lf 9150593986731289870426) (lf 65426781003799) (lf 65426781003799)) (node (lf 9150697582724241866934) (lf 81367618846740) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14295408773) (lf 963877533915988008) (lf 14295408773) (lf 14295408773)) (node (lf 1531963) (lf 8855256902879259574312) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 115461539381284) (lf 1827023) (lf 1827023)) (node (lf 1007711) (lf 108858899480612) (lf 1007711) (lf 1007711))) (node (node (lf 8117414155484147122316) (lf 1080969474624847936) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1614019) (lf 1116998272247857216) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 945866978798223434) (lf 16577781927) (lf 16577781927)) (node (lf 3391773) (lf 990900775847247928) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3359063) (lf 1089541) (lf 1089541)) (node (lf 57728185999399) (lf 1135009369000722448) (lf 57728185999399) (lf 57728185999399)) (node (lf 63227623530515) (lf 9298167921729048674362) (lf 63227623530515) (lf 63227623530515)) (node (lf 16577880275) (lf 666609713080860684) (lf 16577880275) (lf 16577880275))) (node (node (lf 95118293049477) (lf 3539327) (lf 95118293049477) (lf 95118293049477)) (node (lf 1369155863667130408) (lf 8264979100320919928860) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 121510733439179) (lf 1044940126038065160) (lf 121510733439179) (lf 121510733439179)) (node (lf 140754200461544) (lf 8117450179329202356244) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 10134659209) (lf 107215270019136) (lf 10134659209) (lf 10134659209)) (node (lf 9224227824150620029098) (lf 7896134297435675148328) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876611) (lf 891817740988891178) (lf 876611) (lf 876611)) (node (lf 1958111) (lf 11140530214) (lf 1958111) (lf 1958111))) (node (node (lf 1269903) (lf 1008923977362178134) (lf 1269903) (lf 1269903)) (node (lf 6912925767) (lf 1135030262943416416) (lf 6912925767) (lf 6912925767)) (node (lf 132506789388457) (lf 14967079004) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260711) (lf 1098999263142838328) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 1135023662652096528) (lf 1400875) (lf 1400875)) (node (lf 8929206032956583854226) (lf 8265123235300205346880) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905641320661) (lf 8560036924712169029644) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1140973581) (lf 107215269134352) (lf 1140973581) (lf 1140973581)) (node (lf 16443138197) (lf 8265123215508996046876) (lf 16443138197) (lf 16443138197)) (node (lf 68725987057749) (lf 990896930777956364) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846119099) (lf 9003001981259928535060) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698127515) (lf 138550009159804) (lf 14698127515) (lf 14698127515)) (node (lf 12953559213) (lf 9150666016837537234984) (lf 12953559213) (lf 12953559213)) (node (lf 1990819) (lf 134153237332024) (lf 1990819) (lf 1990819)) (node (lf 17249050849) (lf 8117369126630537445418) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319069) (lf 1134992876326060048) (lf 1319069) (lf 1319069)) (node (lf 180326886834184) (lf 9150422825756193669166) (lf 180326886834184) (lf 180326886834184)) (node (lf 16040943819) (lf 7305541231908302716936) (lf 16040943819) (lf 16040943819)) (node (lf 3227955) (lf 990895279363031100) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 8633913991695816810658) (lf 8043537106642709839900) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 134704470319301) (lf 9298122896727891165262) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121147507) (lf 882782500026875916) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161240211) (lf 878307490923020316) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 1080958479844114472) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218709) (lf 9932890132) (lf 139103322218709) (lf 139103322218709)) (node (lf 139105067049149) (lf 120952453529636) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85837127663781805736230924) (lf 1116988373152940067) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564855) (lf 954863188104085558) (lf 1564855) (lf 1564855)) (node (lf 134155989721284) (lf 13154115652) (lf 134155989721284) (lf 134155989721284)) (node (lf 3318163) (lf 107764085456946) (lf 3318163) (lf 3318163))) (node (node (lf 10773348921001831055364) (lf 102266124582928) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8634058124478159274122) (lf 8265123225404600696878) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 765686710691774472) (lf 7584210991) (lf 7584210991)) (node (lf 3408193) (lf 990899677409542212) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 134154512400466) (lf 1204357)) (node (lf 8486322024707362447522) (lf 837769590141796368) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13893165199) (lf 7600923351756606799930) (lf 13893165199) (lf 13893165199)) (node (lf 16175194345) (lf 8117459179931387346952) (lf 16175194345) (lf 16175194345))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 7822203199355556839452) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 118211661586583) (lf 9298276029010826690656) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528306077753) (lf 9932406804) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691175955) (lf 1116985077504344104) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550665770) (lf 8855274917277769089064) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12987084341976450695200) (lf 120959097602084) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105595) (lf 990907372917112868) (lf 2105595) (lf 2105595))) (node (node (lf 778273) (lf 1116998268757762112) (lf 778273) (lf 778273)) (node (lf 1613893) (lf 1080977171810222158) (lf 1613893) (lf 1613893)) (node (lf 7584161895) (lf 990902975072010314) (lf 7584161895) (lf 7584161895)) (node (lf 3408159) (lf 13556596792) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999397) (lf 1008911876090232848) (lf 57728185999397) (lf 57728185999397)) (node (lf 102158438002440724053245970) (lf 7896134310629814681664) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16309182643) (lf 666609717912698892) (lf 16309182643) (lf 16309182643))) (node (node (lf 774704907278172292) (lf 107212852920336) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11289920813158002606098) (lf 8043645193033766928412) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956933029675210) (lf 105012755988492) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615707) (lf 108861583835156) (lf 8389615707) (lf 8389615707))) (node (node (lf 10738647188) (lf 116561320181844) (lf 10738647188) (lf 10738647188)) (node (lf 1548349) (lf 8265096200508301541416) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 105015306289202) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 8560136018197622521894) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564823) (lf 1135030264486920288) (lf 1564823) (lf 1564823)) (node (lf 118211393151111) (lf 6863008546213539004462) (lf 118211393151111) (lf 118211393151111)) (node (lf 1080992019110461608) (lf 884831) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3309867) (lf 8117450201319434911804) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764803079) (lf 3539297) (lf 4764803079) (lf 4764803079)) (node (lf 10994736881380117200906) (lf 1080987063388209168) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327672045651) (lf 9150593972437638709312) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662549) (lf 909804095509299212) (lf 16443662549) (lf 16443662549))) (node (node (lf 3422724115) (lf 119859854393360) (lf 3422724115) (lf 3422724115)) (node (lf 134153036513428) (lf 9298167905236374257692) (lf 134153036513428) (lf 134153036513428)) (node (lf 12839492374438441861204) (lf 76973062479884) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727732019261) (lf 909818389160312868) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14698111115) (lf 864786796906020910) (lf 14698111115) (lf 14698111115)) (node (lf 139101174472877) (lf 837765199745728558) (lf 139101174472877) (lf 139101174472877)) (node (lf 7852597349) (lf 12819333180) (lf 7852597349) (lf 7852597349)) (node (lf 17249018049) (lf 93465736577066) (lf 17249018049) (lf 17249018049))) (node (node (lf 1843361) (lf 837761893560287248) (lf 1843361) (lf 1843361)) (node (lf 58829979607051) (lf 7896071250339426730030) (lf 58829979607051) (lf 58829979607051)) (node (lf 15772246187) (lf 666607514057605128) (lf 15772246187) (lf 15772246187)) (node (lf 3424567) (lf 891820485607211076) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11342520453) (lf 3482023) (lf 11342520453) (lf 11342520453)) (node (lf 103915460059277) (lf 9297915703657241051164) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510330671253) (lf 8855401042256591503444) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798679) (lf 9002902897670079692812) (lf 7986798679) (lf 7986798679))) (node (node (lf 46731190509587) (lf 94569274605603) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107989974220161190) (lf 6862972514117985091624) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 139103322218653) (lf 1044940126843371540) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664395965) (lf 12616957988) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121508719730843) (lf 878307492667850806) (lf 121508719730843) (lf 121508719730843)) (node (lf 4362543137) (lf 1116992774689718326) (lf 4362543137) (lf 4362543137)) (node (lf 7047274535) (lf 1044942878508122180) (lf 7047274535) (lf 7047274535)) (node (lf 3244301) (lf 882808885621522488) (lf 3244301) (lf 3244301))) (node (node (lf 30239724216359) (lf 117659287601168) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832722117) (lf 9150666020136072118318) (lf 14832722117) (lf 14832722117)) (node (lf 7449731119) (lf 882780298319167496) (lf 7449731119) (lf 7449731119)) (node (lf 3547567) (lf 111063962566726) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3490127) (lf 14764834908) (lf 1204359)) (node (lf 1384489) (lf 1080963973643681808) (lf 1384489) (lf 1384489)) (node (lf 16175079631) (lf 8265006138411358617658) (lf 16175079631) (lf 16175079631)) (node (lf 7852679251) (lf 115457848393736) (lf 7852679251) (lf 7852679251))) (node (node (lf 9887580933094851559428) (lf 3506557) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7583686697) (lf 9150368772665060474908) (lf 7583686697) (lf 7583686697)) (node (lf 1108007568553853078) (lf 860264503768612872) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13872528070710259417144) (lf 7231871355800711905300) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1237127) (lf 107214062059566) (lf 1237127) (lf 1237127)) (node (lf 103916399648939) (lf 7822284270745919422504) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101304993) (lf 12818677796) (lf 15101304993) (lf 15101304993)) (node (lf 2105535) (lf 16375513124) (lf 2105535) (lf 2105535))) (node (node (lf 188431) (lf 963883583041880142) (lf 188431) (lf 188431)) (node (lf 15369674949) (lf 1080981569856733270) (lf 15369674949) (lf 15369674949)) (node (lf 66528037642281) (lf 14093639762) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178789) (lf 14093533240) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 2483200005) (lf 2483200005)) (node (lf 7046766601) (lf 954876376337989648) (lf 7046766601) (lf 7046766601)) (node (lf 133605092925651) (lf 7896161332227578953792) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727329415253) (lf 909804095509135372) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5301739535) (lf 95668450738192) (lf 5301739535) (lf 5301739535)) (node (lf 16308953267) (lf 9298023790048298139676) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956382669815962) (lf 882810539720867852) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599027) (lf 115458653700116) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269787) (lf 123156846370912) (lf 1269787) (lf 1269787)) (node (lf 68723839311901) (lf 8855401018067335692328) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876131) (lf 14966734898) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 882796793678037030) (lf 8658034801) (lf 8658034801))) (node (node (lf 8191210140627507527822) (lf 783712100156669968) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1035945575395639430) (lf 8855256906177794457646) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 16376389748) (lf 1925227) (lf 1925227)) (node (lf 3457327) (lf 111063291478076) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208302727) (lf 3309923) (lf 11208302727) (lf 11208302727)) (node (lf 102815948431499) (lf 1135039055815114768) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327135158293) (lf 9298276011418640646208) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712114405) (lf 76973062160396) (lf 16712114405) (lf 16712114405))) (node (node (lf 5570453523) (lf 131954482479120) (lf 5570453523) (lf 5570453523)) (node (lf 1499191) (lf 819749701456150568) (lf 1499191) (lf 1499191)) (node (lf 139103322218715) (lf 105013293023252) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329235005) (lf 11408850980) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 33537050976269) (lf 954858784151683107) (lf 33537050976269) (lf 33537050976269)) (node (lf 9298023808194401632412) (lf 963865989312331822) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7315693637) (lf 103361341546556) (lf 7315693637) (lf 7315693637)) (node (lf 9482761497348356702400) (lf 891806191956049962) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 319523) (lf 963862685005709328) (lf 319523) (lf 319523)) (node (lf 12175328519691862294538) (lf 9150449847353957941294) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314408036) (lf 8559955857719852957704) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359035) (lf 8117513256112264724548) (lf 3359035) (lf 3359035)))) (node (node (node (lf 5033271307) (lf 3277173) (lf 5033271307) (lf 5033271307)) (node (lf 103365704237196) (lf 864785696924631068) (lf 103365704237196) (lf 103365704237196)) (node (lf 990909030104334484) (lf 8855446078252865290324) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130791) (lf 120955675049996) (lf 16712130791) (lf 16712130791))) (node (node (lf 1243039678521843716) (lf 783718697226534947) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 35737953558569) (lf 8264925063722461151272) (lf 35737953558569) (lf 35737953558569)) (node (lf 9298167940976811344028) (lf 105014769303588) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1153060609606779068) (lf 1098981670956531748) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 121508719763613) (lf 963877535123947578) (lf 121508719763613) (lf 121508719763613)) (node (lf 1153027620231151776) (lf 1080966176693944378) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6912794663) (lf 1099000917779185732) (lf 6912794663) (lf 6912794663)) (node (lf 3375377) (lf 891820483057057848) (lf 3375377) (lf 3375377))) (node (node (lf 88859811120682653817520134) (lf 136350985551888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1810573) (lf 7822257256844736544822) (lf 1810573) (lf 1810573)) (node (lf 16175194287) (lf 74774038904840) (lf 16175194287) (lf 16175194287)) (node (lf 3293509) (lf 13288439878) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 286725) (lf 3457353) (lf 120959835799626) (lf 286725)) (node (lf 127005875314855) (lf 954858784151683088) (lf 127005875314855) (lf 127005875314855)) (node (lf 43435743043599) (lf 8855301946572114755638) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040714415) (lf 8117414143935113560072) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476770955) (lf 3408249) (lf 11476770955) (lf 11476770955)) (node (lf 7449468971) (lf 1008900885000749084) (lf 7449468971) (lf 7449468971)) (node (lf 1761367) (lf 9298276022413756923988) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 1098955282677858316) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286293) (lf 927848736896958504) (lf 1286293) (lf 1286293)) (node (lf 11511308769138242404392) (lf 7084369471799921393704) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1843423) (lf 122608700391460) (lf 1843423) (lf 1843423)) (node (lf 1056863) (lf 107759387836452) (lf 1056863) (lf 1056863))) (node (node (lf 8117288054694580748428) (lf 1008911880586788928) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 581699) (lf 981890283426496576) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 1044943978019749958) (lf 16040911047) (lf 16040911047)) (node (lf 3293461) (lf 1098986069003108408) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597579) (lf 3293523) (lf 1044956067077619804) (lf 1597579)) (node (lf 2751782921) (lf 1008908577555300368) (lf 2751782921) (lf 2751782921)) (node (lf 47834460741651) (lf 9150539925943575281722) (lf 47834460741651) (lf 47834460741651)) (node (lf 16846332147) (lf 8560280116893024223240) (lf 16846332147) (lf 16846332147))) (node (node (lf 95118293049483) (lf 3441023) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583834153) (lf 9150404801462079504412) (lf 7583834153) (lf 7583834153)) (node (lf 67626072629275) (lf 945860934235734024) (lf 67626072629275) (lf 67626072629275)) (node (lf 140754200477940) (lf 7305793440084505690132) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 12282159239) (lf 105564659515427) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109995) (lf 9150449844055423057960) (lf 138001260109995) (lf 138001260109995)) (node (lf 876647) (lf 1098969576328650790) (lf 876647) (lf 876647)) (node (lf 2023663) (lf 8117333095634495160358) (lf 2023663) (lf 2023663))) (node (node (lf 1564833) (lf 1080980466318344259) (lf 1564833) (lf 1564833)) (node (lf 5839118407) (lf 1135026964408533082) (lf 5839118407) (lf 5839118407)) (node (lf 132506789404841) (lf 1098993770618060882) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326245) (lf 884792) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 127554691580040) (lf 981901273039798288) (lf 127554691580040) (lf 127554691580040)) (node (lf 8929206034056162730178) (lf 9298113881832055013440) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13724936101522781798484) (lf 76973061996556) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13892706439) (lf 107214866432016) (lf 13892706439) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 8855392004271011168284) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605909) (lf 12818939916) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315707) (lf 9932996628) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361555) (lf 131954482970736) (lf 10537361555) (lf 10537361555)) (node (lf 12685107357) (lf 8855446054063609479208) (lf 12685107357) (lf 12685107357)) (node (lf 1990891) (lf 778296) (lf 1990891) (lf 1990891)) (node (lf 8657838145) (lf 127554489745446) (lf 8657838145) (lf 8657838145))) (node (node (lf 4362346513) (lf 1008892084880637968) (lf 4362346513) (lf 4362346513)) (node (lf 180326886850628) (lf 7896044228741662457902) (lf 180326886850628) (lf 180326886850628)) (node (lf 7449960523) (lf 5460866824533992112136) (lf 7449960523) (lf 7449960523)) (node (lf 3326257) (lf 12617351228) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13355901063) (lf 3244397) (lf 13355901063) (lf 13355901063)) (node (lf 129204361715851) (lf 6862945485923151052828) (lf 129204361715851) (lf 129204361715851)) (node (lf 12544308438262509879316) (lf 8043744299713359953998) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443547861) (lf 7305793435686459179020) (lf 16443547861) (lf 16443547861))) (node (node (lf 12013723795) (lf 107213927710748) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508503) (lf 963864889532268584) (lf 65424767508503) (lf 65424767508503)) (node (lf 14832853149) (lf 945860935041040404) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792886373586534460) (lf 108856349229092) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127537679366701088780) (lf 1080959579020197934) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516143) (lf 1135002775152721966) (lf 516143) (lf 516143)) (node (lf 16443580645) (lf 1004413780731969604) (lf 16443580645) (lf 16443580645)) (node (lf 3260675) (lf 11945836594) (lf 3260675) (lf 3260675))) (node (node (lf 1466531) (lf 1134999473395925008) (lf 1466531) (lf 1466531)) (node (lf 15772377291) (lf 9150539919346505515054) (lf 15772377291) (lf 15772377291)) (node (lf 1957999) (lf 747672312182259720) (lf 1957999) (lf 1957999)) (node (lf 3522875) (lf 13154222148) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260747) (lf 120960372670546) (lf 77978150488493595035746308)) (node (lf 127005338427527) (lf 1080959575597105168) (lf 127005338427527) (lf 127005338427527)) (node (lf 13893198023) (lf 9150539923744552026166) (lf 13893198023) (lf 13893198023)) (node (lf 7584194665) (lf 8117450172732132589576) (lf 7584194665) (lf 7584194665))) (node (node (lf 11476885643) (lf 3506553) (lf 11476885643) (lf 11476885643)) (node (lf 855780147877691534) (lf 6715398554930970476572) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12618104422856248672278) (lf 9298167939321234718810) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2039929) (lf 882786895388770324) (lf 2039929) (lf 2039929))) (node (node (lf 1745045) (lf 1080956277062172707) (lf 1745045) (lf 1745045)) (node (lf 33539064487979) (lf 9297978760649094119464) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843297) (lf 1564708) (lf 1843297) (lf 1843297)) (node (lf 974959) (lf 13556596772) (lf 974959) (lf 974959))) (node (node (lf 8117414157133615890572) (lf 1080969471201927232) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630403) (lf 1135012670757371968) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 13557555274) (lf 15503777959) (lf 15503777959)) (node (lf 3490077) (lf 1044943972181000248) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3408215) (lf 872488965) (lf 872488965)) (node (lf 3825541157) (lf 954868679756480528) (lf 3825541157) (lf 3825541157)) (node (lf 63228026183699) (lf 9298239979323086733370) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880243) (lf 7231790286609372577804) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537246853) (lf 107215269134371) (lf 10537246853) (lf 10537246853)) (node (lf 1466419) (lf 8855274910680699322396) (lf 1466419) (lf 1466419)) (node (lf 138003542139091) (lf 74774039224328) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056315) (lf 8560172037099036901396) (lf 2056315) (lf 2056315))) (node (node (lf 10805747849) (lf 113261241720910) (lf 10805747849) (lf 10805747849)) (node (lf 9224227824150620029082) (lf 8043708250025619996712) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876579) (lf 12819185706) (lf 876579) (lf 876579)) (node (lf 1958079) (lf 990883183661088806) (lf 1958079) (lf 1958079))) (node (node (lf 1564827) (lf 1135024766928781398) (lf 1564827) (lf 1564827)) (node (lf 5839052807) (lf 1117024660526923888) (lf 5839052807) (lf 5839052807)) (node (lf 136904835899561) (lf 15570821224) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162411) (lf 134148204101688) (lf 3162411) (lf 3162411)))) (node (node (node (lf 882786900221427845) (lf 3473761) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 10994520702000933650442) (lf 1080981565829988368) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8929206034056095482002) (lf 8855419045659984740416) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114419) (lf 747674511205515276) (lf 16712114419) (lf 16712114419))) (node (node (lf 1140957193) (lf 113260637044752) (lf 1140957193) (lf 1140957193)) (node (lf 16443220117) (lf 9150566931048665137180) (lf 16443220117) (lf 16443220117)) (node (lf 53332555767837) (lf 990868890211549196) (lf 53332555767837) (lf 53332555767837)) (node (lf 9298289549712696230074) (lf 91263223513124) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627475) (lf 138551552737404) (lf 12550627475) (lf 12550627475)) (node (lf 12953559197) (lf 9298239969427482083368) (lf 12953559197) (lf 12953559197)) (node (lf 8929278100447367282850) (lf 882810542942093372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050817) (lf 891806189405798442) (lf 17249050817) (lf 17249050817))) (node (node (lf 12953329821) (lf 94569274605584) (lf 12953329821) (lf 12953329821)) (node (lf 1663051) (lf 9297996778346138517550) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 76974940848136) (lf 16040943787) (lf 16040943787)) (node (lf 3277107) (lf 9003002003250161090620) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2751602697) (lf 3408241) (lf 2751602697) (lf 2751602697)) (node (lf 8633859947400709554314) (lf 8264898035527627112476) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 117112149942421) (lf 8265123242996786741326) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147495) (lf 108861046964236) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161436819) (lf 954870333855924252) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730988573316399126) (lf 1116987276863143976) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709890928797) (lf 14966489108) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224719069) (lf 127550328602660) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 86322065875085) (lf 1116988373153112110) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564847) (lf 963870387358842934) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 14966882372) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 108863597101106) (lf 3211529) (lf 3211529))) (node (node (lf 10773348921001831055364) (lf 105564659515408) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1663173) (lf 8855446057362144362542) (lf 1663173) (lf 1663173)) (node (lf 7449960527) (lf 9002776794681489833992) (lf 7449960527) (lf 7449960527)) (node (lf 3440961) (lf 9003002007648207601732) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335429) (lf 3408207) (lf 990907373990936658) (lf 1335429)) (node (lf 8486285992611741450374) (lf 864791188308672528) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781650092016033906830) (lf 7822284280641524072506) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952553) (lf 891787500258377736) (lf 17248952553) (lf 17248952553))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 8043564128240474112028) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553951430) (lf 9298276037806919712880) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13872528070710259515496) (lf 990873288056274964) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3691175943) (lf 1116985074618228776) (lf 3691175943) (lf 3691175943)) (node (lf 94905178124558541550665754) (lf 9150422822457658785832) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12987084341976450695200) (lf 120952655151140) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105591) (lf 14764703780) (lf 2105591) (lf 2105591))) (node (node (lf 221207) (lf 1116999922857476160) (lf 221207) (lf 221207)) (node (lf 6778691653) (lf 1117005968829251662) (lf 6778691653) (lf 6778691653)) (node (lf 8121032807) (lf 1044946177043005514) (lf 8121032807) (lf 8121032807)) (node (lf 3440927) (lf 990902974870536248) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409392645) (lf 3539287) (lf 1409392645) (lf 1409392645)) (node (lf 57727112224777) (lf 1080969471201902608) (lf 57727112224777) (lf 57727112224777)) (node (lf 102158438020455122562727954) (lf 8043708263219759530048) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9224480056519836713138) (lf 747674506507878412) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1171471) (lf 11544059920) (lf 1171471) (lf 1171471)) (node (lf 11289920815357025861650) (lf 8265006121918684200988) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8191345281055680184474) (lf 76972189581324) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615675) (lf 8117459186528457113620) (lf 8389615675) (lf 8389615675))) (node (node (lf 10067542152) (lf 117659288232022) (lf 10067542152) (lf 10067542152)) (node (lf 35738222026781) (lf 8855392010868080934952) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925349) (lf 882810542271004722) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 7748515307749944885286) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826967) (lf 1135039060579942512) (lf 1826967) (lf 1826967)) (node (lf 1035945575865442498) (lf 7084369475098456277038) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1117020816129425576) (lf 1826924) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3326251) (lf 8560172059089269456956) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4765048839) (lf 3162467) (lf 4765048839) (lf 4765048839)) (node (lf 102816082665643) (lf 1117015860944044048) (lf 102816082665643) (lf 102816082665643)) (node (lf 51132995624981) (lf 9298167925027583557696) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104933028069) (lf 9395699724) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570207763) (lf 123156241842192) (lf 5570207763) (lf 5570207763)) (node (lf 16376021140) (lf 9298239962830412316700) (lf 16376021140) (lf 16376021140)) (node (lf 12839366271999406669852) (lf 1098983321835044876) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926889558125) (lf 11140382756) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14698373275) (lf 864786790463569966) (lf 14698373275) (lf 14698373275)) (node (lf 12684992669) (lf 864786797510000686) (lf 12684992669) (lf 12684992669)) (node (lf 7047258181) (lf 14966816828) (lf 7047258181) (lf 7047258181)) (node (lf 17248952545) (lf 107763548586026) (lf 17248952545) (lf 17248952545))) (node (node (lf 15101075617) (lf 864783491727163408) (lf 15101075617) (lf 15101075617)) (node (lf 12175328519692063694914) (lf 8043645202929371578414) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1126030764498567338) (lf 7231790284410349322248) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3506487) (lf 9002902928456405270596) (lf 3506487) (lf 3506487)))) (node (node (node (lf 92368171745412) (lf 3506545) (lf 92368171745412) (lf 92368171745412)) (node (lf 103365704237196) (lf 783720903631814684) (lf 103365704237196) (lf 103365704237196)) (node (lf 134705007206549) (lf 8265123246295321624660) (lf 134705007206549) (lf 134705007206549)) (node (lf 7986798647) (lf 7748542315054057996300) (lf 7986798647) (lf 7986798647))) (node (node (lf 1243008891726479364) (lf 94569275613224) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1107989974220161174) (lf 7084333443002902364200) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980353237) (lf 1044916484390510612) (lf 16980353237) (lf 16980353237)) (node (lf 1153060609606975708) (lf 990895278289027108) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 88521223348365) (lf 963877534855512118) (lf 88521223348365) (lf 88521223348365)) (node (lf 8657575993) (lf 1135007173199233078) (lf 8657575993) (lf 8657575993)) (node (lf 7449927719) (lf 107764958199876) (lf 7449927719) (lf 7449927719)) (node (lf 3260685) (lf 891816085010481208) (lf 3260685) (lf 3260685))) (node (node (lf 56628540203047) (lf 119858310889488) (lf 56628540203047) (lf 56628540203047)) (node (lf 14832722061) (lf 9298239972726016966702) (lf 14832722061) (lf 14832722061)) (node (lf 16175194347) (lf 891787497708126216) (lf 16175194347) (lf 16175194347)) (node (lf 3178821) (lf 115462009143366) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335431) (lf 3539279) (lf 134155183489116) (lf 1335431)) (node (lf 2751782949) (lf 1116992771199516688) (lf 2751782949) (lf 2751782949)) (node (lf 1974497) (lf 8855301948771138011194) (lf 1974497) (lf 1974497)) (node (lf 7852679219) (lf 120955406614536) (lf 7852679219) (lf 7852679219))) (node (node (lf 1206973497100812292) (lf 3539325) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 4362461201) (lf 9297942725255005323292) (lf 4362461201) (lf 4362461201)) (node (lf 9076798001593970114710) (lf 860268901815189512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710125199416) (lf 7748380189865518874644) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1499287) (lf 100067102187574) (lf 1499287) (lf 1499287)) (node (lf 103916399648923) (lf 7896071247040891846696) (lf 103916399648923) (lf 103916399648923)) (node (lf 1153045214564941984) (lf 134153237332004) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056439) (lf 1044956066809085988) (lf 2056439) (lf 2056439))) (node (node (lf 86441664369572614215221262) (lf 1008919577168183374) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14295801989) (lf 1117010366875762774) (lf 14295801989) (lf 14295801989)) (node (lf 7584161833) (lf 14966997074) (lf 7584161833) (lf 7584161833)) (node (lf 3195173) (lf 990907372917112888) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999369) (lf 963883575726948368) (lf 57728185999369) (lf 57728185999369)) (node (lf 118211795902611) (lf 8043735284817523802176) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727597867109) (lf 945832893064970252) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5301985295) (lf 107214061027344) (lf 5301985295) (lf 5301985295)) (node (lf 12550824083) (lf 7896134290838605381660) (lf 12550824083) (lf 12550824083)) (node (lf 1810525) (lf 1004410478438940684) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 8117513229723985657876) (lf 16980599019) (lf 16980599019))) (node (node (lf 1946378259) (lf 123158389948512) (lf 1946378259) (lf 1946378259)) (node (lf 12953559227) (lf 9150548923247225389096) (lf 12953559227) (lf 12953559227)) (node (lf 1925351) (lf 1044940128856637490) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 108862791794726) (lf 8658034785) (lf 8658034785))) (node (node (lf 1318945) (lf 837755296490422288) (lf 1318945) (lf 1318945)) (node (lf 7047012421) (lf 9297978763947629002798) (lf 7047012421) (lf 7047012421)) (node (lf 7449976939) (lf 1044956072647655516) (lf 7449976939) (lf 7449976939)) (node (lf 3178801) (lf 8117477222917199183932) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13355786375) (lf 3342691) (lf 13355786375) (lf 13355786375)) (node (lf 129205167038635) (lf 1135043453861691408) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327672045637) (lf 7896161339924160348238) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712114389) (lf 1098955282677432332) (lf 16712114389) (lf 16712114389))) (node (node (lf 10134659219) (lf 136352529055760) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 837764099965665320) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709890977949) (lf 846758100181942292) (lf 123709890977949) (lf 123709890977949)) (node (lf 68726792364093) (lf 990885382684229668) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129237020685) (lf 954858784151855150) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564735) (lf 981880387821846574) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 1098983325056270396) (lf 7315693605) (lf 7315693605)) (node (lf 3162371) (lf 8117513241818613563434) (lf 3162371) (lf 3162371))) (node (node (lf 352291) (lf 981877083783626768) (lf 352291) (lf 352291)) (node (lf 99740291233317385788735498) (lf 9298023799943902789678) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1639371844329750628) (lf 74770549080072) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3391803) (lf 945863681135755332) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2885804043) (lf 3309941) (lf 2885804043) (lf 2885804043)) (node (lf 103365704237196) (lf 927836091707932700) (lf 103365704237196) (lf 103365704237196)) (node (lf 1098999269653364884) (lf 9150593983432754987092) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130775) (lf 127552744914956) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537312403) (lf 783718698635870248) (lf 10537312403) (lf 10537312403)) (node (lf 66524816023607) (lf 8855220874082240544808) (lf 66524816023607) (lf 66524816023607)) (node (lf 794719) (lf 105015306240036) (lf 794719) (lf 794719)) (node (lf 1139548161054572732) (lf 945863679390810148) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 103914386137229) (lf 927848738507571264) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231151776) (lf 1135009372222488634) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040927463) (lf 909835989198389318) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 945863679390810168) (lf 3457297) (lf 3457297))) (node (node (lf 100617059377319) (lf 138550008840208) (lf 100617059377319) (lf 100617059377319)) (node (lf 14832672909) (lf 8264979114614571089974) (lf 14832672909) (lf 14832672909)) (node (lf 16040943823) (lf 1098953083654176776) (lf 16040943823) (lf 16040943823)) (node (lf 3342661) (lf 134153707094086) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155655) (lf 3490121) (lf 127556905664586) (lf 155655)) (node (lf 127004935774343) (lf 963865983540641808) (lf 127004935774343) (lf 127004935774343)) (node (lf 12322848423038629232654) (lf 9298023804341949300790) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 8855513644349823500462) (lf 8560136001704948105224) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624254603) (lf 3424633) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 1080958479038808092) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 65426781003847) (lf 8265123247394833252438) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781943) (lf 747678904554389524) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295474325) (lf 954855485616750627) (lf 14295474325) (lf 14295474325)) (node (lf 1405189058262908968) (lf 7822239234749645635624) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1827035) (lf 111063492804644) (lf 1827035) (lf 1827035)) (node (lf 1007735) (lf 1098986069003108388) (lf 1007735) (lf 1007735))) (node (node (lf 8117414157133615939732) (lf 1008913531800387648) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 614467) (lf 1008911881190768704) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 108864469827654) (lf 16040911015) (lf 16040911015)) (node (lf 3326229) (lf 909835981346619448) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335443) (lf 3342675) (lf 9003056064037875679324) (lf 1335443)) (node (lf 7046766631) (lf 1080966172666970128) (lf 7046766631) (lf 7046766631)) (node (lf 63228026200147) (lf 9298113878533520130106) (lf 63228026200147) (lf 63228026200147)) (node (lf 16443662547) (lf 1044909887589253128) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537246859) (lf 3473791) (lf 10537246859) (lf 10537246859)) (node (lf 7583637521) (lf 7084387479601361141788) (lf 7583637521) (lf 7583637521)) (node (lf 104576584825608357357961242) (lf 9127583752) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905708437736) (lf 7748515297854340235284) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14429642887) (lf 105564660326464) (lf 14429642887) (lf 14429642887)) (node (lf 138001260044443) (lf 9298023796645367906344) (lf 138001260044443) (lf 138001260044443)) (node (lf 942183) (lf 882810541734133802) (lf 942183) (lf 942183)) (node (lf 2023647) (lf 846767993437749286) (lf 2023647) (lf 2023647))) (node (node (lf 1826977) (lf 1135023667417153620) (lf 1826977) (lf 1826977)) (node (lf 6912860231) (lf 1080987067414872160) (lf 6912860231) (lf 6912860231)) (node (lf 136904835915945) (lf 14765514844) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162407) (lf 16375513144) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 10000375941) (lf 10000375941)) (node (lf 127554691580040) (lf 1080980466318344208) (lf 127554691580040) (lf 127554691580040)) (node (lf 8043744303020015894674) (lf 8855401031261475225664) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13724936103172250566740) (lf 1098955282677268492) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13892968591) (lf 105564055535632) (lf 13892968591) (lf 13892968591)) (node (lf 12685041813) (lf 9150539909450900865052) (lf 12685041813) (lf 12685041813)) (node (lf 51133398294557) (lf 9396019212) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846250203) (lf 134150351650836) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361547) (lf 136350985551907) (lf 10537361547) (lf 10537361547)) (node (lf 16980091067) (lf 9150593959243499175976) (lf 16980091067) (lf 16980091067)) (node (lf 1925315) (lf 1826872) (lf 1925315) (lf 1925315)) (node (lf 17249050873) (lf 1044926380263669798) (lf 17249050873) (lf 17249050873))) (node (node (lf 6509830161) (lf 1080949679992307728) (lf 6509830161) (lf 6509830161)) (node (lf 180324605132808) (lf 8264979110216524578862) (lf 180324605132808) (lf 180324605132808)) (node (lf 8255266891) (lf 630578717038575624) (lf 8255266891) (lf 8255266891)) (node (lf 3162419) (lf 134153036005436) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13356032135) (lf 3260781) (lf 13356032135) (lf 13356032135)) (node (lf 129205167022219) (lf 7084306414808068325404) (lf 129205167022219) (lf 129205167022219)) (node (lf 134705007206611) (lf 8265105228598277226574) (lf 134705007206611) (lf 134705007206611)) (node (lf 9298276040563618513108) (lf 107761535320076) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14161207443) (lf 783715955829489692) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 981879288041783336) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103053766813) (lf 945837291984273428) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245789) (lf 111055640920100) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736280084) (lf 1080959575597277230) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581247) (lf 864791195556511798) (lf 1581247) (lf 1581247)) (node (lf 15638241477) (lf 945863686705791044) (lf 15638241477) (lf 15638241477)) (node (lf 3285391) (lf 103366038880306) (lf 3285391) (lf 3285391))) (node (node (lf 1315073083908046852) (lf 95669054717968) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 14698504331) (lf 9298113871936450363438) (lf 14698504331) (lf 14698504331)) (node (lf 7584211047) (lf 7231889363602151653384) (lf 7584211047) (lf 7584211047)) (node (lf 3350935) (lf 134153572876356) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 127557442535506) (lf 1106053)) (node (lf 127005875298439) (lf 1116988373152940048) (lf 127005875298439) (lf 127005875298439)) (node (lf 13893197967) (lf 9298113876334496874550) (lf 13893197967) (lf 13893197967)) (node (lf 8657969261) (lf 882780301003620360) (lf 8657969261) (lf 8657969261))) (node (node (lf 13624369291) (lf 3539321) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176664260774) (lf 6862972507520915324956) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12618104422856248573974) (lf 9298276025712291807322) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528440393785) (lf 909808493555646484) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14295474325) (lf 1080956277062393896) (lf 14295474325) (lf 14295474325)) (node (lf 33539064487963) (lf 7084387486198430908456) (lf 33539064487963) (lf 33539064487963)) (node (lf 1585337444088922204) (lf 778276) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 909407) (lf 1044946171204288548) (lf 909407) (lf 909407))) (node (node (lf 270359) (lf 1080971125838446656) (lf 270359) (lf 270359)) (node (lf 1663171) (lf 981897980007891022) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 13556768842) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522845) (lf 108858899480632) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 1409359877) (lf 1409359877)) (node (lf 2751766537) (lf 963875879145439248) (lf 2751766537) (lf 2751766537)) (node (lf 102158438020456222141603906) (lf 9298276008120105762874) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315731) (lf 7453151215494289850380) (lf 16846315731) (lf 16846315731))) (node (node (lf 11610988677) (lf 105564055560256) (lf 11610988677) (lf 11610988677)) (node (lf 11289668611578869858322) (lf 9150422815860589019164) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 121510733439131) (lf 1098983321566609416) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615731) (lf 882786898073387028) (lf 8389615731) (lf 8389615731))) (node (node (lf 87970997764232) (lf 113262785298510) (lf 87970997764232) (lf 87970997764232)) (node (lf 9224227824150619963546) (lf 8855364989270316662824) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942115) (lf 1044940128319766570) (lf 942115) (lf 942115)) (node (lf 9445859000902036996286) (lf 1044926379994841126) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826971) (lf 1008926174237950042) (lf 1826971) (lf 1826971)) (node (lf 98531217821735768159698950) (lf 1135039059036438640) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803241) (lf 15570108511) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195179) (lf 7305793462074738245692) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (node (lf 10994736881380318601250) (lf 1008926169741606928) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1744981) (lf 9298140903429819285568) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 765688906225369100) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10035172900632860393480) (lf 113262784528400) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12617924756) (lf 9298140883638609985564) (lf 12617924756) (lf 12617924756)) (node (lf 68725987057693) (lf 1044940126306500620) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 846767993437601828) (lf 2072701) (lf 2072701))) (node (node (lf 14698111123) (lf 837765199141748782) (lf 14698111123) (lf 14698111123)) (node (lf 16980123837) (lf 9298275998224501112872) (lf 16980123837) (lf 16980123837)) (node (lf 1876069) (lf 882808887433527356) (lf 1876069) (lf 1876069)) (node (lf 17249018097) (lf 11408965674) (lf 17249018097) (lf 17249018097))) (node (node (lf 15100813469) (lf 783718697226534928) (lf 15100813469) (lf 15100813469)) (node (lf 58829979639883) (lf 7600923345159537033262) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846250187) (lf 8559919828922833928200) (lf 16846250187) (lf 16846250187)) (node (lf 3326259) (lf 108864805060676) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9740061023700435124228) (lf 3441009) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8633913990596238000266) (lf 8855193845887406506012) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 134704470319253) (lf 8855419053356566134862) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121147479) (lf 8560181039900245147660) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 963877533110681628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 1135001675372658728) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980386013) (lf 990896931314827284) (lf 16980386013) (lf 16980386013)) (node (lf 141304224719037) (lf 7248216100) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121506572230805) (lf 1116999921649516590) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581121) (lf 1008906383632629814) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 990899682979577924) (lf 7449944167) (lf 7449944167)) (node (lf 3293449) (lf 115460666966066) (lf 3293449) (lf 3293449))) (node (node (lf 1315106069256880132) (lf 113261241024528) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1810635) (lf 9150593962542034059310) (lf 1810635) (lf 1810635)) (node (lf 7449927759) (lf 97865662087176) (lf 7449927759) (lf 7449927759)) (node (lf 3506497) (lf 1044942872938086468) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597573) (lf 3440975) (lf 9003002015344788996178) (lf 1597573)) (node (lf 8486322021408760414342) (lf 954863182198259728) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1843407) (lf 7896071256936496496698) (lf 1843407) (lf 1843407)) (node (lf 140753663541480) (lf 111059801817096) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 15944059559947) (lf 3391869) (lf 15944059559947) (lf 15944059559947)) (node (lf 4362461225) (lf 8264925057125391384604) (lf 4362461225) (lf 4362461225)) (node (lf 999917328870719638) (lf 1564767) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 13872528070710259515448) (lf 1044916484390027284) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5838921751) (lf 1135014319756378152) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 9297996775047603634216) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1585337444088922144) (lf 127550328660004) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105583) (lf 15570108452) (lf 2105583) (lf 2105583))) (node (node (lf 221199) (lf 1135012670153392192) (lf 221199) (lf 221199)) (node (lf 5704818693) (lf 1080980470345105492) (lf 5704818693) (lf 5704818693)) (node (lf 8121032805) (lf 111057922941002) (lf 8121032805) (lf 8121032805)) (node (lf 3490079) (lf 111057922768952) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 2483134469) (lf 2483134469)) (node (lf 3825541129) (lf 1116998268757737488) (lf 3825541129) (lf 3825541129)) (node (lf 102158438020456222074355730) (lf 8265069192104676802624) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2007157) (lf 76969572335628) (lf 2007157) (lf 2007157))) (node (node (lf 1140973575) (lf 11543273488) (lf 1140973575) (lf 1140973575)) (node (lf 12550856883) (lf 8855301932278463594524) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956933029675162) (lf 860280996711710732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255332443) (lf 8560181044298291658772) (lf 8255332443) (lf 8255332443))) (node (node (lf 10738647176) (lf 117660831809622) (lf 10738647176) (lf 10738647176)) (node (lf 68723839311931) (lf 9150539916047970631720) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990885) (lf 12819251250) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 107763280150566) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564815) (lf 756690501989793808) (lf 1564815) (lf 1564815)) (node (lf 963883583311200390) (lf 7822239238048180518958) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1117024664621465768) (lf 16376127604) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3359023) (lf 108864268189756) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9597689991) (lf 3228003) (lf 9597689991) (lf 9597689991)) (node (lf 96218878664843) (lf 1135030259721961488) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327135158341) (lf 9150666030031676768320) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980582645) (lf 990868890009927692) (lf 16980582645) (lf 16980582645))) (node (node (lf 5570224147) (lf 123158389325840) (lf 5570224147) (lf 5570224147)) (node (lf 134153036513428) (lf 9298275991627431346204) (lf 134153036513428) (lf 134153036513428)) (node (lf 123709890978005) (lf 105013292859412) (lf 123709890978005) (lf 123709890978005)) (node (lf 68727329366109) (lf 1044926379994693668) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8043618171440365453450) (lf 878307492130979886) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980091053) (lf 927837192293302318) (lf 16980091053) (lf 16980091053)) (node (lf 7047258149) (lf 990895278490615868) (lf 7047258149) (lf 7047258149)) (node (lf 17248952513) (lf 882798992701292586) (lf 17248952513) (lf 17248952513))) (node (node (lf 1335331) (lf 927833887449874448) (lf 1335331) (lf 1335331)) (node (lf 12175256455500754599946) (lf 8265006131814288850990) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727060930667) (lf 7305577260705321746440) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522871) (lf 111063828348996) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1138699) (lf 3178869) (lf 1138699) (lf 1138699)) (node (lf 12617883818) (lf 819749700650844188) (lf 12617883818) (lf 12617883818)) (node (lf 134704470204565) (lf 8855419056655101018196) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986667575) (lf 909804097791148044) (lf 7986667575) (lf 7986667575))) (node (node (lf 1243039678052057092) (lf 94569274826792) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1107989974220062870) (lf 7822203205952626606120) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832803997) (lf 81371108990996) (lf 14832803997) (lf 14832803997)) (node (lf 1153060609606975676) (lf 1044938474622779428) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 121506840682645) (lf 864793393975787578) (lf 121506840682645) (lf 121506840682645)) (node (lf 96718788228421268288241696) (lf 864793394579767354) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7986798663) (lf 122608700719172) (lf 7986798663) (lf 7986798663)) (node (lf 3293453) (lf 12616958008) (lf 3293453) (lf 3293453))) (node (node (lf 88859811120685952419553314) (lf 123156845821968) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1810629) (lf 9298276001523035996206) (lf 1810629) (lf 1810629)) (node (lf 16175194343) (lf 9127264264) (lf 16175194343) (lf 16175194343)) (node (lf 3227973) (lf 120959567364166) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597575) (lf 3162451) (lf 15570141288) (lf 1597575)) (node (lf 31338833174565) (lf 1135007169977434128) (lf 31338833174565) (lf 31338833174565)) (node (lf 16107962574) (lf 9150449853951027707962) (lf 16107962574) (lf 16107962574)) (node (lf 7986896979) (lf 127552476479496) (lf 7986896979) (lf 7986896979))) (node (node (lf 1206980094371930122) (lf 3359103) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 7583834159) (lf 6863008536317934354460) (lf 7583834159) (lf 7583834159)) (node (lf 1794139) (lf 105012487716872) (lf 1794139) (lf 1794139)) (node (lf 136905775554793) (lf 8117315071340380995604) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1761431) (lf 107214598930486) (lf 1761431) (lf 1761431)) (node (lf 103916399583387) (lf 8043645199630836695080) (lf 103916399583387) (lf 103916399583387)) (node (lf 843877) (lf 12819152934) (lf 843877) (lf 843877)) (node (lf 2056431) (lf 127550597431332) (lf 2056431) (lf 2056431))) (node (node (lf 1319067) (lf 981901280086278228) (lf 1319067) (lf 1319067)) (node (lf 15369543813) (lf 1135024765385277526) (lf 15369543813) (lf 15369543813)) (node (lf 8121032745) (lf 990907379560972370) (lf 8121032745) (lf 8121032745)) (node (lf 3227941) (lf 115455969345592) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3178845) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402121) (lf 981897974504865808) (lf 128104447402121) (lf 128104447402121)) (node (lf 133604958691475) (lf 8265096213702441074752) (lf 133604958691475) (lf 133604958691475)) (node (lf 68727597867093) (lf 9395535884) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745222795) (lf 100066497314832) (lf 11745222795) (lf 11745222795)) (node (lf 16308986035) (lf 8265069172313467502620) (lf 16308986035) (lf 16308986035)) (node (lf 53332555817045) (lf 891817738975625228) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599003) (lf 9002956945263654748180) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959660571) (lf 131952938975267) (lf 3959660571) (lf 3959660571)) (node (lf 106115557187757) (lf 8265123222106065813544) (lf 106115557187757) (lf 106115557187757)) (node (lf 1990887) (lf 107764957872184) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 8560199068592405823526) (lf 8658034753) (lf 8658034753))) (node (node (lf 2214830097) (lf 864776894657298448) (lf 2214830097) (lf 2214830097)) (node (lf 4765294601) (lf 7084387489496965791790) (lf 4765294601) (lf 4765294601)) (node (lf 8255283307) (lf 120953527591004) (lf 8255283307) (lf 8255283307)) (node (lf 3211569) (lf 115461338054716) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208351879) (lf 3211625) (lf 11208351879) (lf 11208351879)) (node (lf 129204227498123) (lf 774711505353768988) (lf 129204227498123) (lf 129204227498123)) (node (lf 51132995510293) (lf 8265096221399022469198) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664461525) (lf 103363488743436) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10403094675) (lf 138549404860432) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796951) (lf 864785697729937448) (lf 31339772796951) (lf 31339772796951)) (node (lf 14832853205) (lf 882810540257738772) (lf 14832853205) (lf 14832853205)) (node (lf 114852675792889672658419804) (lf 1044928579017981988) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51131384569877) (lf 1008901984982138926) (lf 51131384569877) (lf 51131384569877)) (node (lf 532543) (lf 1008901985586118702) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 891820491177246788) (lf 7852564549) (lf 7852564549)) (node (lf 3187075) (lf 120957688315946) (lf 3187075) (lf 3187075))) (node (node (lf 417827) (lf 1008898681950502928) (lf 417827) (lf 417827)) (node (lf 14698537163) (lf 8265069182209072152622) (lf 14698537163) (lf 14698537163)) (node (lf 1639378441600868458) (lf 9127100424) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3440955) (lf 9002956971651933814852) (lf 3440955) (lf 3440955)))) (node (node (node (lf 5033517067) (lf 3342709) (lf 5033517067) (lf 5033517067)) (node (lf 12617883788) (lf 954857689472204828) (lf 12617883788) (lf 12617883788)) (node (lf 1098995421161226388) (lf 9298167936022699835476) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130743) (lf 9396125708) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220755) (lf 864783491727163427) (lf 1220755) (lf 1220755)) (node (lf 66524279136297) (lf 9150368779262130241576) (lf 66524279136297) (lf 66524279136297)) (node (lf 778331) (lf 105015977410596) (lf 778331) (lf 778331)) (node (lf 1153060609204125884) (lf 13153894436) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 121508719730837) (lf 954870336271843392) (lf 121508719730837) (lf 121508719730837)) (node (lf 140750441922720) (lf 927847087897952320) (lf 140750441922720) (lf 140750441922720)) (node (lf 16577798375) (lf 13289119814) (lf 16577798375) (lf 16577798375)) (node (lf 3490065) (lf 13153894456) (lf 3490065) (lf 3490065))) (node (node (lf 96218610196615) (lf 819750793317302288) (lf 96218610196615) (lf 96218610196615)) (node (lf 120959836651660) (lf 9297996782744185028662) (lf 120959836651660) (lf 120959836651660)) (node (lf 16040943791) (lf 7231970428395444469768) (lf 16040943791) (lf 16040943791)) (node (lf 3227975) (lf 8560280150977884684358) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p31589 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14e484c8f7f008a00a40708f650c3a153c7d290af03d2038c7cd90ad08a63e8412583fd04f105e6774908f1f4e001484c8f7f1f4a14ec29c8045005203847b280d103b218742a790af03d21e6c3af87c7056a0c2c15982db10aa1eb40718f9b071214d4299826f1e9e170c18685311eee15cc0bc8f2b1caa086403c828104a107a60ec81e8a15f08c4774507f83b241fa856c7a10ece21ec32290ab8dae42a61fb8fa0a13717042ee50999dd200fc1c181d9211e3e9c2a7909b00863a8484c9074a1373ba401f81d9000a423c7d3854f0a7614e4014909721331fec3b587a32131425e1c1907507323a8422b80e31f3541462e185dc8f5f074409947a7839604ca0bcc17d0165001684d8fa5000a3ddc29d85351a86351c77480371caa1e9c7a7827302f209ba3d3d09b1dd2016c79582211f4a076c02e8f890ae2013c14187af20ad001602d8f2b044e153c8478fa7009e016c795805d1f1215c400d909b212e3d3c2e186d9000a1d7c82840058b8600040ed853b0a6e1e9c3d687c703f6094c00282db06160b147b2509780b63cac0ed854f1dd208847d2909703d1427e059816d02ea06ea84dc05b1e56426c84f50a7877a3dfa0bcc05900ae003c0bc831f037542968238860a1471fdc850c88110c905e60bc80b2a13f076c2a78ee9044207b284dcee9009e01747c4879b0ebe1e9c02d8f2b03b615c411081f9213642761418f4ea1373e9484bc5350a7601747c4857100b63cac3cd875f0f4e013c0ed822103f20a041388855070a423c2c8854f0ad6425c29885c107da3e4a84bc05900ae3e9c6a18d470c3a3d9418d832305b204b40dd508fa12e3ba42b48f7f007e07647d2854f0a7214cc1de83c31f1237dc02e83b9081a3e4c2e0908f213308c40f650978ad207ac7bf508fa11e3a842b48f7f0aca3e8c29d85390a66350c6a383bd07863e246fb805d0772010c2098029212b04b406e508f8f461dac3fd879b0ebe202477485691efe00fc1c185651f46153c29c8533211e3e4c1cc845f077a0f0c7d08f891bee01741dc840107b201ec849c3fb1ca9423e2b48f7f211e117c848c3ef1f41423e77485691efe00fc1c1854f0731422677480371f4e07642a781ef0706153c29c85370f361e8c3af876b10121fec1cc9075089e117422b8ea11f423e6c071844b093e12ac7c9807b0b820f6a83dc68902520bd20f5d07b1f2642243fd876b0f461fdc3b18773010e3954848854f00ee07ac04e507ba122153c83d87fb0ed61e8c84750919a86351c01c803d006639547508df720f3020c83c507b8706153c2998077004a006483d8fa70aca3e947d18ee90b820ef47c483b908020f64404875f0f362184817859d0bb941ee1c1854f0732113c29b80250042350c6a3907508ae3a847cd844b02a642447c483bf20f637dc83c8e54a123009429b80210896127c1c1854f0a6601dc00c83b908020f5c404875f0f36423e774908d83b207ba83dc3bf20f637da844c3830a9e14dc0128021010e395401c8399089e42247c483bd1f4615947d3845d08ae3e84845cf9b0956112a844c533004a006420683b8a10f202444887f4a10b1d8c432908083d7021c72a803901223d3c0ee908503d63ba2842c0190022086c03680751bed420e774907f806e07ba239cfa50b820e1c77485691f4e153c29b8077004a008483f8ea108e60fdc7d086d720ba21843af880907b6127c250844b1f3511ce7d285c1070e15a47d3854f08e611b47d08f9b0dae128482e904b07b541fe83f83f91ca9420630685dca0ff00ec2b48fa700ee0764838879f07ee1d8c7d0877320fb0574050507b82a6127c00c801100ea086c03b8d431a8e04b409581bb011602247c98f4f070e07742e4907b1efe41f42a78ee9006e0f6c0f5880911221e6a83ec153004a00441d083f708da12d283dc5c9070e086c1ed88090ebe1e6c774803903ba158c0f55079810241de096812b037541d62af803d08c60e62839c45b01aa03e2838c56103dd41be3448129093141b60e1819d0a261e444508846a0d70e2430d80d5086941a607c90678f421e0e4358782a0cb20244488770a0c71a7c350872ea0c3068c0d082930e4a0bda82fc5fb05251f4634d87d11142220a2f1c0850165177e2f185210bbd41762e085e081bf1b2419540dd81be03740dd429186da0a4237fc50b0c0a105237ec6fd0e261bfa82dc11d025d414e4488808800b00140019052a0b322443d65057800a00042e18250a0ab1b642f0485f823e06ea411c76710451d863b0885ea0a70c3430e82b48f9b1d9c3e647c99016220441047a98f52224c3e4505190c21782827c80f0f6541362f0904b9012224443047af8f5e07e2824c8930f510a361b6828c901f1dac40747af8f52224c3d7504791221e9a3e5c38b07411ec63e588810f614116426877d90e61df2821c123024e00a2820c125024200a281fc11b023200a21bec36706f940f6033821686830d040e6837ca0771f6c4508894a0731c6c38b8257052140de7bf84511f3540d60e5811d026d40ce0f0801f0a820862818c3bd07863842817c1d903d522f645e898f119625a61508956917b22f44b4829d11b540b614f902b8552280245ec29f055222f26e9c05f00c606ea6e3c29f0552283a6e2cdc71b8a00b40188e2a9b8b371c6e980371b89371e01780350076371a814c1c906ed) (ReplayFast.packedGroup 6 0xe1c1eb43db870e0f6a1eac38707a910d61c48434a24313f4289450f89fa143a288c4fd0a213cd60e48f349e030da478043a187160e821bfc1d506fd437e0f090dea173142485c50ed83c643b2868c36921a143961c890e4a23f071c28a50b38b9242ca106c0c30419420e3199082a0eb0e0c83a507f8aba41fa0c6c1cf0319021e02e808688e70d84239505f86da417a06fc36901bd0a3e1b6828e852b0db414a44158a161052134c1e304d109b60f1826c84d7078c13544b38a0e12ca1f5c38f07d50bce1b582f285ef0dac17b42f986d60be2222c39108890cc61b4833086570da4195432986d20ca210bc1e1042d084e0f082128433078410c426f83c609ba226c3910899111e1c884468423078410843bb871a0eea24ec5090939126e284849a8933142424c42f186d60bc217ac36b05e940e605f903886830da41a042c583ca0b12138c1e304e10ee61c683b8876b0e341da43b7871a0eda225c391089512562848494892f142424b437986ce0de228ec5050a3912ee28384ba896f141c25b44b58a0e12d225cc507097143761c890dca18f078c863506f8a1241ba83dc36b20f5447644c88970dc1446e02f82148f271e4c0ce50ef823e43bc098483390a220ca3e9c8890fa544662fd8616a22f07341be511583a20df235dc1e50d821aec1625113818602fc01451118a82007c10a510f86d619fc08e82f49e6b13f43a285129d3b3a7422d84571d513a7675d84631fb111261c884489d373a6c74e84631e693a6e22d84571d3544360e08335221704fc0b34fdb88b63f6a884c13f0a023c4c21188371072228444c8789105a059c0c7848ca20f1cf426690170386214c882c1670f1f1fcc3c74f1382861ae421184a69e031b041954efd9e263bf474684551e01145e27e8516874301141d051038b0616d2880c5f70bea153287fc36b023a0bc287ec1c3099a43ee27e873d0a2643e634a90f79096221e4448886a02f13f40e184cd0a253fb67658fed08b2405a87ac7150e3a1bd2224c633089143ce0a380a5030543c63a486f6a1df142440490df0d0a126a224c0ed089143b61c785d30a990cb61b4832ca1d7170c03c853104a221743dac7e70f6943a686b90e7839606a40c350e581c6112a871d0db21bd438678884511dfd437e02d8216a1bb141c2848444a1b7162c2c3872e8567077c15950d988b2382a86bc1cb025d43561508bdaa1a70e440718448a1a31b041964f139e263a442288e949e27117c22c8f12846b1d2411a50cf872211223b7c8450edd433608e82f6a1970e342c083b8a19307842c1821286f70d9c0e8834f06f50cbe1b4832ea18f174c048826e85270db414950c586ce07341bc424d83ba01e412650c3851e430630185ff0a9942fe85f8fe307823f3a85fc3c3077e3fe21bfc75906fd42f638e87130d5142ee39a86e0a173047c24c50b7807242c285ac19f035204c2859c1dd00fe094a858c55b07311fee42287faa15b067c0d48136a157035401d845b20e242a683380f68f0b21143c247878fce1e1a404c58d10110836391871f041a0a5284cc75903aa0df284bc73906ed145627e87410a2941562ac9054a11f41643cd5089909e1d1c3974ff180fe09423e3c8910f8d3c1e14d82a5140504e609c85610aba3fc209ccf050ab23c1a09ac135034204e2841c0ed08990ba61b182e88f6f22843db503d89fa14540b28f6590921e2e44c878a90cb047c09b484f8d7a1aec2a6421583c20852404c1e120791db61b3837e8ed7050425447638fde1d7e428884e89db011c06e802888e71ae40a18314846b17d4397418d8a0a13b428e418b8316067c0c641ed8aae07b20f5c79d11261db2002c54f000a3e8c2b38ee91efe076401f81ef000a3e8c2b28fa70f461dac3fd87631eee08d47b2861d0f361d7c40487c70ace3dfc7d290891caa0e0c774803f03b2153c29d85390a6e14d41cc909703d6113c22b84731f363e4c22585c1093e0f6c004807f056a3d3c185827304dd1d8e3d1876b0ff61e7c3b18865000a3e8c2b38f7f07063ba401f85651f4e3e942a786d90732178423985c11f2508d60028fa30ace3dfc2b283831f4e41d41638ea0800b00146fb8ee9046a42648418f930a9e3e942e0902f0f3e1d8c432908f0c1a176a847d0a91f4a423c8558fa6a15300143d6c7ad1bed1aae360872e8d4f1aac38a86a6a13300c477450958e921bd2841d08321170fb47bf5085a1421e7a841c005078637da239c46308ba115c7508fa11f36038c23947ad87863dfa3b3c6d70bc111ce29c8537089e115c84540059f4a001477440878a7214cc1dc4005800a423c2c8856b08e6021a1f9c53110c2224442a4087800a3e4c0438e5501223d3c2e181d90a9e420c0bcd0850f3d00168478fa7000a14ec29c8ee921323dfc022802907e608c40bc43f38c3618747cd80ed1ec905e677481791d4200ec8478fa703b2153c0f687a10ece21ec84c8f7f1f4a42a436b84610c8905e6002853b0a72423c7d38ee921323dfc022802901a207642a7853501c23d9430e90af03d21e6c3af87c7056a0c2c0bc8f4f04e20fcc3d68f2a87e7423c7d380051dd214ec29c90991efe011401480e11eca076430e854f1f4a42bc0f4879b0ebe038c7cd90ad08a63e8442a83890ae614c42e083f31f251eb66a18d47051242520bcc1791dd2423c7d380050a76)) (q (ReplayFast.packedGroup 6 0x1472911c751244313a428e521f8e8a48760e38516a43719dc08b82eaa4330ce45bd5217899e05a290ac7dd113d484e3d28798a423133c59c520f8ea61db28aac33922a908ee907823b045e3bb2907cdf904623772906d04100520ae417a44ed810a078c276520ba07e04ba904c4c9098e31fa899d1332241481e7fb8fe1077a4062902c15f02c238c25d2cfb71f620ef47e14a8395062e942618a8a950713042678a82a40708b411c8f16a14f3e8c8538f88a40304a424e51ff8cde1a5a8fec0eb01ce06ea8fdd159023a0b1c09951f98eae1db28fbc34d218947d626483daa3e705241a28182a3e3052419751ef820e04c289dc0c12275474608b91d0a2a71f743f545b98d72454a2dbc5b70a6616e28f6c0c304120a4a085c101021600a28f5c041016547a621c8498a3ab18148ea42f9851a06c417c51e78d661b8a8e4d1c902cd479620491e3903221328f0c0b10305477e094849aa3bb047c24d51db854e2bb2871d12121c61b828ecd1130525475e1c8838f096947560638292a3a705240c351d18cee0ba28e7c3e702a612e2861d0c3026e04d4085903ea18701c4039903f218600a28e6d16b102d20763ca881ca3771db438a87172375472e44e8168a3931e343f147b98fba1ee28aac13f0d6a45540b451c789b214728e2c0470bc5470e02380b2a383095c14851bf86c21f6c3b4831502220ab417a51bd87de12ea8ddc1fd052606c417b51b9887241ba8dbc58d00ce0eea8bec33f22f946d612a9127818e449a8d9c00d0f6546c6302841ea35f010c84f8028a35b438c89051418d7e45028d5c78b02d146a608e8132a34f11dc3e544dd829613740c451a582aa0cb28c0c839109145f68c0825506fa067c0d1917ca3471d7c8905179827e45e28d0c145028e00a28bcc33922f1467e38a871d0df546763bc8868a3371a04397462d8c5a1cba8ccc75706f9465e89183fea32b1fbc3af8516a327174413851918e3a12628c7c6bf09b61bea8c6c13f066a05a28c5c803079146260df906d230f0ce42f851858e6e44828c1c74d2229460612a87130e2e0cbc0d59156a2ff13bc37d517da2ae45ee38f832ea2f31ad418b51778ad21f2a42fc50910bd45d643d87eaa2e7145c1e59171900a21328b7c10301fa00a28b6c81b10b945ae417848ea26f02d40cb9136a2d31d844315167851a0a4c2ff826ea2cb06c4097516384b217528b0d04105ed457e05e840aa2bb1b2c25d515b874a19d633b8117091d17c635a813f06c2133c39b81c309fa211c42487db0f1621ec18b831502ce05a437186e1207a01e42e1861d01a6177443090590f8e215412882b30cea17c442c5159823a0bd28abc25505214556371889d8f1e22728a9c143095145461388278a29f092c13c514d80b608528a5c583042945260a584b8a28f17a42045145828213248a1c6b3095145061ef84b8a27f41fc89ed0850bc144d60e19134a2770f8c049513982aa1b2c25c5137862e092c1485135a23e44ce7b28168a26317a41d2840aa25f0e941e4512da13e01d2895c1410d66108c25351298bf60a42893c605052144960e9851ca213160c86f50ef8d66129a875c1b1026d438e43d884886ff0d9c1bf50cd8f6a1e62861c101026542c642c8846a1571da4423509f80ae01640dd509783a21db2838c19d10b91dae359876aa0db1cdc2679120a0c317ec14747e58fca214a81ec6e10ab21b8a814c4c722113fc6023909e9e2707748754f0789fa41b2455c1e121dd22a61b590cc914f0db486148a583c2438a450c1c32079144e39e85128ecf15643b3489989fe3c4a11ac6bd0469225e1538f0691270d7c84b489183b242aa444c383216122062e48ff08ed713fc3b54873834a4182428c03b20e121162b0908c83db07640f6483b808201d2157c1df055d079e0ec81e6849f0774127425383ba094a128c1dd04a10f761c383dc85d70d8c17541fb83b607ea0fbc1db03ed07e60ed81f887b30e1c1ec42ed86c60bb2189c36106250a1e1b28286856b077c15a42b183be0ac23f9c35f20510dde1af837687330e0c1cc4433871210ca1d7c385075d10be1c4842e886f0e2421b4431871210c2254c4ff0951102628184088f2b1fcc3ca47f18fe61fc23f2c7f30fc91f5e3f987d6833b21440ce482990a220a23c6c8510f19206e428881a900f214441d477f90a21dfa3f3c851100d1f163f387c48f4b1f9c3d247798fce1de23e7c7e70f9d0036422800c8eef21143bb4825908a2092438c87310e120664398818900b21cc40247bb90e61eea417c889105d200e444880290f7226444b4839913220e23eec8990fb9216645088588ed322843b44837914220da415c8a11055204e45088128fb722843ed486b90d621ea421c86b10851f6643587d890832204420480b9102202a3e0c8810f811dce44087728f7f224c3df4855912221523aec8910eb9207e448881e8e23229c38848a391561c4244fc8a30e212176454871090b722943884859913e1c42298c8590a61215e42b853090ab2154298479990ba14c23cbc85b0a6106763cb819c8f2b1e640ce47918f2a06723b4c791033900363b4800c8ecb1d94006475d8eba0032891c40d07d507be0ec855903dd0c661b0831886230d84188431586c20c5218bc361062d129e27f84a6891b1404246448f8a02123a203c503080d102e281840a87af) (ReplayFast.packedGroup 6 0x34c41cc87fd0f4a00fc652902e9a6311646cc4ce58732428c2ee4cdb99ca336a677c457073133960bc821f007e40bc3d187fb24de33941cc845107f633ba66fc7fb20e9329610e817883db21140f68d731976329466f4cf9843e419a028c05100dd329601d8179043a3294817879f214233e4693827319e635346ba85bb1a3f178436e83fb1add33e60bc821d007649bc6b38ca5205e1e8443587a30f0a1e6c40f905901aa076c12582831102358467c845b0c3641cc322843509920fd46b74cf99af232be1648276994b05e410e836b06da0d9c9318d270506279c56c8b5516a20aa45b085af16c60bf469f484583da4a642a282c7108a32ec69f8cf31a4e35346528cf304ed32960bc836d06ce0a0c1b88b54908b05e401f884510fe1e9464ec21d205d211601f82cb24de05e44228cc319aa32e422b8cae908b0b1c94c85370a8a14fc165926f055a329464e868d19e633e401f8d1f108933e601f81791b8634cc6ae8d31043e40bc3cf87c10b6218241b88283055533ce1b4836d2521327693782cb194a00fc0bc8c9d195f087c64f4ca59b6e115c6cc4c9f9a3e40ba64ed2990c320ab4699864324de0ab469984571a8107b69378179044233cc01f8c9d05964a6430c81ed0f4221ac67c83c3194a32bc64f8d4988ae190a67cc3bd0b2205e40f8824319f134f6349864299f3010c03a805d1afd327667981790b2249bc0f8836906d634f46728cb11ab2115c67c8629058a004c00d83c31a9232726accd59078632726acc1790b2207c41b4836b0082356467c8629058a006c6a44d59a4de339430d803f02f208840f687a110d6190c3498cda9a7b33cc01f8179044207b43d187fb20ea00fc0bc822103da49bc69e8da50026006c6ac83c3194935662c8817903e2352612180749a7b1e8c3fd8d2b88b20e6268fd2750f4533ce0bc822103d21e743b08d750c1a05e42b982210b2207c4396871b06ce16846798d790592353469f861704860dc45914cf38d2634fa667c5c30ecd32de03d84a107b532ae29f8218993700841624c998f4a07a230fc1e90adb42142ee41799a3e4a140bc92810e5a06dc38d81a50c2e0fb41fb84150a3a107a0bccc991a1a15b42ab908d1a1a15b42ab8d1f250a1e7c850861f077a361c93581791a55187e3cf90a10c3d326668f856d1a1a155c64d9251043632640f44c9b9a1a00c401b803f0ada4a9c64d4c999a1a00dc01f856d0f3e428430f83f9196e334230fcd0d0ada155c6ba90810b86170494f456d9a1a4a042b68cf3007e00dc6b983f9199d15b668f836b06da32ac02d82190ada34349408dc10aba076495492851b0a0e14928821b03d21e6c42a879f2142178435785dd0c16183c29f853d1a9232640d9836906ba1ca41b38d3d24de0b1424e8da30042186c30f82711b86228c16487d704ee35641b88b831a5f2d9c08b82ec99e74a046e092a91a1a157468f8cab24a2086c0f4879f2142178436787a30f0a0dac1b6805b043215b40ec92851b0a0e143cd88550a7e14cc0d9871b0e5218743108dc31b46126c3548d7d0cce33cc22780d301ed32ae9408cab25460fe49408dc12502333c6868cab006215749548d2f1b2a01ec956879b0f461e7c829877721420f6c05085e1099236f41fb92a3a54635ca956d07f1a1934be9408d0d199e15746558031251634bc956822f205d4ab603c87a30eee4aae066809ca553170c2e08d2f2516365265bd26b0b86170465b52a79a3e4a141fc92a699830fd46834cb7996e4a2c66052a799420f046af52a58c4e433a940c36b1a3e0db486481b3034a08fc09b4d4b8dba4a02699cd4b059634ca951cd1f250a0efc6bf52a18a8a09c26d2c36906d649bc16286291b4933f606980d519fa49bc685529f9a4e4a2c6b0529d95b20a7456f529b8ec2168294cc36906d64a5e07082c4a52b0aa41508bd0981b0bec6064c9f995e1a4c64f4d7d81c611bc8674d2b9afa170c9458d2aa52709c413b5291810a09c2947c079013935f694283bd1af905e62e0803f02f24232946c53d04314a2e1b4836d2513174c0488270a50f1e6c0f4528586d60db4941c58d00ce0862940c55d211a421482e527f807e158c1cc87fd0f4a423293ec07b24e549ee02e83baa4f301fc2e483daa4ef01ec05052758ff60e62854d0a9211949ce3d18777014149c63138666a4df0da41b5926d81da18cc162514f812a453a3d8c0010006094c3d882b4a4c70da41b69262a4d7154484052698ece4674050526780f202823b9c7730f3d469e02591a6a4cb159c3e55263810a09a2930c60d03d21e7c3ce90a10ec2177429285a0a4bf00ec833c0f720ce40ba92ec5810775469e2b491a6a4b7012c3e552598ad20e8292bc5670741495631390e4a4a70434099525186d60db4927c05b042149361b086b510b147860d181ab23c1492e0f181e1051d49263ab9096a48f1d3c2d786168c5b18c431652458d6a1b8a921c2c101de189c16a51c18052444c8e052418076079a91fc29105260964100854ca47b074c08f851d0e2a126a91dc66f0d2948e61fd827ea46f047c09851e58e2a1c9430b4831838e02ec8f285168e0702ec418882b1032211c2058703243948d60e88378a467055436584b6a1c71cdc87152318ea21a92917c751244948b609f922b8d6a0c52914c4ef0e960d2437d52278e6e13048905225839e))) (q (q (ReplayFast.packedGroup 6 0x1a945d646d38e2e445438f8ef30da6159437b8d191e3b2e3476fc2a913f934c685185169a33159436c8f1a8da73bcc38b91150e3e3bb41b886d31a622e32369ceed06e2183c38b91150da61b7436c8f1d1e420fdc1fd83ef1e06390c78780391dbe090c32d8b8b1a320a844f64d199a32345c2f28b5503fa2d9c8f8c67121b93b7e8f88adf1ab2088c14d87711dae416497792df1dbd4c1e0fe88a8a60b1ddc6ac5303854e26e2051c6710d35027e0518001013d4c0602e90caa5db47c44f682a5139947c615382a915bd3c2e87b851690e3213443886109df33be43068717222a16445c48f0b26023b8498182490486016c299871f0e2e19849768baf222e086419d828b23e22a1a981c717222a2e249808ee10b221c7c3958aeb044e08ec76688a525db14d438b8661222e0adc97653018b2208e457582430cb62eb497fc2fd16e207f497ec9f924030a745b04f0b8c1a1c5c88a8b890b221c7c39286f70d462ebc5d68f0b06e21b647784f0b9df61a4c7704ef98e2e44542c88ef91dde08e41b88adf0492021c78592010ad20ef478252019dde164438b87251e461a8c90052fb8516181a97ccadf15de0cdc56e52f780ba0ee297ac4112591021e2088086a5df14d429992eea5e70a8c5c4521990b2220c34b5117975e2dec90c8337222e2e22978c6d9175d4bbe1458215003209b2976c71f06560cb4145808d04d94ac64dc89eb067227f2940c71f0e2e34c290cca8724322eba91fc3892501187e2ae861e8f6318843d84d7f806e35fa8e0d24b238134f6860923e8aa7154c69e5251897e4ac2695c03d1a55359e01b8d669b7b1ccc6de52178386485a452d25111494b060e192c0a5d700dc81752e9807640ba355c3690d554b9e01c8398a5cb156c82e520989864822895c4c72255144e27e8512a58b04949624da38ad2368a67fc03f19fd48b619c922ca4531b0491444dd839e1372971c1c320d945062719140a5c3074c43250b7870642da440c1dd110121460ec88508fe71d143f9525588de49521bdc74d06f523d6493829711e9378611d822d0472378296fc0790b8609428b3d16704d1477e34491dea5bb15f42bf872ea5b707643ae879b03cd4b6633882e8a5af095482452d5810a020414852d3a242478c20551ef839647ba968c5410a7216c2967c065076d4b360d481a103094b2e27b84e508954b262c283b8a58f01840dd52c584060bda961c06b046e08ea7eac0bb080d3f4e7e98fd50dae3f42960c4c322414afe4208820a57b17f42a652bb817617a420552b983aa1d6428e52b78c52199a95ac753212d4ace32e86a6a56322648c08510a55f070c0b352ad838605a28c6c1c123194aa639e91fea54f1874159417d82fa021413991c2a0d300ec834902ea09b035492f4d85a09a2b0a65bc4a11b0a32da951c5910c2d4a7e3d1878501e94a660be91c2a50b0a4410c528181b618843e7507588ce41d293ac61b0c85489660e82a1177d48063498b8aa3671f1c158417f82fe14142838475080910b63ae842d10a945b68b6840a903b207420450dd8d2a221c42d50a3a1ee1a6a838c82f0f2131fe84388888eeb1424285906681f702843ba878301f5121e2828507159231e42618c7e87d702442e983ea880b1bcc27d44038912121c202840320e1327e01f8c9ea1070bd417b82bb040a1532840d0810a0a142c20f50818e561c6430b50758c4e4372839c3912105419e02e83b68dcb1cdc37244f38e9613cc912504d95922b062608ac0a0931b2c0aa832e9b871704672c55b19c937060f082429b7b13f4265863f0a2643dc34b4da5868e43426d1c46b074136563a786a88d571d243554d8780aa07e205bc0b70339361629484349aff41a483f4d7d8f4a41fa6b7c6bf0965359e0ad90692119357613c827f068609c26acc07b0139350603d85c107b121de43b88269a671c7438a8d318cc21bda68ec6892401346e03d85c1209a0f6267fc0370062372267ec25b02a20ca23d8c0db056a07dc84642538f62148c0f4879b20b21f1c12947b185621ec43e687a103cd0abe824879c84a70ac415785290012094a28fc73f06ee335c34b41f78f8e1e6a0f6c1ed0f3640bc291851f05661ea40fb41eda08e1f1c0f64cb99972349a67dc7690fd133e689e902e99e709cc9314cdb81b6336a66fc563007e423266dc6210869335e3f8888e998321ac43347cf856a1f3c3cc4cb9850605e2659c33b16f9329636785e097ff01c41204a9f8a6a1514333487d86d20dac1b38bf917fe0cec54f48798b861782293c0f1108907b60fb85270565013e0f6804f1a3a0b2c422c1b3034a04ca027c1ed1a022114659804f2532335c01e836906d60b14068926f1a16115c65248778f0e03da027cd1b0a8a33cc67d926f1a16115c30d81790b86013c0048cfd19ae0b1c67f86d90c8a21dc82c818185060942027c54519e633ec2e1926f1a16115c30d804f19ae0b1c67f86d90c8a21e48509054809f49bc68584570c36337c43e86450d9e03c42a282c10a9207940d98369034a0d9c36c86d719fe344c0c0835b0152013c020812e809f05e46798cfb050600f41c181db0052013c660807f23662202658d04703f1329607b87830ff241d2422c1ed1a02156c68d41ed83da158c2ae8d7483db49bc0bc884503da00fc6528cc31962035422c8cf91971329666d803f24de) (ReplayFast.packedGroup 6 0x1e6431c86af0cd6349486e47739df2181420f86d31e3a1dcc98790b709d23f4a3b9c63f1ff914ae77c860526960a0429583a9074e4a3c724452b9df218147328e73083e1b4c99e927e849b01f4299800b1df2181497b854f049a15a4121860d1df218149a5828104361c5c39281fd05161a8c9a493090ee6423c737852b1cb11dce7a88f590a570bf420f83f7074a48f45c1424d80fa090c2a7821b0c1a14ac126879a8a5740bc975803f1cd10936306852b1df20a0482c92df049914ae77c828b1ec109363068e7c80fb14cc0058ef90c0a4bdc035821b0a9e179403e85910aca159c2d6823f26121cec308886f10060f249438ef90c0a4d2c140824d006e40bc3d187fb03f23be43028f3b083e1b4c78e424d9c9a07e4738407d801601ac03e83930ad20932127ccb10f35093638b85e50e4a1a8c984873b0b3218441e587e710e901f6005854f00fa090a0fcc3a9074e07e2043cfe5077a3fea028c08700a101f677c860526960a0410d85e500b607f414592c92692014401b902f00fa01e43cd407d9ec63d5c1de8f5a80f3416401b902f0f461ddc1b1850303b2220403c824d24ce1dcc128813f037e02ec295881d022604543ae40519d064cdc735400b80a2153c10d82490ace33fc81787a30ff61dbc3cd85ad26121cec2b28ef90c0a4d2c14081d90a66179420f86d31e3a175c005807d048227b477c821b03fa0a2c2089349049e0bf403780531e9901f62d693091df2181403e8240849f37b44448de680fb0aa49a58ef903fa4d2433892e11c322e0c40b8117074a45aa005d0590a062204128824f001601f41b086b508122064388866b0cda2152444c63f1111014612485911df218142f285ad26121cec30888751036153c10d856719fe40bc3d187fb0ede1e6c82390590aca4d2c299841f0da63c747138de525fe3cec0288e0f269e38a279dcf3b1e924d3e31f83989bcb0a0495d83a307520e9c0fc933f1bc9389e2c8873b0c2221d440d934b1df20a0412588811c4e102405a828ca11f4bac84792dea6972dfc15489ee9c4f3be410d81fd26924b8470c89ed0ee60bf472d4e1985522dfc9a58b829c2b00dc817879b20b21dcc0668e271c2a0ef44408e0f07da38626e8ce831ba20f0473847d1a6621f429a6c73d208937966f5828b1bc94d2e1d292baa0af170c2ee886110d241643d29057205d4cf631f8f1ca5ff0a2c99e47d1812a179439287d100d64bfc5c489f9053a07145b08605172602ec067877b1026102c1d183a523ba2e6a822c1c70a2e361e82280ce9a6315ec6c347d1a6664bfc5c489f9053a07145b08249048216442d681f103fa2eb45b8873f0ce20bf46988ba725c22e6c3e8921aa5ff1c5c77c8605083e074c97f534996ce0aa44f453478f7e1e74817534583820cec44947eb90721faa9a1c63b10a94a3e0fc9287a08e4a1a3b9c037251e1dcc81751e78282472c8f353419c424cfe7f283bf1ff54cf62088deb1eae0efc7ad533b855a474299cc4ef175d4cde1de8e70a66b12f41ff416b899e4b8c7b2816aa6674bb4998c717212d4c0e231927ea5e74c0c52f4ad995b22bac4fc829916c14bb69768aeb25e627e2997c3b901860a32996cc8118820bf4605532b86360b5298bcb2305fa2c2a76bc23904463b5a98ac063042d4c4e1cd856aa5ff107c1fd851ca5871cf4698518b80ce0852818cddf044a3b52772c6711b791dfe70f90311c151b4e38f8717262d08ee369918b0e2e08ec98845f1859215aa11dc5f104760ccc3929321175a1cfc3bf8591047e22a44fc8b71038a0bf43388ddd86ee1fb4443869a8eff0ccc11d85f126422eb439f835f00d624fc4a1854f0bca090c4fc829d038a2d8430281fd17262dc428182fd0ce23bbc77683770fde1fa43bf881b262a21622f8caeb0e2e17c45d69313175a2bac2db859f1dd917c638b87251dca1c5c392865b0d4508ee49f8943066614cc11d8249048216b42b38bad1bba4bfc5c4837f067a0d3c1a68ba713f22dec5d78a870e7a17c490e4ddd8822377211dcaeb0e2e4b0c5d693130b6e08ea961c7170e4a3784772c5650d4937869618de09dc712f437a4ddd9dc63b946ee4ad995b20a6c15389e695b327341508ad88823104403383b8a6531fb43e9921aa3171c5c84b918aa6470b2417a518b8e4a4bb499093230b223ba4994823f26123be4302932b00e2432c0358b7f13da462c1d291dd1705462e95d918b102d4cae15482fd115227a2994d2ed26463be412085670c0a07fc86593279bbe3bfc1df8f08a64b0e94897848f10562002772c3bf1dc94c8e99093090b323c5a990c7170e4a196c2d686a2a2e34c84570488ba2e2145a402c80511150c7e18f826ea6430e94572531f89d24ae298ec1c91a614c6e0e18d30a6330e9424751dba3b627ea98bc4ef0de946560e49194a62b16fc05d80cf0812102c03d85710bba218482988550d6e0f6a989c3012623425c5c4530f93e20aa45c047639e6a1d8c3f951958e8a46543f9530d9bf6033472d530b8d26408a984cb8b25e30aa44fd50b18d7242c2977c2a116c53bee01080b29df33be4150829f13d93be65aa8d198552279a369c7171df23c6488a871f0da62e2468c83711dda159437b92f11de1346638b871f1dee159437b8efb175e346457585ad175a18fc5cb8f21821a0b6268ccee10e2e44545c487250602)) (q (ReplayFast.packedGroup 6 0x1a628d6c78b02cd33ee0c68717212e3be25c9c60125791c461508b52894b0a844f541d583921c420c6c6050bf607545c98503001625044a290c1235a1c5c39289f90176129484b930717122dc41af81c508762e6c08b9117175a0bf49338ba703a61474275818d09ae2ebc5438ba30676224c0a08cfaa4cf27e40e28710a22f1c5c392864b0d491c463a282fd0a2e1c0442544a58bf607544fc926703aa17ec2528725001625044a2920f2181129630285fb03aa2e4c05d8503001625044a290c1235a1c7c38b85e50e4a2eb484b930717122dc41af82fd038a1cfc33887111736045c38084a50fda1e441bb813b0666445c40cc2bf06591c460e9835f0a3a140c85c91dd08820e8c5d1840b10321c4435993388f831ccc31f8696894b0d8c33785030e3e179438088170f22216c204813b094a0f343e08ba2a4cf17ec0ea8605172627e405d800b1282251486091ad0e2e17943929267260e2dc43528627196242e45cd52678bf62e9c4fc8b97175a071c39e851710a61fc442588870e3e1c5c3929097260e2e245b882fd0fe619c46de869706662ebc31b86f6a41746ec2a641d5a4ce4bfc0ea85ff0c06002c392920b241f193491841d583aa483a97fd267235a17ec30186050016179439285b125fe4d2c9848599260e4d2498683b5261e27b44f982fd074a3e32987c2a9017632c45c1530da3ba4bdc97052ff86fe499a380c8870e0218dc8ff529d89f60ffa947c59923991dc63b880a0a4cf18142fd841e8f531ea415a516b8e2e1c948b5520ba0ae0aa4900c92712561532093c499092a049c1dc51bb87220e3424a493d83ca0e44319854c927746ec0fe8872926724ec49e854c926324c4499854ca3b70aec17a51cd85fa028a8d6c5fb266545ae32686a28e0319dc08b871f0e4a20bc3e98700a2930aec8ac50afa15e3e8a85fc55d205d429605d8cb0a11f410c24d4701891a474421082ad0c691a7628b884b0fa6221c90d8227014510ee21d90b88d331a743808698a0d30cf456e5057917222d42a64fd387464b4a7add1db17593d367a68bdc93df0a5c5ac400b93de4cc400585fb083a3942741c9fb053a2d8a728ce8313ed393e20e8b8693df4cc400585fb1eb627bc1518e5093df3d6c4f79331001617ec38b87251c9e16ac7e9829d0d5227ea7e9c7170e4a1aa45b14f5b93de4cc40058b8b0b52393638b87250d5127be998800b0bf627bc10d8e4d1ca12d5e0a5818493df1cf4998800b0bf217ec29985e51c9e16ac7ad81c916ae0a744f78249048601c497b82190a2e211c409915f074a477c4f94b578b5617e42fd85330bca279c5ab80bb0492090c03892f70432487c423881308160e948ef8b5a9ec70cdc35a8f618c7e1b827adc5ab0e7a17e42fd85330bca2d545bf89ed0492090c03892f704324874423881322be0e948ef8b829eb3070c4df4f57823e47a27a9c73d263537b66f685109ea302f4658c11719612276370889d02cd3d365ed863f17a13d268d6924499630e9433b8cb09e77108468e4f1d81aa41a2273c4e722913a165b2829d17193a0e5c3829d16bd39ce18d826a9ce31cf428b4e599c9a393c728c9ed052e279a727c9cd1c9b4a74151829916a9392615b89d29c530adc83d46e5a35a1b92713c1170919386638b87250d4538567b291209bdb3d949564deb867a379e16282d49bcb0cf45bd4dd193ee0a845af4da58e6e132c8904d25833e12da658d1cd08152d86267833b0ec5222626c923c90eb3aa475983bd1d8521c60fe824290df0adc6d2481d855a4b62402c4b90966053c867480189722c7a3e8c7410a2d1b4e2cc86d28f83136c25c44eb89d614723bfc19b08151dee85f877e8ee73be43b0c9f924022e22369c74110e2145a357c67116d9183e332856a8a57199498943af900a0f2a126c53b0a72482a11dc57b075d01460aa814d0895002e11d93330fa20144302800b00f31c5c4fc8b61053a4c42028c5350a66181c140823b26661f44005821b0a9e179439289f91726140c05d80510b2215942b385ad175a107c3698baf0e6601e4035823f06fe2e241af81c5049a14ac975879f214217742e085bf0812206438886710cde2dc45cd85d782520bda295c06b01763924067877b1026102420585c11a6242942ee424d843617941268037205e1e6c3d190470ff63cec69883c9081610464098800849b39ac742863f24fd01e612082810436153c2b38cff205e1e7c3e082ab0b5a2eb4299828b082207f45b882fd261a4b8482b8b9b074a3d32028c23b26661f4400589f9172602ec29a85330c0e153c028841f00f2090a122c5c10c3d01e610d828120ae140c38b85e50e4a0a2c0fe8b7106fe0d8c5c4807925d61e7c85085df0bba1ce42e085bf0812206438886710d522eb203cc21b1c9e394417e926080a3002c4fc8b930a6a14cc303841f048a4bdc12182810436153c2f2828b03fa2dc41bf8b8900a200dc817879b0f3a01e43b08f531ec63d6c17e85710b41014638b872500a2396c2b482fd0d462eb2122c2810436153c2998245051610446e880cd1c2a37aa005c717212e002a0fcc3bf1ce101f601f902e80173be4302934b0a060a04005821b03b2153c29985e525ee01f4307860d049a15942b385ad047e4c2429592eb0f361e8c3d290470ff61dcc1d381f90bae3c7477c86050da6107a2ebc3850bae) (q (ReplayFast.packedGroup 6 0x2c39288bd2722002c96093a50afa16c49ca8fff1b8e16442f28a1b274e4e6c9d1841721a9379e1a18de6a7471ccc9d293a109fa48744258847110e4e8c6028671249a1a5460e863f06863c8462053a38e660a845da83630ce24e8a9d3c2a9053a07145dd8bf527322a6250dcfff1b8e16442f2938b143628d450a8a39137e0d8c33884171b8e4e8c86a53a586aa041416c53a389fa070c97186d31096211c44388590da21a5250dc57d0b62371c50d82fd00094e8655b939f85422a429cec71f0e4a0d0c67dc2b719f60cb29cdcc5905422f729ccc33b272f19c417e8ddca2ff1c7c38b835722fd4e561ab92808477015411d5393917a4e4698980a9015e4ce29c2ca1514374e1450d538f85422ed29c6c73725a54b0e0e392c2a63b1cfc98e496f932a0a744b7538b8e7e1cec51a538991b20a7c4635387853a2eea9c2c29f13fd4e0e508829f14b54e061df8ffca6f70cec6ee4be997d24e0c50350d5a1aa4dea5f4cbe905420a7462350d5a1aa0aa49c04be997a60aa45f4537ba6f6294a9c1ca2f053e29329bccbef053a314a86acc51053a2fb26e3d3791b8e315c14e8bf29b8f371c86a5379a6f229629c0c2a117ad4dfe0e48f58a6fb137c226847ea6f7282c14f8a32a6f3371c51b537781c611e29baca5514ba133c4e45373827e37b29b8c73318a94dbe01b90be9e93133c7a4536d86860adc67e536b86aa09fa303c2790b9a181a9b4c08d2621181e7ff86070b0e090a445c88b07914d9e01f803b1d514d9639f8376a6bf2ad460d833918a94d5e39e873f18a1377639f8ddca6a73e943068fa2a6a3018c7e9534f887a126299cd2c5241938767f08e1d077e3fda7afcf5f05063d0a988c5cd04e14b062b292bca43316141da4c4f98b22adc19c8c1c95772aec2618c4ea4030d5c32890f0a11f46ec84750b183c609e20b5c1c302d53ffe396871f0e561c5c96e92bd0a6a181a7e9c72d0e3e1cac38b8fd29fd33ffc1df8fe8a0af020c04081ba80c301841dc477f8cde0e943bf848e9fa7436c10c4ee3933225f44c0897f11d625e4399863f0a0619bc9874e858882127270ac0710432090a0a2c1cb020a43a40c3807300e205140a3802903ca0b3a67dc1a905e92df6349901c96b7137c2594931a07649123dcc1f1055a0a1c3dc8310923713f485892c09063130c0a08f0685f3133c70a921683ab1364919418d8e3e1c5c37b407983c607840f282f88017075403c818d0b5e45ac0ea92b5001504a639292c520f604a4964893d0939002e03c85f70bea002c48d9200831b06340ea92b51cb11d8697b813689cf0e94273851685c715f42d941d5831a0754998934a83ab0b8c38b81d50e03074c91041d580f2002c171883126620634728870103a9139e8f1915e83ab06343b085f90bca075427348318bee17e4392843b023e46ec24d9101003a0ee20eac91b03aa4d8a3b0cb8313e60a745ad448d821a04d2171c2e3083a1232380c00b0e4a4c4c8a4891b12564402273cb5516fe2e0c7a88b66891b0b8c67d818d06fe1d82171d33105c606349a542e3a6620634728807926624d7c0c6800b05c6123417e818d0e4a246c8a49362891b002c0c6807926624d7c17181c9091a139c38093630ce236f49888e848e03246c03c44e78e4a452448d448d8016063417181c90e7a1c7c38b848d26a6139c48d86510e021c7c38b8ee28e031d8c19986f689cf17dc2fa934f151613343b18333066a4d445be448d80161c9408e931322920bd44989101056e214c47293570fe20cd43f942e38e7a13f42fb85f90bea1c7c2f2872516aa249c4958b7f06ca15348a48b670ce21c041718a7b26722ddc4f68831243a0f344238859249a1ae45c684e717090b8e39289270bee17d4495854d22922d9c3388b550bf22dfc05e83650e7a13f42f281c3099a405c423885905c62e3482b8b77027e1ae47838b850222045c7e98b8285c719c439e85e509fa2d541b29017108e21643db884b105e133438f863f261e1acc5bb8b85057e0554198824b04da024414384bb05c61084220848d17051c0639289270bee17d4495854d229213f42f28701267248645c693118ca24c4290cc63f24311c0639289270bee17d4495854d22922d9c3388b550bf22dfc05e83650e7a13f42f28a7b0386133480b93531096211c5c6870110b2415c5c18b77023e1ae45c28fd388823f4c24e536396a24d8614e89e8a6bf06349ac4cd7845e378a03cccfb031a01e23e0c1c10676224c66b87c0a4331ccc5aa8b7716ce0d9435a867124314d7629f85450c0d4d6e1a69098a0af0d1c9a8491b8bee17d40c6800b20ae246c14e8918923717dc2fa818d0016415c880829d123527be4f78ae2a6b32e045ac829d13e13a1674289fca6a317d438f82bf26a14d5e49089232201469615f91a4926317dc2fa89312202405c472535585ea0bcc0928214a67305241a29338a6a74d4c6de867116ce2d8453b49ef93de2e029a9cb8116c229fa9a8d33906560544136534f929625342a6534b9d062e2a9a4c29d14e94cf60cf837ca67317d438f832d065e079415f826d004a440244ec4d1113948fe0ef923ea66f05241a29333856e0cb298dc4f703154c4e0f081e505e51a6687b8698a6231c7c38b83590ded4c3e92686b506724c3644a86e0a613166434d52ffa45a0ce409f91c8a57b15f42d852678b32) (ReplayFast.packedGroup 6 0x15f42b385b29d0b016c5fc4e6f835212da420c8410fed03e60a889588137057407c8009013530461ab90f0960f0bf45834c0398060bec1808c108b0f161c1094de78b92433444047ad8f5a3e8a5efcbdf1645373e2c392fa9b972b7c57682fd15b5300e62982ff180531265908b0905fa2d1a61ccadf232a2ba261bc45d073130be6e583bd1b9d306e0f1827683d707ac0f34c1986020bfc5b34c138ab6155478f4c078aae15742b18fee97f3161c10a46458c3619125f5c6570b692f7e589833514dd2f063308bc0978b1c7c38b86f725022f06328910095674c5c5a54aaf8aba154478b4aaba07e04da553cfe52046115c8084a9d8c664ea254dc2cf0de60b5254ac55b02712a3e330856a94bb2ddc52ac1c326e5290e75e84571d5529060a084c3255d28a633b87d305d928961df8e6e9447195c3514a1f8e0e0c5a50cd3132105284e163804c937b26f419b833b155526f6615833515a5264612a834904ed25b635981410992129a4b5c255068609da4b0c961066e0cec557496195ae0cd461747f39bce0b623f0c07304911eee21d920a8f6f1cf478592a88e57305c51c4607877e399a270c1a90362024c81f42e7a76a0aa49cd428789c21bd2094c12900161cb4395827f04f20d0c2e6827126d20084044828703a606ec08e9351271e090483b861325824af416a853705890a1e094800b04f2173413f834304e2009400c93692512092c1998bf126d642c438b90970bca1c9417386070fe625b430485f912d61ccc3db83610d6a258455a93bb17ae30dc8bc85030fc21f743dd889f050e19c40f888a926f125863998717212e1c7c27e8961108e264425e84cf098212e45594991838e44824b0c6b50e66179439287db249a45e41898671055a456455047b78e6617e42fb8717212e17943928c13154e306c5df8503017606fc267836522424b4c42383a30f6e0a1c0f888a904862fe42d5867112c2153460c811f1d0925b686a93a10fca48923f9c717212e1c7c2f2835f053a0714154873912da17e44b587f3152e2f1c5ef91790d6a140c3ed87dd0fd2225444f93650d1e1b8425e84c917d51fce0e2871f0bca1fcc4c884bd099e13048e78a9493231ad427e873913791fce2fc8739038a17943928a8f1782133c05d9121271a214c1d187f10fe60bf45d9811d09360e945e2496b94aa2a6c4b592e292db0aa414e90d512ce258c54c8bc90f73461c97146078e2e425c2f2872514ba264439e81c70c0e4e6c5ee85f918724b2427391dd1891181e39e8717212e1c9414e8a9d179a04fc8ca921d05fa211c4b687db22b20ab418842e78252002c13c824b04fe0d0c1998bf126d61c5c84b86070bf20b9c3dc89c9937e28cc51087e5838645e4267873723451ee6005812926d62fc413f8333068609e412586070bf20b9c2e682710e2e425c2f2872506be1ce43dc87e50d6a27244e28a0b148245e428180bd0fc21f743dd889f050e19c40f888a9143127269b5871f139212f426784c1239e270a4e4c717212e4dac13f83330bca1ad439c84fd26fe26f689088471092214c926887b0fe21b8434787f28fcb179439289bd144a288c50092e3017a211c42987b70fe20a1c3f981f105fa22a450947b98e7229544e4937514524dfc8d1917885cf1c5c84b85e50e4a272c52e8a57147228445218a2b038604fc27e835f017a0b9c3f487f305fa287c45487b922b10b9e2f287250f6e1f6c3b48287062207c417388a9143d181e094800b04f2173413f834304e200949b4928904960ccc5f8936b21621c5c84b871f1b8e43549c5938326fe301c35a8ddd12de181c9c287e5277228c44df83170986468e8d187e28c0f04a4303800a9bbb18fc26590e28fcb04346ee8b9307364cd43f24ddd8e2e425c392914914364e3c33882fd0b2237723f2c66505aa0ab489087e506254e1625c84bd09be25bc31f90e2980f4e145134bf7893a26025f8c35704fd29765fb8a5c932701540fd499198aa0a745f8496d980e0a745de496b93220a744b6896b230e2f2a4c8c9911326461c60f5387821e062a98dc10f26354e168168a20982f4edc4df83391441286e9c3938492c3258460b4129a72610740944961977e02e46588c128253286c38b90970252002c9c888d712c20a744c353718e7e4dc29ddc0bb01722f7a9bccc03053a2ee252ad37914a92fae25c8beaa77328c40a089bea76f0cdc19d89bca7674a549d98c40a76b4e6c14e8bf4a7670a745f1496f945a291c14f8a0492b30d0c19741298e2e002c9d38a1b00164e4c09481c712de1cf404a8517109a1df44ac80cf00d6092260cc859249a1acc60c49598bf202ec05c895927214ec62608ab28253002c0588128a75f072428b412994364e4c4b7873d00164dfc28b88471026212c41785f90bee17d42f29391271e14e446781290efe23429c9ca1b00161c5c84b9392a7074e0c51c53938e4a4e4c9c7c2490486016c7e95387a71e0aa49c353ad86661bea4b7c00b14361c5c84b896f2721385670a8248a7230924121807127223f4a4b7c96f11b94e46392939095372ae414e8a9a9b0f361c8904bf797ee0a7462d52018e3e48049ca9100a7570a7c4dd53a981da112a7c2c4db0de937f66fe83bf1f094e3e9c78c049437002c38b8a1b274f0d2c88a53a3820a435a50dc61314354c7607882d49fff19c417e931c9437))))) (q (q (q (ReplayFast.packedGroup 6 0x7be686803f2826115c6cc926f1a6e187431b855b070605e40ed872306d21c6c1b683330db207bc37b879b0f3e1f1c85092e51b1a4a2c69685c3061a0ac442a81f5179921f616e887ca82749fc686519b8a12466a9eec53f0a6e16d29c9c0b126d54d8e31682c4a60b0d0c13a4311827e0c4296bc34325ad44562b192e69d07010c9ee46df8c7a176436f4d7983520cb2254d121230212a26bac753222935ce3ab911490331b1440c4379867a0de2158c61d061a0ac26b0c6570d4d357e33f86a88567036c15941f781b607dc1594d3f8bd232c269ac5a70b5a1532693c71d065914ee2a1853b0b6134069fe82d092633dfc7cd84591d410c4e19b8931062532eea098fce9973078c9c94ca18b5e36521b3c67f05e909ae15c82f084a346840c141f3a202185a027c3671aea34042ae826b03e609dc6508845009e34d469385c3197205e469f82dd03d21e6c16690590f8e35e41288009254d32860f9826b012a09e264dc40d260107ce6808c9b19763a0c0668ca106ce07cc1b68369251235846ba85c102f24dbc77c879b0c1a411c8298d731a6235046af840126013a0e741836782f2087468041f382f20dac1b3930505320a5c0f98a14a60b0db41b492891ac235d464d8cbb0b823a0c1508ef91a014bf601a815b01413be62ae856d26dd3a0e64d8cbb06da0da49448d611aea34049b780371a9b4c143d14d1f8b824dbc01b861f0f460a849824c9b82f2340410e8cf31a9a35d42ae81e90f3e42841b68369251235842e08d1e84d7506c69f826b0e5a0db41b38ef91d06491c97e426b82f20da41b5836d06ce2d545b38cb905ba09ac1348d350a8a326a741c36b06da3a0c17e9362a8370db41b38e58a8333b147f2845920213d462f98f50a7ef195c9fb54178eda1d5c2db4d578a12142c6ab541580b620ea372c7370dc9504e7fe84571fe9504630d8434829f053c077424f849e40baa07c1d3026550363ab8616a817133c0e190e29073131444c482d907220b232cc6590c961532a04c36d0c061cbaa03c2cd026544ce0e19132a7f30b2483d4d578b020ed20a9c15327f1353e08f90d699bb355c6a7845f19b9472e8e586e0a80b08fc2db51758dc245d49b243e9a7e215341f484b8a8070bf43e0540182aa1b2c19653ff8b0249ea9fec53b0a96199a9fdc5650ccd4fe60a78028a7ef1d1c35253f5a7e24fd42a683e509654fd62208681024d2d6e1f28b5aa2bb05548ae53f389c612ca9f8c6c30d8e1532322c56108a61b6c32253ef8afe1a042a653ed81a2497a9f5c04b08da1f2a9f4c45d1b51012602487caa7cb0a0494153df8a0613fc9ef52bf89fe13f49f244d389fe140430d845309a64afc21744d389fe13f436b845309a54f9e0428028a7cb1b5c26953e38a0613fc9f0c5c107a94f7e03d83d689ab057426a443189fe140406a8430907f0f5c829883ea7bb038c01442b38c420aca8d9c4af0896111c34091dc9bcf17041ed4c9d8ac63272129c21f05ba079c129879b0a5246ca0eec1dd1bcd4f6e324865517254f661b5867f0e5d4f4e03393d2a7af16a42d1854c9ba7374c10c53d59cce39b41de8e7ca7a716341dc53d18d0a126a865c5fb20be432c14753cf8a7a14d42da51c9827e47248bc4fdd8c5e18ac3974eaf9d5e3fac22a8fdca19702fc1374061a1961604030806720bd4d1e9a382aaa79b160c10b53cb8e6640ee35a917920761b829e4c6250c461cba9e3c6b3098a1b7a6a3c33b1481350e6a38d4303754f1633d86790a9948c608e81d30cfe443c09982cb24614f0e34491dd085a175a9e0cd5920ca35029dfc67f260d4ef63a0921ca777124c03283baa77319f424d4afda76a2bf44f0829d164525be9d9896ea76f1624397538ba5ba16c29c0d38b0b6d3e467f393811c4537f66fe8f90a76b4ed4154829f139d4ed657a82a113a948668db82930c0a48629d4c7510a39051e08180fd06da444c0dd814722dd073e08281cea743492c014911300b60a4a797cb2513c60aa45a544f3843a08b479741cf89e6073c278939ba59a04ca9c9c1e105294e461c7838b07fd4a7e01d929f205d4e3e03892438a92152c9218028a71b189c222538b8482160c2d853858a7e16c29bfc5810b614d6e4f88b8105522e5a279d35b09e210740e7851d09e61d441fc8717014e02b4082937f0266061c0d88119023a0d149c2903f03c6150c0f0853b052a16c470a5385872214e42a4847b058a199c16a53198cde4c629bfc1a902da04ca9bcc53f00c14dd6241847b0ca611329b9c2cf0c520b129adc41d01624d6c97650a58bd242929b8c05d00e94da61a99182a6bf1c7c3898616a6af198c9a8c4f50df94cd632b931786ae1bf2949c01925254bee2d485a3109d4aa62d285ab109d41362b18459209907ae06681eb00dd4a062c085b2a44b08bc9b7520b8b8249aa7b4c0d501a63da2532c33714c9476e1a590989d0b299c5938339161d2b5619b8ad4937b26f49af4c5585163a12625cab518aa132462551a59692132453640f984b603e26e7c5cd1b9d304e2b18c12a3471cf49b8518b8e764d5a8afc68323b5452636591a489d7074c27550cd8be6457a3e7c683229110ee340843a8baf1a242eb442d8b1a462a1c4c3890859100e281840283bf077c3e74beb8e3e1c5c2be86f70cc22faa841c03d1b853fbe08684829d7b3cdc10f8efe9d57) (ReplayFast.packedGroup 6 0xa8c4dc45f1881a0ffa0dbc5f118a206da5abc1cb16ad337e19b8ddc98a310649e941b7836e01746d881a3036201d44e4c0430265263696581848eeb45e48a993448be31dd42f8858124f606dc98091d52212449c940898d0a6a38a4137498d80224dc23bac1b70be24c0489391d52212160493d85b720f60ae47688e29049609fc9b58bf1069648c43ba898d009e27244e989b70fca277a4e4c2a9161e299c3f28b20931b243c4868b13168a29bc4c4c7b916991dd6893824b0eea316462891270496262415189c70fca289a4c4c989131a30743dc8ab68eeb0a9415389c9009d17c60db805d0eea4754893858d10121ec4953915900ea01040228cdf25da096467485f104fd337e0db877523aa20249538cde8eeb06dc3ba805d20ce4f4c6d881ab03460db489680432593047c0994ecd85522c826d8d1d525920a4a6d6c65b0d4d08c67418132836f4bc40db8ad91b32369a0dbd249085a017403a804125e24c2472c827f0c124c2c022804104623b346038279036e4a242dd853d1b62177497b807b1b5a2182985c3431cb14c2620c9300a5e34bc456c9305a492396297ecfdd08954bc602e80750082311c6cc805d00ea2bf40db853d08324bda96fcafb053a2c8295bc29d15e54a9e2c4868924f54a2e83b8184a4df1d042cc888a9daf13348994e4b8b3e222a71ac5890cfa49ea6a5c5d1064209c2279c4f31dae352a6d6d05308020f62118c231043a36b2118ce4b046238d28f3caf5219a2c62623c34304fd29364ed8b1d05522932189c6b5062529366238b3b0546293262cca5b054631628f1c255260945b666f81d10e2a1db28a8c2a5145931465298c4f85463142616c355031512ae25584fa95ab196c2b54aad989e2b54556833b18592b5619a8ad4a27f271c14e8a98a18b3bfc78884591d253c16313844a982719f49a74c07980e304c78285511e0542ce32486550a990d461a890c4a13b3c5c3498f1aa0ab4c2c80f4f4787c2175252cca591e5d3cfe0e581470265296652c82a7054a28da52cca590546315a79ccb8b25e22eb278fca47166a0a8c6204f0f854e0aa458d4ed99d8a118c8114ed39cf2115c7404ed183c601741c6804127cd3b36766822704623b62766cf1f043a3d1a738ce7105320a5c5164e7197a20a8c5024db79b6e3b441138f029b6f08c410e8f389b6336c4118821d1e7d36c678782271da51b562a286d49b5b089c7214da7912e369c14c82971469369e50682a317b136661a592349b1b4adc1674d53a13a3caa674c38d03c2163467488089a9713cc76682271dd934de9be848289e708c42794d2d8bf604a268fc9d505fa2742584cb2105fa2c22686c27f010a09da679cf1b1de60b347494ce9a2be153266fc1d123f648d2662c11f192f19f424c4bcd817644c48f193bc88070d9420190cc90fb071c73848798e9244623d8c11d26291c8e00586168dab096445346d1881a4f4a322c5a9278915e629f85370b6115d610b90c900be0a422b9c23f2212443c2da4527881a0ee21fec1fd05250e0e33f88a886bb0adc887430d8cde4c22129c13f067205a20fac4c923cd07b60e184c30a2a460425341b7802201048a8404f809e27941548b2683034064306901a809f0a941538a38800f05e40d981b7034a06b40038d3724de36640278da70302354c2938ce9059634346a18db7043e19142b08c9910fd06060d680071a6e49bc0278da7034a36640bc81b3036e0b241638d0d1b6e33a46a1856108a6035410f925e809f06041fb804e800f343400381ed03ea094c0c0804f07fa09f2129c253061a00dc662430d800e354c0fa8d2d061a07b40bc81b30e4606dc38d81a5035a1bec6a180b110f90a0e15682d084a706940038d5303ea34b41868179036606dc0d682531a8507d60038d530302013c0bc836906da4a246c681f5006e33146d8855d043a07a43cf90a107fa369c36e905c83eb0db41b492891b1a36c42e080071aa615746a5908d1b4e1e8c3cf8777214207d482a8db683eb15740c0804f07fa331403d92fd03ea33a20f6c0071aa60604027836906da07b4696928924c636c46c68cc5006e352c1fb8da683db001c6a9817906d20db4186828316a5001e6868179034a06b40d981b7108a350c10f82dd059a36dc2b08181009e07a43cd90470f8e4a9c00380db03f636642b9846d1b5a495c09b41819b6206046db81ed1a6e49bc1658d0d1b3233a4158c45924fd07b668681ed20b21e6c66f41ed9a1a07b4696855b007e42343cf90a1108a06046db8879059a354c18686dd0f6242cc6d38d991b1a12ac92a41ef85064b7a0f6c1ed007e34320f6c1ed1aa60db41b492891b1a06046db855b108a07bc6628d0d03eb01ec2e0907f227e1e6c3d190530eee0f6c050849f067249543d88d9883df07b46a9836d06d24a246c68d0d1a960fec6d341ed99e6331401c81ef19d2034c6798cc506da0da49448d8d02f206cc0db81a5035a34346a1821f05ba347c0f641ef83020b346db41818ab60e0c0bc81db192e0da41ae836d2826115c6cc926f1a6e1874686803f03de354c0c08d2d251233cc6c68cc50b8201ec83f913f0f361e8c36886d520a621543bb8d410af615e42ba809d017645b20c0cd0d007e504c22b8d9924de34dc2ad81790b8642343cd90590f8e07d49538009030107d60bc81b3036e06940d682dd1a85)) (q (ReplayFast.packedGroup 6 0x2174403830b02b21b3c1c684c9094e3b8c24484e91fed1efe2f58417130d100e28188ac831f063c4c0811f0f7d063e201818f11660d4c4ca8733091600344ab8365109a0f3c1c8838f12f245744c184ff10b620bc98c4403916621341c8838f12f245744c184c902820d4c4ca8733079e00344ab8365091613fc42e8807094e450c40d88a310c61e5445c8403130122e608887be916717ac4c388ad882e25f2426c38f07221ad49f345eb89160d4c4ca8733079e00344ab8365071e0e4427e81c3099e4484423875f10ba49349f3448b801a255c2f585f3131e10644be435390c60d4c4c38737099e21344c186b302824c2c4c081c309fa00344ab8365224220c44238117106e25cc253867f1152122c8888859194217ac4c74863801a255c05c88ca909b213426f91d7033e06a4929484d86a6261c26781c30e6e003400f838b0a820e3c1c8897f109a45744bc813f06721ad489090e3108e21243ed878b245a4abc15680f108b6118c8878f7d043225cc16e8e9a909b25fc1a989870722260c43487b3899e070c39b912b230244821a9c41d03db263c4658969001b00340f691f71b3223920f6c00d03da1ecc1a947c3812a094a1a9cd9906a51efe1c68391092d0d4e1a981bf269e152429c85470a820e341c8892f129a140c05d87bf1276247c1b1837f12664b8c42387c30ed2044408b9097126e1c5424e47c3871e0e440a0813f1272457449147bf86a623e4153924912891ece1bd800c86a722e41a991db11ad0d4e8fb88b306a6236c45c87b326d223823d9d17d118a1f9412591290696068c8cc435386a623740ee88b886a71d0425e91f71166070c9a788cf22421d7c2f48503071a0e443d988c506c222e41a9885d0ce219bc4608d1d11a10d4e1c783910d5a1ad435c88e111a61d341a9933d09751ece8be88b8839b07348fc477d87160e4480c900f08a23f8a0f6c00d23ee07b231dc34b1ae507b60f6800c87a31c4c25941ed804a005c9c88d99016507763a993a6819f0e3c1c88d6e805f00bc26884cf134100be47684cb11e100361c5838f03ba0ffc067871f03ba1df447588cb0bf6507449585e50e2e00344c3917f133202540df863a801b0e441c784b3130605040df898f269e25f405d87410986448496988490f164e4404a8d8700a6003495693ad133100364c78741098606fc9a7897d0176361c0a0912110921e2c0b2802f108e204c8a383d1125622b414083810d6607b4129897901aa095400687a30f6649044408edc8efb0e3c0ee892b07164c222cac3fb17e1077646580cf0bf61c94a14898f12564d3c4be82810702506c27884ef09d223ac4cc897f0b2a02540ee94228b2b13644c184ef13321acc27888eb028213a44bf941b097a263ca108595225639aa2cac38b072220f441b878f112a059c85d80f11d39146608f8496879f0e341c886710cde25cc68e8980827b4f6433e89731302045c8558510819f146430488cb269e25f4140838b071e10744c381c7027a0ffc04a892b016223ac0678999079e133c424878b2849033e1c783910d9e033c2619426819f071c05d8511109a1df4067806d0b2a0aac2ef87bf10c51dae7578ec908b240522cac38b071a40041df8fea879f4b8c913937c878f4bc44c141f9856e0b4209ec13d07f64dac495413d897a232c1fd81f9019a146420e89871196071c9a7897d11d61f144258803097a0fec0fc8099012e182405d88ad05020e041c683911206086c92382ab132a1ef43e1873d0ff60f1c88c8591079244bc1d489810eba347409e897306c6044c78343c7a0a626544c388eb0f8a211c41b884b1006152429c838b071e0e4438a8749133241142ca8597078e25fc27d86670c7e127c5538de720150f1e25e88ad089e137c1cc8983078e0504359876b079e129c1d48388a08b44bc735d1bb1301240e28c801f0a720e2c2a08017071a01d448185b50ef5240e9a7897d07221d3c88c8591225e21a666289808f8b12f428841f9925623ac9a7897d1196146420e8987038e02ec0fc890300da033c3be884d0a2107e69a7897d038e182405d82810436491c4ca873d208a4484424878b05561f1443481f9284a177a0fcc38b071a07e4735515583a6488a28cd4290a0a263c495934f12fa17a4281836d0a92151c1c5838f22aa0ffc26c84f109de14644c188eb1332050435994210e6a25ac13c89790d9a092c1b0872f062e19a490a5155a8525074481892b07f645544cc922912f20d843a5934f12fa263c2f48503266a2654968873b0b320d5c43886fd0df625cc31b86ad23e14556465892b016250a41fd8095283618ee9a7897d0502508c475898f11960e041c5839103ba25fc2bbc10d08f5077619c813f0d6a0d8439a85e90176140c268825322aa472c3c485d90fb6204c42c863b22f2451c95d857703b950a69a7841ea84f35bc4c1542584a6508e4b58978a84324ac199833912f2095413a541f83a64ea2a0ec98f054e232a922c3392489506e0df9413839e23aa9f9c38f07221afc9f9534f8c0a4d3a9f3c9790d6645744c1537d93064bc44754703874a1c0c8ad534f871a0e3c0638414a65740347f0845720394c2e1c88cc4a61302c41ff52f18296475a7e8c3c11fa11bfe06386fea597072c082818683e714cc29f85a303e5454e359912b0e6618fc41b930ca2134cac16c4ce994f6) (q (ReplayFast.packedGroup 6 0xab477f81d9071e3f5c1c68fcf00a614e41c085411efe07ec2b98fe30ae208cc0f483970f3507ee77f8f371d7a4a1c0fd424f871601fc1568eff00a614e42a085611efe093c0f482331d7a15cc7f1424f87220e2c7ec8621055a014c29c85410f361e843e3886b0566154c16e8fe30ae63cda03fc38b07020e347e7838f1fae0e447ec8eff1ed6093c7f384351d520e441c58fd90c3615841638f7f00fe190c43f87a50f2b08b40f4407f87161a343498fe300fe4b4221ac61b0ac2076401d885101aa1e6c3d2881f086610d41d583ad0f321df61e9875c849f0e2c77f82cb26ce3aa4127838b07223f6406a90a8849f0e2c067402f83b215742e0921321190096029801f0716005c1c78391004a01d410d802f1fae3f6477f84a1049e0e441c58fd9071a3f3c00b801f00a601d410d845308aa3f9c754903705963dac3be85571fc608fc79b81fb05ba1eac3e682b28efb0e441c58fd9003e005c029807508a63f9c22a8ea905963dac06d903704361df4000839107163f641c78fd709420e347e7862103d21e6c829881f086e0e941eb477d803e005c029838b071a3f3c03a821b205e1e6c82381fb1e6e08fc3be857105963dac3b7c1d907220e2c7ec838f1fae0e04310839790aa17047f241fb80aa15ec0fd82dd05963daa017c017003e014c03a821b004a0e2c1c68391005e4384228845d08be0e541cb8ff520263aec3b7902f077a1e6c8079047047e3d0402a857b03f60b741658f6e805f005c00f805300ea086c1c8802f0aee3c42017c017003e014c03a821b071e00bc2bb8f0c805f00bc01245778ac6327a017c4a1005e0e441c58576849f00bc23c847b05963dac66d88270f4a07a4067c55d1fc900be1c78391133e033c8eb92f10966269c0cf87130a3a00ba012c38b071a3c547f08ff7077a40641c58fe1007e158c1c68ff700a6007c0128547002e01d410d823f205e3e847a1879b00aa15ec127904705023d7c0fd827105ba3dc418d83051f811dbe1c88f9a860b0dc491a813c848b08fc88842258ab63c620f5c38f0722400c22c8eb880ff0e2c1228fb080df00c40f5405380a6089410d838b00fe382c1c78fd70a72150403785b10c123bfc0188fe50b8207ae2ae856d205d01be1c5838d0ef5014e1c6838b0ef61a34112807f071616bc77f8f7f04820c2c7d8838b00fe382c01882250436079c3d087d900a6003418282db2065014e112821b071601fc705803103ce1e8c3b7879b20b20e347e78053071e3f5c03781eb05520a747338945110209cc7aa4225871601fc7058225045e3bfa112c38b071a01fc7e785390a821dec2d985b508324c2c11242f98e6e0be2185c33306e235d409e42459ae60dc409e422592160e94482407f87160e3499385630f2a01fc3bd85390a820e3c1c882251c36385c6fb822d205e1e6c3d0879f0f8e21ac3ec90a1056637bc122868d0b62182484d9340848b0e4470d830506e2380c16382c9079e49d4711422587160e3499385630f2a01fc3bd838f077e08bc7f98f89048a40bc96887a10d1a1f64183407f85b60e341c5877b003e15041c78391109a4c9c3ca856300fe0efc1178ff31fea3db41128245205e188410c92d10f420034346886b1f120dc47db904d1d660b3465d86431ff901fe1c5838d264e158c3ca884d05b6007c2a083911c3637bc310807f042e086410d800d205e37dc1b882fd0f42380c826886b1bb20b346a48e2280ff0e4470d80db0c420e3c70b838d1c2207642a383810bd6378c81780550f361d7482387c700fe01ec69882b51bd23734140830b252121361c5838d264e00fc2b18391109a0efc70d8df7045a40bc3d187fb10b60b2c6778e2290b700fc2b1884d077e37dc116902f0f461fec1c88e1b0716376486c8398909b0b6c1c6838b003e15041c88e111fea4c9c117822504323e2400683711f6e41341638eb2844b0e347088f3d044a0e3c7f9838b0ef614e42a08245048216ca122c609048a3fea3eec2b705e60bc438e8d788f8b19fc65047bf88ea0ffa3cac033007e377a2f5d031043a335a24ec563205d122e1c5838f07223f5c22b900289131c7438986a4880715ec4c943cf87160e441e3ce9d1fce3b1c22c901286a71c7437b418f8c6e304209ec00d117a00344ab88cb0172063c4cc8365071a0e443a4848b06a612f427c84e309de23ac4c18987037e050427f83c7083225f43e2884710261da42058111074a2604284849d0cd21c74392813d132a1cf448d897912560d2413f43c787f60d4e1a9897f031e2664245800d12ae232c05c8365071a0e440679391083a260c04a8987083213fc0e384bf12fa100c4758511028237b4423833310261da48cf840b02220e945fb4353831e266446584f5019e4e4420e8983012a261c0e3840311d605042618ded066607b633186fc831f07b41a98987031e23ac25e84c1078d07b61a989870e6e232c0e39121108e07b41a989871196071c00689570e6e13f442683650722122c42c8419079e25f44ca84e710d1100e058892a86a7504c0c7c18f037e232a0c7c18f06a62654399884d091600344ab8365079e17ac4c38403113e1f7491682ad114604fc431838f07221e5445c8981022e25cc244898309b212cc38e9158891300344ab836506a626541e78733109a122c2f589870806228c0c7813f10c61e543df88b91302) (ReplayFast.packedGroup 6 0x1ade2f981e304ee23d403c469783420df22f9cd750be5190e08882f08be707941bd854184463402093c11f277101e62a0812700f217cc20f42df8d6a07241b184fd027e4b8c26788470ec61f6c3b482df062917ce0f081e320c115c62638898824f031c3028cb880f3150492581e103c60a340d187170a3a150492581e123aa078c14680b503461c9403c85710bca049a1c7c677071d049e1fd854b004e150c26c90b10896049c48e892d196224d22b8c717244115062a089188aa704145ab454183c609dc2a0835712e11506199857111ce0d0c4a7813f0aa6257c26790b1012a15049564553883a154a2a0c78f0a8117261ab82d08b8f1afc37c457186aa15c22a9c55312a6259415488ba8b8b07940f090fe816f132405b457386ae306a2b8c1e3016209f22a9cd99123115260f28105069a0b3a2a3c10d05a915060e184cf10a6461229cc1e503c60d1c780452f8bfe0a52296c71d0e2a0cf499e832c81471cf4051452186aa0b62287c583047e437a275d1b7254e22a2273c04500e9128e00686c50d924f5a24ec4c709a21334646448b838607040df8a32886f369c57e4231801a06c406080c5046204da21acf1f1e1e45444ec442b885637fc1e08fb488570efc1de8e0688530f047bd44278e9e4462212cdf5077a37e2201c3bf07863e321eec23f0b650e2e33b838a87b7074c27793a887af1d3c2d7911887a71d1c51142af88060abc01743cf8cfe0bda1d6c2b722b10ea619e9234874f1cf428743498d820d2487843978ce20bf434b43918d6a072466f438f871620b441c438d89de1d2c892438b8846389a1c0ce0d1c260ef471243738b3e0bfc96143138e9613aa185c343056e0b3a184c63727490c1e2f984e6860b0d148e9430389d20ffa172c2b705a5093e19c910a848b02c46164225874a4332111c10d059d07ae0e58183027b06a409940f38e8e195c37b40b78d661ce4370409d835e1cba03eced31ccd014e11682231da900be2b1807c804b19fc179401f80fe3bfa00bc3bd200d0036012800d21260034774800d071e3e4c029801f002e00bc10d8074805f01ec01780b7007212743cd87a3208e1ddc04e8017003e014c03a800d07160e34853823f1e56091469840b7801a0e347c4407f9e120ef478b400d80fe04f400680b70a4604f4017803f045a40bc3cd87a30eee1fec291802f072203cc7df861b0c423f1c7b3839908b20b2c75140f38a4600bc1cc90530a5e14a40178025097a0e041c6839103d63fd41fd8e7900f60f641ed80a1013a0ea40a086b7094e06fc3ae883d01e644120f5c529084e0f6c03d8224827b00bc1c78f0d1f76158c01f822d205e1e8c3fd8399091607ac166900a801b003403f802f004a014c00f8381071a02dc0ec8563007e08b4817879b0f46414c42a87770ff604f41278fb71cbe0ef42bd8fc31e6208fc41d424f873208961fd83911cf23b4c22c82cd1c6104f60178025097a0e341c8807b014202741ed83d9037e032c0a083a70bde102c7fa88151a5646b205bc02f004a0e3478483bd1e2e089409e83fb1c7e02dc78c413d87223c4422c845719e502de01c85390a820e646e187fd0c121de42d88d59256a0aa409e400d8b823c642e0800d07224042006c0b701b60024017822d007e148481787a10fb2033c3cd90530b8a17242e385c1049e01fc01284bd071e0e4493f842508520f5c281800d060619a48dd89a922ba4fcc4bd8313135902de01785c100a60e2c1c8927f016e04b4a0c40b7805e00fc290822d205e1e6c40f927f089e115c01284bd0b82171c2e287a10fb207ec0068373209a033c127807f0a9214e4181866923760c1405b83070d1a19bc333897523f63f1a05bc81f03f6170429683810cee0b9421b89ad09460f4c9e3875d113602dc4684305804a12f42778305224221243c5866923761e6c40f802509f24fcc9fb8309084629044774309886e19bc4d843058cd246ec4d593f727e619bc21189b0860717142e385c1097a152429c85470a82227c42e887b0ebe1b8c79a830309de24cc1ab8fc4860726cc47082a9083a26d2006c0cf049e01fc00f85390a82003409e830906064ad40e8867105b61db444f82190e9a1d5c43d85b10dc6090c48b424f8e620dd484b813c848b007c00b829d00ea04f412192b503a247e496841fb8a0213fc21b40cf86c60d7c181407f86660c12017c07f07220e2c7ec802f084e07ec77f81d9071e3f5c0298381071a3f94095855d0b82125c7bf80cf10aa1e6c3ca402f83f60e2c77f807f03b20e447ec838f1fae0e347e7805307023f942ae85c1048a00bc000812b092e033c1278797104a203c21b83a507b9093e30d8621049d00be1c58eff1fca15740fd8381071a0e3c7eb83911fb2014c846879b0256125c067802f0ede186c127cf6b05963f9a122c5c10aba0024001842b211a00bc3cd83a720a60f720fdc38b1fca01fc1e7838b1dfe4d9c227838f1fae152429c855d0b8242343cf90a103f6329433341fb87160e3c7eb83911fb23bfc03f9367079e0e0498580cf005e18847b582c912620c2c7d840cf87160e347e78053074e0eac2bd857113363cdc7f1934f048901fe1c58eff019e0e441c58fd900fe036c3108eff03b20e3c7eb838d1f9e0e040fd9367211a1e6c40f8cdb08660eac1d6877d10a907ee1c5824f1fce0e447ec807f0c42)))) (q (q (ReplayFast.packedGroup 6 0x5fc31644ed82fe13b2426c17f23f91cbe0bf88628e4f05fc84f471982fe3fc211ac17f0469142e0bf90da8a1305fc452450782fe2132282c17f20c5121e0bf907881bb05fc06e442382fe1cba0ddc17f03750df63998f6085bb04fc35a91ca855f072c9cd41b9852e0a6451741b5919e1a920d7c31b056e4a120d3c62b05e905fe0d781b9036a069c6a1817f1b76141446f8cc90072142c28488b120ce360c84084871b561c6439386a5055e16dc9ee86091b6a0b746e183ef1b210b7628285090a0e113c22b84451b390abe2828cc911621424283821b047e3444691802f055e1e8c16e87fb1a7641cc6ce8457222905fe28585091162419c6c19081037206d40d381af118e33b46a1817f047e344469182cb119a0aba0bfc1af037206d40d38d431a2208b438c81a7090e36ac4638ced02fe142c28488b120ce360c1be81af037206d46a18d5508ea41d46ce8423074a0dc458e48c7837206d40d381af1a8614142438dab20ea367422c80d51a22158c46f8cc91ace35544909081043e231c69149218aee1412463c8b1036a1c9c991850e855f141410f82ae9187016c11f914a8a0b231c68288df197a230c6bd84871b5614142858561083e0fbc3048d651aee41fc842909a91d314fc29b85b290ab15ec42a44238a12141c2858b2d1652108c59548c39ada121c6d588c31161237e24383fb1b5522c684088c71161235631082b4919b0b7469d48b19aae22c46c148c7890e0fdc6d548c388e2496245fd053103e32da159c2dd0565121e0da8487034e494a45ac22f00dd22c665483bf1ad922be2c185b28fd7130453540099bce0024a0847ab8f4a00ba3d4c9cb138613044e2472186023032243c7a9090e12f439081b50e32069ca0386fa8f531c6439084bd0dea121e3d487eb0f56121a3f5c5050a0e12743f584bf098a2b4a3f5c5070a0a127456784cb15951eae3d485050a0e1eac5608ac28f57141428384cf099231d23d4c1a7020a06d40994769803201d2300c725248d13c6278922e891f19dc8e88643091e18843d48d308bfb1c9438b86010bfa1ade2b986a48d2f21a447546438cee389a2f9c3370ec514b62968cfb05ea1c4c34b45738cb619342a6434f853a0a8c57d41d78182031408540bd853e02f40eb88df06ae22d21a6c7550e01075e05e8079053a075c14f834b06ae265a0ebc29f069e249a05ec079017a0a8414e81d7126e25020ebc079017a0a741a682a1053e075c1a583430d6e22bc4748977083a46244c2434d853e0d541a6829e817b02f414f88b50696106435b45498cfa1a9216fc4c90fd502f605e860905be22d43d586b685bf01e415080bd817a0b7c2a4829f0be60d2c14f834312ed152616f854900f20a744934549817a0a7c19e892085bf02f446188b506860a7a05ec92f0a9224cc03c829f017a0a742b982df069626122b9c29f069623a216fc92f053e0d2c03c80bd053a24bc0eb88af0ae61ee44cb40bd925e1524499829f00f2233446a8503017a1eac16f835711bd0b7e46388b1027e070c14f833300f20d940f281e125c60b7c42388bf0c861da23d5c36f0f5524be49788b500f20a7449bd249124d24d63f7881b0449152614f80790a9224d414e8355124d24d614f8355116924be497829e92670a7c20e892f8d6e0d2c4a0492d904e04c2032c065258d24ae0aa86cb06864cca491c0910ba609b248fc1cb216a060a48ec0c50051246e0e38ddc92330bf49b24917868e0974699854c92170cc40dd828922350b961a282e48fd7050487787eb268912a60a081c30951241606680311a9a4892481c5430b061604034802891f316a425188dd02ad00ce77f8ddf00663c646e18f0c91eb386430b446988d2434a478c4d70a3a06848f448ef8b0607842b286a120c64f242e8854c87bb160c1ee45858b0a4eda006c00d1e7d23b600690b283e700340f948eb801a4762322c00d0c891b5600686d491cf003474148e5801a34d232cc00d0cb1238600693f487d300341f448dd801a4fc246dc00d27dd054e006815284a3003412848d9801a4e8246bc00d2341234e00692a891a3003497d48cf801a4f120a3c00d028d232e0069160918b00349ed48c1801a4f5a45ec00d155522ee0068bc0917300345e244e1801a1382459c00d143122b60069200914f003499c4145801a0512451c00d1725227e00691c0912f003469e487f801a4832435c00d22dd042e006810a89db00342764869801a4302431c00d235d216e00690c290a30034880484f801a229a426c00d211120f6006884e905b00348204827801a40fa412c00d208500a600680288a9b00342a648158b3248ea407c62f095a11323e6c6d70bbd1eae14f834b118d0d3e1a7894a804b07940f08024813b06b404e477983861de217cc1c305f102de19d80b686e719c41b9430d8e760c32143c6bf050d1e6601f8c9c8f2f225c9da47958e8a4eba135c5fb07f90486090826a8f1f003414080792225026e01a809a8efb071c6c347798e6e3d223b7c73f251d1d7639c8f628df319e490746e38e7e47321a6c34d124d1ade03c86b7053a0a844c546b7a71201e22f9c29d00f115063a5918e853f0a7c8c180791836249c14e88b4853f1adc2a08dc100f20a7c14e81e511b20b3c16885af0dc5150635b85f300f215046e085af13160a84463454183ca1502371c10d27f9) (ReplayFast.packedGroup 6 0x2b0e364854c8de31bc42114ac189ea0ffa555c46308c23f82535ca6b1d5a376c1df8eb694d729ac1e183bd1bad29ae6ea83c11d49290e34386830a99290646e8a2f82a612e2511c5690cba0e8250cc545058926d62e78422936715cc16a49b187f611ea49dc1cb127526b66ef8f1707863bfa4d5ceff1d26117c78a49a991a61bea4d3c2931343068c0d88975025d267e6f88f73077e3dd2396c08901911a4e7bb8fc30d263f1a38dc71b0e5a185a4c5c105123d10ae215898b1f5d0f4e079871d07a5020e04180b2933738649234999853e1d2445c8616932f006c46c4995a79e09ba0c3c1ab0346061a4c9c05d27a636c24c7c8df0c5a0b5a062c009036e03124c5cfb9078638021d7c1cb10bd0b0e15f82d083b7235c0dd40a181c200a202cc1410d66472a004c059001216bc1fb941f083d023e1b482bd124e00a202ac8270f4d002604792490142016404780bd24ae0024830905f0346022442d4009811e184c20e861507da0fdc0ed80f10142002402c80bd0b4a495c2b38591008a01ac1c9807100aa0dac2eb90ff115218b4334871d0a9a175416182690042473c226847d0cc618dc9a591a3075e1a52161c2c304ce00a202ac08f083a0154004859100d60e4c41a898b170e2e2c0e3873d22e5262e14e8b6305fa0a745a8483593da27a417e89fa811f1e0402c8009083e023c3b9478186fe107a3b8c153096d17b646e84b2887f10fc936400987f200222b0c27305b103ee08c80ee80130fdc1f685610142076c98080590c2a184c2d28071043609fc1a190b104f203c492b844f0ace20d4010825f0a9a194c3e785ed0ee200243c080d51b1203ec6cf483581e2495c0228029104e04843b88835033e216a41ac0f124ae03bc164847c8013002441a4781806a03dc3c0878320a6207c3d081e71a0e342c65b8d12801305e466a8cd11986332c0048cbe906b39d471d8e7701aa157492f456184fe0d2c1a180a103b603c42b385e10ee2076c07880a1017a495c41a9301131611c42b0498b87ee11f241ac567008a09e412b88270266067c0d18835271e225a2b0c561083d1dc66d1926d05a9178608e81508ac303c492b847d24ae159c2c8806b072618dc32e85b10afe1254380873117d2371c1d7923a879f49cc0f34151879e0bdc2bf85b08137282c14b8a3280ab015410d805880ab0fb41fb80550142076c078930101363b9c77583f91c6e0544777803500f61704934409ba4ae113c04d87710f3e42843d18777007615847d483f91cb601ec83e45618ac217042f0898b0dae0fe472b409b8ee21e7c85087a30eee1e143cd90471f0e3ca47ca8d3107f2394c7cb809b05421f323b8c56125d1015605083ed00a90e2606a8d7e8143016c11f84e680ab076c92b844f26020fdc4c7846b07f23e4c7748e5500f600ec02a8f9f1f5203540ae88bf0ee1015603d803b03b215742e0936f0f361e8c82987771bce02840ae8f8b1e5a3e7402a857b0711263e7788f991f5600ec1fc8e5d1f5a01ec9b7815d24e5262e2e0803726de3be43cd87a30f3e411c3bb90a11ab21d9c1508f8b1a623cb20edd257021a262a004c1db0af600224c5c059047e086c98083f907ee0fb47498eb91c62262c2ae8ec4931701ec01b902f0f361e8c3cf904720a61ddc850898301423b142e0909b1bce178415084c91d6a34c474f4987a10a1f324c2c825092d260e01b8d589303170477c408f817a08fc92b80450e02074c38b885b004223aa045c08f0116229210ecee9043a3caa47cc5b7256a10da41ad05f1d560a4a411c29d15f10c7618e832304f917b62a382d90c5a0c6c162401d8036007400c85a311f1165e1c185b50afe22a202cc3ed07ee0fe4273805b00b2015c00d80192602495c2b38597083e185482f8613104620d42f685b51302218a2f6c1270bd9260613c8d4b04fd03ee03d815d006a03ea2f6c10d0bd9257e46e84b890af0c9c1384835a4ae01640d2925287e717041c385590c360fcc84d482387ee165c20f8615212e139c02d80570faf417c72c45eda4a619740cf847d091212e4490844c8b2f1074a0f85b68a630da42518422887f44e483940098ab217041c384a10c36215c298880b104600220a8ce371dd60574745414d82a20534014430f887e11f2062c567061e01141f68415018a01d2187c5f905c50ba601692aa83bf380c1df8fb681b319bc39f8cb112be456c17e81170bde17b441a882b0fae1fc444182e926ca47fc34d861d01b20c3c2cb81de92ff068c8b2497d86d604740dd497b8182107a4bcd049153925de39e81c700da392a4bac0ff02121e3a4b9c10d0cba0b62296c2b7067a14b24b8c43916b525a6130815122f60a424b2c74b09b61472256c491095a12bc211806525e9257e2818363022e41c48ad495789a20df24a9c1d32591253e2eb8448929b05b40dd494b9296253475f845d1d4d253622884531d61252e5218eca928b02340dd49418d6a0ce4a05462585164c42311c6671282188c31286130c2a108a4a0d3850ccd242e2ae81e882ff05fc485406582fe0192477c17f11dd16160bf8584927705fc945493982fe4bf2006c17f001924de0bf9362926705fca04492f82fe4e2a0a3c17f028d249e0bf9056924305fc7ee48df82fe4f22466c17f1ba5231e0bf912c916305fc9ec48a582fe41da431c17f25b91aae0bf86aa8c5b)) (q (ReplayFast.packedGroup 6 0x1c0c5704ae38e3a19e467740618b6e04d474e8591045e03c48568e9f206a01845748aed15be2b944e68a5f0f2a19bc4248d050f16043457184cd0c7e4434577886f15b901869e1806123bd3a7e74e8591045e2ba45768adf1ffe2b6a38cc1e3008e021493188270e313a760e894169d37068c8754d1f9a3e278a745d10f0cfe387e16586a49bc733242b282e2984f099414a422f845e309c11b822e9bbf218c2a643b594860bda11ec5d7076a4b3c2c482f6845308a411e8de2845719f41dd4229845608a470f423d847a08a47a243c19bbe0f0478445758b0615d2742c47f0906137c8394e8394860bca73cc6470ae534469aa90c88c8f17342e885048c83039416245238c8e148c3204c5b8992293a613c22d1bbd2b3e24e84cb159d307e6888c1f0672316a069c0d301aa3dba554cc271552311419c8c14984f2aa419d8335184d39de1ab93569ceb3c44749845b1e3514be29e90df0a5d34464b08ab882f706a4688417382f605cc0dd4e6b82a612ea734c8dd096d367e32e848299531c946544b2d805203960728d9e965717dc2c747d78fae4bb24a5cb2b129611845964d5f8ea2357a62bcc571cd126d62e589b49c33110c64b4b6391622d8a6ffc03f1c31315e2cf8dff18ad39a66ff8b22997732ec5944c47988e4a22732ce7b02b63b0272ed0cf078d396e19192a10589395e3f28b0e9bfb09646fe4e53a24e431c37f4e4b86ae0f4a71bc67f10fd38c6343914c9c5b14f429a85b29c4f15cc6644e25869609fa564c2a7159134ee01c8d3a9c3300dc01d8e2c80ff49fc03f463580ba4bd2228c7250e3e18d4451432989d2120a15fc4512025014615f805106512b261528a3295532aa456483371561384e7098a5e9c2f480c8574e1395d22bbc3bc8adc9c1b29c45a38b4f0fca2c52703c869052538068f6889e9bff16742cc8b249bfb082c2a64dfb889e3522440c881209e49e2688c1a1030514c63a785308953130c2544231834608c2128c29f04a1051e0e581468c6708fc68841a78c66069a1cbc73f072d205639d881491d7492c47546d58a6a1b5244bc0bd112d213e05e884e857f1b1415f4c918e7632424b8c6c712e125a605f89689bf31cf480b4c138246304a285c1f10a1537d639e8e4a9be3131c8a946df8e761b7a075c0eb236537be19c93ca9bdb0ce48e4487fa62621fa45cc29f117127c65c08ae3054627c26b2cd6517152e7e5cf8b829bd33f847f384611d5133be05e8cee8e431c8460082ff1885376e044808d1149375e7388b1b13b20a7457b476980221da26eacb1d074a2c626e9d1a30e6e316a416c2f5262620b26e0c74f0c2600742114b2d88aa2cb47ef4dbb84f20c6c13f4db58416417a6d8c73322e9232e98988ca9b57248424c4b07966e2c1c58d40f386ae03ca12fc25f04f1367e07481ba9ab335648ce909a8d6f168c3a786450d6d367655c82ff15412c5e07f813294cb2c5c5324d91961e2c0c17e8b14962f3a1419d8335162d29965398a6514cd0afe15f832a9b134c4400c8fd2904b209424c4cef90a233ba6c3c8d121e12cae7f68b2b1fb6252a6c1c47b109a4dd2407c80f090535fe87b80a29337234c21141f38b5e37043a4871b23ca07cc4cd823511d935ee46e885108452ca659484229af31d3c0f9477986721de237dc7490df535de2fd8586933f267c36c8dfc843b014c10e4d6d899e2ec2117cdf7045e3ba26b3c33916ed3596544833b176132ce19a8cb29aaf1b048784d558e3e1bea5cfca8106762e7a110c73f0e722ec210fc21f1dc23b3c1158ef6843f0884119821f1e65353608480ff0051306660c8b8b05f62dca285c1790a1516162c2806484433c9c1108f78896b054c25a4d4ba42229a2049c1a9012620b26a4c449078d350e1d6835a9a7b13342658a728ccf237c3334d3b807a38aa676c12319d9298e5388a6305fa299a567c4bf159d34d6299853f0ccd337e66f88bc9a571c9445440dd904e00a406e81329a4732f42da46a38e9e07cc8f286170d4634762fa857286d30da418d850505a92c365868b2705fa2d3a407c80f08fd344e2bf868a8c6318c4168431f811a0c7a030c41900c134460db91df0a1d342e82f8d078362068c4ba81329a0b1cf487c921c96af13945ab41af85aa06bc1ad4d01804209a2679c419001133be2ea854c99db10f424b4cdf808e04d266dc73b0d35324639e873319212a562af8563152a3c8a497c5650dd224ba198c3310d8a2b0a66bc24119ab160c4664cd191be248423f46079b9a181c7364ccb85160902664c7250e2e1a92661c6c50d92239265fceff19e6115c7884cbd8b024f4265dc7290366126a65cc6c5066132a638e8ca8996f3e0c6fd83bf1f1d021e043901e9963133c9d84ca98baa290a240d26d090132963a48616993f19ec10c4c9da0f646da617c921219d23d63a788f480cb01941dd46f18ce2500a375c6eb0de120164028444985b068c4ba905a82ff0adc0bf4c1b8ae61a8a608c36d051e0a4402f8b6296b7017c10b49978032265a512cb5b185e0f0c5124c0d8a7e433a5fbc041118d2f167108fe50786407a5e0c28100f20db421182931486162c10b4b938bf60a0403c836d0e9e233c2114b638a16085a5adce651cd20f046e44b2d88be252a595c94b08c63fb24cbc00f132d2ca68cd86850a992be64139242942f28b452482fd142d) (q (ReplayFast.packedGroup 6 0x3c9e1508a208e531c543944ac78c7e2962558c1c71eb12a8e5518ac705fa2ac260bc11d1167290c4594969858a25a410c4a2b86020bfc50a472b8e56305c515833513953c8e154939e98b3016c273458790121bfc2c3404f809e31645a64f1f9d82407422d900c84230a241084c9383fe324a787c1ff113d3c2e44f82189e13038c4c24f079f6615dc77a462f8c5e1252556c9bd155a49bc4b04f0182a612ea77dc25705193bde2bb8f169dcf3b24941447988f23b9c22642e785ce4e0a764d1271d910ede90c80c3018e0eda764cec927a614cc9974ef188ce49c246dc8db23b93bbe19a8c229dcf4ddc2414ee39c46115c70d406980d200a269ecd3d16650a363c7828c99270a2c44f471b8e36324a76ec1c30a2d3b565a78b47099e29c2596cec9085905e60f8817903c60a240ff82571659029605280ab039621ac4964ecfa36e41bc9414ecb955a299402782a7182d3b2689393d3109e4de41464e058356068c0c14d9d8f1e0a422c3c42d0422161c02f8414923b324439b874119290306060891c9a97039449b458f8e2e163a691d0e11e2905de78884571e3505be0bb816f037531f649090d2967338147d983c31f910afe99582bf08ba2ce215fc2bf1fcd2cce6a58b3296531c545944051a0922a740284ad395a613145654b298e3a1c9459441a5888a4d740d247298e3a1c943948b289673114c7ec497992f249b2588c2b7075a1c741954a699a46247a484c33d1ae9241e3048a69121227644838b33167246245884c3f853a298225dc8dd09752c1e2dd81b2954b1d3c3914a63954a298a390c721160d29b62688a6c954b367418082fb1549302651c84cf137d1ae661f8c0905fa31f2254c6b909513b1639e8f0b1d7f1cf434a4dab9d56278a4c5cdab1315059612081649d7b0a744db4eb7a56e274a5b7cb8717520bf45b74eaf83a6416a74fc83d0ded26a63a489a89be72d5417e8b5093170d544c54069904e01a26d5c1051a452e0633a8b1c96d72dac5cc82fd1701348e05580a5104e435a4a2c0891289292e2ef9085121529160098efa815b02b40538826938319f43544429956230f42648c44884b270452284c91495100e2148403084926a605e89a89a27234c84a4ce5817a1a8a115c67b045532f64f289d5066e274a571c67b15c522d62e088b48c6318c47594c9793be27544f285f313a5322e4ea919513bd2c264ea89b706762792214cf81085237ca441c03919c91fae2e18ce4812706c404947ad91061a5238dc4c9191508a626787ea82cb05941148c510ef5161662891dc845305948f2935f0e36365485681351d364924454905f0f5a1c0c08682290ef6347c53183a31d562c0c584875503a64b842c24b099bae2c246fc8847102610648f34b03853a0bf457847ad82ca1eb2327c64f0cbe1532411c9d50ec6277a2b6c8231639059620e816483d332f42a688db1b5506ce2ae856d21190696490844482cb018409a8e9b034a05942c181e90366084c30991291af63a7a10ac567220507a609a810d183e04d407f810902ca160c3d88137039606f407892491d3618240308c970a9e14d429b8565000a2c0c65f842d042a00641178d5d268207a49934b038c1201844048213050244a44b5932704963acc1ab827319fe08bc7068a6318922c349a382fd099e37b45814cbf8bf6380264bd10302cb04d40b2891b821a307a0b2c135021a02f40b28d790b52325c85692491d36417c35b81050a8a03fc86785eb0b7603c40d2860900c2246c24480f3197229946eb8aa70c3e32fa65cc25d12b1246e1668d7b04ed200665c82730659059609a810d183e184c75b81351d36417c03093dd123605941ab83491d65059603081351d36417c48d8d230bd63adc92481a5215a1854400816492374f3c87f82c704ee3abc13f4165a7ba041408680f114c631245868d130916133c971842310921ab43c5824f02ca299458a89d312362c420b2c0f102c9240e4138902900317ac09a810501e242b403088650bae06f45318c49161a133c97188490f16093c6c88165899e0d0c168827704fe0c9404a816b02ca0fc41fd833b02822002691ceb7026a043407f8e9b20be49240d28f7f1f4e00146eb84571f361854617811f1a453ade09a8eb581fe042474d80bd00c215941668d0d104e240c2da4eb385a24a5c16c4eb19f1237dc1df8f7e9d3f1d3c05e84890d4a22c43228e9f0425077e0ef8fb09d5b2bd405c934c83d307a43cf90a11d593abe13987dd25213ab61f883fb2136177c80286d720153aae592829d15fd3a9e03388ca9d4b02bc0264e9f84b215d274ec5fb11d5307e2b3925a930f15744c3902e92c3258460f40619d3a01841bf92ec9b9730646e54e9d883a018268ec5a31a3a3322708c5d10d9908f69e9823c8e07041409a4061826a041438181351c22018411780f115d22bac52f89cd277a21243c58e9d06f62bba74ec1c3099e093c8344e11a46a1c0e9768061883201848f287031d3608bc74e91dd139a45c473680cd1c213a7692493d30fad3a2e0e888bc8f7f11dc3df4703826a3a6c38c91292609018603092b50e064bb273cc581082935ee0f18e788e0704d403081b30b52168c64b822f0e0506ce3a78e8a834b06940d981368e0710643814c97817a1d3c09a811f10ca19f464b8549034a189c6bd92548e072ba456d8ae5139a) (ReplayFast.packedGroup 6 0x50524dcc05b00e903f607e8a448f3b37cc9a54525a6de3be43ce8525253524d63a6874925d9238e35e916291970a2413b485d853e1d1c2d385ad1d3d211613b88450c8d192632488e486a71c541a946ed8dda1b9c46f8dde908323449af4833882e0faa411c8410731207601b927d25d51d5e3ab91188f2b03043ca88ca9003126c24b87150e3a12e449c40d381a6497a3d7c44f219e0afa3cac725254e10523c7c24900c1062e0c58e6503e51a0e00592470ee507ce0f98a850d061074543468383e62a14798837f14f50c360f891d483e70c3454381f3249229ea0f9c6831372071c0f98a8b1962214c3f8884b110e0c345438a77151626e40e3878f15120bf433883971b7a4d9431b8a7f06663c823c7c36f19d2002c92346838d0629ec4dc830d150e0a8c52f934904d707f41358121185a1dbe039878e8d070c349248a8683e71ebc1868a87249229ec3ca884b110e1d244dc800b053a29d40f98a892546492453d87490016238c3718a7703fa4c1c13586830c2e16ac0908c2d00e61a5a186c9b9061a0aa43b747af9372297c151876f86f629ea186c30d14ee26e4304876f15021a2497993071e651dbe1868a7713720a845e68a7514fa376c979430d903a2a244dc81c70fa2212c443882f0ede2a0433a83a3061a0bf453d89b905422f3453a8a7d246a0cf4729476f823e2a2c40e8a891372071c3e8884b110e1dbc4118a7f021a1ebc4004823866626e40e3863f1bba0e5c35a8a7b067a29e23b7c11f1516212c443882314fe04343b787af14f5208e31f8397246a29ea40ed2b5100326e41548a7a8fab37fc69d45f9866629722fbcf7f0aee3ba22fac2731d650d1681b8fa086831c5c6aa4247a4ba091a183ca6d166505260a48ce513c505261a0830713b205244ed811f23ca47a44ee90b90842477420e89df249227540db91ef136e130c16f8823197a27921a0d1e50292276c8ee811f0d1a10744ef80bd2492347c8ac88a927860adc03391191892274c0068749049626dc3f289e4860f1a3420e89df23ca0c1c92489d51a3e456415b89d3072227944e6835713310c1e20e844f0d1a47949248c8b066626646c68c27075a325a0a4c41d0682278c4ef873d029227943a492490c2e44644ea85f9139e072418389d68293052420c89d68293277c1a086cf029250344ea8795139a211c409884b105e278c0e4850123ca456c98c877f169227440cd81950e120eb48df89d286831d3c30b85f913ae44644e7848f06823d444e843418bea1d3c40041498bf6273c1b287170bca27949af8341029226dc99885f6868320cc4f1414993c619bc39985010faa217435a89d3068205244f19337068a274468f832d022e20722fbc9e30cde275439c85fb139e0d942fc89d70bee179428091e5106624d442e8d1f0d6a39249aa48338bf2275c2f2883310361dfa49ac93526892d261998d73169232f6199899896931074199935f16920a7c5848cbd02920cb415b86a32636309a5a4c33301620fec37d8b088a4f160429348f1a0de12645a492828a3b135c21c88f10a3a1c7469246998c7e1a646d2497980e242b24a7c94f12f13cf627c818a9caf004c00d807496a32d449b08b668193015c0644ce999d2297a5c0cb81160933065338e57164d148e36b8523198241722e8c4f90df909b62e8826c9ccb3cf49028e649e7b3a8c72f815d1f8111f623e83f708fd359e6b38b8c8c5712442c4862b0d1538c6116801e82ef05dc77f4b1782322c5a6f5c2f11c62456266bc55d227a4dba42bc2cd04fd09d61a1825b04e903ae91e80eb0a31027631f8f90811b023404e85d110ad321666b8248981f311460782fd19092a566f582d882732a5409c487790ee41aa0f0c1e100ce00a279bc2c9066139ce3658e729dbf0bf45bf4e73a37a48ca72dc0e5064624da70cc2bd059d2b466c88b0d14c61f945694247a36e091a50cc31b143239ca541ca8315a1381e12e827699631cdc28b4abb99622aea5bcca8517560ce45bc4b5d970a0a745ae4825804210f441243fd80160ff43b94ddb83fa47526e0cdc113f50db6005877306da108a6e0d2ef175936364ef84cb13c936168948b5b051d35e64f589f713da27f41c889fa96bf2d9453a8b530ef22d7a65dc96f05ce18fc6e3462f8e5218bc65d4c6789fa14042818c669a7b137c8e74b498e4a0a42536cd3d14da2d225fcc29917b524ce2fd8bf891db23b44678932997303bc0cf81328b1f1c542c749c3898a270a107c20f10fd31266839128984f27444ec89df13aa27944f18d1f183719c40e48dbc9807376c085472d85121cb248bcd8d05b1200601289168f771ca43dd46c58d8a20025d0c08d1cb52be605e8e068423017c108491d8a1a24724e0c75113812b5e3648cb88dab02fc613412382463862247c5431af1079605e86d481430794050436b822e123a0bfc36b02fd152e2a58af8835b06b46e0492f8dde24ba48bc67f183501662648058811f079404746238aca188a29cc539122d2b4e6018c48959f36145678ad295a32eac5d084c915092b3603382408e3747543b944c18e362b4456b84c11599323e5c68edf175d235e5b289fd05422eba1e7c037079d062646b81888e371c6c26784c3191d3cce53a82a1150d3cc615489b88b8f27dc5d382a9170d136e3a584db0b8d3cb60fe85d69e5347b410487251195)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x93497083b7085515f691a805b234e155c2798a6510a913b616280e503c602141088d4d008e0b2c4138f6304e648d404a84ed00d6017402d8deb234e155c2798557086e2e948538149083a0dc461f4557a7ba4fea276c047059634d44139235234e33ec109915f26aa4fec8f28436858b03940f180850422353454f82cb1ec601c4124824127f607fc94890ad0d8908460728211058a092403884ec858b001c0f186470c9a2392108c00701ca011c04281e30422191c35085650d3e03fc35b8573115e15f4563808d14f23d140d1890284233d8c1088273246a078c16244ed810a078c6a6421198f203947b1827304aa0b2c887855709e63784108805b025a13b22abd23514ca0fec346941f060e3f2477a8fcb0aae4982072c0e502690b16351843681cb3d8c13980e5059d057e1fd8fc081cb078c0428041104e04cc0728f630346057c12e8325057a001c020808503c600a4768805b0cb615cc4678d550d42163a0afc6290082039404281e302be00a4162805b0705057e0728f631cae006c3148273010a196c15c8897252229ec422824281cb31e47b18273246a02140f18d35153e245c167854f0ad2159407281bd03a602bc567806b1672086c038802901a20af4076929102be42e44c291e507462ab47518ef31f6241347df415f876e0fec00f8ba5240e21d40af929e967303947b18c791a6a2a7c13989170ad215940e98085015e2b3c1678b3909e6437c02d82ef10fd2ce61fd830726e2481a567c273246a09246f0824d25220c2c1098cfa849b0c1c139825514ca0fec59c40e59ec609cc48b8565153e02bc0038537059e02140f18827049a023c70f8d2b005203940638ace9a57006c4cb805b1a560b12047c007011d31e60588f62959f001c0d5872d0486231a24ecacf2412127463c84cf18e93d8e0f18f63039602b408281329ec702148e291eb02693d8626781c325c63d941294ac388be2b0a70fc007128a09c23e2d2b5000e387c33f8f630e9e3d844b987cf246204741c180bd05b2195c32d88511162365409a87c50d6e1e9c02d8c59107626d4363929c9c3f19fc7b1874f1c3e443a711c0070396249c7114f619ec23d8e97693bf0ee53d8688782c90cfe2a127acc3df0dfd359e15189fc996707cc6598d6681e71b040794f498bfe389a107c58b041d3d16003812d0e5d3bee00880210edd287e0088efa829f110c0a747e98fda1fa43e987db143e0baa5d0c8490f16211c3ed8ba104a53d0e49885f69e831944330854c9e7f001c4a280dc83b7001c0e581da9df7008477d4f37800e04d403980dc90b7074c42d4f0f86ae195c16c476f9e1e23aa392d30703fa1c94120829302421dba799c5991a093cc63368f129d5b04740064e79a3ca266a72ec7e11a6a38548f29159114e0b246864e4986164db46a6499b800e1d244cd86169743453c8bc420586860812191c0070b4a02f43a482351741023e1918727011d03be07784b92719175641e85d49c47072c1284e219e6e0d6a6fec5450d6e4f7267dc165086d26566ab8994958711747634205853e19fc3ee81f919f6081432d864d158504be038812e9be742747744ddf80e201cc0a64d8d83fe0a326c4c0091b0f0fb420a45a1a2d216826acc07100e600a2599cd35166534462c18d109aab218c354427b849609ea692c86124d521de30680cd1ab11b667e490270db2409206ac0d510ed33a67018e230db23882291c5590a45335e1ff841907d5118678f846108aa404a61fcc3f25be3ab47554c3f85322f6c5da837317ad2ae65ee8b27053228e2550caa1187e26ec14b89b695432ad453389bf15720dcc5504c3f854630fa60bc91d22412aae21a8e9d1bad272e6f48aab08be407242ad37117490e161c28854898f10944e584c714a12e864d485ab0dda3552563cd070525085e29f87cf042d2ac621a8ac7009d1b5632b8ce8804b009466b402380461b52412c55b213517162e28c168027004c41244ed800e13b2243c007090d1d2e3a58d248fab0e4c3ea494d85163622396c05f0e5903a60748ba082eb011c0598175000e25324b4c1c915610dae1b5921a86d300644b4432186420da2581c3011605355614f8e9e9a77078c6fe495982aa1b2c4ac44ef89de1bf2699c54d07ca33ba692c6bf1f0933a61ab83d299af19fc4534c9f8ea21aa46af8c9e997b133c3e1d2e30fca2124125878b0f8609e2650c2031a99325e04a877c9917074c8e346018c02328262dc56719e600241f68a8683130a7c0e581888b13126424b85890771312e6d692b30f95309e2278e5c979b353416c4b5ba17a39342ea4b4985aa44249364b33881a4bda594c99700e92aee1f786fe8a17090c2858e1481eb3da407a4a8b83620bd45ad4a89899e316a228c45108292a1e95e8e790b61049609282f091c717fc4714a858e9e1a92540cab71e4626fa22bc4570aed29fe265857694fb40ac5df4a7ba51a09c2052c0bd014929e605e872f1179032674d80890191112e08281cb08960fec8f9444b83960c120a9c153089529de55d8c4a948734cc52146d58a9a21a436a4a75889611148728e57246d294e5648a5294db025413f485d853e195c6c343d390ba0f4a4e4c1a30362272224acb290929297e0d181b10265024e0498ca905ed29762db910302c920769b7855d0b8201ec40e879b19ae414c8fa49d7847e) (ReplayFast.packedGroup 6 0xf4407884390c6e1c2c0cc81930e0a13f425981670f121e343ed889b0dc230ac18b824b04f22eaa259c3d103f6139427e84e3137a38945bc44ad858a1efc21c41fb887249541628cc70596363c6cd8d3927be1f240fd43d18872140c27f850103a6105c1e8925518ca047c28c90b90d0a1d8223ac2cb28010f4621c82c507a2105c0e984750c4e434c08f843112ca34d409b92f7111111d621c82c507a2105c07884d922ba073c6b784b30c421c7485c43d188ea11bc1e88c8a886319f425643e78f562042162c3e7082e0f9c16283ef0e9603c421c82cd0862150426e94010c421e94a0f8b3325c11e9607882c507ce10e416684310a8213743a594010c420fbc91e4621887218dc38585030332064c382850118ba2af463587a5184110c628184ff106609f45c743e788621b4427f84fd0a06188463683e7133a01ec1c9841f1a9a01740b24431892a188427e850309fe31b41f2850309fa267421c91dd0e5215946c084311b5d188621c862107be4952310c40d0a321252162c3ef087211bc16288210c42103428c462187de10e423782c51042107c38087152171147628e87150c41208624a880da572140c280841718d228f41548c32892b13fc28084fd18ce0f7c64342c5858a203420e83df18cd0b1620e80bd087211bc1f7850309fe13f420c8c6d12e20b142b288e10b021252162c4fd0a0610641f784ff18da25c405e852b0e524d7c162480d8a0613fc28084fd190e106c63247a5867222723a5c2cb087110c61de807a8713414c692409f9b1e20fc6d9407b9ad60fb46b58cc700f6365c21c91a719c60fdc6c9815d0712328c066809f0eee1e8c9128d08871310e48d38ce307ee364c0ae92591b46113c6c583891a1101ee21c91a700f61d2c67b407b8872140c1fb87a5089e11ac03d8da1086220844058d411b7d1e9621c92590e962edc656474b907e343a310c7130589134e2b2861509da18b42da445da7be419493b41fb8c42036c0fd44398872331c1fc8d6b09a636e49f4845d09a61d2c6df8d15007e1354406474b9a1e36e401f874b1b6511766dc84d30872333422e87a5007e32d2406c3f11b251d2e2af874a8ff30fc46c747a59b72157c21c8cd3199a1d2e41192be89ab31fc9f144d387f6331c21cc4d5087236e46d985591742134c1f78d8e89a700e42ac83990ff2210c95f87fd0f4a41fc68a4439901a10e41f68d8e887320346dc8db31ac6134c4068d6309aa36cc6dc85030a022bdc6b886d7257e210c4338ccf1a522f0c419874b07be31ac21c8c6297872f0c1ef8be18a0613f4633843918bd2f0e04885d309fe140427e9123190e323487a91dc95ef20345f244d39ad2134c5e1480d89aa36e46d985031a8220443d2880d20fe340a406c3f70a0635044068843257e345441fc50317c113566d98db90a06135457b93e9107e35c257bcdb315ee0fdc5f18be587de358a5f1c5031a062f866a08d7d10212bde281803907de363c6a093c115ee20441538bd18f4a00bc687423b8a06140411d483f9a2a41fc3cd90531a822f4226acdb91b66117436b85590a0635ac1f68d1b1b1d01ee03d850309fe20fc26a4bd187da364a5e1c3ef1ae1135627f84fd09a92ede03d93df20ca0ba25d0d3df210e4b9a5acc22d25d50d3e1a78b2105322f5a549ca9327c52bde6a08a93a0962092502d3cf27ba0a7c9fd856517d61bb2256d0b923ba074c3a884ad283d24b60e580bd21e624b20b8c04102e21cba0b7c0bd001e006408d816f00a9180605e807300e2076a0c1c0bd082601740ed40a5820a435c08d90b503960d54052818280b306fc02c418f831e4ad43008dd6933723a433c8a8492bb010466f495b91ca42f2300c18f12b618045f1495b831e4ad494a8a048a730d5c3e78b110a720eb2469c4cf1741063e5028be500f230bc5f08b590c1249245e882a315ee4d64696818f17ce234c54993a5020a0d5472e85ab122d234e4ad895d140a01e45b0918905fa2f0c5db83430fba4db4650830a831f2f8450280791cf2266c2c888d30cd2063c6824c2f86fe10744b74b5996b225ba601c34b05b12d6691a834b16b12fde3308651112d2d8e4b490fa9673157467c4acf8d760b3a556c00b05221dca18ac13f062911860f981c1037e27b2229c4611e3e3b1c2298eba800f001c6aa4641800e190253cc00714f1022e003808a928b001c4a246ed800e1bb2532c00717ed20060038800892b001c24a49b5800e396a0d2c0070349263e0038c84930b001c601493b800e31f20b7c00702dd24e60038d4a83d3001c0f44937800e30ba497c0071af5191e003864682e7001c0b94927800e26d2490c00716c5240e0038d828ccf001c33348ef800e263a06ec00701b91bae00386ea91bf001c49748cd800e3342032c00700c9231e0038cd4875f001c1d744ad800e12b2311c0070c45229600388ee90c7001c49d485f800e24e242ac007126d21360038926908b001c490482b800e237a3d6c00711991cbe00388c68e4f001c42f46c5800e2292316c00710c5163e003862c8afb001c4264557800e1cba283c0070e4d08d600382348a0b001c28344ed800e1412211c007084506ee00381ba885720ac3d642c5a3d210e4737424d80ba20ea0f1c007051623ba072cf6304e631e4072804703c602141088d4d058a13b412a857d246a469c2ab8de114ca)) (q (ReplayFast.packedGroup 6 0x1b3c3a4807b0b76176a256c7a9151229442618a5688af36ec42a43a7817a0ffc04984bd16a235fc1d3442f80be08fc09a43e991ba12dc22083e882eb36744c7406383a625f202fc10d183e08fc2d785a5043602f43048d2d0c2a10649e99341264e157422b893b085e017c67f82e10c0e40bc2dd87a30f3e01ec3fd90a1057e3e4485b87cd1fc1017e22b842f0b5e08fc60f8d2d0c2a24ec20c93d3264e4d0420e85ab0b4a086c05e83f10bda017c0ba84ad25aa0214053821900c632a44d483171a2512b605e886b238505d62d285ab017a0fc42f6841d0b5e086c058806306ae26a2031c623093a0afc2bb8fe080bf182400c806300be05d40588a4b0c3e1b3c2e0849d2009115e20c93d30b5e08fc69685a5017a115c1fd83f1095a006c03190ad100112b602391df04324b54784802888af307c11f85ab0b4a086c05e86090c2a184c20c93d326824c9c2ae8cff205e1e7c85085dd0b7618bc2a6442f8c2a10649e983ef07f6184c60f85af0b5608fc10d80bd0c1224ec170842f0b761bb4333442fa6824c9c7c882e10b823f5c22b900285c3181c9a08ef9264d0ace77e876b1216187c3cd85c30f8e3d2c79282b31eb907de0fb890a856b0ad4170842e892b16bc696447581ca09da22ec18706ae07ca191c55f186d0b4e79193aa84d322e416789a9026a08fc1338ac700420af42ca826884cf117409a82d30aca0a7c45c8323233e1bb425e857f0e3a19a433186370e9223bc1bd885d0b2228140388073059e061c56380291a1a0fbc677826710aa46a40e98e5116c64d2a191c45d026a22e43a488a908460c8c72b8ace85a722e41a982d30646395a22ec45d06a643c46ab88a90c61117607f810d0212041442e88b9053e159432882cb21fe117438e919f0afe1a2c08f84750f960594038812d1a9a022c4a28cee88eb0434502445d8e921aac21183230d7e1f2c0b2812d0ed2055c53c42d385a60d4c87888a90d75116675582a317f10d667748fa11f4a395440e8f9285ef159431685b2833318049d14079850201e44344193815a04ca0c3c199032619441ac8105059e13e408281cb06b2467c8738187060a43a44268641008221fc02d82f683330d640cc4439a1d2439c0c38600807300e486e442f80724c3a202c03924990f9e01c91be87a300e43c843af80721e4a0cec03903390e5601c8858862f1bbc3748422858b0d6427c81448477028441641858396061496681ab0c0242d2119c9f705462ba20fdc841116106660828f3c83270d642e841039bd2272c5618ec0813f46443b8407b8aca20ac2a64039813e36cc21c81030aca01ec2c08193033216cc10d803907e2363c9f18bd11021066608184390d4218242d78613017a134c41588c10b9e2a4c6c7419380f6040c2c084390aca00e42d8860915261fe203dc07b1b01040e6a2809f1b5e343c11983e700720fc40814167993a3b9a0b0c56526fd056e05e8d4c80f7027c03d83bd1b5d027e04f8d6a80f7027c6b5803907e201ec3ff880b020736cc9f18d8e80f716441df823b00f5027e1fc803880f700e46538d2113ae36ba01cc09f07de00e495c807b0a06105c20e810302b614746188a3b055231820adc039083a2032081c039083a105c95c850309fe30d463782a9147d01ee03d810308be36a2081c10319d500e6081807b198e10e428184ff09fa059c0c98acb00720e5422781610332101427d86cf03f6056c6718d1b19ed07ee2818d5b1a3635420ccc1fb02c3064c27f84fd02ce2b2c66383ef02c205746d441618072064c27f84fd00f60fbc081839302ce2b2c0b08cdd0a0631b41f0840d149e106464482a7167e113c4d7843919c233c41de849d19ea192446f403989fe13f40c981671596140c636810300f6331c20c8a4f19120a9c2bb8039058a057466c403980720662162c3ef1b5100e627f84fd02ce064c5658cc702b6057463a807b072610e431b870b0e0a0b145608039191a4474436403989fe13f40c9850318da331c03d80390e1e1c1420c8a4f19120a9c308857709aa3422162c07b198e15545d08d8e8333040c663807b0072338c26a8cf68327064c1f7809f9a1e027c6634193862e18240b3810300f6331c28184ff0a0213f420c8abf058a0ebc0c990b711061fd4294881f085e339c0ae8da083270ebc28184fd02ce0c5c20c8abf02c2040c03d8393087218dc385819903261c1466e83d118e2227426884591b410f4628184fd06ae2e421d7c07b07260c5c281841909fa059c55f8b9102c2040c5f08cdd075e0d5c63843af8a0613f40b38abf09a236a20b0c103198e056c0b08cf0858b040c1628cc6862f07ec1ef841e858b33dc0ae8dbe83f701ec1c983fe82cf05640b383ef198e01ec01c845d1b1d059e0b380bd0832040c03d8393087213fc27e92cd07fe103c20683df092a0f846448a4f054e2cfc24d87290aca18043bd416789fe13f42818c6d16ae040e21c82cd058a01ec1c983ff087207ec18b8627095a434c1d780bd02060b2ca00816704fe07ca081c0e30296040a1d7c3af07a20b1403d83930a0613f463883ff09fa12b41e8850318be07ec07884390c6e1c2c0cc81930e0a139455f8167113a0ccc23a43af83f60b1403d839309c60ffa081c3af0206030218bc2c500f60e4c1ff81fb058a4574663807b0072059c22e82c51b1d059e0fd84e3097a) (ReplayFast.packedGroup 6 0x8ce4f681c715be167c34c410f801a043c5768aef0c7e27340e292ed044208cc1c884cb1b4a2b744258887072e2b6c1d6866921f616448f24221883a4bb2087c31706020d3c006810f088e088460d82328443073c37881f2821f4bb41d0831706020a8c1a7800d0a1a07246bc8dbd012719a41d6400d875e024c0068301062d00361d789f104420474086940f0466002c72c91ed017a2bbc087800d03e5043e47988f7139a043400592ed0c12462456e82b7075a1c5438e82b50c2d024e11083af13e24bb40878aed15de024c1d381f281272bbc1c38ae5139a07140e7810704661edc049863705c90e1e08e91b920de477c1c38ae6821f088408e83af13e20c5c1a782a3021e27cc8dc906f23be27d41c3c421036e0b7c8f781f2821f0a8c20d823303922d843db81f3232a18dc0878386883719bc0e781f308c2167c9bd4221875e08846e58447085e106c18b834f054627cc2228233039e07cc230859f273111160e4869c883710bc1d784471b9608844f889cd15da2bbc57281c5022e106c0f981cf020e08cc3db8517232a18dc42583330fa64cec16b441ba5da2d849a282330fda106c417931915c110be6e583af13e24bb422281f3085e0e9c577442fa5da10bc1d0444795b60a8c4f44445820e072c964442f88763964005834f16c207cc08381cb1a9e22ac0db89970fae1464676883b035626321d7c9f117162e3439983af13da073c5c381c7020e2b7c72c806d0b3e37d41b983a316ce145c4258803110e477c5c1923b225e18dc5bf82e51ca50ebe9768e4f03e62e345c589ed124a24a456f89f125da18241b98b670f722ddc1d6871d056e0434976800b056a47921d3cb6107431074119438786660cdc16b82b713d50d3e6b38b8c862f27ec1518b8a85c30d549b58d0d0156229a162c0bd0ca6199442842b58046134c16a420384060492159d1ab075d09a666190bc846b0434407413d833e04f20fbc0bd0f76160446d409b869e026c4ef41e99bb2436470d41e58b820e1c8178b3926861e6a0c2cabb083d03d605e811f10ca42e4099805d0ed2239a067cdcf04f101be00c8ea680a701bc0298aa480df014c1fc802300de033c82f81ab034629940b240cf80465054030406f80a6008c9824053883a0fec1fc806f0e9e02f405880af0152123c67280230c26033c03d892f0d3e134c41582350d8e423c07a865d03ba111424e80230c1209dc16682c91a22059472b8aab1262014c15940f5891e07940648d84819f33941f8874f0d4a16a405e86790c8a19fc571825d0be903261048e3681274be461c405f8e9e059402f80670e3a2482037c41927a60fe40b293011b2a38d40b2405f8b52008c3a781650d4a2294596403d80ae1052019ce9308c63c6a011c03d07f200f41f8805f007a16bc6968023089e169405e860904361854019807100de120c03d85bb012615dc7868f1921063a4a049ceff0c3e3f92037c487021500ce01985771fae3f9445a8e0a80bf0fec01ec03d0b5e34b4011844f0b4a02f4304821b0c2a0fb41f7805f1dfe3c5478c8e3f216e220c3fb85bb214201ec3e68f1a80bf02f430485771cce3f947f080371df2261c2dd807b1fcd00f6011844f043600f42bb806f00be3f5a037c023089e086c01e85770c12024c73f8e670b8201bc6798dcc8127008c227821b007a15dc304805f13023f9202fc02319e6123201ec023089e182427c8f191c7e3c342e0888319e63bfa011c5ab074206142d585a50b5e02f4304821b00461074696803d1fca3aa477f855d00764ba43cd87a30f3e1f1c3c290a10bba414484d85df0a5216ec2de8f551fae1b3c2a6809100be3f9c938807b0c52024c7a18f691fb203d43988f6b08aa0ad40fb405f8aba4ba43cf90a10bbe1b3c84d8fd70076261c4488fe109563f6201ec023017a182410d805f0aee3c64749855b007a0e646e187eb0ffa3c3476d87870122024e07b813501a2356202fc5af004616ac02f90c51d2626ac2318f1b1de21bcc54d842f04d2253a02fc21b005e1e7c850856300464d9c2d78d2d083a061492485ab0b4a182409a823f00be024c16a83c71db22c1c49e409386662b1c017879f21421e843ec856326ce182431b82c921fe024c33392710e6250647a181b320a2177c06785bf0b7a03241a181e9058a0b84268930c85c31f6c1ca917917fa19c461442c5956a12dc54b41e992d229fc87140c983e6502c72840938c6e164418b835708ba19a49a590fd1ca1017e0118135047e16bc69685ab0b4a0b6448b8269059e12cc4a794188047125404980e3058a017c2d585a5017a182430a8419126e211442f811f03d2237469985bb07ca108c1ff8491095e0324011905f1e8a2682064c21b05c203243624093858a017c0c292490b5616942d78591017a111c0f98461083a10640848ac702ca4d2c9ac8e5100e204ac09684cd0a2235342c4884b128a022c417888701260e9c7808b51106a2d74371838b1705111e162805f04f202f41208071025604b44a28d4c858b017c0c280bd058a02a407f804717fe00a2162c0472386020c04086c502c9061608284fd058a072c92485af017a086c0998119023a047c056818502f613942238f4306aa2dac31183c689fb16ac1d0cc1f074204d212fc0a904bd13e609a805f048113760968f3e89ab01c46a644b7853a2712259c0bd0c12))) (q (q (ReplayFast.packedGroup 6 0xfec1f78e551a823e4a0a1cee908aa3dfc7d2802d1bee0014231802f0f3e428423c8143047e3e8c217920b06b1050e23c8ee908aa3dfc002802d1bee118c017879f21421e6c82985f71f4a090c0a18f8919364c047c984010b824b946a083d51caa1314222414388f2090c7958ee908aa3dfc002802d1bee118c017879f21421e6c82385f7089e00fc7d2855d017a07642bd8d311aa6123c7c985c125ca07941c286cf1f4e18640a18622891f00140168df708c63ba422a8f7f005e1e6c8238f2b1a62354c23c824300be0fc462344799dd211547bf8005005a37dc231802f0f3e42843cd90471f4a06dc853845d00be23e4304841d2492177c412809b1f2629fc84844638436385c10e845d80b622bc04e914a88ab00b46fb8221088f086c62c821c888b0fec7d0442f8442429a02fcf2b005a37dc14091d51a624c047c4402d9dd210bc7bf8fa5005a01ac117802f0f3e42843cd90530bee0fc41fd805f077e3e4c7d082411f12170497293d3098a10041ea442f87f200b6035802d00be109e10d8220805b3e947bf8ee91caa00b47d1806b120a0efc7c9805f1f122b3429343598da23e4a016cfa50aa20f0c1ac8f7f1f260fe40168e5486b30f0c845422187f20fdc1f6835880bf017c7d283ed1f2637dc1108e55120a3ba202fcdf7000a3dfc1df83c3084e3e247d1861300be2972110cdf7000a0fe47bf83c3084e08847d14427800a0efc1e18f8925023e8a212c5830569106e7ac841e880f01e414843e7a65a31046408301166a1c941dad3b3148d0ebe26b851c874f14f429a82b4820f072c083923687430e94203439188920e1e2eb926c869f18b415a43478e7e1ce464a432584fe003218bd28303c63b9a17cc91d0a2d0b9621284c709a2270a113cd1f1456089a15ac5b5004616c2143c26f021e159c2db85b10b063c8492b824084df0fe413f423585720b5210ac21b001904e68db824081ab010413f409d8c2a008c2fd8235013a010c594409d8472008c11a8eb51d36417c2c187b1026e072c0e99129049608542fd806122ae035420c93d304de08bc09c80230c124c9c9a08cff205e1e7c85085df0d9e38342a3809d120d09be011806104e60b4211ac0d505aa008c11c85fb0aca440c52f829281ab008c2fd858f01aa08d40308e9b026a455c94b42358a1e342a06ac5fb0b1e008c11c80bd23da0a1c3b480c5165220ec08e8ead279e395c01580430266068c0e98873225236d4177807b08460c941378bf10d9a03547ab823481ab008c9e784230d9a127c8818e57018a16140118c27126e241c002822d1d263c4406a8f1a850f008c11c85fb017a4f3c143829302ca06c42b383b4850f008c03082390bf6440c10a856505723804624828704fe011c16c428784e6284a11cc4270b4608e433f8a85125e312211cc4270b52168c01185fb1b0a24bc2448b9304b201842878b2913920a4a119cd37219d089e4f18a3705f62872110c05314b9050e32388e4805b00b443b410f80460032051c9b909e5024e01184d2801b003495a80a3139a043c57481c7012618247ad873b15b2003400593bd108e1f6c0a1837b0a5a47dc5778add1c2607cc1b086b5067244dc305813f07ce19a41ca41438126028c3048f5b15b619c404980a3139a043c57493bd108e18247ad873b001a0dec91a91f715de0cf456e8e130c161012051c0930c122b641408f5b021e003415389f70b360a9c0a189e905fe028c1bd888d23ee27f43af92e303e5050e45b873b06f614b48fb89fd13d64ac40f9813f25c625043bc82f9108e18e431e860b080a3cc43f24093801a024c9248aea81270034049833d001a050c84c8ba7256a2eb41108b7106e627e2110c00d0a5a024e04981f323ee00320a1d2490019024e006924916f6024c087c37f0019024e00681d1128624fc5d3876d126a1ee45d7400d801602f472c92ed001a24d40878093279e050c03d84d30b061b048654143821e024c9e7814325da003472c8227279a1f5c83090cb017e0882113c10f01264f3c976800d1cb2002c0078019003636741378221868e26520a1c00b001a24d472c8143041602f40878093279e01ec9ee821500c2395c59486330086309c4f8828709ea11e20a1c10f01264f3c3eb81ab25da3964006886f2195043e00692ed126a1c8a049c00d126a4bb472c80bd0016185c46881fb00c21424563400da5da396405e800b001a1d3c04989f1021e050c2d187c500c236140db89971cae26144978127119a34da0a1d2ed154a0032087c00b1cb201844cb84e681274bb404983a101264bb4006810f028601ac03041438e8a07243a7800b0c2e164444583a3024e10648b8410f81261d140e4851710a61fc4006834f0546132c08787c513d1043e17d93450be607cc22589ea812700349768b8d15be27b41108b870e6e071c2659121109620bc3e9806d01262d9c08785910472089c279921b1012049c5c1410f91160e8c09384191706456c5bf409393da2b7c03681c70e6e132c8908847106e4bb43a780bd001622c435680930b2216a42d184a3111623745bb83a3170a20e40a184a71e762e0a049c00b25da1d3c30b400da5da043c727810f171600345c6863f13da2b7c0e384cb046607cc4a08b770126372c11c83ad0cd22d8a049cee51b7a024c5b34233821e2e3400681cb1716041411991a91b95) (ReplayFast.packedGroup 6 0x2c5410682331696278c09f8339226a02543f2834b04f508ce0da8a71028e2c540d98b4f122a244430487b8841b06cc5a78147162a06d4538891512223cbc304918913c5051e0a38dab028e2bfc4f182a124922d2a0a3c1b3169e45f412a8f2f028e44a20d9c1b306f629620d9d249164a06cc5769249164a06d45388b37099a3cd4424878b12260d5c4568ca5041a2c54536918c841b0d5c1a486c1140a1bea0f7c6870a7106d69c9800c83670d345a389e30e8a4874423881306de116420c89e3166202ec304809d23ca342c9e991dd167a0e947fc8fd508163fec2a8909b0ade16820a3c14701860034367841d12ea25fc41d81b3049609547064147818606c40068913028e0d548f041b384f200320d6c45b016d05b660a92d7187903f6326865b112d029e1aa938680ab02c40538055039605b407e8a7882ef274c58782a9162505be299853d04163a0a049c52707fd02360118248807b19544764015802a00440078d4c807702f472b87691e8900d63a885ad09da06d200ec001003a1d4435087530e2a23a472b80c5006a04b4086803b01ea0fbc3d78434806b000400e86a10ea6031401a847f078e10d201ac01d00021a844748e57018a08cc0db8126803b00044748e57018a0074086865d08fe1524119401d8002007432d82e3115e00d417b8a5f1c5a1da401e8ac71aba09b201ec29511f100d600088e91cae007432d928105c602f471685730cae0bdc34f8769025a155c6a68035011a0c9c36684b1283e106a01ac20d11f1007600088e91c5a1da472b80c5017a122466485491162143c00e812d0aae041401a803d0f5e13640ab816f063a0b4201ac09305a24ad40d58293006a357418f409383560b1c4da8d750125007666484891162143c00088e91cae031400e8a5f05aa0b6454a88550636024e149803480af076420a403d800223a472b80c5003a00ec2a483ef0f5d00762a48c268003008c02b87c50a1e0074000803d027a297c3b48e57018a1d3c30480bd256a08e468e86b71bfa16ec0bb81ad10aa0b54049865d0d8e27bc7829419036643120d6c5a90046168c05e8531066219f434f8dfb1a6e00d20bbc32122cd015e13c85a9004611742cb801d1cae168c497899b0fe500f601e801d0b4624bc16c403d804609f4006402b84ba0caa00ec0231cae1da40218075025a141c015841d00b60e0c02b937102564ee4062874f017a494c08286b71bfa00742e985cb07ca14bc2768157121200f40b7c343001900f672b86f704fa13ec3d789ee8057008c021807500b6015c9b8812b277204b42838e57018a16a405e83ff0c2605bc00e81ad012619e446784690b764ad4304812d0086494c555802b02ee06cc553403b808601d420f8de3007900de341800c806b09e44f7402b80fa00dc0bb400387c21052000c03b0faa0d646e2800100561a9c1c28da324b211c41de8003006a39041e883ed1c76170425083891bcd000e01d83d1007600ac1c287d506b23714353925908e23a54715844f1b460ef400183ed1d1e170445f8d24805700ec3ea83591b8a00040159265018a002405e85a7047e10041f683f707a20f547158e871d1e3a542e083d91022414c3da886103de1d9c7448ec70c8e19621eac7d506b200ac932844f0d1a00d471d8e410a461974723403b8faa0d646e28001007600dc1ea80090802031410d83ed1c6638bc2ae85c107b2326440843d58faa0d640158c4a83b702f40ed841e87a3391401a8e98877b3a4401a8e3c870b3a5c01a8e4286b337fc71c80351d190d165a28b2317be1d8a10fc9e916ce0aa45b8418983ca04341fc80450312002416c81e508d611c4227835900ea016c10f834486b307940c4800905b211ac238844f04360d167518fc51de63efc7328aaf1e39062e1fc818a831307941cd83f707f210641ac81891f920f7491a827f0e35062602283f907ee0d141f6803d0312105c02281e5077a397a1acc04507f20fdc1a283ed007a062420b840103ca0d641c283bd853e09fc0f9815d1d46469c2369351096a2a0a1c2c1e507da0fdc20c8417068a00f402283f908020d641cd8e6303120a7c306827f246a2e9c0f9877309861bfc8ea8ba30b1a29021accfcb1cc23ef42e083891a810d161fc827f00150c7618e800c83cb079492c82d883cb01143e5854f24b2495c14f810507f204b409586930d4e0fb41fb86fd068a086c0388d4d128a09f40f989fb128e2e645d884d10db239847e58fbd1f9a3bd429280990b2607921a2d259008a495c08283f90d261a9c16883f70dfa0ab409680f10e5e316410f8a7113c62cdc5a781bf09a24bfc576831d16290c8e2b282b4807b017401e428d80222572110c41f07c610520edc0c11b0d03d608f80f5093507660eb8a5e828715949c0405f817620bc1e8403f853e47840ed402f92d2122c55a402d9cae0a32002c02d1bee00fc02d8005084e139a002c005005a37dc01f8ee91efe017c1ee8fa31f4a385c9a983bd005e3e243cf86d1214220947c9405f828608547bf8ee900be00b46fb803f13ae3e8c1de8c511f11017e7d28609007e050c72a8ef90b8617047a78f9312461b4404e90a6807f3e947748f2b0286087400682430442008c7bf803f0f321e6c3d1904720a61fec02f877306fe107c20085f703b23e841a2832308be3e9c7509255093e0f7c9f08f9283b3)) (q (ReplayFast.packedGroup 6 0x27840df80bf06fe2c8c06c8b4d00262cd4268863f067636c4383851e81b30e3405fc0bf169a0dec0098b35168a13340ac8aeb0692036455980d70689036605f8b4d168a0dec5918013166a133479a88490f16211c40987db15d605644f081ef20f62c4c5ef82ad231a0a7418a831108e610dc0658709049622048938409165d035e4c88436817f2d144f0890d037e243c3dc8b1300262cd47148b0b017e108466281471dca0ea455940bfa5c6211c41b896d00b32d041d480d715d5004e05f81d100262d1402c8b4d01b2243c48687b906f22c4a05fc0d900b22d345918013168a02fc487890d25c62d84559800d086e461c589810b8686095458840d981b2048a05fc0bf1646077400640bf801a02fc06cca6f014f13dc05340c3820a0aba05fc36f00b22d340098b45121e243421b80bf0f722c4a05fc00d017a03648ab80c314be02fc08540d98bfe3324301865881af4b5c21b40599cee0032009c31300264c7c591401393c2004c20b8b2f01762d3425e890f06de07140e78a6f09920cc40e9941f028e036408691a91615004e02c81cf14de0c4c00940a78162029a02cc37f086d004e1bf8b23169a0cec39c844f06be27840df890d02f62d040a086b3002601640fa81690f1220dc8a2896d082e2cbc05d832b01ae0aca009c4e9012a105c597816d1676105c2749125247a1c5438b93d31d92004c47583eb073a0ffa0b6c48502d905ee27483af082e2cec597816d876e0e947fb41458c1203ac0a2816d14920c044ec872512dd05b607582a9028b28b40a280bb02d90516516806b028a05b620b8c30828b310c2cc82a716364a547968c3b2262104489740eb942e051435c817b18020ef40b6818f265a105c61880bb0332254c97089750d8a264c07541999a7e30ea0bdca17028a1ae415483d082db051420e86b8828b2dac1ee8721142e02f4038814506ae05b4996817b03323bec5e686370552310c60086711e65066639080bd028a05b41ed417b8e42051428687170e3e4e541a7871f0e2e02f40b691b10a1505b601188ad1cf1051650b872100e601c4035850d017a0c740b683630bf63bec413815b07120d540cc8145097a05ea1c4c363181e2a8c9718a17038e25ac4698c1507b230921b1c72102da008c286831d181e285c03581c7031e385405c8d35274a2a8c97184cf0efa025414e827f11a60d0c60a416d942e4ecc9968a170552143418e8c0f142e310c600816d0ce216641b1887d1a0a211c31b8395274a17a45518c31099e46d41c443dd8e42285c05e898b011a2a8c99683dd181e133c9d9896b07110f7650b8721011a4ecc1ab808d134209244c88bf70af23aca1edd3b3142d0f6617e8bfa87ab02f4052810506aa072c0388a5f21e63cda0b6c6b30d6a05b21dec3bd07a3107499643bd8542285a1c4c1bf223e0aa462288d318290b0e1a182c2870b44347b28f3485a70b4c540437d96d23b7c5ca433d82461dcc1bd91f7067a0dfc46b81f316be37443bc84a485a70b4c89f4359a05a2f2414e8a26868f0ae453d41bb8d861b1c4ad4153837615f40a9431f808604ac26e42639bae027421a41fd863e0786353814680bf0e2c0a0805e8247048c5d381e106fe003400583fd0ee602fc61681fd00e6048446c41e196e2048c5d3800d001602f41bf8b8903c207cc0e081d30ee6001417e8bad283e2b1c68384bd03fe080455683db175e098c09a8f370a1e09942b986a684c7092c05e80f11a9a37b41308b7a83c30d1c091c00b024607840f991f704c50786091800b03c2098e3b98263175a1f1424692b30a1e2b1a131c50d0ee62e24002800d05fa2dc46ed841e83c348d484b874d175e250c49f87b91bc9048e1ac92b5001a2e5c1ac800b017a250c49f8b890f8a27e43b98b71243e212c423882f106e0df408f81270cfa33147648d07158e4fdc2108baf033207cc8c3896d16f62e8c1308263024611040f088e50fc10df62868b9b076e0e2c20d8ba286b32e5c5d68359070a2e2491a909713f20ccc3a681c7175e0ef46ee4359972e2eb41ac89f9038e144c424887b07122e2491a909706661d345d7837d077b1ad46f24389975a00341b7800505fa2dc468383fc870b0dbc3b9436b876e106a1acc4cd09960d640f94369a3a2190c06d836a86b3061c5d743498e8e195c2a44347839e2e9a198c331163e2d0415489dc86630ebc5264063a15a3a6c031432b8c3615641f9909b0bde21841ca881f0ce610ca185c6e709f50c160828a6883d72a7416740ad815a02f40f5804100a902b6082897f0159080e1648480815b073c1018b2103d602f40568198832704140e580bd0325080e10a80b103d7073c0f58355170d07ae08281ea82f702d464b8e04829b0d0c15b830b26da080c023814d1a4e21fa0b8c2cf0c521902098c30502e247ca055c105039604c449680ab02f50c9e3d6897904310c860e481c7146d0c7e82a8004863b1d146e9403d8e8e00f20f7c1ef075904be0078f288237046c09741b3801e3632003c67b000d039e07381b282df150c0b7402b8d9200aa037c743068d009e007806e8027009c009431b91e2125a17bc1551ce50a56010836884f70a7c521426d823a37aa119c0bd0d2d083615b82f0836b366400641b3892630349dd4147801a051c5a391db1e5e051c20e8b46828f2bb40da8a7103662d3c2868ed5028e) (q (ReplayFast.packedGroup 6 0x19c43218733085501662b29381056a160c0b092bd074e015c5f8827f04f2188c1a18ac714be09c49448c5b0606088202bc857021215941f8819900ae16dc17185b302fe160420a81ab03461cbc74d405780ae02f42b280590d3e05fc2d3819101ca0b3413b4059817a15949c0848709a9015e1f880bd0aca11bc080805700b24e042438d5880b3015c05e856502fe331432581d91146016420a4057817a15942db82e30b6605fc2c080568333159402982b5012e043469a419587f226c20c8c8c50a0905fe20f83fb283d05ee1d386bd09d905b63aa912482d3299c14c89be828302f466f413b8f5e0afc0718102822b0d5c08a4139916215d208ad2390df9043e33f90c8816b160c01187b0812f02d41fc8097074e061c30987490046027408781650ed247ac08a857f0c5a1aac94882770dd200b208ac18700461da41fd91eb012e0c8c98b410f816a0fe404e80230c121b3ca0a842d264e3ac49a0822d149502d65f8810e8133297472b8266812f184c05e87490046014c42081fb0472007427686f521920fdc0b2403f807e36645cb403f886a048c01f8c41012e0dec6414097807e310405a8ac5134626941bf923518f60cfc3dc8c22807f02d45628a47012e04ec01f8c73024e0d2464180990fc60a740c78ec9049609548bc8c2281330d246418cc5084202d4562875f100e25b463b8431016a2b149718c7a807f0dbc52393b3013231ec3a28485012e04ec1af80b5158a4efc6058117007e0edc418841b18ed026604b813b0132058c089c5ad1b5902661b783b4812f0454640873f01321fb4443811318e647fc31b866f0d3616443e980b5158a025c09c8c8323a20d5c141411586de291c9d980bd028216b42d3816318f604543a383570cae3a7a0b1c6f91a0e225a0a0c7251816044c63980b5158a392c1218c8303e24ca49a24113816a2b140898cc508420d24641811505be31ec2188c76822b320c05a8b611589044e05a8ac519021cfc04c87ef0ebe044c0e98edd18f5044e964811f017a03fc09b8d59109a03de4a2827881331cfc1b78a47016a2b140df934506ee25bc04c8c82816b02d408f81050f4d02d60e78c7b18e6291c07b8c41038a061c6418739016a12f4890884b105e044c60586750746061414e818e822704140e591a881ef0d4409140b5820a09145cb409993223bba01fc03f1b32310201fc191032e291c05c818f017631848da8c2323aa07c4893824b007e2b140ff86051df602d416d80bd066a026409d80fd1a9a0b545a48f0f055a3314641922b18e628a43ef40998fd2224c9b28c830daa320201fc03f030e47dc6418c410e720cdc3f48376812f291c9a287ed0fa604e404b8671033602e405d82eb031e0c346304097a68a1fb43e98139012e065409f814125b2308c63b82ad0686500204bc139268a1fbc3c6833b148e07141af821b033a0454089811718e6025c0b1921701e2254c63d40979346269404c80970eca4b6c3c18ee101ee3a841668df2822b045409cc139181504ee1b783e6827321c41b7896e81af4c8403c403f86aa0d44620803f18160bec082801308720fec06b403f827202f41aa83050396041408e90f301aa04bc01f413986a20ed2016c3fb02720d2c139802d118601041fc8e570275052e2278391129504ee7f78103155504e61a5835706aa09cc0168437017a0ccc04a82c701fe04b4086812b04da014c42685570276107404d8263063a3b5c550402d817a010401680a9027100b6020802c8273016c6a6850f00b621fc17782d481eb4fb443a40d9936e277c26789e481af04140e5811b123e01cc12840cb9df61dbc6ac8109051a0132048c07b0d420c8a044c08901221052032d27b215a019205fd00508be3ae202fc43f08f501669ff8138804f0fc420a4013804e29bc2258b1300b22d044f081cf168a071c0e5810500262cd492892c9167501660138a6f0296016427292ca80b3009c53783550019009e0098b3513c2243c48681bf00be051c02c8b13004e2d14266851310921e2c3dc8b4d06f62c8c8c6800d012a0d5c192402780b22c4c0138b3b00be051c3378013166a05640e9837f17be02fc55980cb168240a46f880f1169a2bac82d83570b6e13ac0f28ba48197035c02f837f028e2c8c39f815900b22f7c5898027167627840df8013166a127c06c8b4d09a21d7416e8def1136206c14e8417019622041d08b2e81b315041ab812281af017c0a38013166a18fc5a6863715d60d5c27740bf80be051c1bf8b230e7e056402c8bdf1626009c59d866f00262cd44f081bf06ee1f0428f87ef169a18dc40380bf0ae22d0205fc4db06ae003202cc0271676004c59a80bf169a035c5a287b300b1035e05f8b4d004e2cec02f81470cde004c59a81d306fe2c8c3e0833b156637c408e83ad041a2d0438e858b02aa05fa05fc00d06f6035a02fc05f168a243c48680bf12120dec4c48b12817f27840df8013166a009c59d805f168a13342888847106e02fc5898899086e0dac5a040bf93c206fc0098b35004e2cec02f8b45099a1444425882f06ba2c2c1c586431682108417b405f804e2cec0098b3506fe2c8c1af941f13c206fc9188b0b022e136420b8b4100be2cba013c0bf03a6009c33e80f4804f02fc1bf81d3023e004c05e814701b22acc4a991df0f9e1a249e1906f004e04244ba815281b3) (ReplayFast.packedGroup 6 0x4e413982d90cae19741084139813200346579127027205fe000841e82731d442448cc902720a3a087cecd13bd032600e81348133032404c82d48193032404cc5650c9a026403c8ac68193003408780c900020b440be912702fd043e32b85c881930074006827f059a032466489a68193003413c825704964dac8f1801503ba00042c180c9262a123409b80f1037a074c117804f002605dc1838ded020726dc1548a66800308e40298ce50002003408181350cfe432448d8164818b4d144dd401b83760c2a004c3ed0036002406280230ace495c0ec8a86803703140388023008a08fc2b385e10012495c1fb85a7037e04f40ec822903ee151400183f9021e006c6d18029169244ea0fbc1f706064ffc88b84148453169c1f083e306060bec187836a8007075c11480028043042444f802104750e8692c83fe87230a2444b4389838a27121c0ca531592313a05ec0bd1e91037605e80dc832302f40c84377817a39a20cac0bd03290dae05e8d58812302f404840cb817a032a1b1c0bd1d1506ee05e81ba82a702f40a9435f817a3d020a6c0bd029900d605e803483b302f40ec4269817a09a21aec0bd1c4d0b8605e82e080f702f403d4359817a38821a7c0bd13650d2605e8f36868b02f442d4341817a377a19fc0bd17990cc605e8794807b02f401e432b817a28ba18fc0bd11650c6e05e84b4818302f40604315817a12ea189c0bd12bd0c4605e8a40861b02f42b94305817a17f2118c0bd04610c0e05e88e485f702f432c42f7817a233a175c0bd11790b7e05e88ba853f02f42704295817a423a119c0bd114d08a605e88a283d702f428241e1817a209a014c0bd0051075e05e854c833b35b45d4418b84662d0c1148b3e83130bac9ea417b83122e9204fc2d903ae093414f809f0682062c121858102f602420c5c18b1b464f4c2f893d30b1a062c0eb824d013e0d0414f840d033a10f432f864f1da217520ced3d303ae09340c5813d013e45040f5418b83ae093404f919f2171027e0f0819d03ae09340f0829f04864f4c04f843b03b211ec7678569112e062a04fc1d7048609340f08cc500e601748bb8917059e14dc6628a9f0b1a047c14f8a5f20de027c18d829501ca465a126d3ff236e090a0f0cda303ae030c14f8953027a0b3c20f83b103c2196c6cf83e91539078614f895303ae030c16780ed083e0ec46ac8d0d14be189c91a832304860ff414a41d780ba20ec192419da7fe16046628322821f4ffc2c08cc5036d026604c8583033902660878d1080930fec0249095012e4d7a024c6630cc2012405e88bb0cae078416f83570df6467c41e80990832075c0b293d30ef5075e126941516550266330865703ae026216fc2df14ba329216fc0550ed247aa0f0c023194a014c696410380a6040a0e6c11d00aa4e8a081ca8510ae04d207ac66324b103be35e86c906b5034e34981e080bf01c405e8073002e02a4014882707f60fc401191e5018649248ee90a7180e007c6a6887f027a040c0698277059e017c07240d380464d7c10d82c901de113c07a401780461064038824304f21cb400b80d1817a0c7a00bc0230186429c9ea8c07003e2d643cf90a123ca47749af807300e2086c02a841d017a18240698017239e00a4068887505d64a7a00bc3ef010e426c7eb80171fe5034e011827904fe301c66b84fb01a60b2474240d3889e007c10d82d508ce034c43a40c38832008c9e98242816b10641be4055a726015416f800c80ab072c0828055272607340ac80bd162e04cc8d480c3023e02d48db86a3000a372c60c8d5900ee0fdc00f83cf27a9015602080bd00a9040e241810301d50bae43a815d240d0b8e011935f0a150b7e0118242848b091416c40dd80e6074c03880dc85bb1ad44ab42b58bce3c4a159c10d281d0abe05e8e48851b008c43c4101817a377c08090d083b70e047f483c31fa1075e01191028037006c60983ba837f469c0df404b83b60fdca0f841f07da0a348d3804b017a1a9c2b3926527d6075c66282af08a1076e14681db123636b492d41db851a038402583f7283e11dc23686a7199233140ed82af8b020192146ca5f051a04cc09a86a71992047c9ff8d88851b288c09a428386ae232c5fb4267817a216c81c870084c702545f841b3803601c43b78ccb0365065e3be8197255905ce375817309f500ce0198efe84a338741fd8606848b0b548848d01143108ce24f91a50452130c539420d8b4e1a9a0fdd1d51ab907d62cc859d028d07961e08f1681b7036c46a41e38ace10920dfc91b0d4d06de2b382b4833b1a7c32681e31516101a0cdd1930845028608480a0833306dc2168cfa832b09846a68134832313ec1f78e6a831b13ec233849882c3070c3e1415786b22efc79383591839040615e86c101f23562034c0bd001e006400d80711d3601a2045c12d008602f4045840f01b902fe021837b017e1da472b800d06ae10dc0c688d8817f0dec021807500b6395c32886610cae16dc279823315f9016672b872f0ed2055a02bc5b70436159415a85830afe058429d8057000a4e0402c83f900820fec1f880a90bc2423c08082cf087e065448b86cf26d203ac691941926ce2ce42e080bf1fad04060b0853b0aca4e0402c80a9056a15fc020908f0b0617842bc80570c6e164413988df0696213c31181950842371c50d8be905ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1dcc341934b1ca207cc65291e52346036409680c3048647740f880051dba02d4425817b059e1f4c6598b9f06e20ab41d6866f1a5d0366014878e811300a40068249001a00a40058b1706d6036492492470186107402a817f26be479472891dd005e0c740028517108e204c05a817b06e232cc5cf8b55075a0d04197822501120df205ac00d2492002c923841d1ca205fc18e802f0a2e211c409934b1a862d443ce82fd1706089405a40d980520034121800b0ee60dfc8b6928301ab25ec1104029801a008c091802906fe48d40e8909706f64ad439880d51b82374446b800523ee0de419e81f3006a182c76e83610d6a2504423868f0729035601481d10016003406a8137047e2b1a06ac00d00520dfc0e88023001606a40d88119023e0a44149823f026a005453c83b70112107a01ac71113d500a60148a5f001a008c4ba8772805300340118aad0ee6002c149823f026a1c6400a81ff04020ff406a80e9006a091c0498cc501c600a413080d8806b003400580230ee62ab4149823f026a00540748201125e122401a81ff0442056a074c00d00461dcc0058293040208fc09a80d5155a041423081f30e3207fc1fe81430af203a40ad81951d6608841c6835a81d30034011821f1e7219c42bc81430ee6048c2c883a3048e024c97084bd0b8e3d4c937883505fa065475980cd0bf1036609a8105002a00340118773001616b44978489006a06141dd822b198a07ac936835b05a100d60e9803504ca0baa06ac1bf036d03261fc83f707da39f478b901f20322074803404d82120132017c48b12d20e2401740bd893a2aa478340bb9f422df480c40b9862a13ea055c6051fa5028630180bc8137343405040998cfa0a5204bc81915ae075a036c0010b6d00ee00083a6800f0264006827f07f200ec006800700da0a641508013013209fc04a8d730002051c05c806b083a4d3404d403b800e01b414c80990542004c6b9803b03321dea01dc001000e01b414c8147053a026400682a1002635cc0558e0701762c1433882770192025c16882d901d200ea064c00700da0a6415080130b2202646b98001028e18dc68281f681774e740fc87dd0b060242055c099001a09dc6868001074e09c2036c099246a01b204bc287074e0594864914b03f24a4a036c06d086e025c05d80c901562c2406a8b09086e02641fb841d01b23f0206ac0990332077a064c06d086e025c05d8099001a107402a80d91612057c13f40ab813202ac00640bb80da001c14b80bb1b4e032404b8a38819302ec6d38099001a032402a80aa819302ec0038297000228dc39980c9013605a497188471096221c03685910132001411b8227278606e4337923b027218dc5108ce911861f72064c0bb083a369a05dc06d013200046b985b680db01b404c80bb246a275205dc4f3013200346868de101aa4534107924e80db001c1b78297029210da003c00100da283c0038099001a03246b98a030602040c4cc8a110b3e02ec7e180a5067626ea081c00100da283c0038099019235cc5018301012e284405d8103085a160c0f18cb70646267a081ca0f1ae6280c1808097142217ac05dc41d00aa282c5b089ba80db032492480c90206001c15180990002003422c8419179e02ec0368a6d2699041e06a89b88207040c0649249013503260da8436800f00346cc81bd14c206ec064843715ea273c0818afb038e00040a3921f1096214c41787d30fe2072c08281cd15e22c0c48c8ee5066e063c57983690262041c00341bd8376032457a879702062bec47e88fb139e00040a380990f722d845798b03075a0adc38e832d04da42b20ddc4370132025c4cc4103813242640ec4099801a06ec0de834b086e026420e8afa813306ec00681bd06960d5c064879711fa23ec08187b9013106f6006834b0132040c10881bd053a00341ab8ab8820706ec006834b06aa040a04cc00d069606ec0068343013108460dd81bd0542004c14e9249120223fc10887b9013508460dd81bd0542107400941bd800206ec0a3800d06960d541a183570206275404c80c90e7e08444ef81bd108e4b8a108c00d0696076620e8436837b00040a387db027248b43348671055a45644e841bb801a0d2c0068da70f2e0d541a18357037606f41518a9115722efc0ec81f7883a026a0ecc95512a21ee20dec1bb001a0d5c1aa8da7000226ec5018a11141e0c049a281c10fde1d7c20e906d013506ee006835706860d541998001052e0a6455c8169144228dc39981bb037219bc09c8847112a0b7473881bd0916026c6048512837b0d346d341bb853200049e18227000905fe04b8ca482731ad41b287db072a0a148bc410394c23af453340c9964e2c0414e89e481333adc58740078ada276a000c00d0002001c0ee843681170fb437f841e807b040c0094007813242f40068139224e4754064800704b2082c18640078132032409c91d5224e003412c8605000e1cc401e841704aa092c06392b50c6e00042c38809024e05fc4cb808b21be14fc09e84e71076395c0c2841b214e218c226847b1c6204ba0bfc135037e1dea003c007061904e60648099001a393485e817f0ea2357c0038c1104b20c32097cecb009e004c0bb83072076040a064c6a70133003404c80c9058e09dc04c80c9058e0b2c006800104ae0954050812f11d23aca064c00d0192) (ReplayFast.packedGroup 6 0x8400b803d156e0a8c4e3403d854e0a944df4021807a005e01080171152005c02a802102ca01ec8f28687036d005e00b800d009a4d7c05c8055004205941fb909500f6005c2f5841d009218ec048827e809b015401085eb02ca02e403d841d0092005c143804d0c762fc4048c34326d600145698b0d1b2200bc65e8a62809b005c0304021813a005c0108209000d0086026805523ca024404e804904f202e400b80c3000e095c010887f05aa3a941cf82bb1a750136048807b013a012413f834304f2015405c8017074e078c0a4914b04ae0124026815b046a32fa0a4c019041209c204ec049012209e4125827f26d60d0c5f8863b00aa01ec20e8017000a298c569816d1bc2027486440558122015403d91e5002e0e9c3b48049013a357206ccac71ab9015692480171cae1da405c807b00aa316402d815b042e297c00280d9000e003404e91290ad634ea06cc7f31b950156454924900aa01ec20e8049002e001410e8a6315a6372c5f8827f04f20d0c125816c817301ec024801701720e9c19185830afe027406c8769249222a46ae8dcb0009036603d80b90646160c0b291a7026902e60a48049017203640af84f7058a05a4a06809104f20d0c12591e500f6107400b800522b2298c569920302d9057e06c814923ca01ec00b8d3502be05a4924841d00f6005c8f28049012209e41a1936b049600148ac8ad081b3012400b80d882d3005c02483248173012400b80b901b30b2419240b9809202e41ff80d90ca614ac048827921da088c1a1928902de335c9b582cd058a50348f28f57076e05a20b6cb0d0fca36420b4c07b0092005c002818914c50366024801701b20b3419240d980f6052469a80b923ca012400b8325059203640afcde102be13ca06cc049002e0c9420c91e500f603649e98a8b02be45646bb8213281a44a466b840314d628940ed855302ba298a0afd15921bd03668f2807b083a005c0b282f300aa00149248091005e0c1c5318ad3161a0d0c3e18d908173469c05c80d882930b7c65240d9a4b204d205cc017073a0b142468b29000d024600b800c811b16041d380908093012400b8041282a395c0a4407b802e000202fc3f50171014e1db80068093014c005805f0092005c1fc8165069a02c41f8841907f64f4c03d935f03b6043485a84b91bc2062a03dc05f021a0fe40b280170c26160c1d3861500f60232061c0171265017e00b8007013a017a046c00712fe1584894405f802e10740068049016210641fc83fb02ca4f4c0ed8de1060d005e046801700a6012400583f900bd008e64988970582194c16b4017811a057c061802310f2005c00540c382be0f5c01185fb0eae47949af826b01860fdc1f68243011a002c0028045040207fc77d827904b2056c09e91dd01b2075c1cd8569100a114c075415f811a002c0b4807100e610740af8023194a47949af805507ee0fb4195816d04be05ec08e831f073612740b8417b8046057ca068ca500aa10748f2924702d200141fb83ed00e201cc9af832b04f205b412d802f02e212b42608a7705fa0a745dc8bbd176632f45464171843618248028e7b2036260478a416d848601c4039827904fe0d0c1198a7a82d3057c0118ca5002d057e0af827f004647948ac82c911ea34b20afc71705c502b60568a9082933a74003406d80da02740034137a83e05b42db90188253169c33d86a8823704641ab800a8233000432b83d2822f046465c40c994be032204bc343012d043e564810e82070ce416e4011820a0042074c00114b1036e094800681b3056c2a5408f8082023a064c11b069102d64cd93dc80230044711406580022ac2014d36b0019002e005800d0112341c5638291040207fc06c80d1027a00a4924837f03a20de420f872700ca394a014c0c9001a02240058ac703fe341c14880d901a2080405a802910e2036c16a82d9221206bc02a81cb039e1d6c49c40db819202d40448029001a03640058ac703fe341c14880d103e221c431b810301b627ec4a48b73128e2e2c79c8ba917620c8415491e50186015465891dd03e635944258b9d033a1ee437290e3105e1f4c08b86750c8619dc55786b105da0eac91f40db801a022401488710016341c14880d9158e07fc06880c9020618dc05a81f10502086c8d180e90c124794061805523ba07cc230800516de20d476e884b105e1f4c44381370d22052417e82ab124a24a45c18b8d0f7a462408b86430f8e036c17641499dba211c409884b105e2dd45b38b6d099e0cec871870908321dfc1be41378d2a48ec35740e9801a022401488710016341c14880d9158e07fc06880c9020618dc05a8123043e171c2cc867101d1040e68381cf03a60374130835b02e103a668288350009032606c800d0112002c56382011a0e0a4405a802910e2061c146837b03e6048c79c821f0b3219c4064863706be198c132935b01ba43f42e340c9816a00341bd8089051a3ce40918599005203640058ac703fe341c14880d110e22d24006821b08fa4d6c06483c6816b0034005924701124ad401480b50b8e090c0ff820102461a9c85e8d071ac24acc1868291191e4d6c13284cb02b6060409a8349030a01cc71a88d90342072c8db81910886063205ac2430402491c0e989c100961a9c6838065061a0a443bd826501b90226014800b001a02240e981d10396)) (q (ReplayFast.packedGroup 6 0x14e1bd8bdb00a60592015c14d02be00ac5aa80530245057e0a6816d02be014c5aa835702dd014e154805282bf0604091818701720d5c16c931701e212f41c280c303de02740a8c2fd000900ae0b68357030e053439e86370cc6063c01580b9030237e44258887072e02740f780c304c605a2015c637029a014c9de884b110e0aa4015881517a500ae0b68053029a001c31b802b277a212c44383570cc2047c2cc8fc302be06a40a1823f02a100ae199802b02df05b437e83fb17e205b2015c3331a1a001c1998053029a05b401582cf0c6e4ef4425888702de0dac15c815f035105be0a6816d026a00ae0038333059605bc67e81010056056c120820706bd05be331818f02de13340788a7d0e7a04fc13188a082df061c0f9416d829a04dc0ec414d9b320dec09b8b6480a7283c09b8a1100a61d349d389e680a7280c0c389bb02921cec00389e717e20d5c04a8169140205344ff867105fa39dc0c7859900a505a619a813f22663b5c25e81ed031d04de0b489e702d204dc9c989ba826f05a40b68d99026d05b60e181c913760d44501416982d247dc0c6816d024605a41ea800682db4ef442588870b3205a439b80890612001c8fb80890d2a19a433882e1035105a60b481311e4602e20b4c131038e04de0038089031a133c36781f70f86212c0ab8887068609fc0a681a9026e057e33883971d7e16640c041378c6e3c8410941319b32002a085c17b0312057c3ba817e8013246c0048134820f160c1f080030dfe06ac0d181b106ce231a063c15b026901be0dc806f039a314a060c2a30552004a052c2e5007e0aa421440a389be07d200ec0010039022e0d18b170181014e8518df8803b0074074404ba3aa00f200ec01d00a607ac0458053003a065400680a312ee0dcc1d1804b02de05c4003803d0216083c37f816d02d20f3425440a3801a01340518355039604140528e5702624dcc16c40a386aa014c05190348117077c026805313da28dc0458355014a028e08384f2811705fc00e8a3313da014c01789bf0fa2212c4238849110e20dc3c5887b04460a6c50a8a030216288409f80a306ae031c7628637262e138c25e808b1461031e3e888470fb619a43839159055a089418c40a3944226fc0bf8741119228e4604872b045d022e3e789ed06ae07bc51085b9079a238c13d88a904160d7c0eb931707ee2a3a03fc4d901150076000801c80970a9c029401d8096007405189531cae077c026807f1e2e3b0c9819021254a0ac4807407f889e013420b906700fd028e025804d00a6010c051404b809a3784029401d80a6074c0638751009648c400e90bd0a1236da00ed41f07f60072063c053088e077c0268f0300a6029e11680048117134409b4053814e2c7400980e90d1a077c0298b27071a2c844ea82a115ea2b7c43e884b1006013401e808b07460ecc1d8840d078a238c1c98a8f03ae085c8ea40a7802603a40298b27071a2c844ea82a115ea2b7c43e884b110e20bc24288150c6e4c5c1ab818506a60e8c8db88a91701014e05380c701d21a340ef804d082e37540298ff8818f004c05389d501d21a340ef84171632031c1d192bb102e200c1e4806b25c1031e0e9811f093648f428c868109b213a453a40a79642004c074868d03be27541508af515be071c36782111096221c39d81750da61c342f2803d0d2a031c893806522ae092c0538cc082eb2b7c0ba939314cd05d6590801301d21a344ea82a115ea2b7c0e386cf0422212443d878b108e24040ba896b161d05d626785d904521f941158f608117022c09381468117022c4ea850d0d1a02cc02693bd0542212c57a8803041e0f2c0c28b1f02ea113c77b4175963612fc80c408b93aa14340358127009a0a8457a808b0ef5035e8b580d681671a340fc40838be200f2040c82b0c9a062a023c105008e178c059808101061b1403081d112fa29149988174845f1ad41148253248a1f9481e822b8cda19ac78942298fb61d0412986b5245a491420283390fca1b7c85d861d056908961258276844719c417f859b19b50886007815a83f3167c0974085810a02a404081f8843f1b7436d9022843b04d452f82450a1e0a4a065d22d049e0ab498e401980960284065400f801e006403882ea83eb0ffc1ef803c825f07d40094017802e04ba045c0170115050e00b81428097005c0254057802e015a0abc01702ad00fe00b803e8027005c0094123802e048a109c017197505de00b817681ab005c06a406f802e01ba108c01705f1061600b8184841f005c20d4209802e1e02067c017019d07e600b8aac83ef005c60b4065802e01920f9c01705a5013e00b804e83e3005c54341eb802e0e020f1c0170af1069600b81a483bf005c62b41db802e0db20ecc01705cd073600b891c837b005c47441bb802e10d20dcc0171921054600b8150836f005ca0240e9802e03a20d7c0171b9d06a600b8a1a8343005c4b7419d802e2fa20ccc01721a9065600b918a8323005c960418d802e371a0c5c0170eb5062600b8a268303005c5ec417f802e28d20bdc017138d05c600b8ab682df005c602416d802e30720b4c0171899059600b8bf282bf005c52d4149802e2832061c017179102fe00b8bec8173005c54c409d802e2eea048c01712cd01ee00b896280ab005c5fa404d802e16da024c017017d00f600b841e8043) (q (ReplayFast.packedGroup 6 0x5c2b0806f00f3449c01e406f85b20d5c1a18017016236640294017800600a413c8e2504fe2fc49b58343013a005c022806f04ae020492c85691b460b24329811700f22362040c00505aa00bc43880bf16920e6c07583f708a500be0178013021e00840bb8cbd009d01be13f834326d62fc4712805380a6066200bcbf11c4a0274037818b04fe0d0c13c824b26d6000c01480ad04b2095c05b86370102012c02d8c550512085c00b860f014638445e040818592000c121807300e221c4100836b05160a240f0808103ae199408b806b0106083c24e920680d713ec035820e816f09e412b8e2517e2062c13f83430ad60b5405f8e57016e012a05fc25704860dac1608390813b38949b5827f06862fc413c800300362b5405f864d013a01e456383910001027604e8278817f000c35340b98996058205bc2790c4a15ac16a84570b1e34ec177819a815b38949b5827f068609e45f8809da5120ffc04bc4bd012300bc0cc81d903e61f0c0ab406d81d60012035c63501060eec315814f02e500fe742838708fd006e0228c4a800701b40398071047e00fc2d385ad00a201ac34f86a10cba0c343268a5f0c8e249c046864d061a1974039803d07f60c140018f47053e060c00d408d94be2be4015865707420c440c9849d1ebd01ae036803f00ab01cc11f8051256a3324563805480a30e0c0e993a90df204cc58b83fb07de0c0c14f80910c8e173410e403f80da00240f18051071a074c4a9803f27f6297c06e84e9224a240c3898d3c80a301b41d3823f007a01440c8808d14be035401381fb00150146098805100ab0b6400581990a420d0c1ab805392d207cc0ab8cbd03b10146036823f23aa00f4036823f007e0644563403f92a60dfc004832905aa002422483c7006f00fc0a280048053014c1258051006e086c00e800d045a0a8c152802904fe0d0c5f8810a80a700dc13c821480a3086c0da40378436505403684f2806b26440bb402b806e0dfc015818f021a0142015c44f00a600ac01b838d17ba0604286805517b63d340358bd3102a22344428807105221ec05684d12256040c2328bd5006a10840ea406b805600dc286806b02b202b2035c02b00aa2f6c01b838d089e3d345ee8a9109a2047c01b81d3005606042cc844f00a60e345ee8735000e003c970806b00e6025c44686950cd219c48ee90b9176a08f40d3823102a5025e3f38829079211941d18421092d015601b875100560604501800703a648c420b800f176a04a45e783b9214a049c5e94053805600dc1c68bdd16aa001c0788053031e01545ed941f2462254c05f84d9176a2f4c01a838f17a9015601581810b3203c401b81d323522ed409a8953026619c40358bd302224c9420b8bce80a703c4028c02b006e01448aa8bda80a300ac01b850d015a0e345ee805117aa13240c085990d1a2d5427490190012015c2414051806e001c64587131a7a0d1201bc053005604c45aa805100aa0d0c01b405580a600ac098809d16a901460298055026e35d405b802b16aa02c402a805300562a44971884b105e001c09b80b716aa1b3c01b8973031e014407280f905b20b0c1688a9d09f606fc662813a80a3001c0158b5512e6063c1028bb512b201445ea8cc5012d02de0298055026e35d4015827f16a9025e1c58bd280f709a48568113065a025c165820c80ab014c015805516aa02745ee40559aea0534029c02b02622f5a015c0550172014c015836f033101561c68055039e02dc03d82a9142102de02a82a9137501ee06180b703a604348d4805503820cec03d89ff0b324e5a05bc18f019618fc02a80b70552499c44781cf0fe2031205bc2fd00aa02dc15489fe816f063c065863f00aa0dbc0e782a9001607cc1b880f3110a21ec08180b7140224ac50440f380aa16640e9818f019618fc3a188150d2a281c334895320f647ec1658fc681970e341b781d8818702e41b7818c80a72fbc029816c8173032c05c81870185032e05c80cb029203cc091807b1422133c4dd412381960524003812300f6282407cc1550d960d0c07c8ad7280245241818249057a0daa0a4cd1900a9048e05c81c900aa1454424887b0f16211c41b80cb01e60d0c4b9818f00f628444dd8123035a25b2091ca111a8e26ea065c0b9023600da05fc75102521be408981d70686025c12e827d033e0fec9d440b980aa0aa400389e714161d440e99231019501ee1548055824601ec02a838d017e027600383570daa00ac0af407b8d9e01ec04e815102da02fc031800700e21b3c0a8816d017e073c05c833b02ca01ec04e811d0e7205240e2836f02460abc1598035031e084c35a813f09a2472c8a78dee82a3001c03d809d0d9e048c918867f017e4b14157803680f701ec0a8816480f70b6c091800700f61d440e980cb8252003c10c8b170df2044c0eb80918482097c1b5407b8d9e01ec05c833b0e72048c0a480bf099e00dc97188490f160d0c13b827f012a05ac0cb80f100d6158424680e480f7112c0e780bf006f04c40ec8037006a030c065814900f602448c480b8819704c44b480350d6a05a41548a910672133c971884710921f6c3c5887b019618dc85d4169826225a401a8cbd1375030e9c9803782da04c401b403582ae00d4061816d178e1d649d38b52818700d45e5838d00562f1a01ac0c302ae077401a415f8232) (ReplayFast.packedGroup 6 0x1e4015408f817e00aa001c00303c90226050802a8067000c0194085800639d2041c283005502060d9802a80ff0a040ab407d82c600aa03dcefb005501de0018df280eb287c015406f850207ca036c28103b1019600189ac803f000c00f406390e200aa030d3bf0055017e8ea802a80b30a040d4405385023852025c28103410126140818c808f000c9934045912e00aa021d127005500ee0018d16806b000c776403180063baa016c1ff0055009e100802a80430964015401580063a4a006c0031c7d001e7798003804e029c01d8105002a004c003800d000600b404a80a902820d8c0e9801d0042043c086896b037605dc266833514a900b6001803b004e029c082801501e2004c0008147000e003413f82790666095412b836305d600840bb81d3027e043c883848d0375009e00182490482160c018802d004e010c02282cf05a2380c0238565006a0c8c326830d0cae191c08380df007a13c4659404580060904124802700920b5401a8044809300c494c80470109011600182490482160c018802705aa1594191864d061a195c323810707f6082401e84f12752067c1ac4043800609241208583004e010c1688277125e0c8a021c031016202a41a5834306ae010c0018241006205040ad81d303fe014a021c0030482009c018827302ce0d2c05780a90492160c004802d05aa159419186a10d3e1974326830d0132249c08383fb007a4ea40cf81a3062603f40d281e9034100c600182410062019c022800919fe086c0f3879b20a600b4013803527a646dc200907b01264a0c05580431c1e37246a083ef1c11010e01382d5002a00b410d80030aee3b8c071876f001500c602180310016011400a8417000609042c180cf01fe018c0e9800f1e15010e02280030482160c013803d00861594191864d020e0c32021c00b008a002401382d1000600f401882411c4a2fc413c93930686010c1ff86ff012d010e1f1928903fe056a018c045000609042c18027059e0b542b283230d421a7c326834f0c8e041c13c8209007a13c407781da805b00c400182490012090401d802d004e4cfc021816702fa0b42018c04900060924004802d0482019c04980310436079c3d1877707de39fc066898320110126001824900124d04016c00b005a000c01382d1048201142c1814304ee2294323835c805b000c0248241005a07fc05480c6805b000c0248241004e09cc0b3803b06ae0d541a582cd03b207cc0168003012a086c025857709a20942025cfe70dae0942024c003048209e402481ff05163bec0634049807600b413c8049068600c410d90bf0f461ddc94483ff097a0d5c1a1835506960ba404880770a360882024c109000609041ab834b059a00c410d90bf0f461fec2ae804905161dbc071807d0732399a024c0030482086c0138e67077e15dc7698e811cda113c073928306ce084a021c003178a4d0401ac027236e41ec00183170285009e01383f900860c94013802d80120112013c0a7005a00d4013804300062684030813502120384165804d016a332470091571d6500b6001802d00860b640058043004e000c12081ff013500d602280270086000c3c78135246a1c0c165801d01a600840608335006a2c22022c0030491009e01381050075009e0038003004e00b61658134804f022402182d9000609241208583005a0c9c0e992831d3648d413f8045007a036c013402d85b204240018241005a343404440458596010c7908003215a086c07081130232169c664807b10aa49b43a8827f00be0afc1bb80bc80870b1c01dc003026900b61778232805302cc0744023837e0024086812d01fe04ac8d3800b1b32005c1b5804900ca04bc81040038016000c086812d0256010c01480230ed2012403a804d007606f402d8383005a09fc13b80e505a2023c759402d859a332401680d8805300a401180031b3200040a38049021a011413f827707f6039405d8693043e013a022c0290006010c03a805b0092004c6cc810d025a041416382cd068604940fe805900da1834027802100fe00ba011c003025a04ac1108017890e03da001c00b0046005c00181d3008a04f43974003802e254c0e981cf0006008c00d91db000a01141c68071082e0fb41fb83f9009609fc13c82430686092c396806f05aa18dc92c8da304ce0c6c015819d03b207cc0ab818d03523d446f782fd099230d2037c64102f232aa025c017023a503a00cc1d3162e006464f40238016005c0e991db0052008c0258013003a46a400282a9044d012e00180170046012c8ed803700de02a40e980c880df090c1c6895300de34d40e9841700e201cc13c81af162e46a4785406f9a920b52025c01712a6074c8ed84e90e022c5c9ba91a90e2600148e78345003a03041134023802e074c00187511b5a1aa401182f704be0964064800680471d4456a941f0d520fbc5ad82f6802f002c00b83f90006005c03780810096090c1418022809750540254023810201bc00180170082090c03c827301ca0a2430780228103000c00b80a901020d5c1678277000e0d5c121807106d604041a34081810200ac00b8d990152010401480831cae00740a39415000a00f41f882fd053a0cc44e84083802e366405480b106d6014c1a18e18810301bc00b8d990162046c32e80e504ee0d0c0d0819903b207cc05c815680df)))) (q (q (ReplayFast.packedGroup 4 0x24601834306ae052c038836b024203b4101831b01d60294018400d826a00040028057000a002401982d505b200040db8e25068600fc025805f006e00f2002c249000a0fe400f83fb001d001600286370002389400c856924b203d413f936b04f2194c52f834304960114024806d00de01fc6f7801502ba003200cc243000a007c9e984130da218d42c6824d00b6000413f8bf126d60ffc16493f927ca105c03d8073027a07841b580fb087a01aa007c243000a09342c693d3013e4fe40298273008500166018001000a0b6416a807706860124031926d010a11f4075400180020064030800f0b4e16b403e8091048200b400d810901fe0224785401b8032003c2d6807d012204d2007c0190fc2090c124802b0102009c007801b00f62b5403c815b011e00841a740198032024c2d6800900a2090409a8047021200949f2405192e60464038827f1a1a025200cc0510482024c2d6800900324f940234019a21e009400c8a1280a3024c0388073047e005c02880710126005c11f85ad00e6169c02a869f0c9a1974350830d0c8e249c13c83fb0119005e096812b002e056a04ac475067d024e121824900362b543f0802527ca007a012c5c504be0092048c23f00be00f200cc0a9015e0092007c1d3001e0062015c0d7005501ae035802a80f3) (ReplayFast.packedGroup 3 0x14084800d000e469c12182cb003e019c9e9816701160342006c26f00c9001e0018005000e0034137801e801b04ac000805d00ee0cfc00884871b3209d44b04003801e003400180010029000e002821b0006008c00f4015801206dc023400f800a00341218009008e04ac0008333058e0d541a1834b05e2003c03a806902b5003e03f804900da01bc02c86b50e6619c409c889512ae0434025400d801a16348db8067000a0424163834302ce41ec4a680ff1e150036002824100ba005a002c0050002003400781430aca02a41f8800114be03740f8803c801f04d400683fb07e2001416c80a901620b540208001036e)) (q (ReplayFast.packedGroup 2 0x1ad475792590072182c0434007800636640144005800600040268d9900ee03a2001c003000e000402b4003800a001c8d3801f000600140038243236e0b2c83d93e50105001e08a8003800e00140008003021a188a001c0070012000c00680471a1a0904033833e801b000c00282d101c234341b540078006) (q (ReplayFast.packedGroup 1 0xc02680070076001431b80351b324e4c00e80e906ea0dc406083011f86089c00982cd05920d5c1a193f9023a0bd487f804f02ee00bc8db82b30cd2) (ReplayFast.packedGroup 0 0xb0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31589 : (runProg 6 (evenMask 217) (s31589,get4 s31589 0) p31589).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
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
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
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
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [18, 57] [30] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h44 h72 h76 h82 h88 h90 h92 h100 h102 h104 h108 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31589 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3652,(R Z7792 u118 118),(R u1 Z4 1)⟩,⟨Z950,(R Z4801 u72 72),Z950,Z950⟩,⟨Z1977,Z5601,Z1977,Z1977⟩,⟨(R u127 Z2849 127),Z6830,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1129,(R Z5082 u22 22),Z1129,Z1129⟩,⟨Z2187,Z5850,Z2187,Z2187⟩,⟨(R u127 Z3056 127),(R (R Z7030 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z489 76),Z4211,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1412,Z5221,Z1412,Z1412⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6194 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3233 63),(R Z7253 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z717,Z4532,Z717,Z717⟩,⟨Z1659,(R Z5366 u22 22),Z1659,Z1659⟩,⟨(R u113 Z2623 113),(R (R Z6583 u44 44) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3412,(R Z7649 u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3701,(R (R Z7847 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z974,(R Z4838 u72 72),Z974,Z974⟩,⟨Z2083,Z5681,Z2083,Z2083⟩,⟨(R u49 Z2932 49),(R (R (R Z6876 u44 44) u108 108) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3881,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u24 Z1192 24),Z5116,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2300,Z5990,Z2300,Z2300⟩,⟨Z3108,(R (R (R Z7113 u44 44) u92 92) u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z550 79),(R Z4266 u22 22),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1482,Z5264,Z1482,Z1482⟩,⟨(R u49 Z2510 49),(R (R Z6275 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3255 127),(R Z7291 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4660,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1762 u100 100),(R Z5408 u22 22),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2669,Z6659,Z2669,Z2669⟩,⟨Z3493,(R (R (R Z7678 u44 44) u92 92) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3745,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R Z4879 u72 72),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2121,Z5735,Z2121,Z2121⟩,⟨(R Z2988 u26 26),(R Z6913 u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4000 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1271 90),Z5173,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2351,Z6070,Z2351,Z2351⟩,⟨(R u127 Z3154 127),(R (R Z7163 u44 44) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4302 u22 22),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1529,Z5304,Z1529,Z1529⟩,⟨(R u113 Z2532 113),(R Z6470 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3272 63),(R (R Z7383 u44 44) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4761 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1828 36),Z5446,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2706 49),(R Z6702 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3547,(R (R Z7723 u44 44) u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1063,Z5058,Z1063,Z1063⟩,⟨Z2155,Z5820,Z2155,Z2155⟩,⟨(R u90 Z3009 90),Z6988,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4048 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1345,(R Z5200 u22 22),Z1345,Z1345⟩,⟨Z2380,Z6135,Z2380,Z2380⟩,⟨Z3200,(R (R Z7227 u82 82) u92 92),Z3200,Z3200⟩⟩,⟨⟨Z691,Z4356,Z691,Z691⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5324 u22 22),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2550 49),Z6538,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3320,(R (R Z7480 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4781 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1900 102),Z5490,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6761 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3594,(R (R Z7759 u44 44) u108 108),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3661,(R (R (R Z7810 u44 44) u108 108) u118 118),(R u1 Z12 1)⟩,⟨Z960,(R Z4808 u72 72),Z960,Z960⟩,⟨(R Z2001 u40 40),Z5634,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2859,Z6840,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,(R Z5086 u22 22),Z1167,Z1167⟩,⟨Z2204,Z5863,Z2204,Z2204⟩,⟨(R u127 Z3063 127),(R Z7038 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4227,(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨(R (R Z1420 u12 12) u26 26),Z5243,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6203 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3238 63),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z721,Z4541,Z721,Z721⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5370 u22 22),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),Z6606,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3451,(R (R (R Z7655 u44 44) u92 92) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z978,(R Z4847 u72 72),Z978,Z978⟩,⟨Z2090,Z5703,Z2090,Z2090⟩,⟨(R u113 Z2947 113),(R Z6883 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3885,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u24 Z1202 24),Z5131,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2319,(R (R Z6012 u44 44) u108 108),Z2319,Z2319⟩,⟨(R (R Z3122 u92 92) u108 108),(R (R Z7132 u44 44) u108 108),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4271 u22 22),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1494,Z5285,Z1494,Z1494⟩,⟨(R u49 Z2518 49),Z6311,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3259 127),(R Z7335 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4676,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1772 36),(R Z5413 u22 22),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2684,(R (R Z6675 u44 44) u108 108),Z2684,Z2684⟩,⟨Z3500,(R (R Z7683 u92 92) u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R Z4887 u72 72),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2133,Z5742,Z2133,Z2133⟩,⟨Z2992,(R (R Z6927 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R Z349 u72 72),(R Z4007 u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u90 Z1321 90),Z5177,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2358,(R (R Z6084 u44 44) u108 108),Z2358,Z2358⟩,⟨(R u127 Z3165 127),(R Z7168 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4307 u22 22),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1535,Z5309,Z1535,Z1535⟩,⟨(R u113 Z2537 113),(R Z6482 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3292 127),(R Z7397 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4766 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z5451,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u49 Z2719 49),Z6721,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3555,Z7727,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z139,Z3817,Z139,Z139⟩,⟨Z1070,Z5066,Z1070,Z1070⟩,⟨Z2169,Z5825,Z2169,Z2169⟩,⟨Z3018,Z6998,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z449 65),Z4146,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1364,(R Z5204 u22 22),Z1364,Z1364⟩,⟨(R u102 Z2385 102),(R (R Z6150 u44 44) u108 108),(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3210,(R (R (R (R Z7233 u44 44) u82 82) u92 92) u108 108),Z3210,Z3210⟩⟩,⟨⟨Z695,Z4360,Z695,Z695⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5344 u22 22),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2575 113),Z6547,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3325,Z7591,Z3325,Z3325⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R (R Z4786 u22 22) u72 72),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1911,Z5496,Z1911,Z1911⟩,⟨(R u63 Z2814 63),(R (R Z6788 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3614,Z7763,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,(R (R (R Z7835 u44 44) u108 108) u118 118),(R u65 Z20 65)⟩,⟨Z964,(R Z4812 u72 72),Z964,Z964⟩,⟨(R u104 Z2009 104),Z5648,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2880 u40 40),(R (R Z6851 u44 44) u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z239 65),Z3866,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1179 u88 88),Z5091,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2229,Z5870,Z2229,Z2229⟩,⟨Z3080,(R Z7047 u82 82),Z3080,Z3080⟩⟩,⟨⟨Z512,Z4245,Z512,Z512⟩,⟨Z1468,Z5251,Z1468,Z1468⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R (R Z6216 u44 44) u82 82) u108 108),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3247 63),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4545,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5393 u22 22),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,(R (R Z6612 u44 44) u108 108),Z2647,Z2647⟩,⟨Z3460,(R Z7659 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3721,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z983 24),(R Z4854 u72 72),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2105,Z5725,Z2105,Z2105⟩,⟨(R u113 Z2956 113),(R (R Z6896 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u102 Z293 102),(R Z3978 u72 72),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1257 u26 26),Z5141,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2331,Z6030,Z2331,Z2331⟩,⟨(R u63 Z3126 63),Z7136,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R Z4286 u22 22),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1499,Z5290,Z1499,Z1499⟩,⟨(R u49 Z2524 49),Z6346,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3264,(R (R Z7348 u44 44) u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z751 79),Z4704,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1808,(R Z5417 u22 22),Z1808,Z1808⟩,⟨(R Z2694 u100 100),(R (R (R Z6682 u44 44) u108 108) u118 118),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3521,(R (R Z7692 u44 44) u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1046 u22 22),(R Z4897 u72 72),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2141,Z5747,Z2141,Z2141⟩,⟨(R u90 Z2998 90),Z6943,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z406,(R Z4028 u72 72),Z406,Z406⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z5188,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2367,(R Z6094 u118 118),Z2367,Z2367⟩,⟨Z3182,(R Z7178 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z658 79),Z4325,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1540,(R Z5314 u22 22),Z1540,Z1540⟩,⟨(R u49 Z2542 49),Z6503,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3296 127),(R Z7431 u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4771 u72 72),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1886,Z5457,Z1886,Z1886⟩,⟨(R u113 Z2744 113),(R Z6729 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3572,Z7737,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3829,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1075,Z5071,Z1075,Z1075⟩,⟨Z2179,Z5834,Z2179,Z2179⟩,⟨(R u63 Z3025 63),(R Z7007 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z459,Z4176,Z459,Z459⟩,⟨(R Z1388 u92 92),Z5209,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u102 Z2389 102),Z6155,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3219,(R (R Z7237 u82 82) u92 92),Z3219,Z3219⟩⟩,⟨⟨Z706,Z4366,Z706,Z706⟩,⟨(R u24 Z1617 24),(R Z5349 u22 22),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2597 49),Z6555,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3372,(R (R Z7623 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z917,(R (R Z4792 u22 22) u72 72),Z917,Z917⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5505,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u63 Z2824 63),(R Z6818 u92 92),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3619,(R Z7768 u118 118),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,(R (R Z7843 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z969,(R Z4834 u72 72),Z969,Z969⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5658,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2912,(R Z6861 u118 118),Z2912,Z2912⟩⟩,⟨⟨Z258,Z3875,Z258,Z258⟩,⟨(R u24 Z1188 24),Z5099,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R Z2238 u108 108),Z5943,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3095 u44 44),(R (R Z7051 u82 82) u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4254 u22 22),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1473,Z5260,Z1473,Z1473⟩,⟨(R u104 Z2494 104),(R Z6223 u82 82),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3251 127),(R (R (R (R Z7285 u44 44) u82 82) u108 108) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4552,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1737 u38 38),(R Z5401 u22 22),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u36 Z2664 36),(R (R Z6654 u44 44) u108 108),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3467,(R Z7666 u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z988 24),(R Z4858 u72 72),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2110,Z5731,Z2110,Z2110⟩,⟨Z2966,(R Z6907 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z3988 u22 22) u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1264 90),Z5146,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2345,(R Z6054 u92 92),Z2345,Z2345⟩,⟨(R u63 Z3140 63),(R (R Z7147 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R Z4296 u22 22),(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨Z1510,Z5297,Z1510,Z1510⟩,⟨(R u113 Z2528 113),(R (R Z6431 u44 44) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3268 63),Z7359,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4752 u22 22) u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1814 u100 100),Z5439,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2699 u100 100),(R (R Z6687 u44 44) u108 108),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3538,Z7702,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3771,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1053,(R Z4901 u72 72),Z1053,Z1053⟩,⟨Z2145,Z5751,Z2145,Z2145⟩,⟨Z3005,(R Z6979 u92 92),Z3005,Z3005⟩⟩,⟨⟨(R u1 Z423 1),(R Z4038 u72 72),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R Z5193 u22 22),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R u102 Z2376 102),(R Z6103 u82 82),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3195,(R (R Z7186 u82 82) u118 118),Z3195,Z3195⟩⟩,⟨⟨Z671,Z4340,Z671,Z671⟩,⟨(R u90 Z1545 90),(R Z5320 u22 22),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2546 49),Z6522,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3300 127),Z7458,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4777 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1894 u38 38),Z5461,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2764,(R (R Z6743 u44 44) u108 108),Z2764,Z2764⟩,⟨Z3585,(R (R Z7754 u44 44) u108 108),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3845,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R Z5076 u22 22),(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨(R Z2183 u108 108),Z5846,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3045 127),(R (R Z7022 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4192 u22 22),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1393,Z5216,Z1393,Z1393⟩,⟨(R u102 Z2394 102),Z6166,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3226,(R (R Z7246 u82 82) u118 118),Z3226,Z3226⟩⟩,⟨⟨Z711,Z4472,Z711,Z711⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5359 u22 22),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2609 49),Z6566,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3380,(R Z7640 u92 92),Z3380,Z3380⟩⟩,⟨⟨Z940,(R (R Z4796 u22 22) u72 72),Z940,Z940⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5587,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z2840 127),(R Z6826 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3637,(R (R Z7788 u44 44) u108 108),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3654,(R (R Z7803 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z951,(R Z4802 u72 72),Z951,Z951⟩,⟨Z1989,Z5604,Z1989,Z1989⟩,⟨(R u127 Z2850 127),(R (R Z6834 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3858,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1130 24),(R Z5083 u22 22),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2188 u108 108),Z5851,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3057 127),(R Z7034 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4212,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R (R Z1415 u12 12) u26 26),Z5235,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6195 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3234 63),(R Z7254 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z718,Z4536,Z718,Z718⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5367 u22 22),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2624 113),(R (R Z6584 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3417,(R (R Z7650 u92 92) u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3703,(R (R (R Z7848 u44 44) u108 108) u118 118),(R u65 Z29 65)⟩,⟨(R u24 Z975 24),(R Z4841 u72 72),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2084,Z5690,Z2084,Z2084⟩,⟨(R u113 Z2940 113),(R (R Z6877 u44 44) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3882,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u24 Z1199 24),Z5120,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2313,Z5999,Z2313,Z2313⟩,⟨(R Z3119 u92 92),(R (R Z7123 u44 44) u108 108),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4268 u22 22),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1490,Z5265,Z1490,Z1490⟩,⟨(R u49 Z2511 49),(R (R Z6276 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3256 127),(R (R Z7292 u82 82) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4661,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,(R Z5409 u22 22),Z1765,Z1765⟩,⟨Z2678,Z6662,Z2678,Z2678⟩,⟨Z3495,(R (R (R Z7679 u44 44) u92 92) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3746,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R Z4882 u72 72),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2122,Z5736,Z2122,Z2122⟩,⟨(R Z2989 u26 26),(R Z6914 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4002 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1273,Z5174,Z1273,Z1273⟩,⟨Z2352,Z6078,Z2352,Z2352⟩,⟨(R u127 Z3162 127),(R (R Z7164 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4303 u22 22),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1531 90),Z5306,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u113 Z2533 113),(R (R (R Z6474 u44 44) u92 92) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3273 63),(R (R Z7388 u44 44) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4763 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1834 36),Z5447,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2707 49),Z6706,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3550,(R (R Z7724 u44 44) u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3811,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1064,Z5060,Z1064,Z1064⟩,⟨Z2156,Z5822,Z2156,Z2156⟩,⟨(R u90 Z3010 90),(R Z6990 u118 118),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4126 u22 22),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1349,(R Z5201 u22 22),Z1349,Z1349⟩,⟨(R u102 Z2382 102),Z6139,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3201,(R (R Z7228 u82 82) u92 92),Z3201,Z3201⟩⟩,⟨⟨Z692,Z4357,Z692,Z692⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5325 u22 22),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2551 49),Z6539,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3322,(R Z7486 u118 118),Z3322,Z3322⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4782 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1901 102),Z5491,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6774 u44 44) u108 108),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3595,(R (R Z7760 u44 44) u108 108),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3665,(R (R Z7811 u44 44) u108 108),(R u1 Z14 1)⟩,⟨Z961,(R Z4809 u72 72),Z961,Z961⟩,⟨(R Z2002 u40 40),Z5635,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u24 Z2863 24),(R (R Z6843 u44 44) u108 108),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u65 Z233 65),Z3862,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1168,(R Z5087 u22 22),Z1168,Z1168⟩,⟨Z2205,Z5864,Z2205,Z2205⟩,⟨Z3068,(R (R Z7041 u82 82) u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u76 Z500 76),Z4232,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1447,Z5244,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6210 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3239 63),(R (R Z7263 u82 82) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z722,Z4542,Z722,Z722⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5371 u22 22),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),Z6607,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3452,(R Z7656 u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3716,Z35,Z35⟩,⟨Z979,(R Z4848 u72 72),Z979,Z979⟩,⟨Z2093,Z5704,Z2093,Z2093⟩,⟨(R u113 Z2952 113),(R Z6884 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z290,Z3886,Z290,Z290⟩,⟨(R u24 (R Z1204 u22 22) 24),Z5134,(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2326,Z6018,Z2326,Z2326⟩,⟨(R (R Z3123 u92 92) u108 108),Z7133,(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4272 u22 22),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1495,Z5286,Z1495,Z1495⟩,⟨(R u49 Z2519 49),Z6314,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3260 127),(R (R (R Z7338 u44 44) u92 92) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4680,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1773 36),(R Z5414 u22 22),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2686,(R (R Z6676 u44 44) u108 108),Z2686,Z2686⟩,⟨Z3503,(R Z7684 u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R Z4888 u72 72),Z1023,Z1023⟩,⟨Z2134,Z5743,Z2134,Z2134⟩,⟨Z2994,Z6929,Z2994,Z2994⟩⟩,⟨⟨(R u24 Z356 24),(R Z4008 u72 72),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u90 Z1324 90),Z5183,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2360,Z6086,Z2360,Z2360⟩,⟨(R u127 Z3166 127),Z7169,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4310 u22 22),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1537 90),Z5310,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u113 Z2538 113),(R Z6490 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3293 127),Z7419,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4767 u72 72),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),Z5452,(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u113 Z2738 113),Z6722,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3557,(R Z7728 u118 118),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨Z1071,Z5068,Z1071,Z1071⟩,⟨Z2170,Z5827,Z2170,Z2170⟩,⟨(R u63 Z3019 63),(R Z6999 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4148,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1366,(R Z5205 u22 22),Z1366,Z1366⟩,⟨Z2386,(R (R Z6151 u44 44) u108 108),Z2386,Z2386⟩,⟨Z3213,(R (R Z7234 u82 82) u92 92),Z3213,Z3213⟩⟩,⟨⟨Z697,Z4361,Z697,Z697⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5345 u22 22),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6551 u44 44) u108 108),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3326,(R (R Z7592 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4787 u22 22) u72 72),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1923,Z5499,Z1923,Z1923⟩,⟨(R u63 Z2815 63),(R Z6791 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3615,(R Z7764 u118 118),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,(R (R Z7836 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z965,(R Z4826 u72 72),Z965,Z965⟩,⟨(R u104 Z2010 104),Z5655,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 Z2891 104),Z6852,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z244,Z3868,Z244,Z244⟩,⟨(R Z1180 u88 88),Z5095,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2230,Z5871,Z2230,Z2230⟩,⟨Z3086,(R (R (R Z7048 u44 44) u82 82) u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z524 15),Z4246,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1469,Z5255,Z1469,Z1469⟩,⟨(R Z2477 u44 44),(R Z6218 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3248 127),(R Z7279 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4547,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1712,(R Z5394 u22 22),Z1712,Z1712⟩,⟨(R u36 Z2653 36),Z6615,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3462,(R (R (R Z7662 u44 44) u92 92) u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z985,(R Z4855 u72 72),Z985,Z985⟩,⟨Z2107,Z5726,Z2107,Z2107⟩,⟨(R u113 Z2958 113),(R Z6899 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z294 u72 72),(R Z3980 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1259 u26 26),Z5143,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2342,(R Z6034 u82 82),Z2342,Z2342⟩,⟨(R u63 Z3127 63),(R (R Z7140 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),(R Z4288 u22 22),(R (R (R u76 Z614 76) u92 92) u108 108),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,⟨Z1500,Z5294,Z1500,Z1500⟩,⟨(R u113 Z2525 113),(R Z6402 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),Z7350,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4720,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1809,Z5431,Z1809,Z1809⟩,⟨(R Z2696 u100 100),(R (R (R Z6683 u44 44) u108 108) u118 118),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3524,Z7693,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1048 u22 22),(R Z4898 u72 72),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2142,Z5748,Z2142,Z2142⟩,⟨(R u90 Z3001 90),(R Z6974 u92 92),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4032 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5189,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R Z2369 u38 38),(R Z6095 u118 118),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3186,(R Z7180 u82 82),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z659 79),Z4326,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1541,(R Z5315 u22 22),Z1541,Z1541⟩,⟨(R u49 Z2543 49),(R (R Z6514 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3297 127),(R (R Z7432 u92 92) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4772 u72 72),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1891,Z5458,Z1891,Z1891⟩,⟨(R u113 Z2745 113),(R Z6731 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3575,(R Z7739 u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3830,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1110,Z5072,Z1110,Z1110⟩,⟨Z2180,Z5840,Z2180,Z2180⟩,⟨(R u63 Z3035 63),Z7008,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z466,(R Z4189 u22 22),Z466,Z466⟩,⟨(R Z1389 u92 92),Z5210,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2390,Z6158,Z2390,Z2390⟩,⟨Z3222,(R (R (R Z7243 u44 44) u82 82) u108 108),Z3222,Z3222⟩⟩,⟨⟨Z707,Z4428,Z707,Z707⟩,⟨(R u24 Z1623 24),(R Z5350 u22 22),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2598 49),Z6558,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3375,(R Z7633 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z922,(R (R Z4793 u22 22) u72 72),Z922,Z922⟩,⟨(R u102 Z1955 102),Z5506,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2826 63),(R Z6819 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3620,(R (R Z7771 u44 44) u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3686,(R (R (R Z7844 u44 44) u108 108) u118 118),(R u65 Z25 65)⟩,⟨Z970,(R Z4835 u72 72),Z970,Z970⟩,⟨(R u104 Z2064 104),Z5659,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u49 Z2920 49),(R (R Z6869 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3878,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u24 Z1189 24),Z5100,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R Z2240 u108 108),Z5954,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3096 u44 44),Z7058,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4256 u22 22),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1478,Z5261,Z1478,Z1478⟩,⟨(R u104 Z2495 104),(R (R Z6226 u82 82) u118 118),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3252 127),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4628,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1755 102),(R Z5405 u22 22),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2665,(R (R Z6655 u44 44) u108 108),Z2665,Z2665⟩,⟨Z3488,(R (R (R Z7673 u44 44) u92 92) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z989 24),(R Z4876 u72 72),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2112,Z5732,Z2112,Z2112⟩,⟨Z2971,(R Z6909 u82 82),Z2971,Z2971⟩⟩,⟨⟨(R u15 Z309 15),(R Z3990 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1265 90),Z5147,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2347,Z6062,Z2347,Z2347⟩,⟨(R u127 Z3151 127),(R (R Z7158 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z618,(R Z4298 u22 22),Z618,Z618⟩,⟨Z1516,Z5300,Z1516,Z1516⟩,⟨(R u113 Z2529 113),(R (R Z6432 u44 44) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),(R Z7360 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4753 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1815 u100 100),Z5440,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2700,(R (R Z6688 u44 44) u108 108),Z2700,Z2700⟩,⟨Z3540,(R (R Z7707 u44 44) u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1057,(R Z4902 u72 72),Z1057,Z1057⟩,⟨Z2146,Z5752,Z2146,Z2146⟩,⟨(R u90 Z3006 90),(R (R Z6980 u92 92) u118 118),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4040 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1341,(R Z5195 u22 22),Z1341,Z1341⟩,⟨Z2377,(R Z6122 u92 92),Z2377,Z2377⟩,⟨Z3196,(R (R (R Z7197 u44 44) u82 82) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z688,Z4341,Z688,Z688⟩,⟨Z1550,(R Z5321 u22 22),Z1550,Z1550⟩,⟨(R u49 Z2547 49),(R Z6527 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3316,(R Z7459 u118 118),Z3316,Z3316⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4778 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1896 u38 38),Z5462,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2775 u22 22),Z6745,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3589,Z7755,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3847,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z5077 u22 22),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R Z2184 u108 108),Z5847,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3049 127),(R (R Z7027 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4193,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1399,Z5218,Z1399,Z1399⟩,⟨Z2397,(R Z6174 u82 82),Z2397,Z2397⟩,⟨(R Z3227 u118 118),(R Z7247 u82 82),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z713,Z4492,Z713,Z713⟩,⟨(R Z1655 u92 92),(R Z5360 u22 22),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2610 49),Z6568,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3392,(R Z7643 u92 92),Z3392,Z3392⟩⟩,⟨⟨Z941,(R (R Z4797 u22 22) u72 72),Z941,Z941⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5591,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z2841 127),(R (R Z6827 u92 92) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3639,(R (R (R Z7789 u44 44) u108 108) u118 118),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3656,(R (R Z7808 u44 44) u108 108),(R u1 Z6 1)⟩,⟨Z952,(R Z4806 u72 72),Z952,Z952⟩,⟨Z1990,Z5605,Z1990,Z1990⟩,⟨(R u127 Z2852 127),Z6835,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3859,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1133 24),(R Z5084 u22 22),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2189,Z5852,Z2189,Z2189⟩,⟨(R u127 Z3061 127),(R Z7036 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4224,(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨(R Z1416 u26 26),Z5236,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6196 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3235 63),(R (R Z7255 u82 82) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z719,Z4538,Z719,Z719⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5368 u22 22),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),Z6590,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3418,(R Z7651 u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3704,(R Z7849 u118 118),(R u65 Z30 65)⟩,⟨(R u24 Z976 24),(R Z4845 u72 72),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2087,Z5691,Z2087,Z2087⟩,⟨(R u113 Z2943 113),Z6878,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z281,Z3883,Z281,Z281⟩,⟨(R u24 Z1200 24),Z5125,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2315,Z6006,Z2315,Z2315⟩,⟨(R (R Z3120 u92 92) u108 108),Z7128,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4269 u22 22),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1491,Z5266,Z1491,Z1491⟩,⟨(R u49 Z2514 49),Z6289,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3257 127),Z7303,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4663,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1770 36),(R Z5411 u22 22),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2680,Z6670,Z2680,Z2680⟩,⟨Z3496,(R (R (R (R Z7680 u44 44) u92 92) u108 108) u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4884 u72 72),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2130,Z5737,Z2130,Z2130⟩,⟨(R Z2990 u26 26),(R (R Z6915 u82 82) u118 118),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4004 u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1287,Z5175,Z1287,Z1287⟩,⟨Z2354,(R (R Z6082 u44 44) u108 108),Z2354,Z2354⟩,⟨(R u127 Z3163 127),(R (R (R Z7165 u44 44) u108 108) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4304 u22 22),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1532 90),Z5307,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2534 113),(R (R (R Z6475 u44 44) u92 92) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3274 63),(R (R Z7389 u44 44) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4764 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R u36 Z1839 36) u40 40) u44 44),Z5448,(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R (R u36 Z1839 36) u40 40) u44 44)⟩,⟨(R u49 Z2712 49),Z6713,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3551,(R (R (R Z7725 u44 44) u108 108) u118 118),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1065,Z5061,Z1065,Z1065⟩,⟨(R Z2159 u44 44),Z5823,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u90 Z3011 90),Z6992,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4128 u22 22),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1351,(R Z5202 u22 22),Z1351,Z1351⟩,⟨(R u102 Z2383 102),Z6146,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3203,(R (R Z7229 u82 82) u92 92),Z3203,Z3203⟩⟩,⟨⟨Z693,Z4358,Z693,Z693⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5326 u22 22),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2569 113),Z6540,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3323,(R (R (R Z7573 u44 44) u92 92) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4783 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1905 102),Z5492,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2806,(R Z6777 u118 118),Z2806,Z2806⟩,⟨Z3596,(R (R (R Z7761 u44 44) u108 108) u118 118),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3666,(R (R Z7833 u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z962,(R Z4810 u72 72),Z962,Z962⟩,⟨(R u104 Z2004 104),Z5636,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u24 Z2872 24),Z6844,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z237 65),Z3863,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1176 u88 88),Z5089,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2212 u44 44),Z5865,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3071,(R Z7043 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z4241,(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,⟨Z1452,Z5246,Z1452,Z1452⟩,⟨Z2454,(R (R (R Z6214 u44 44) u82 82) u108 108),Z2454,Z2454⟩,⟨(R u63 Z3241 63),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z723,Z4543,Z723,Z723⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5372 u22 22),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),(R (R Z6610 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3456,(R Z7657 u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z981 24),(R Z4852 u72 72),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2102,Z5706,Z2102,Z2102⟩,⟨(R u113 Z2953 113),Z6891,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3930,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1235,Z5135,Z1235,Z1235⟩,⟨Z2327,(R Z6023 u118 118),Z2327,Z2327⟩,⟨Z3124,Z7134,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z602 76),(R Z4282 u22 22),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1496,Z5287,Z1496,Z1496⟩,⟨(R u49 Z2520 49),(R (R Z6330 u44 44) u108 108),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3261 127),(R Z7339 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4692,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1774 36),(R Z5415 u22 22),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2688,(R (R Z6678 u44 44) u108 108),Z2688,Z2688⟩,⟨Z3517,(R (R Z7687 u92 92) u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3761,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1044 u22 22),(R Z4891 u72 72),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2135,Z5744,Z2135,Z2135⟩,⟨(R u90 Z2995 90),(R Z6930 u118 118),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4018 u72 72),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u90 Z1333 90),Z5185,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2361,Z6087,Z2361,Z2361⟩,⟨Z3175,(R (R Z7176 u82 82) u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z656 79),(R Z4312 u22 22),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1538 90),Z5311,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2540 113),Z6494,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3294 127),(R Z7425 u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4768 u22 22) u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1871,Z5453,Z1871,Z1871⟩,⟨(R u113 Z2739 113),(R (R Z6726 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3559,Z7729,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3827,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1072,Z5069,Z1072,Z1072⟩,⟨Z2171,Z5828,Z2171,Z2171⟩,⟨(R u63 Z3023 63),(R (R Z7004 u44 44) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4164,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1367,(R Z5206 u22 22),Z1367,Z1367⟩,⟨Z2387,(R (R Z6152 u44 44) u108 108),Z2387,Z2387⟩,⟨Z3215,(R (R Z7235 u82 82) u92 92),Z3215,Z3215⟩⟩,⟨⟨Z702,Z4363,Z702,Z702⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5346 u22 22),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2594,(R (R Z6552 u44 44) u108 108),Z2594,Z2594⟩,⟨Z3352,(R (R Z7600 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z4788 u22 22) u72 72),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5503,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z2820 63),Z6792,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3616,Z7765,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3682,(R Z7838 u118 118),(R u65 Z22 65)⟩,⟨Z966,(R Z4827 u72 72),Z966,Z966⟩,⟨Z2029,Z5656,Z2029,Z2029⟩,⟨(R u104 Z2902 104),(R Z6854 u118 118),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z247,Z3873,Z247,Z247⟩,⟨Z1181,Z5097,Z1181,Z1181⟩,⟨(R Z2236 u108 108),Z5872,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3092 u44 44),(R Z7049 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z529 15),Z4247,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1470,Z5256,Z1470,Z1470⟩,⟨(R Z2478 u40 40),(R Z6219 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3249 127),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4548,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1726 36),(R Z5395 u22 22),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u36 Z2655 36),Z6618,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3463,(R Z7663 u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3724,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z986,(R Z4856 u72 72),Z986,Z986⟩,⟨Z2108,Z5727,Z2108,Z2108⟩,⟨Z2961,(R Z6901 u82 82),Z2961,Z2961⟩⟩,⟨⟨Z300,(R (R Z3986 u22 22) u72 72),Z300,Z300⟩,⟨(R Z1260 u26 26),Z5144,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2343,(R Z6035 u82 82),Z2343,Z2343⟩,⟨(R u63 Z3128 63),Z7141,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4290 u22 22),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1503,Z5295,Z1503,Z1503⟩,⟨(R u113 Z2526 113),Z6410,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),Z7356,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4728,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1812 u100 100),Z5432,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2697 u100 100),(R (R (R Z6684 u44 44) u108 108) u118 118),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3525,Z7694,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3765,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1051,(R Z4899 u72 72),Z1051,Z1051⟩,⟨Z2143,Z5749,Z2143,Z2143⟩,⟨Z3002,(R (R (R Z6977 u44 44) u92 92) u108 108),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z415 1),(R Z4034 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z5191,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R Z2370 u38 38),Z6098,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3188,(R (R (R Z7183 u44 44) u82 82) u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z660 79),Z4327,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1543 90),(R Z5316 u22 22),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u49 Z2544 49),(R (R Z6516 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3298 127),(R (R Z7448 u44 44) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4773 u72 72),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1892 u38 38),Z5459,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2750 u118 118),Z6738,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3578,Z7740,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3831,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5073 u22 22),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2181,Z5843,Z2181,Z2181⟩,⟨(R u63 Z3036 63),Z7010,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z4190 u22 22),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R Z1390 u92 92),Z5211,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u102 Z2391 102),Z6159,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R Z3224 u118 118),(R Z7244 u82 82),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z708,Z4448,Z708,Z708⟩,⟨(R u24 Z1624 24),(R Z5351 u22 22),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2607 49),(R Z6562 u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3376,(R Z7634 u92 92),Z3376,Z3376⟩⟩,⟨⟨Z935,(R (R Z4794 u22 22) u72 72),Z935,Z935⟩,⟨(R u102 Z1959 102),Z5507,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2834 127),(R Z6820 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3632,(R (R Z7782 u44 44) u108 108),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3688,(R (R Z7845 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u24 Z971 24),(R Z4836 u72 72),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5660,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u49 Z2921 49),(R (R Z6874 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3879,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u24 Z1190 24),Z5101,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2241,Z5958,Z2241,Z2241⟩,⟨(R Z3097 u44 44),Z7062,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4262 u22 22),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1479,Z5262,Z1479,Z1479⟩,⟨(R Z2503 u108 108),(R Z6230 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3253 127),(R Z7287 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4634,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1756 102),(R Z5406 u22 22),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u36 Z2666 36),(R (R Z6656 u44 44) u108 108),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3489,(R Z7674 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z990,(R Z4877 u72 72),Z990,Z990⟩,⟨Z2113,Z5733,Z2113,Z2113⟩,⟨Z2976,(R Z6911 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z320 15),(R Z3992 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1267 90),Z5166,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2348,Z6064,Z2348,Z2348⟩,⟨(R u127 Z3152 127),Z7159,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4300 u22 22),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u90 Z1527 90),Z5301,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2530 113),Z6438,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3270 63),(R (R Z7365 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z758,(R Z4756 u72 72),Z758,Z758⟩,⟨(R u36 Z1821 36),Z5442,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2701 49),Z6690,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3545,Z7708,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1058,(R Z4903 u72 72),Z1058,Z1058⟩,⟨Z2153,Z5817,Z2153,Z2153⟩,⟨(R u90 Z3007 90),(R Z6981 u92 92),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4044 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,(R Z5196 u22 22),Z1343,Z1343⟩,⟨Z2378,Z6127,Z2378,Z2378⟩,⟨Z3197,(R Z7198 u82 82),Z3197,Z3197⟩⟩,⟨⟨Z689,Z4343,Z689,Z689⟩,⟨Z1553,(R Z5322 u22 22),Z1553,Z1553⟩,⟨(R u49 Z2548 49),Z6530,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3317,Z7475,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4779 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1897,Z5463,Z1897,Z1897⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6752 u82 82) u92 92),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3591,(R Z7757 u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3848,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1127 u82 82) u118 118),(R Z5080 u22 22),(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨(R Z2185 u108 108),Z5848,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3050 127),(R (R Z7028 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4195,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1401,Z5219,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6182 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3228 u118 118),(R Z7251 u82 82),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z714,Z4524,Z714,Z714⟩,⟨(R Z1656 u88 88),(R Z5362 u22 22),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2621 113),Z6570,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3395,(R Z7646 u92 92),Z3395,Z3395⟩⟩,⟨⟨Z948,(R (R Z4798 u22 22) u72 72),Z948,Z948⟩,⟨(R u102 Z1968 102),Z5594,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2846 127),(R Z6828 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3641,(R (R Z7790 u44 44) u108 108),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3658,(R (R Z7809 u44 44) u108 108),(R u1 Z9 1)⟩,⟨Z953,(R Z4807 u72 72),Z953,Z953⟩,⟨(R Z1999 u40 40),Z5607,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2855,Z6836,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z227 65),Z3860,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1155,(R Z5085 u22 22),Z1155,Z1155⟩,⟨Z2203,Z5853,Z2203,Z2203⟩,⟨(R u127 Z3062 127),(R Z7037 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z498 76),Z4225,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R (R Z1418 u12 12) u26 26),Z5240,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6202 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3237 63),(R Z7256 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z720,Z4540,Z720,Z720⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5369 u22 22),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6594 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3420,(R Z7652 u92 92),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3706,Z7850,(R u65 Z31 65)⟩,⟨(R u24 Z977 24),(R Z4846 u72 72),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2089,Z5692,Z2089,Z2089⟩,⟨(R u113 Z2946 113),(R Z6881 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3884,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 Z1201 24),Z5127,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2318,(R (R Z6011 u44 44) u108 108),Z2318,Z2318⟩,⟨(R (R Z3121 u92 92) u108 108),Z7131,(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4270 u22 22),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1493,Z5267,Z1493,Z1493⟩,⟨(R u49 Z2515 49),Z6310,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3258 127),(R Z7332 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4672,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1771 36),(R Z5412 u22 22),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2682,(R (R Z6674 u44 44) u108 108),Z2682,Z2682⟩,⟨Z3498,(R (R (R Z7681 u44 44) u92 92) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1020 u82 82) u92 92),(R Z4886 u72 72),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2131,Z5740,Z2131,Z2131⟩,⟨(R Z2991 u26 26),(R Z6916 u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4006 u72 72),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1320 90),Z5176,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2355,(R (R Z6083 u44 44) u108 108),Z2355,Z2355⟩,⟨(R u127 Z3164 127),(R (R Z7166 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4305 u22 22),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1533 90),Z5308,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2535 113),(R (R (R Z6476 u44 44) u92 92) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3291 127),(R Z7395 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4765 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),Z5450,(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨(R u49 Z2717 49),(R Z6714 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3553,(R (R Z7726 u44 44) u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3814,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1069,Z5062,Z1069,Z1069⟩,⟨Z2168,Z5824,Z2168,Z2168⟩,⟨Z3012,(R (R Z6996 u44 44) u108 108),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z447 65),Z4130,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,(R Z5203 u22 22),Z1355,Z1355⟩,⟨Z2384,Z6147,Z2384,Z2384⟩,⟨Z3209,(R (R Z7230 u82 82) u92 92),Z3209,Z3209⟩⟩,⟨⟨Z694,Z4359,Z694,Z694⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5341 u22 22),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2570 113),Z6546,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3324,(R (R Z7583 u44 44) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R Z4784 u22 22) u72 72),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u102 Z1906 102),Z5493,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2811 63),Z6783,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3613,(R (R Z7762 u44 44) u108 108),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,(R (R Z7834 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z963,(R Z4811 u72 72),Z963,Z963⟩,⟨(R u104 Z2007 104),Z5637,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u24 Z2874 24),(R Z6846 u118 118),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u65 Z238 65),Z3864,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1177 u88 88),Z5090,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2214 u44 44),Z5868,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3075,(R Z7045 u82 82),Z3075,Z3075⟩⟩,⟨⟨(R u90 Z504 90),Z4243,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1453,Z5247,Z1453,Z1453⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R (R Z6215 u44 44) u82 82) u108 108),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3244 63),(R Z7269 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4544,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5392 u22 22),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,(R (R Z6611 u44 44) u108 108),Z2645,Z2645⟩,⟨Z3458,(R (R Z7658 u92 92) u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z982 24),(R Z4853 u72 72),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2104,Z5707,Z2104,Z2104⟩,⟨(R u113 Z2955 113),Z6893,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3931,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1256 u26 26),Z5136,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2328,Z6026,Z2328,Z2328⟩,⟨(R u63 Z3125 63),(R Z7135 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),(R Z4284 u22 22),(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨Z1497,Z5289,Z1497,Z1497⟩,⟨(R u49 Z2522 49),Z6338,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3263 127),(R Z7340 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4694,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1791,(R Z5416 u22 22),Z1791,Z1791⟩,⟨Z2691,(R (R Z6679 u44 44) u108 108),Z2691,Z2691⟩,⟨Z3519,Z7688,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,⟨(R Z1045 u22 22),(R Z4894 u72 72),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2136,Z5746,Z2136,Z2136⟩,⟨Z2997,(R Z6934 u92 92),Z2997,Z2997⟩⟩,⟨⟨(R Z375 u40 40),(R Z4020 u72 72),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z5186,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2364,Z6090,Z2364,Z2364⟩,⟨Z3177,(R Z7177 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z657 79),Z4322,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1539 90),Z5312,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2541,Z6495,Z2541,Z2541⟩,⟨(R u127 Z3295 127),(R (R (R Z7429 u44 44) u92 92) u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4769 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1885,Z5456,Z1885,Z1885⟩,⟨(R u113 Z2743 113),Z6728,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3561,(R (R Z7736 u44 44) u108 108),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3828,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1074,Z5070,Z1074,Z1074⟩,⟨Z2172,Z5829,Z2172,Z2172⟩,⟨(R u63 Z3024 63),Z7006,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z455,Z4168,Z455,Z455⟩,⟨Z1382,(R Z5207 u22 22),Z1382,Z1382⟩,⟨(R u102 Z2388 102),Z6154,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3216,(R (R (R Z7236 u82 82) u92 92) u118 118),Z3216,Z3216⟩⟩,⟨⟨Z704,Z4364,Z704,Z704⟩,⟨Z1606,(R Z5348 u22 22),Z1606,Z1606⟩,⟨(R u49 Z2595 49),Z6554,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3357,(R (R Z7618 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z4791 u22 22) u72 72),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5504,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z2823 63),(R (R Z6813 u44 44) u108 108),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3618,(R Z7766 u118 118),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3683,Z7839,(R u65 Z23 65)⟩,⟨Z967,(R Z4831 u72 72),Z967,Z967⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5657,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z6858 u44 44) u108 108),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z249,Z3874,Z249,Z249⟩,⟨(R u24 Z1187 24),Z5098,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R Z2237 u108 108),(R (R Z5935 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3094 u44 44),(R Z7050 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z531 15),Z4252,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1471,Z5257,Z1471,Z1471⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6221 u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3250 127),(R (R (R Z7284 u44 44) u82 82) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4550,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1727 36),(R Z5400 u22 22),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u36 Z2661 36),(R Z6623 u118 118),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3465,(R (R Z7665 u92 92) u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z987 24),(R Z4857 u72 72),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2109,Z5728,Z2109,Z2109⟩,⟨Z2965,(R (R Z6905 u82 82) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z3987 u22 22) u72 72),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1262 90),Z5145,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2344,Z6042,Z2344,Z2344⟩,⟨(R u63 Z3136 63),Z7142,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R Z4292 u22 22),(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨Z1504,Z5296,Z1504,Z1504⟩,⟨(R u113 Z2527 113),(R (R Z6430 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),(R (R Z7357 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4751 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1813 u100 100),Z5436,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2698 u100 100),(R (R Z6686 u44 44) u108 108),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3536,(R (R Z7700 u44 44) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3769,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1052,(R Z4900 u72 72),Z1052,Z1052⟩,⟨Z2144,Z5750,Z2144,Z2144⟩,⟨(R u90 Z3004 90),(R Z6978 u92 92),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4036 u72 72),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5192,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2375,(R Z6102 u82 82),Z2375,Z2375⟩,⟨Z3194,(R Z7185 u82 82),Z3194,Z3194⟩⟩,⟨⟨Z669,Z4328,Z669,Z669⟩,⟨(R u90 Z1544 90),(R Z5319 u22 22),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u49 Z2545 49),Z6519,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3299 127),(R Z7451 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z811,(R Z4776 u72 72),Z811,Z811⟩,⟨(R Z1893 u38 38),Z5460,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2755,Z6739,Z2755,Z2755⟩,⟨Z3579,(R (R Z7743 u44 44) u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z194,Z3842,Z194,Z194⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z5075 u22 22),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2182,Z5844,Z2182,Z2182⟩,⟨(R u63 Z3037 63),(R Z7014 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4191 u22 22),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R Z1392 u92 92),Z5215,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u102 Z2392 102),(R Z6163 u118 118),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R Z3225 u118 118),(R Z7245 u82 82),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z710,Z4470,Z710,Z710⟩,⟨Z1629,(R Z5352 u22 22),Z1629,Z1629⟩,⟨(R u49 Z2608 49),(R Z6564 u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3378,(R (R (R Z7638 u44 44) u92 92) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z939,(R (R Z4795 u22 22) u72 72),Z939,Z939⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5508,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z2837 127),(R (R (R Z6824 u44 44) u92 92) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3635,(R (R Z7787 u44 44) u108 108),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3697,(R (R (R Z7846 u44 44) u108 108) u118 118),(R u65 Z27 65)⟩,⟨Z972,(R Z4837 u72 72),Z972,Z972⟩,⟨(R u104 (R (R Z2081 u72 72) u100 100) 104),Z5661,(R u104 (R (R Z2081 u72 72) u100 100) 104),(R u104 (R (R Z2081 u72 72) u100 100) 104)⟩,⟨(R u49 Z2926 49),(R (R Z6875 u44 44) u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3880,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u24 Z1191 24),Z5115,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2295,(R Z5982 u92 92),Z2295,Z2295⟩,⟨Z3099,Z7064,Z3099,Z3099⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4264 u22 22),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1481,Z5263,Z1481,Z1481⟩,⟨(R u49 Z2509 49),(R (R Z6274 u44 44) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3254 127),(R (R Z7290 u82 82) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4656,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1757 102),(R Z5407 u22 22),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u36 Z2667 36),Z6658,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3491,(R (R Z7676 u92 92) u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3742,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1006,(R Z4878 u72 72),Z1006,Z1006⟩,⟨Z2119,Z5734,Z2119,Z2119⟩,⟨Z2977,(R (R (R Z6912 u44 44) u82 82) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z340 79),(R Z3998 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1268 90),Z5168,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2349,Z6066,Z2349,Z2349⟩,⟨(R u127 Z3153 127),Z7162,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4301 u22 22),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1528,Z5303,Z1528,Z1528⟩,⟨(R u113 Z2531 113),(R Z6454 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),Z7374,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4757 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1822 36),Z5443,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2705 49),(R Z6695 u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3546,(R (R Z7718 u44 44) u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1059,(R Z5057 u22 22),Z1059,Z1059⟩,⟨Z2154,Z5819,Z2154,Z2154⟩,⟨Z3008,(R (R Z6987 u44 44) u108 108),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z437 65),(R Z4046 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1344,(R Z5197 u22 22),Z1344,Z1344⟩,⟨(R u102 Z2379 102),Z6130,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3198,(R Z7199 u82 82),Z3198,Z3198⟩⟩,⟨⟨Z690,Z4354,Z690,Z690⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5323 u22 22),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),Z6534,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3318,(R (R Z7479 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4780 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1899 102),Z5484,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R (R Z6759 u44 44) u82 82) u108 108),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3593,Z7758,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3849,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),(R Z5081 u22 22),(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨(R Z2186 u108 108),Z5849,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3051 127),(R (R (R Z7029 u44 44) u108 108) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z4209,(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1403,Z5220,Z1403,Z1403⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6190 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3229 u118 118),(R (R (R Z7252 u44 44) u82 82) u108 108),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z716,Z4528,Z716,Z716⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5365 u22 22),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2622 113),(R (R Z6582 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3397,(R (R (R Z7647 u44 44) u92 92) u108 108),Z3397,Z3397⟩⟩,⟨⟨Z949,(R Z4800 u72 72),Z949,Z949⟩,⟨(R (R u102 Z1975 102) u118 118),Z5597,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u127 Z2847 127),Z6829,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3645,Z7791,Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31589 ok31589)
