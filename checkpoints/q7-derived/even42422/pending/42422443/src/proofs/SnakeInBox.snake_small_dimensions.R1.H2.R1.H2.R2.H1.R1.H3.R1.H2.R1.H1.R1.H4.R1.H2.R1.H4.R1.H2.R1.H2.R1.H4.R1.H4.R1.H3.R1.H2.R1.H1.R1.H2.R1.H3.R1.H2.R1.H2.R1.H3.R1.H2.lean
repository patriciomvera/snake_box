import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s32169 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2023647) (lf 7305793452179133595690) (lf 57349)) (node (lf 1826959) (lf 963883583041880142) (lf 1826959) (lf 1826959)) (node (lf 680003) (lf 1117010363385823308) (lf 680003) (lf 680003)) (node (lf 139103322218653) (lf 9002893888271801679880) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 92918464454789) (lf 3227955) (lf 8707800052675719594040) (lf 92918464454789)) (node (lf 7046766601) (lf 963849490866470928) (lf 7046766601) (lf 7046766601)) (node (lf 51132727140427) (lf 122604942589964) (lf 51132727140427) (lf 51132727140427)) (node (lf 7047274567) (lf 8707691942095406694412) (lf 7047274567) (lf 7047274567))) (node (node (lf 720655664502898824) (lf 3260781) (lf 8707809069770579001418) (lf 720655664502898824)) (node (lf 16308953267) (lf 1134999473395957800) (lf 16308953267) (lf 16308953267)) (node (lf 132506252353681) (lf 1004413780195098684) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584211053) (lf 7748479269057321205780) (lf 7584211053) (lf 7584211053))) (node (node (lf 1269787) (lf 107213658357800) (lf 1269787) (lf 1269787)) (node (lf 1581241) (lf 1008922871206674476) (lf 1581241) (lf 1581241)) (node (lf 103367511432038389123694614) (lf 7453151213295266594824) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577650871) (lf 8707709969688055742500) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1204363) (lf 3293443) (lf 7231970451485188653106) (lf 1204363)) (node (lf 12953329809) (lf 1117010368419266646) (lf 12953329809) (lf 12953329809)) (node (lf 6912860231) (lf 9150593980134220103758) (lf 6912860231) (lf 6912860231)) (node (lf 1827023) (lf 8707854069482969071624) (lf 1827023) (lf 1827023))) (node (node (lf 13624500363) (lf 3506497) (lf 8707755018878469062716) (lf 13624500363)) (node (lf 15772115115) (lf 7084306414808068325404) (lf 15772115115) (lf 15772115115)) (node (lf 51132458639373) (lf 1062972117538930708) (lf 51132458639373) (lf 51132458639373)) (node (lf 8121032745) (lf 8707745985290935238668) (lf 8121032745) (lf 8121032745))) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (node (lf 12685090981) (lf 1080956277062467624) (lf 12685090981) (lf 12685090981)) (node (lf 133605361361107) (lf 1004413780866187334) (lf 133605361361107) (lf 133605361361107)) (node (lf 7852679251) (lf 936830093333495828) (lf 7852679251) (lf 7852679251))) (node (node (lf 1286173) (lf 107215269134380) (lf 1286173) (lf 1286173)) (node (lf 138001394393259) (lf 7822284278442500816950) (lf 138001394393259) (lf 138001394393259)) (node (lf 8120967253) (lf 738665112659066888) (lf 8120967253) (lf 8120967253)) (node (lf 8389615731) (lf 945846088681275428) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 10000343173) (lf 3277077) (lf 7748542335944778924082) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 8855139796094808195088) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4765294601) (lf 9298239996915272777818) (lf 4765294601) (lf 4765294601)) (node (lf 1876163) (lf 9002677717688710758412) (lf 1876163) (lf 1876163))) (node (node (lf 702640716170477700) (lf 3359055) (lf 891820485338775620) (lf 702640716170477700)) (node (lf 7315365933) (lf 8265006121918684200988) (lf 7315365933) (lf 7315365933)) (node (lf 114912858300559) (lf 1004403883113906214) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930667) (lf 945832894541742092) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10537312389) (lf 107212047745040) (lf 10537312389) (lf 10537312389)) (node (lf 1499191) (lf 954863182198259756) (lf 1499191) (lf 1499191)) (node (lf 64327135158341) (lf 1062972121565462608) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936103172250681444) (lf 7674593222366639472676) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 103914386186381) (lf 1080963977066709046) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311917) (lf 981890277923455040) (lf 68723839311917) (lf 68723839311917)) (node (lf 9224371956933029675162) (lf 8707628889501600137224) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732084797) (lf 7231970444888118886438) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 9597689991) (lf 3260709) (lf 8707709980683172020280) (lf 9597689991)) (node (lf 2751782949) (lf 981863889644126224) (lf 2751782949) (lf 2751782949)) (node (lf 860169) (lf 1004423672310235144) (lf 860169) (lf 860169)) (node (lf 7047258181) (lf 9002758782482003574796) (lf 7047258181) (lf 7047258181))) (node (node (lf 13892706439) (lf 3375457) (lf 1062957271447568452) (lf 13892706439)) (node (lf 4362444841) (lf 8265123215508996046876) (lf 4362444841) (lf 4362444841)) (node (lf 62128917192783) (lf 1004411580500721714) (lf 62128917192783) (lf 62128917192783)) (node (lf 131957302051044) (lf 7231889370199221420052) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 12282159239) (lf 1135014318145765392) (lf 12282159239) (lf 12282159239)) (node (lf 1515577) (lf 1116998268757737516) (lf 1515577) (lf 1515577)) (node (lf 134704470319301) (lf 6936606350433440595976) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461525) (lf 7453286336677250744356) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8117414155484147122316) (lf 1080969474624847936) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1135012671898730652) (lf 954876376337989708) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 53332555767837) (lf 7231970428395444469768) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664527037) (lf 990883184466690086) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 548869) (lf 8658067569) (lf 7674737340853250474026) (lf 548869)) (node (lf 4362346525) (lf 1080977173353726030) (lf 4362346525) (lf 4362346525)) (node (lf 1728707) (lf 1117012562409111628) (lf 1728707) (lf 1728707)) (node (lf 9298167940976811344028) (lf 891787499989942280) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 1138699) (lf 3424567) (lf 1062950674377801784) (lf 1138699)) (node (lf 101716168319113) (lf 1134986279256686608) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928551710789) (lf 1004393986301149204) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911015) (lf 7453331359479384997900) (lf 16040911015) (lf 16040911015))) (node (node (lf 936836693155217544) (lf 3441009) (lf 1062960569982451786) (lf 936836693155217544)) (node (lf 133603213598867) (lf 7084387486198430908456) (lf 133603213598867) (lf 133603213598867)) (node (lf 1080987069898670224) (lf 1062972120223285308) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8657969257) (lf 7748515297854340235284) (lf 8657969257) (lf 8657969257))) (node (node (lf 6107144219) (lf 878307491728326696) (lf 6107144219) (lf 6107144219)) (node (lf 2039993) (lf 1008923970718318636) (lf 2039993) (lf 2039993)) (node (lf 1108007568553951430) (lf 8707529810309797806088) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8658034805) (lf 7674728330355460833316) (lf 8658034805) (lf 8658034805)))) (node (node (node (lf 7158066364012550996100) (lf 3457287) (lf 7453367409167124955186) (lf 7158066364012550996100)) (node (lf 319523) (lf 1080983770423492698) (lf 319523) (lf 319523)) (node (lf 56630687948871) (lf 8855401042256591503444) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709958095008) (lf 9003074032256896827400) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 24740957921293) (lf 3227973) (lf 8707773033276978577468) (lf 24740957921293)) (node (lf 4094009387) (lf 819740897712635932) (lf 4094009387) (lf 4094009387)) (node (lf 100344237589254090412032012) (lf 1004406082002976804) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742795) (lf 7748524300655548481548) (lf 7315742795) (lf 7315742795))) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443187365) (lf 8855392010868080934952) (lf 16443187365) (lf 16443187365)) (node (lf 8043744303020015894674) (lf 122608834904134) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846332147) (lf 9002956945263654748180) (lf 16846332147) (lf 16846332147))) (node (node (lf 33537050976269) (lf 117660831105068) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126003273486450858) (lf 8855401025763917086774) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 51133398278219) (lf 6936723444023752441864) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 1098968476817358884) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 11074117765) (lf 3391773) (lf 7748569357542543196210) (lf 11074117765)) (node (lf 1026913085091496068) (lf 756683907336044560) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 860231) (lf 9298276029010826690656) (lf 860231) (lf 860231)) (node (lf 1892547) (lf 6936714439023520940044) (lf 1892547) (lf 1892547))) (node (node (lf 85771571798148) (lf 3162451) (lf 7748542345840383574084) (lf 85771571798148)) (node (lf 59926403915789) (lf 963856087936237596) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092566125297862) (lf 1004418176765280294) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722466349) (lf 8707854071681992327180) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14295408773) (lf 878307490117713936) (lf 14295408773) (lf 14295408773)) (node (lf 93696104730989123407855638) (lf 102259682132012) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852499029) (lf 1099000918718709842) (lf 7852499029) (lf 7852499029)) (node (lf 13724936103172250566740) (lf 9002758795676143108132) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 121506840682645) (lf 963877535123947578) (lf 121506840682645) (lf 121506840682645)) (node (lf 11658900734477227884572) (lf 1135012667535753280) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 53332555817045) (lf 7453286321284087955464) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329235005) (lf 8707709970787567370278) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 11208351879) (lf 3211559) (lf 7748515317645549535288) (lf 11208351879)) (node (lf 3825541159) (lf 1134986279256424464) (lf 3825541159) (lf 3825541159)) (node (lf 58829979623499) (lf 1004384090159480844) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315693605) (lf 765688909446594572) (lf 7315693605) (lf 7315693605))) (node (node (lf 1140957193) (lf 3490145) (lf 8707773038774536716358) (lf 1140957193)) (node (lf 7583834157) (lf 9298167905236374257692) (lf 7583834157) (lf 7583834157)) (node (lf 7583965261) (lf 1062972119552196658) (lf 7583965261) (lf 7583965261)) (node (lf 1957999) (lf 7231925398996240449556) (lf 1957999) (lf 1957999))) (node (node (lf 12416376981) (lf 107212853313564) (lf 12416376981) (lf 12416376981)) (node (lf 66524816023593) (lf 117653516156972) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510330671253) (lf 7748263089678137262088) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 8707664933691781955620) (lf 2023543) (lf 2023543))) (node (node (lf 221207) (lf 113262784528460) (lf 221207) (lf 221207)) (node (lf 1581121) (lf 1080977167783411788) (lf 1581121) (lf 1581121)) (node (lf 68725718556749) (lf 7748479262460251439112) (lf 68725718556749) (lf 68725718556749)) (node (lf 1139548161054703804) (lf 8707664936990316838954) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1106053) (lf 8658034753) (lf 8707773023381373927466) (lf 1106053)) (node (lf 6510092321) (lf 1008922877850550356) (lf 6510092321) (lf 6510092321)) (node (lf 125908377182341) (lf 1135030259721961548) (lf 125908377182341) (lf 125908377182341)) (node (lf 1826911) (lf 9002920909869565952008) (lf 1826911) (lf 1826911))) (node (node (lf 9597722763) (lf 3506491) (lf 7453367414664683094076) (lf 9597722763)) (node (lf 828755251310133384) (lf 9150512881256066826256) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928551710733) (lf 1004406080929234964) (lf 59928551710733) (lf 59928551710733)) (node (lf 1108016365720617126) (lf 8707709956493916209164) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 3422724115) (lf 3178869) (lf 1062963868517335120) (lf 3422724115)) (node (lf 12416606357) (lf 7822284270745919422504) (lf 12416606357) (lf 12416606357)) (node (lf 63228026200147) (lf 1004417079266902084) (lf 63228026200147) (lf 63228026200147)) (node (lf 132507124990160) (lf 9002893894868871446548) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 12550643867) (lf 981891932425502760) (lf 12550643867) (lf 12550643867)) (node (lf 16711622825) (lf 1080983764853276716) (lf 16711622825) (lf 16711622825)) (node (lf 9076798001593970114710) (lf 6567779555349635563528) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121032761) (lf 7674737337554715590692) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 2483101701) (lf 3260685) (lf 882803390479368242) (lf 2483101701)) (node (lf 1368227) (lf 1117015865977405536) (lf 1368227) (lf 1368227)) (node (lf 1035945575865442498) (lf 9298140914424935563348) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 876645) (lf 6789068428839538032652) (lf 876645) (lf 876645))) (node (node (lf 80999653353768227677749252) (lf 3162443) (lf 9002956967253887303740) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 963856087935975452) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523139655) (lf 1004418176631062564) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846266603) (lf 7748542315054057996300) (lf 16846266603) (lf 16846266603))) (node (node (lf 1243039678521843730) (lf 3441023) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 16443220117) (lf 9150548923247225389096) (lf 16443220117) (lf 16443220117)) (node (lf 1744981) (lf 1004418179181199434) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 1062930883168501780) (lf 16577880243) (lf 16577880243))) (node (node (lf 85837127537679366701088780) (lf 131952334995500) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1548349) (lf 9150449853951027707962) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357961242) (lf 9002758780282980319240) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 7231925408891845099558) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13221798021) (lf 3359007) (lf 945853785262669874) (lf 13221798021)) (node (lf 12282306727) (lf 9297915697060171284496) (lf 12282306727) (lf 12282306727)) (node (lf 7047094341) (lf 1004379691844468744) (lf 7047094341) (lf 7047094341)) (node (lf 1925283) (lf 7674584201973245181964) (lf 1925283) (lf 1925283))) (node (node (lf 5301723143) (lf 3424599) (lf 936856481612562500) (lf 5301723143)) (node (lf 16040419495) (lf 1116978477548535836) (lf 16040419495) (lf 16040419495)) (node (lf 1712209) (lf 1004406082405629994) (lf 1712209) (lf 1712209)) (node (lf 110016382146554406048989228) (lf 6567779561946705330196) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1237015) (lf 954870333050617872) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 1116994970222805036) (lf 101717107859607) (lf 101717107859607)) (node (lf 7852433429) (lf 129749620686911) (lf 7852433429) (lf 7852433429)) (node (lf 139104664576213) (lf 7231889378995314442276) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 103914386137229) (lf 105564055633984) (lf 103914386137229) (lf 103914386137229)) (node (lf 139101174472891) (lf 9150539929242110165056) (lf 139101174472891) (lf 139101174472891)) (node (lf 51133398294605) (lf 8707664918298619166728) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852675792889672121417788) (lf 7674737338654227218470) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13356032135) (lf 3244331) (lf 9002893914660080746552) (lf 13356032135)) (node (lf 57727112241161) (lf 7822284257551779889168) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291233316286277107722) (lf 1004406080392364044) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16443613413) (lf 801717706465624076) (lf 16443613413) (lf 16443613413))) (node (node (lf 82209907356971112272592904) (lf 3195235) (lf 945864780378947654) (lf 82209907356971112272592904)) (node (lf 7583637521) (lf 92364077367336) (lf 7583637521) (lf 7583637521)) (node (lf 62127843418129) (lf 1004413779926663224) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194319) (lf 7748434233061047418900) (lf 16175194319) (lf 16175194319))) (node (node (lf 12416360585) (lf 981891931620196380) (lf 12416360585) (lf 12416360585)) (node (lf 1515703) (lf 136347495530540) (lf 1515703) (lf 1515703)) (node (lf 990909030104334484) (lf 9002641686692668473352) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130803) (lf 828752498369429540) (lf 16712130803) (lf 16712130803))) (node (node (lf 1319063) (lf 117660831105100) (lf 1319063) (lf 1319063)) (node (lf 106115490054304) (lf 981901273039798348) (lf 106115490054304) (lf 106115490054304)) (node (lf 123709890978005) (lf 9002857859474782650376) (lf 123709890978005) (lf 123709890978005)) (node (lf 1056891) (lf 828755796904312874) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 1062942977796407338) (lf 1597573)) (node (lf 15100813469) (lf 981902379597906006) (lf 15100813469) (lf 15100813469)) (node (lf 1026937276495052932) (lf 7896161339924160348238) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 778319) (lf 945830695518486536) (lf 778319) (lf 778319))) (node (node (lf 11476787339) (lf 3375425) (lf 8707746011679214305340) (lf 11476787339)) (node (lf 10994736881380184383522) (lf 8855446040869469945872) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 59929625501773) (lf 1004417076045676564) (lf 59929625501773) (lf 59929625501773)) (node (lf 66527500754985) (lf 7674728317161321299980) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10403094675) (lf 3342709) (lf 1098999263142936668) (lf 10403094675)) (node (lf 16443220147) (lf 8855301938875533361192) (lf 16443220147) (lf 16443220147)) (node (lf 102158438020455122562727954) (lf 107759119622212) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175169744) (lf 909808495569223700) (lf 16175169744) (lf 16175169744))) (node (node (lf 12550627467) (lf 1080956277062393896) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 1135030259721961516) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794711) (lf 7305649318299359805448) (lf 794711) (lf 794711)) (node (lf 136905708437688) (lf 909817291662245924) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 2483200005) (lf 3457297) (lf 8117459203021131530290) (lf 2483200005)) (node (lf 10773096719422698307588) (lf 6198808649475800924176) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8486466157489704943750) (lf 8855446079352376918102) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 106994141370981130044981282) (lf 7748299120674179547148) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81000834017453136398098436) (lf 3391821) (lf 1098981670956892220) (lf 81000834017453136398098436)) (node (lf 4094009381) (lf 8264979100320919928860) (lf 4094009381) (lf 4094009381)) (node (lf 100949364644900102929465358) (lf 1062939679261450276) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250155) (lf 8117504218126684389388) (lf 16846250155) (lf 16846250155))) (node (node (lf 10537312403) (lf 878287698908119056) (lf 10537312403) (lf 10537312403)) (node (lf 1098981675520901268) (lf 9150666016837537234984) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 5704933397) (lf 1099000918181838922) (lf 5704933397) (lf 5704933397)) (node (lf 9224480056519836713138) (lf 6936723459416915230756) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85837127663781805736230924) (lf 136352529055788) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 33539064438813) (lf 9298167921729048674362) (lf 33539064438813) (lf 33539064438813)) (node (lf 121510733439131) (lf 7231889363602151653384) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250171) (lf 8117396146029278461990) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4764803079) (lf 3522847) (lf 1062947375842918450) (lf 4764803079)) (node (lf 12282290311) (lf 79169937834000) (lf 12282290311) (lf 12282290311)) (node (lf 7046995977) (lf 1004410478170505224) (lf 7046995977) (lf 7046995977)) (node (lf 8929278100447367282850) (lf 6789149493632830849036) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13892722831) (lf 3473755) (lf 9002956971651933814852) (lf 13892722831)) (node (lf 15973302438) (lf 8265096193911231774748) (lf 15973302438) (lf 15973302438)) (node (lf 44535523155985) (lf 1004418177033715754) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104396091627) (lf 7231871355800711905300) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1499287) (lf 1008913528579162128) (lf 1499287) (lf 1499287)) (node (lf 1107986675685277862) (lf 963875879145439276) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 64327135043605) (lf 1099008066416705644) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980582645) (lf 8707628904894762926116) (lf 16980582645) (lf 16980582645))) (node (node (lf 6936696433977169445004) (lf 963877535526600768) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953559197) (lf 9298167925027583557696) (lf 12953559197) (lf 12953559197)) (node (lf 51133398229021) (lf 7674674271766769500168) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105067245757) (lf 936839988938145830) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 9731907719) (lf 3391789) (lf 8117477220718175928376) (lf 9731907719)) (node (lf 57728185999397) (lf 9150449830861283524624) (lf 57728185999397) (lf 57728185999397)) (node (lf 1053955576127045770) (lf 1004413776973873164) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443547813) (lf 7453313345080875483148) (lf 16443547813) (lf 16443547813))) (node (node (lf 88520417976457) (lf 3342691) (lf 8117504252211544850506) (lf 88520417976457)) (node (lf 11289920813158002606098) (lf 981877083783659560) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 62128917192721) (lf 1062972119954849848) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911055) (lf 828743702276407316) (lf 16040911055) (lf 16040911055))) (node (node (lf 101165808402580) (lf 1135014318951071772) (lf 101165808402580) (lf 101165808402580)) (node (lf 136902151184567) (lf 1080977167783411756) (lf 136902151184567) (lf 136902151184567)) (node (lf 1098999269653250196) (lf 6789068426640514777096) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880279) (lf 7305757420083579682852) (lf 16577880279) (lf 16577880279))) (node (node (lf 1269903) (lf 136352529055820) (lf 1269903) (lf 1269903)) (node (lf 12953518240) (lf 1135023662652096588) (lf 12953518240) (lf 12953518240)) (node (lf 121510733455517) (lf 7748515291257270468616) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056439) (lf 7674692304856976687146) (lf 2056439) (lf 2056439)))))) (node (node (node (node (node (lf 90117) (lf 1958111) (lf 7453367404769078444074) (lf 90117)) (node (lf 999887088542466190) (lf 1008919577168183374) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1614019) (lf 1135024762163740748) (lf 1614019) (lf 1614019)) (node (lf 139103053717661) (lf 7453376393276635529224) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 11342520453) (lf 3277107) (lf 9002956965054864048184) (lf 11342520453)) (node (lf 101716168335525) (lf 1008885487811264528) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928820162635) (lf 1062972117002059788) (lf 59928820162635) (lf 59928820162635)) (node (lf 7047274535) (lf 9002839847275296391180) (lf 7047274535) (lf 7047274535))) (node (node (lf 936828446616682632) (lf 3309933) (lf 9002956974950468698186) (lf 936828446616682632)) (node (lf 12550824083) (lf 7084369471799921393704) (lf 12550824083) (lf 12550824083)) (node (lf 131956429430990) (lf 1004418178241675324) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129722695761) (lf 846758100785922068) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1946378259) (lf 819747502097350696) (lf 1946378259) (lf 1946378259)) (node (lf 16711688377) (lf 1080980466318344236) (lf 16711688377) (lf 16711688377)) (node (lf 135804116164807) (lf 7748299118475156291592) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150697582724241866934) (lf 9002857874867945439268) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1335435) (lf 3318163) (lf 7748479285549995622450) (lf 1335435)) (node (lf 15100813457) (lf 1135024766928781398) (lf 15100813457) (lf 15100813457)) (node (lf 5302181895) (lf 9150666037728258162766) (lf 5302181895) (lf 5302181895)) (node (lf 1843297) (lf 9003001974662858768392) (lf 1843297) (lf 1843297))) (node (node (lf 7453250302387237781643) (lf 3522881) (lf 7674755365147364638780) (lf 7453250302387237781643)) (node (lf 15771984011) (lf 756690504405811228) (lf 15771984011) (lf 15771984011)) (node (lf 59928551661581) (lf 1099000914557960212) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807751488355205487820840) (lf 9002893890470824935436) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 12013756563) (lf 3375485) (lf 12013756563) (lf 12013756563)) (node (lf 12685090965) (lf 1134999473396219944) (lf 12685090965) (lf 12685090965)) (node (lf 120410819158163) (lf 1004417079401119814) (lf 120410819158163) (lf 120410819158163)) (node (lf 7852679219) (lf 9002947938064399990804) (lf 7852679219) (lf 7852679219))) (node (node (lf 33537051025429) (lf 13086851116) (lf 33537051025429) (lf 33537051025429)) (node (lf 102816351084699) (lf 8855301946572114755638) (lf 102816351084699) (lf 102816351084699)) (node (lf 991317) (lf 8707601867903835865096) (lf 991317) (lf 991317)) (node (lf 8389615707) (lf 990882084955062308) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 11074084997) (lf 3293461) (lf 8117477217419641045042) (lf 11074084997)) (node (lf 11342749829) (lf 756683905188560912) (lf 11342749829) (lf 11342749829)) (node (lf 663623) (lf 9298276025712291807322) (lf 663623) (lf 663623)) (node (lf 1876131) (lf 6125057699778824273932) (lf 1876131) (lf 1876131))) (node (node (lf 79174300680324) (lf 3457359) (lf 8707755023276515573828) (lf 79174300680324)) (node (lf 7315234829) (lf 8855301932278463594524) (lf 7315234829) (lf 7315234829)) (node (lf 131405666967751) (lf 1004410480183771174) (lf 131405666967751) (lf 131405666967751)) (node (lf 68726792478765) (lf 8707809035685718540300) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1286293) (lf 878301992559493136) (lf 1286293) (lf 1286293)) (node (lf 31339772796967) (lf 1080963973643681836) (lf 31339772796967) (lf 31339772796967)) (node (lf 46734814781461) (lf 1004423677276291154) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936103172250681428) (lf 8117315080136474017828) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 121506572230797) (lf 878307492936286266) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311901) (lf 1008911876090331200) (lf 68723839311901) (lf 68723839311901)) (node (lf 9224371956933029609626) (lf 9002776794681489833992) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926889558077) (lf 7453331373773036159014) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 10134560903) (lf 3309861) (lf 7305793459875714990136) (lf 10134560903)) (node (lf 31338833174565) (lf 1008885487811002384) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663051) (lf 122604674154504) (lf 1663051) (lf 1663051)) (node (lf 7047258149) (lf 6936741460621285212172) (lf 7047258149) (lf 7047258149))) (node (node (lf 1695887) (lf 3408225) (lf 1098986069003403332) (lf 1695887)) (node (lf 3020234769) (lf 9150566931048665137180) (lf 3020234769) (lf 3020234769)) (node (lf 53331750412305) (lf 1004413779524010034) (lf 53331750412305) (lf 53331750412305)) (node (lf 138554573168874) (lf 7453250299084138692628) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 14429642887) (lf 107212853051420) (lf 14429642887) (lf 14429642887)) (node (lf 35737953558569) (lf 1135012667535654956) (lf 35737953558569) (lf 35737953558569)) (node (lf 117112149942421) (lf 7231754255613330292744) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549861) (lf 7674647265562168016932) (lf 16980549861) (lf 16980549861))) (node (node (lf 8117414157133615890572) (lf 1080971125838446656) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 532543) (lf 963883575726948428) (lf 532543) (lf 532543)) (node (lf 68725987057741) (lf 7305757404690416893960) (lf 68725987057741) (lf 68725987057741)) (node (lf 139104664395965) (lf 1062940778773151782) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 155655) (lf 8658067553) (lf 891806191687614506) (lf 155655)) (node (lf 6509830173) (lf 1135020368882270286) (lf 6509830173) (lf 6509830173)) (node (lf 1613893) (lf 1135026961187029068) (lf 1613893) (lf 1613893)) (node (lf 1135030266232520860) (lf 8707754990291166740488) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 2885787659) (lf 3522871) (lf 1098979471933636664) (lf 2885787659)) (node (lf 828755251310133384) (lf 7896134284241535614992) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 42336231399437) (lf 1004396185324437524) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781959) (lf 7674692288364302270476) (lf 16577781959) (lf 16577781959))) (node (node (lf 1204243) (lf 3457393) (lf 1098989367538286666) (lf 1204243)) (node (lf 8929061901273685835922) (lf 8855274917277769089064) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131956429430928) (lf 1099000917242314812) (lf 131956429430928) (lf 131956429430928)) (node (lf 7584161873) (lf 8117450179329202356244) (lf 7584161873) (lf 7584161873))) (node (node (lf 6107389979) (lf 107213658619944) (lf 6107389979) (lf 6107389979)) (node (lf 12953526441) (lf 1080981565829988396) (lf 12953526441) (lf 12953526441)) (node (lf 999917328870719638) (lf 9002677715489687502856) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121131113) (lf 882795693897973796) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 1089541) (lf 3211529) (lf 7674728338052042227762) (lf 1089541)) (node (lf 352291) (lf 1117012567442522202) (lf 352291) (lf 352291)) (node (lf 47834057990151) (lf 9150548947436481200212) (lf 47834057990151) (lf 47834057990151)) (node (lf 1013431976714698912) (lf 6051198665889813790732) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 42333143965709) (lf 3260741) (lf 936852083566051388) (lf 42333143965709)) (node (lf 3020251149) (lf 864776894657429532) (lf 3020251149) (lf 3020251149)) (node (lf 100344827939109294114947084) (lf 1004410480049553444) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742763) (lf 891789699013197836) (lf 7315742763) (lf 7315742763))) (node (node (lf 1220629) (lf 3539325) (lf 1220629) (lf 1220629)) (node (lf 16443187349) (lf 9150539916047970631720) (lf 16443187349) (lf 16443187349)) (node (lf 8929188018558074372242) (lf 1062972120894373958) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 990873288862040084) (lf 16443662547) (lf 16443662547))) (node (node (lf 51129237020685) (lf 123156241842220) (lf 51129237020685) (lf 51129237020685)) (node (lf 1126003273486450842) (lf 9150566945342316298294) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 67626206978123) (lf 8117315064743311228936) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599027) (lf 9003074047650059616292) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13221601413) (lf 3473693) (lf 8117504239017405317170) (lf 13221601413)) (node (lf 1368103) (lf 8264898028930557345808) (lf 1368103) (lf 1368103)) (node (lf 581641) (lf 9298276037806919712880) (lf 581641) (lf 581641)) (node (lf 1892515) (lf 7231862344203410636812) (lf 1892515) (lf 1892515))) (node (node (lf 1140973575) (lf 3277139) (lf 8117477227315245695044) (lf 1140973575)) (node (lf 59927477723149) (lf 981870486714155036) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781650092566125297806) (lf 1004423674323501094) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68726792233005) (lf 1062926485121990668) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1745045) (lf 107212048007184) (lf 1745045) (lf 1745045)) (node (lf 93696104730989123407757334) (lf 954865381221548076) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241820693) (lf 122610311299164) (lf 6241820693) (lf 6241820693)) (node (lf 139104933028083) (lf 6567806592340562624548) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 103914654638221) (lf 1008913531397734458) (lf 103914654638221) (lf 103914654638221)) (node (lf 11658900736126696652828) (lf 8855365002464456196160) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 53332555817037) (lf 7748434226463977652232) (lf 53332555817037) (lf 53332555817037)) (node (lf 68726792364093) (lf 882796793409601574) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13355835527) (lf 3227943) (lf 8117450199120411656248) (lf 13355835527)) (node (lf 2751782921) (lf 7084369458605781860368) (lf 2751782921) (lf 2751782921)) (node (lf 50032947060747) (lf 1004393985764278284) (lf 50032947060747) (lf 50032947060747)) (node (lf 7852564549) (lf 8707628891700623392780) (lf 7852564549) (lf 7852564549))) (node (node (lf 44531361882121) (lf 3514795) (lf 9002920943954426413126) (lf 44531361882121)) (node (lf 7583670289) (lf 819747494782402600) (lf 7583670289) (lf 7583670289)) (node (lf 5436448785) (lf 1004406083345154104) (lf 5436448785) (lf 5436448785)) (node (lf 7584211023) (lf 7305712375291212873748) (lf 7584211023) (lf 7584211023))) (node (node (lf 12416376969) (lf 927848736091652124) (lf 12416376969) (lf 12416376969)) (node (lf 1405189058732695592) (lf 119852807847980) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 134705007206549) (lf 8117197971152999383048) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121147479) (lf 6936804524210208047140) (lf 8121147479) (lf 8121147479))) (node (node (lf 221199) (lf 116553870311459) (lf 221199) (lf 221199)) (node (lf 4362575929) (lf 1117005965339246668) (lf 4362575929) (lf 4362575929)) (node (lf 51132995575837) (lf 8117414143935113560072) (lf 51132995575837) (lf 51132995575837)) (node (lf 1139548161054572732) (lf 6936804527508742930474) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1138821) (lf 8657969249) (lf 936842187961401386) (lf 1138821)) (node (lf 1319069) (lf 1080980471888609364) (lf 1319069) (lf 1319069)) (node (lf 125358554259650) (lf 1117024657037197388) (lf 125358554259650) (lf 125358554259650)) (node (lf 794719) (lf 936823496263729160) (lf 794719) (lf 794719))) (node (node (lf 10403029131) (lf 3178813) (lf 7674728343549600366652) (lf 10403029131)) (node (lf 101166412513416) (lf 8855391997673941401616) (lf 101166412513416) (lf 101166412513416)) (node (lf 51132727140421) (lf 1004410478975811604) (lf 51132727140421) (lf 51132727140421)) (node (lf 66528037642343) (lf 9002857861673805905932) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5570207763) (lf 3228021) (lf 1098992666073170000) (lf 5570207763)) (node (lf 16443187379) (lf 7896071247040891846696) (lf 16443187379) (lf 16443187379)) (node (lf 63228026216531) (lf 1004418178778546244) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175186156) (lf 891794097059708948) (lf 16175186156) (lf 16175186156))) (node (node (lf 14698127515) (lf 1008898686447255592) (lf 14698127515) (lf 14698127515)) (node (lf 1531963) (lf 1117012562409111596) (lf 1531963) (lf 1531963)) (node (lf 6510272597) (lf 6789140484234552836104) (lf 6510272597) (lf 6510272597)) (node (lf 136905775554745) (lf 891802893152731172) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1409392645) (lf 3293453) (lf 9002893911361545863218) (lf 1409392645)) (node (lf 1400995) (lf 1135030264486920288) (lf 1400995) (lf 1400995)) (node (lf 963883583311200390) (lf 9150593983432754987092) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 942181) (lf 6936642381429482881036) (lf 942181) (lf 942181))) (node (node (lf 81000834017446539126980612) (lf 3260747) (lf 990895279094595644) (lf 81000834017446539126980612)) (node (lf 59926403964965) (lf 1008892084880769052) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028197556295) (lf 1004423674189283364) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726091) (lf 8117477196528920117260) (lf 15906726091) (lf 15906726091))) (node (node (lf 1243039678052057092) (lf 3473791) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16443023509) (lf 8855419032465845207080) (lf 16443023509) (lf 16443023509)) (node (lf 6241820755) (lf 1004423676739420234) (lf 6241820755) (lf 6241820755)) (node (lf 16846315731) (lf 1098959680724336660) (lf 16846315731) (lf 16846315731))) (node (node (lf 85837127663781805736280084) (lf 131948912074796) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738222026797) (lf 1008908577555447866) (lf 35738222026797) (lf 35738222026797)) (node (lf 104576584825608357357895706) (lf 6567806576947399835656) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 6936804525309719674918) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 7231862348606289805445) (lf 3408159) (lf 9002956961756329164850) (lf 7231862348606289805445)) (node (lf 11342766215) (lf 819734300642869264) (lf 11342766215) (lf 11342766215)) (node (lf 5436383241) (lf 1004384089891045384) (lf 5436383241) (lf 5436383241)) (node (lf 1990851) (lf 738667311682322444) (lf 1990851) (lf 1990851))) (node (node (lf 9731956875) (lf 3539287) (lf 8707800059272789360708) (lf 9731956875)) (node (lf 16040419471) (lf 1134992876326453276) (lf 16040419471) (lf 16040419471)) (node (lf 5436465229) (lf 1004410480452206634) (lf 5436465229) (lf 5436465229)) (node (lf 110016824881924623630434348) (lf 738671709728833556) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 5838921751) (lf 963877532305375248) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669479) (lf 105558217064492) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327672045637) (lf 129749620686943) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980549875) (lf 7305676355290286866468) (lf 16980549875) (lf 16980549875))) (node (node (lf 121506572181645) (lf 107215269232704) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685107357) (lf 8855401031261475225664) (lf 12685107357) (lf 12685107357)) (node (lf 68725718605909) (lf 9002812823478508863496) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852565098911132447113276) (lf 891803992664358950) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1122313) (lf 3260715) (lf 7674737348549831868472) (lf 1122313)) (node (lf 3825541157) (lf 7896071233846752313360) (lf 3825541157) (lf 3825541157)) (node (lf 99740291233317385788735498) (lf 1004410478438940684) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676933) (lf 6936804511016068513804) (lf 15906676933) (lf 15906676933))) (node (node (lf 79724190736521) (lf 3228003) (lf 990900776652734534) (lf 79724190736521)) (node (lf 7583834129) (lf 927833887449907240) (lf 7583834129) (lf 7583834129)) (node (lf 7584096337) (lf 1004418177973239864) (lf 7584096337) (lf 7584096337)) (node (lf 1974511) (lf 801722104512135188) (lf 1974511) (lf 1974511))) (node (node (lf 12416458889) (lf 1008913529384468508) (lf 12416458889) (lf 12416458889)) (node (lf 16711622839) (lf 138546787221548) (lf 16711622839) (lf 16711622839)) (node (lf 1098999269653364884) (lf 6051198663690790535176) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130791) (lf 8707691955289546227748) (lf 16712130791) (lf 16712130791))) (node (node (lf 1319055) (lf 119859854393420) (lf 1319055) (lf 1319055)) (node (lf 12953551032) (lf 1008922871206674508) (lf 12953551032) (lf 12953551032)) (node (lf 139103322218715) (lf 7305793433487435923464) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056879) (lf 8707691958588081111082) (lf 1056879) (lf 1056879))))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 9003074050948594499626) (lf 1138823)) (node (lf 1319057) (lf 1008923977362178134) (lf 1319057) (lf 1319057)) (node (lf 1026937276495052932) (lf 8265105228598277226574) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1843423) (lf 8707809033486695284744) (lf 1843423) (lf 1843423))) (node (node (lf 13624270987) (lf 3408193) (lf 9002893916859104002108) (lf 13624270987)) (node (lf 10994736873683535806474) (lf 9150593946049359642640) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 51132727140365) (lf 1004418175557320724) (lf 51132727140365) (lf 51132727140365)) (node (lf 8121098345) (lf 7748515293456293724172) (lf 8121098345) (lf 8121098345))) (node (node (lf 12013707411) (lf 3252619) (lf 1099008059235991656) (lf 12013707411)) (node (lf 12013838485) (lf 9150449844055423057960) (lf 12013838485) (lf 12013838485)) (node (lf 120410953392339) (lf 122608700686404) (lf 120410953392339) (lf 120410953392339)) (node (lf 1990771) (lf 8707773011286746021908) (lf 1990771) (lf 1990771))) (node (node (lf 14698111115) (lf 1080971124227833896) (lf 14698111115) (lf 14698111115)) (node (lf 103916399648939) (lf 1117024657037197356) (lf 103916399648939) (lf 103916399648939)) (node (lf 8120967255) (lf 7453223270889304653832) (lf 8120967255) (lf 8120967255)) (node (lf 16712122552) (lf 8707773020082839044132) (lf 16712122552) (lf 16712122552)))) (node (node (node (lf 4630683653) (lf 3490065) (lf 891810589734125618) (lf 4630683653)) (node (lf 10773348923201055662114) (lf 702640709660016656) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 5436399685) (lf 9150593984532266614870) (lf 5436399685) (lf 5436399685)) (node (lf 1892581) (lf 8117234002149041668108) (lf 1892581) (lf 1892581))) (node (node (lf 86321394720907) (lf 3457357) (lf 9003074060844199149628) (lf 86321394720907)) (node (lf 3020201997) (lf 9150422815860589019164) (lf 3020201997) (lf 3020201997)) (node (lf 100949364644900102929432590) (lf 1062972118612672548) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15772246187) (lf 936825695286984716) (lf 15772246187) (lf 15772246187))) (node (node (lf 1220755) (lf 756694357259911184) (lf 1220755) (lf 1220755)) (node (lf 1098979476094877844) (lf 9298239969427482083368) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 51132995625029) (lf 1004418179583852624) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007157) (lf 7231871364596804927524) (lf 2007157) (lf 2007157))) (node (node (lf 86322065875085) (lf 138551552344108) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860077) (lf 9298276008120105762874) (lf 68723570860077) (lf 68723570860077)) (node (lf 120410684874907) (lf 7305676339897124077576) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846119099) (lf 828753597881057318) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 4764852231) (lf 3178789) (lf 1098976173398753330) (lf 4764852231)) (node (lf 15503646887) (lf 927820693310373904) (lf 15503646887) (lf 15503646887)) (node (lf 860241) (lf 1004411577682149384) (lf 860241) (lf 860241)) (node (lf 1876069) (lf 6936723446222775697420) (lf 1876069) (lf 1876069))) (node (node (lf 1171595) (lf 3490139) (lf 990899677141106756) (lf 1171595)) (node (lf 15973302414) (lf 9298113862040845713436) (lf 15973302414) (lf 15973302414)) (node (lf 6510223439) (lf 1004423674591936554) (lf 6510223439) (lf 6510223439)) (node (lf 139104396091621) (lf 747678908983590932) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1761431) (lf 1080953530431176720) (lf 1761431) (lf 1761431)) (node (lf 1107986675685277846) (lf 981890277923356716) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 121510330785989) (lf 5460866824533992112136) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641205973) (lf 9002776810074652622884) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 8117288054694580748428) (lf 981891934036115520) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16980123837) (lf 9150666030031676768320) (lf 16980123837) (lf 16980123837)) (node (lf 68725718605853) (lf 828737105206640648) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180253) (lf 8707800042780114944038) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 92918464454791) (lf 3211569) (lf 909828286778523704) (lf 92918464454791)) (node (lf 57727112224777) (lf 9298023783451228373008) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053962173196812426) (lf 1004417075508805644) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15369543845) (lf 7674674273965792755724) (lf 15369543845) (lf 15369543845))) (node (node (lf 114908697043081) (lf 3211625) (lf 936859780147445834) (lf 114908697043081)) (node (lf 11289920815357025861650) (lf 1008898681950535720) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 132506252353743) (lf 1099000916973879352) (lf 132506252353743) (lf 132506252353743)) (node (lf 1958119) (lf 9002839851673342902292) (lf 1958119) (lf 1958119))) (node (node (lf 101165137297544) (lf 92361929850915) (lf 101165137297544) (lf 101165137297544)) (node (lf 12416639145) (lf 1117005965339246636) (lf 12416639145) (lf 12416639145)) (node (lf 1761367) (lf 6936642379230459625480) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 7453331372673524531236) (lf 16577880247) (lf 16577880247))) (node (node (lf 1826971) (lf 138546787221539) (lf 1826971) (lf 1826971)) (node (lf 565315) (lf 981902372551442508) (lf 565315) (lf 565315)) (node (lf 139103053766813) (lf 8117450172732132589576) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056431) (lf 846770195413827626) (lf 2056431) (lf 2056431)))))) (node (node (node (node (node (lf 155653) (lf 137455464202462) (lf 882798992432857130) (lf 155653)) (node (lf 1318945) (lf 1008919579315667022) (lf 1318945) (lf 1318945)) (node (lf 1630403) (lf 1008926169741606988) (lf 1630403) (lf 1630403)) (node (lf 1135030266232520916) (lf 7674737322161552801800) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 11342585993) (lf 3309875) (lf 990893080071340088) (lf 11342585993)) (node (lf 92919941079177) (lf 1080943082922934288) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388921869) (lf 1099000914021089292) (lf 44535388921869) (lf 44535388921869)) (node (lf 6912794663) (lf 7231970430594467725324) (lf 6912794663) (lf 6912794663))) (node (node (lf 936836693155233932) (lf 3342701) (lf 990902975675990090) (lf 936836693155233932)) (node (lf 16308986035) (lf 7822239234749645635624) (lf 16308986035) (lf 16308986035)) (node (lf 123159329751184) (lf 1004423675799896124) (lf 123159329751184) (lf 123159329751184)) (node (lf 7584194665) (lf 7305793440084505690132) (lf 7584194665) (lf 7584194665))) (node (node (lf 1946378251) (lf 878304193193394216) (lf 1946378251) (lf 1946378251)) (node (lf 1515689) (lf 1117009263874179116) (lf 1515689) (lf 1515689)) (node (lf 118211661586583) (lf 8117233999950018412552) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 7305793448880598712356) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597579) (lf 3326211) (lf 846774593460338738) (lf 1597579)) (node (lf 15101075617) (lf 1008926176385433690) (lf 15101075617) (lf 15101075617)) (node (lf 6912925767) (lf 8043744303011894837332) (lf 6912925767) (lf 6912925767)) (node (lf 106390194929471084095471648) (lf 1062924286098735112) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 1155085) (lf 3547567) (lf 7748542341442337062972) (lf 1155085)) (node (lf 1053944578863022218) (lf 8855193845887406506012) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59929625468941) (lf 1004393987374891044) (lf 59929625468941) (lf 59929625468941)) (node (lf 1925227) (lf 7453376395475658784780) (lf 1925227) (lf 1925227))) (node (node (lf 14161240211) (lf 3391869) (lf 14161240211) (lf 14161240211)) (node (lf 16443220153) (lf 8855364989270316662824) (lf 16443220153) (lf 16443220153)) (node (lf 133605361377491) (lf 1004418178912763974) (lf 133605361377491) (lf 133605361377491)) (node (lf 7718199347) (lf 945837292588253204) (lf 7718199347) (lf 7718199347))) (node (node (lf 18143888187405) (lf 113262784528428) (lf 18143888187405) (lf 18143888187405)) (node (lf 138001260109995) (lf 1008906378532192310) (lf 138001260109995) (lf 138001260109995)) (node (lf 991329) (lf 9002749773083725561864) (lf 991329) (lf 991329)) (node (lf 8389615675) (lf 8707854084876131860516) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13221568645) (lf 3326229) (lf 909824988243640370) (lf 13221568645)) (node (lf 15369314469) (lf 6862945479326081286160) (lf 15369314469) (lf 15369314469)) (node (lf 7047094343) (lf 9150666047623862812768) (lf 7047094343) (lf 7047094343)) (node (lf 1925351) (lf 6272631652368769122316) (lf 1925351) (lf 1925351))) (node (node (lf 85771571798154) (lf 3490127) (lf 9002902928456405270596) (lf 85771571798154)) (node (lf 33538124849165) (lf 9150449837458353291292) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912858267791) (lf 1004411579695415334) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727060930637) (lf 9002956940865608237068) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14295474325) (lf 878304191582781456) (lf 14295474325) (lf 14295474325)) (node (lf 31339772796951) (lf 1116992771199516716) (lf 31339772796951) (lf 31339772796951)) (node (lf 64327135158293) (lf 122609640210514) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724918087124272316500) (lf 747687705076613156) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 121508719730843) (lf 107214866579514) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570745373) (lf 1080969471202000960) (lf 68723570745373) (lf 68723570745373)) (node (lf 9224371956382669815962) (lf 6936777487219280986120) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366109) (lf 7674692302657953431590) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 11208302727) (lf 3326245) (lf 7453367412465659838520) (lf 11208302727)) (node (lf 22542605918217) (lf 1080943082922672144) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033081294923) (lf 1062972116733624328) (lf 50033081294923) (lf 50033081294923)) (node (lf 7852630117) (lf 7305676342096147333132) (lf 7852630117) (lf 7852630117))) (node (node (lf 1187857) (lf 3440993) (lf 9003074065242245660740) (lf 1187857)) (node (lf 7583670313) (lf 9298140883638609985564) (lf 7583670313) (lf 7583670313)) (node (lf 62127843434513) (lf 1004423675128807474) (lf 62127843434513) (lf 62127843434513)) (node (lf 138554371817700) (lf 765693307493105684) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 14429905047) (lf 878301993364799516) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023607) (lf 113254932774956) (lf 66524816023607) (lf 66524816023607)) (node (lf 134704470319253) (lf 7305541231908302716936) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980549845) (lf 7748434241857140441124) (lf 16980549845) (lf 16980549845))) (node (node (lf 270363) (lf 1116999922857476160) (lf 270363) (lf 270363)) (node (lf 516155) (lf 981897974504865868) (lf 516155) (lf 516155)) (node (lf 53332555702301) (lf 7453331357280361742344) (lf 53332555702301) (lf 53332555702301)) (node (lf 139104127525053) (lf 1098969576328986662) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 155659) (lf 8658067521) (lf 8707755008982864412714) (lf 155659)) (node (lf 4362346513) (lf 963886881576763476) (lf 4362346513) (lf 4362346513)) (node (lf 5704884293) (lf 1080987063388209228) (lf 5704884293) (lf 5704884293)) (node (lf 1135028616763703452) (lf 909801898499457032) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 5033271307) (lf 3211577) (lf 9003074058645175894072) (lf 5033271307)) (node (lf 101166412513444) (lf 8265069165716397735952) (lf 101166412513444) (lf 101166412513444)) (node (lf 59929625469003) (lf 1004400583371014164) (lf 59929625469003) (lf 59929625469003)) (node (lf 16577781927) (lf 7748479264659274694668) (lf 16577781927) (lf 16577781927))) (node (node (lf 1543675923) (lf 3482023) (lf 945870277937086544) (lf 1543675923)) (node (lf 12685090995) (lf 864783492532666408) (lf 12685090995) (lf 12685090995)) (node (lf 1728595) (lf 1004411581708681284) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991999184976) (lf 882786897804951572) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10537361555) (lf 927848736896958504) (lf 10537361555) (lf 10537361555)) (node (lf 136902151184553) (lf 1117010363385823276) (lf 136902151184553) (lf 136902151184553)) (node (lf 1108007568553951382) (lf 6125057697579801018376) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528306077753) (lf 8707745998485074772004) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 872488965) (lf 3178765) (lf 7748515314347014651954) (lf 872488965)) (node (lf 417827) (lf 1135026965952036954) (lf 417827) (lf 417827)) (node (lf 56630687883271) (lf 8265123246295321624660) (lf 56630687883271) (lf 56630687883271)) (node (lf 123709957996704) (lf 6272559594774731063308) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 42334217707533) (lf 3293509) (lf 8707800054874742849596) (lf 42334217707533)) (node (lf 7315234859) (lf 85767007600668) (lf 7315234859) (lf 7315234859)) (node (lf 100344827939109294114897932) (lf 1004411579561197604) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7181262891) (lf 8707754992490189996044) (lf 7181262891) (lf 7181262891))) (node (node (lf 1243008891726479364) (lf 3359103) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12684927125) (lf 8265105207707556298792) (lf 12684927125) (lf 12684927125)) (node (lf 8929206032956583854226) (lf 1099000917913403462) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16443662515) (lf 8707854076080038838292) (lf 16443662515) (lf 16443662515))) (node (node (lf 51131384569877) (lf 123158389325868) (lf 51131384569877) (lf 51131384569877)) (node (lf 1126003273486385306) (lf 8265006138411358617658) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 51133398212635) (lf 747672311913824264) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599019) (lf 6936741474914936373286) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11074183301) (lf 3490077) (lf 936846586007912498) (lf 11074183301)) (node (lf 10847144912192706764834) (lf 8855193839290336739344) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 7047012361) (lf 122606687084582) (lf 7047012361) (lf 7047012361)) (node (lf 1990891) (lf 7305649320498383061004) (lf 1990891) (lf 1990891))) (node (node (lf 5301739535) (lf 3293523) (lf 909834883848290372) (lf 5301739535)) (node (lf 90673421238057828838834188) (lf 1008892084881031196) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8781650092566125265038) (lf 1099000915765919782) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110016824881924623630630988) (lf 1098955282677825548) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10537312389) (lf 927831143100301328) (lf 10537312389) (lf 10537312389)) (node (lf 101717107957927) (lf 981886979388424236) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852433477) (lf 1062972122370768988) (lf 7852433477) (lf 7852433477)) (node (lf 136905641320661) (lf 6789167521225479897124) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 121506840682637) (lf 1080966176089964602) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953559227) (lf 7896161332227578953792) (lf 12953559227) (lf 12953559227)) (node (lf 68725987057755) (lf 8117369107938839773192) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419804) (lf 8707745999584586399782) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11208417415) (lf 3162411) (lf 882806689014251576) (lf 11208417415)) (node (lf 7046766631) (lf 864770298393133072) (lf 7046766631) (lf 7046766631)) (node (lf 58829979639883) (lf 1004396184787566604) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852564517) (lf 7231925394598193938444) (lf 7852564517) (lf 7852564517))) (node (node (lf 5435957261) (lf 3539297) (lf 936857581124190278) (lf 5435957261)) (node (lf 4362412049) (lf 837761893560320040) (lf 4362412049) (lf 4362412049)) (node (lf 62128917192781) (lf 1004410481391730744) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194347) (lf 7453286327881157722132) (lf 16175194347) (lf 16175194347))) (node (node (lf 10805747849) (lf 954870333855924252) (lf 10805747849) (lf 10805747849)) (node (lf 12953526455) (lf 123151745384492) (lf 12953526455) (lf 12953526455)) (node (lf 134704470204565) (lf 630578721601978376) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147447) (lf 7231952429390097743908) (lf 8121147447) (lf 8121147447))) (node (node (lf 86441664369572614215221262) (lf 116561319460940) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 96718788228421268288241696) (lf 1135020364117164108) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68725718556701) (lf 846751503716155400) (lf 68725718556701) (lf 68725718556701)) (node (lf 1139548160517701820) (lf 7231952432688632627242) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1204357) (lf 8657969217) (lf 8707800044979138199594) (lf 1204357)) (node (lf 10805813393) (lf 1117009268907638868) (lf 10805813393) (lf 10805813393)) (node (lf 116561454579844) (lf 1135039055815114828) (lf 116561454579844) (lf 116561454579844)) (node (lf 778331) (lf 8707800026287440527368) (lf 778331) (lf 778331))) (node (node (lf 11476770955) (lf 3277117) (lf 7748515319844572790844) (lf 11476770955)) (node (lf 101166412497032) (lf 8265105194513416765456) (lf 101166412497032) (lf 101166412497032)) (node (lf 59928820162629) (lf 1004411578487455764) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584161895) (lf 7305793435686459179020) (lf 7584161895) (lf 7584161895))) (node (node (lf 5570453523) (lf 3277173) (lf 990907373722501202) (lf 5570453523)) (node (lf 12685041829) (lf 8043645199630836695080) (lf 12685041829) (lf 12685041829)) (node (lf 50033618214931) (lf 1004423676336767044) (lf 50033618214931) (lf 50033618214931)) (node (lf 132507124990160) (lf 9002902902068126203924) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 12550627475) (lf 1008913530189774888) (lf 12550627475) (lf 12550627475)) (node (lf 33539064487979) (lf 1080987063388209196) (lf 33539064487979) (lf 33539064487979)) (node (lf 712789) (lf 6936714436824497684488) (lf 712789) (lf 712789)) (node (lf 16712122612) (lf 8707755005684329529380) (lf 16712122612) (lf 16712122612)))) (node (node (node (lf 2483134469) (lf 3326221) (lf 7453376416366379712562) (lf 2483134469)) (node (lf 1466531) (lf 1117024657037197347) (lf 1466531) (lf 1466531)) (node (lf 1035941177349128326) (lf 9150666041026793046100) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 942183) (lf 7231790286609372577804) (lf 942183) (lf 942183))) (node (node (lf 81000834017453136398098442) (lf 3293515) (lf 8707854098070271393852) (lf 81000834017453136398098442)) (node (lf 59927477723179) (lf 1080949679992438812) (lf 59927477723179) (lf 59927477723179)) (node (lf 100949364644900102929465414) (lf 122606553202724) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726059) (lf 909804097522712588) (lf 15906726059) (lf 15906726059))) (node (node (lf 10182981046450943836164) (lf 3506559) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 846777896962130068) (lf 8855446054063609479208) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 5704933445) (lf 122609103339594) (lf 5704933445) (lf 5704933445)) (node (lf 16846315699) (lf 9003074038853966594068) (lf 16846315699) (lf 16846315699))) (node (node (lf 85837127663781805736280076) (lf 131954482479148) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738222026781) (lf 1116994970222952506) (lf 35738222026781) (lf 35738222026781)) (node (lf 121510733439179) (lf 6789167505832317108232) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 7231952430489609371686) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1105927) (lf 3473695) (lf 990889781536456754) (lf 1105927)) (node (lf 15503532199) (lf 837748699420786704) (lf 15503532199) (lf 15503532199)) (node (lf 860229) (lf 1004392885984198664) (lf 860229) (lf 860229)) (node (lf 1990819) (lf 8707601870102859120652) (lf 1990819) (lf 1990819))) (node (node (lf 9731956871) (lf 3359067) (lf 945863680867319876) (lf 9731956871)) (node (lf 16040386703) (lf 9150512887853136592924) (lf 16040386703) (lf 16040386703)) (node (lf 53331750412365) (lf 1004411579963850794) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016824868412175078228012) (lf 8707601874500905631764) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1237139) (lf 981891930814890000) (lf 1237139) (lf 1237139)) (node (lf 100617327796375) (lf 927847081589604396) (lf 100617327796375) (lf 100617327796375)) (node (lf 51132995510293) (lf 129757338239080) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104933028069) (lf 7674611236765148987428) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 121508719730837) (lf 927848738507571264) (lf 121508719730837) (lf 121508719730837)) (node (lf 16980091067) (lf 9150548936441364922432) (lf 16980091067) (lf 16980091067)) (node (lf 51133398294557) (lf 7231952413996934955016) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792886373586534460) (lf 909818391173873702) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2751602697) (lf 3309867) (lf 891813888269008952) (lf 2751602697)) (node (lf 2751766537) (lf 8265006115321614434320) (lf 2751766537) (lf 2751766537)) (node (lf 1053962173398212802) (lf 891789696731439116) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15906676901) (lf 7231952416195958210572) (lf 15906676901) (lf 15906676901))) (node (node (lf 114908697059469) (lf 3260771) (lf 1062958370959196230) (lf 114908697059469)) (node (lf 1369155863667114024) (lf 954855485616783400) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 6510223377) (lf 1004423675531460664) (lf 6510223377) (lf 6510223377)) (node (lf 16040943823) (lf 6936804515414115024916) (lf 16040943823) (lf 16040943823))) (node (node (lf 828750302433935496) (lf 1080971123422527516) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115288719529) (lf 954876376337989676) (lf 106115288719529) (lf 106115288719529)) (node (lf 1098995421161226388) (lf 6272559592575707807752) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130775) (lf 9002839860469435924516) (lf 16712130775) (lf 16712130775))) (node (node (lf 1826977) (lf 123158389325900) (lf 1826977) (lf 1826977)) (node (lf 106115490054304) (lf 1080980466318344268) (lf 106115490054304) (lf 106115490054304)) (node (lf 123709890977949) (lf 7453367386077380771848) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007727) (lf 7231970447087142141994) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 1204359) (lf 3260675) (lf 7231952437086679138354) (lf 1204359)) (node (lf 1581217) (lf 1080981569252753494) (lf 1581217) (lf 1581217)) (node (lf 1630279) (lf 8855401038958056620110) (lf 1630279) (lf 1630279)) (node (lf 1827035) (lf 9002956938666584981512) (lf 1827035) (lf 1827035))) (node (node (lf 11476885643) (lf 3440961) (lf 7453376421863937851452) (lf 11476885643)) (node (lf 90068884532266470469812234) (lf 9150666003643397701648) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59928820162573) (lf 1004423673115541524) (lf 59928820162573) (lf 59928820162573)) (node (lf 66528037642281) (lf 8117450174931155845132) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14161191059) (lf 3449251) (lf 14161191059) (lf 14161191059)) (node (lf 16443138213) (lf 9298023796645367906344) (lf 16443138213) (lf 16443138213)) (node (lf 133605092925651) (lf 1062972120760156228) (lf 133605092925651) (lf 133605092925651)) (node (lf 7986913395) (lf 9002920916466635718676) (lf 7986913395) (lf 7986913395))) (node (node (lf 14698373275) (lf 1135014319756378152) (lf 14698373275) (lf 14698373275)) (node (lf 138001394393267) (lf 1135039055815114796) (lf 138001394393267) (lf 138001394393267)) (node (lf 991319) (lf 7674584199774221926408) (lf 991319) (lf 991319)) (node (lf 16712106168) (lf 936838889426518052) (lf 16712106168) (lf 16712106168)))) (node (node (node (lf 4630814725) (lf 3522833) (lf 9002902918560800620594) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 7084252365015470014480) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581701) (lf 9150666042126304673878) (lf 581701) (lf 581701)) (node (lf 1925349) (lf 666609717644263436) (lf 1925349) (lf 1925349))) (node (node (lf 86321394720901) (lf 3490125) (lf 7453376426261984362564) (lf 86321394720901)) (node (lf 7315234853) (lf 9297996768450533867548) (lf 7315234853) (lf 7315234853)) (node (lf 114912858300615) (lf 1099000915631702052) (lf 114912858300615) (lf 114912858300615)) (node (lf 9224444023324234301610) (lf 8707800028486463782924) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14295408787) (lf 878294295977984016) (lf 14295408787) (lf 14295408787)) (node (lf 1098981675118133396) (lf 864791188308672556) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 64327672045651) (lf 1004423677142073424) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867093) (lf 7305658340891777351716) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 103914386186389) (lf 878307492667850806) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570860061) (lf 954868679756578880) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224371956933029675210) (lf 7453250292487068925960) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9298289549712696230074) (lf 8707691956389057855526) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 4765048839) (lf 3195173) (lf 8117414170323392626744) (lf 4765048839)) (node (lf 8486322021408760414342) (lf 954842291477250064) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 663561) (lf 1004413776705437704) (lf 663561) (lf 663561)) (node (lf 7315726437) (lf 747674510937079820) (lf 7315726437) (lf 7315726437))) (node (node (lf 13892706443) (lf 3539291) (lf 8707854102468317904964) (lf 13892706443)) (node (lf 15973269646) (lf 8043744272225569259548) (lf 15973269646) (lf 15973269646)) (node (lf 7583965263) (lf 1099000916034355242) (lf 7583965263) (lf 7583965263)) (node (lf 1135039063399416036) (lf 9002758786880050085908) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 12282159251) (lf 1080971122617221136) (lf 12282159251) (lf 12282159251)) (node (lf 1107986675685179542) (lf 1008911876090232876) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 134705007206611) (lf 6051162634893771505672) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712114405) (lf 7231925407792333471780) (lf 16712114405) (lf 16712114405))) (node (node (lf 8117414157133615939732) (lf 1008911880586788928) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139101174472861) (lf 9298239982621621616704) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332555767885) (lf 8707691939896383438856) (lf 53332555767885) (lf 53332555767885)) (node (lf 139105067180221) (lf 9002947947960004640806) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 11342520455) (lf 3244337) (lf 8707773031077955321912) (lf 11342520455)) (node (lf 3825541129) (lf 927820693310636048) (lf 3825541129) (lf 3825541129)) (node (lf 8634058124478159274122) (lf 1004418175020449804) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1099008066820014244) (lf 8117396131735627300876) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 114909770817677) (lf 3178861) (lf 8707800062571324244042) (lf 114909770817677)) (node (lf 12550856883) (lf 1080956277062205480) (lf 12550856883) (lf 12550856883)) (node (lf 123709085573265) (lf 1004410481660166204) (lf 123709085573265) (lf 123709085573265)) (node (lf 1958095) (lf 7231970434992514236436) (lf 1958095) (lf 1958095))) (node (node (lf 101165808402568) (lf 92369915838504) (lf 101165808402568) (lf 101165808402568)) (node (lf 16711622839) (lf 963886874261880876) (lf 16711622839) (lf 16711622839)) (node (lf 5839151175) (lf 7231790284410349322248) (lf 5839151175) (lf 5839151175)) (node (lf 16577781975) (lf 7674692301558441803812) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237135) (lf 138551552344140) (lf 1237135) (lf 1237135)) (node (lf 581699) (lf 1008923970718318668) (lf 581699) (lf 581699)) (node (lf 139103322218709) (lf 882780300735184904) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056415) (lf 8707709972986590625834) (lf 2056415) (lf 2056415)))))) (node (node (node (node (node (lf 286725) (lf 8658067577) (lf 8707746001783609655338) (lf 286725)) (node (lf 2214830097) (lf 1080977171206242382) (lf 2214830097) (lf 2214830097)) (node (lf 1663171) (lf 1080983764853276748) (lf 1663171) (lf 1663171)) (node (lf 1008927827197329564) (lf 7748524298456525225992) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 756683911430455428) (lf 3359031) (lf 9003002001051137835064) (lf 756683911430455428)) (node (lf 101716168335497) (lf 1116971880478769168) (lf 101716168335497) (lf 101716168335497)) (node (lf 51132458688581) (lf 1004392886789505044) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911047) (lf 7305757406889440149516) (lf 16040911047) (lf 16040911047))) (node (node (lf 936836693155233928) (lf 3285391) (lf 8707854105766852788298) (lf 936836693155233928)) (node (lf 16308920467) (lf 8855256902879259574312) (lf 16308920467) (lf 16308920467)) (node (lf 131955422773392) (lf 122608163815484) (lf 131955422773392) (lf 131955422773392)) (node (lf 7584194641) (lf 7453367392674450538516) (lf 7584194641) (lf 7584194641))) (node (node (lf 3959660571) (lf 864783498371137576) (lf 3959660571) (lf 3959660571)) (node (lf 16711622825) (lf 1135023662652096556) (lf 16711622825) (lf 16711622825)) (node (lf 135804116066455) (lf 666607518621007880) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440393785) (lf 7453367401470543560740) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 1597587) (lf 3358983) (lf 7305793456577180106802) (lf 1597587)) (node (lf 303139) (lf 1080983768276009050) (lf 303139) (lf 303139)) (node (lf 5839052807) (lf 8265105231896812109908) (lf 5839052807) (lf 5839052807)) (node (lf 123709890896033) (lf 1098953083654569992) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 42333143932939) (lf 3178821) (lf 909830485801779260) (lf 42333143932939)) (node (lf 3020251173) (lf 9297915703657241051164) (lf 3020251173) (lf 3020251173)) (node (lf 100344827939109294114947140) (lf 1004396186398179364) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8255283307) (lf 7674737324360576057356) (lf 8255283307) (lf 8255283307))) (node (node (lf 14161436819) (lf 3416479) (lf 14161436819) (lf 14161436819)) (node (lf 12416491669) (lf 8265096200508301541416) (lf 12416491669) (lf 12416491669)) (node (lf 8929206034056162730178) (lf 1004423676470984774) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577896691) (lf 8707809040083765051412) (lf 16577896691) (lf 16577896691))) (node (node (lf 33537319477269) (lf 116561319460908) (lf 33537319477269) (lf 33537319477269)) (node (lf 846779546229620890) (lf 9150539923744552026166) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1794139) (lf 6789149491433807593480) (lf 1794139) (lf 1794139)) (node (lf 8255332443) (lf 1062939679261524004) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 10000375941) (lf 3375389) (lf 9002920932959310135346) (lf 10000375941)) (node (lf 15369281669) (lf 7084306408210998558736) (lf 15369281669) (lf 15369281669)) (node (lf 5436399625) (lf 9298240000213807661152) (lf 5436399625) (lf 5436399625)) (node (lf 1990887) (lf 6789140486433576091660) (lf 1990887) (lf 1990887))) (node (node (lf 85771370446980) (lf 3539279) (lf 7674755369545411149892) (lf 85771370446980)) (node (lf 59927477723173) (lf 954848888547278876) (lf 59927477723173) (lf 59927477723173)) (node (lf 131405666967695) (lf 1004413778718703654) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727060930605) (lf 990868890815528972) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1220741) (lf 864780748316999696) (lf 1220741) (lf 1220741)) (node (lf 93694038668630720082395158) (lf 864793387331960876) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6241820741) (lf 1062972121699680338) (lf 6241820741) (lf 6241820741)) (node (lf 13724936101522781798484) (lf 8707610890496253411364) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 88521223348365) (lf 954870335869190202) (lf 88521223348365) (lf 88521223348365)) (node (lf 11658900736126696767532) (lf 1116998268757835840) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1810525) (lf 7231925392399170682888) (lf 1810525) (lf 1810525)) (node (lf 68727329366077) (lf 846767996390572070) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13355786375) (lf 3162407) (lf 7674728341350577111096) (lf 13355786375)) (node (lf 57727112241189) (lf 1116971880478507024) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829174317131) (lf 1099000913752653832) (lf 58829174317131) (lf 58829174317131)) (node (lf 7315693637) (lf 7674611223571009454092) (lf 7315693637) (lf 7315693637))) (node (node (lf 1140973577) (lf 3473761) (lf 909835983359918150) (lf 1140973577)) (node (lf 4362444817) (lf 9150593952646429409308) (lf 4362444817) (lf 4362444817)) (node (lf 6510223437) (lf 122607492726834) (lf 6510223437) (lf 6510223437)) (node (lf 138554573168868) (lf 8707628896098669903892) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 10134659209) (lf 878307490923020316) (lf 10134659209) (lf 10134659209)) (node (lf 66524279136297) (lf 116553870311468) (lf 66524279136297) (lf 66524279136297)) (node (lf 134705007206597) (lf 7453115184498247565320) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040563618513108) (lf 801730900605157412) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 270351) (lf 1135014321366990912) (lf 270351) (lf 270351)) (node (lf 516151) (lf 1008919572671742028) (lf 516151) (lf 516151)) (node (lf 68725987057693) (lf 7674692286165279014920) (lf 68725987057693) (lf 68725987057693)) (node (lf 1139548161054703836) (lf 7231925411090868355114) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658034785) (lf 909820590197129258) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 981901280086278228) (lf 6509830161) (lf 6509830161)) (node (lf 97926681115943859833552900) (lf 1117015860944044108) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1135030266232471708) (lf 8707773004689676255240) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 5033517067) (lf 3359035) (lf 7305793462074738245692) (lf 5033517067)) (node (lf 92919873962120) (lf 8855364976076177129488) (lf 92919873962120) (lf 92919873962120)) (node (lf 51132458688525) (lf 1004403881905946644) (lf 51132458688525) (lf 51132458688525)) (node (lf 15503777959) (lf 846753702739410956) (lf 15503777959) (lf 15503777959))) (node (node (lf 1812111379) (lf 3506545) (lf 990906274210873424) (lf 1812111379)) (node (lf 12416606373) (lf 7600923341861002149928) (lf 12416606373) (lf 12416606373)) (node (lf 50033618231379) (lf 1004413780731969604) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507192107217) (lf 8707745989688981749780) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10537361547) (lf 954870334661230632) (lf 10537361547) (lf 10537361547)) (node (lf 16711688377) (lf 1135024762163740716) (lf 16711688377) (lf 16711688377)) (node (lf 1108007568553853078) (lf 6272631650169745866760) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121131065) (lf 7453376408669798318116) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 1409359877) (lf 3244301) (lf 8117450195821876772914) (lf 1409359877)) (node (lf 1351843) (lf 1080987066810892384) (lf 1351843) (lf 1351843)) (node (lf 127008023109831) (lf 9150566961834990714964) (lf 127008023109831) (lf 127008023109831)) (node (lf 843877) (lf 6567707499954620760076) (lf 843877) (lf 843877))) (node (node (lf 42334217805837) (lf 3342661) (lf 945859282820808764) (lf 42334217805837)) (node (lf 33538124898341) (lf 954848888547016732) (lf 33538124898341) (lf 33538124898341)) (node (lf 1695823) (lf 1004413778584485924) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 7674755338759085572108) (lf 16040960235) (lf 16040960235))) (node (node (lf 10182981046450943836164) (lf 3383707) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16443220133) (lf 8855401018067335692328) (lf 16443220133) (lf 16443220133)) (node (lf 8929206034056095482002) (lf 1004417079669555274) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 9003001981259928535060) (lf 16577880275) (lf 16577880275))) (node (node (lf 51131384569869) (lf 131948911886371) (lf 51131384569869) (lf 51131384569869)) (node (lf 1126002723126591642) (lf 8855301948771138011194) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 104575551798932480008470554) (lf 8707610875103090622472) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599003) (lf 8707628905994274553894) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13221666949) (lf 3522845) (lf 9002947954557074407474) (lf 13221666949)) (node (lf 10847144904496058220550) (lf 9150341744470226436112) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 663621) (lf 122608834625599) (lf 663621) (lf 663621)) (node (lf 1925315) (lf 7453223273088327909388) (lf 1925315) (lf 1925315))) (node (node (lf 5301723147) (lf 3342675) (lf 8707773037675025088580) (lf 5301723147)) (node (lf 11476983951) (lf 1080949679992700956) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092016033906830) (lf 1004400584847409194) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016824881924623630630956) (lf 9003074034455920082956) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14295474325) (lf 927848735286345744) (lf 14295474325) (lf 14295474325)) (node (lf 101717107957911) (lf 1080966172666970156) (lf 101717107957911) (lf 101717107957911)) (node (lf 5704818709) (lf 1099000919389798492) (lf 5704818709) (lf 5704818709)) (node (lf 16712114419) (lf 6936741473815424745508) (lf 16712114419) (lf 16712114419))) (node (node (lf 121508719763613) (lf 1116999922454822970) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557187741) (lf 8855392024062220468288) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332555816989) (lf 801715507442368520) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658288700) (lf 9002893904764476096550) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13355901063) (lf 3195179) (lf 8707746009480191049784) (lf 13355901063)) (node (lf 57728185999399) (lf 7600923328666862616592) (lf 57728185999399) (lf 57728185999399)) (node (lf 99740291179273090748661770) (lf 1004403881369075724) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 6778560549) (lf 7305712370893166362636) (lf 6778560549) (lf 6778560549))) (node (node (lf 5435957257) (lf 3162467) (lf 8707800060372300988486) (lf 5435957257)) (node (lf 7583834153) (lf 864783491727196200) (lf 7583834153) (lf 7583834153)) (node (lf 53331750395921) (lf 1004411580903374904) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194343) (lf 7674647256766074994708) (lf 16175194343) (lf 16175194343))) (node (node (lf 12416458901) (lf 963877533110681628) (lf 12416458901) (lf 12416458901)) (node (lf 12416639145) (lf 131948912148524) (lf 12416639145) (lf 12416639145)) (node (lf 1098999269653364932) (lf 8707493781512778776584) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986667575) (lf 8117396144929766834212) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319067) (lf 117653516156963) (lf 1319067) (lf 1319067)) (node (lf 106115557171361) (lf 963886874261880908) (lf 106115557171361) (lf 106115557171361)) (node (lf 68725718491165) (lf 8707709954294892953608) (lf 68725718491165) (lf 68725718491165)) (node (lf 1139544861982818492) (lf 7674674290458467172394) (lf 1139544861982818492) (lf 1139544861982818492))))) (node (node (node (node (lf 1335429) (lf 8657838145) (lf 990885383489945642) (lf 1335429)) (node (lf 12953329821) (lf 1135023667417153620) (lf 12953329821) (lf 12953329821)) (node (lf 125357547602052) (lf 1135043453861691468) (lf 125357547602052) (lf 125357547602052)) (node (lf 778327) (lf 9002947931467330224136) (lf 778327) (lf 778327))) (node (node (lf 13624254603) (lf 3350935) (lf 882808888037507132) (lf 13624254603)) (node (lf 1400875) (lf 8855401004873196158992) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 1004413777510744084) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121032807) (lf 7453367388276404027404) (lf 8121032807) (lf 8121032807))) (node (node (lf 10134659219) (lf 3309941) (lf 1098993765584797778) (lf 10134659219)) (node (lf 12685041813) (lf 8265006128515753967656) (lf 12685041813) (lf 12685041813)) (node (lf 102158438002440724053245970) (lf 107759119401023) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175186128) (lf 8117477200926966628372) (lf 16175186128) (lf 16175186128))) (node (node (lf 14698111123) (lf 1080956280485314600) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550665754) (lf 1117015860944044076) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120885333) (lf 7231862342004387381256) (lf 8120885333) (lf 8120885333)) (node (lf 136905708437688) (lf 7748542328248197529636) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 4630618117) (lf 3375377) (lf 7748524321546269409330) (lf 4630618117)) (node (lf 1351717) (lf 1135043458626453624) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 8265123247394833252438) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 942187) (lf 7453151215494289850380) (lf 942187) (lf 942187))) (node (node (lf 81000834017453136196747268) (lf 3375437) (lf 1062952873401057340) (lf 81000834017453136196747268)) (node (lf 59926403964941) (lf 1116978477548273692) (lf 59926403964941) (lf 59926403964941)) (node (lf 100948774286038799349235726) (lf 1062939679261188132) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943819) (lf 8707773006888699510796) (lf 16040943819) (lf 16040943819))) (node (node (lf 1243039678521843716) (lf 3539327) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 1098981675520901284) (lf 9150593959243499175976) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 7852433491) (lf 1062972121162809418) (lf 7852433491) (lf 7852433491)) (node (lf 16309182643) (lf 6789149506826970382372) (lf 16309182643) (lf 16309182643))) (node (node (lf 85837127663780156267462668) (lf 136350381572140) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723839311931) (lf 9298140900131284402234) (lf 68723839311931) (lf 68723839311931)) (node (lf 138003542139091) (lf 6936741458422261956616) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250203) (lf 7305739406784581795878) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 2617319431) (lf 3490079) (lf 9003001997752602951730) (lf 2617319431)) (node (lf 127005875314855) (lf 864770297587662864) (lf 127005875314855) (lf 127005875314855)) (node (lf 565257) (lf 1004393985495842824) (lf 565257) (lf 565257)) (node (lf 1597603) (lf 9002749775282748817420) (lf 1597603) (lf 1597603))) (node (node (lf 1187983) (lf 3391835) (lf 8707809066472044118084) (lf 1187983)) (node (lf 11409866894) (lf 8043735265026314502172) (lf 11409866894) (lf 11409866894)) (node (lf 62127843434573) (lf 1004413778987139114) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016824881924623227781164) (lf 9002749779680795328532) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1237127) (lf 1008895936393117712) (lf 1237127) (lf 1237127)) (node (lf 828762948696850582) (lf 954868679756480556) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 64327672045589) (lf 134155384815720) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028053) (lf 765702103586127908) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 121508719730829) (lf 954870336271843392) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100906021021) (lf 8855446067257749012544) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725718605901) (lf 7305739390291907379208) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105067245805) (lf 8707773021182350671910) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 9740061023700435124228) (lf 3326251) (lf 8707755016679445807160) (lf 9740061023700435124228)) (node (lf 7046766629) (lf 8855301925681393827856) (lf 7046766629) (lf 7046766629)) (node (lf 981897982089117834) (lf 1004411577950584844) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16443547845) (lf 7305739392490930634764) (lf 16443547845) (lf 16443547845))) (node (node (lf 114908697059465) (lf 3309923) (lf 1098987168515031110) (lf 114908697059465)) (node (lf 1466419) (lf 963862685005742120) (lf 1466419) (lf 1466419)) (node (lf 7583965201) (lf 122607895380024) (lf 7583965201) (lf 7583965201)) (node (lf 1958123) (lf 8117396136133673811988) (lf 1958123) (lf 1958123))) (node (node (lf 87970997764232) (lf 1116999920441557020) (lf 87970997764232) (lf 87970997764232)) (node (lf 12953526455) (lf 981897974504865836) (lf 12953526455) (lf 12953526455)) (node (lf 9003002017000365523092) (lf 6567707497755597504520) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130743) (lf 7231970443788607258660) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269911) (lf 131954482479180) (lf 1269911) (lf 1269911)) (node (lf 12953551008) (lf 1117009263874179148) (lf 12953551008) (lf 12953551008)) (node (lf 139103053766869) (lf 7674728314962298044424) (lf 139103053766869) (lf 139103053766869)) (node (lf 115457138689183988937637950) (lf 7305757423382114566186) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 828760194950823986) (lf 1597575)) (node (lf 1843361) (lf 1080981571400237142) (lf 1843361) (lf 1843361)) (node (lf 5839118407) (lf 8855446074954330406990) (lf 5839118407) (lf 5839118407)) (node (lf 1827031) (lf 990866691792273416) (lf 1827031) (lf 1827031))) (node (node (lf 13624369291) (lf 3473729) (lf 891816087292264508) (lf 13624369291)) (node (lf 12550758539) (lf 756690502258327580) (lf 12550758539) (lf 12550758539)) (node (lf 59929625468997) (lf 122605479460884) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584161833) (lf 882782499758440460) (lf 7584161833) (lf 7584161833))) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (node (lf 16443138197) (lf 1008898681950797864) (lf 16443138197) (lf 16443138197)) (node (lf 118211795902611) (lf 1099000917779185732) (lf 118211795902611) (lf 118211795902611)) (node (lf 8255348851) (lf 8117504222524730900500) (lf 8255348851) (lf 8255348851))) (node (node (lf 8043618171440365453450) (lf 105564055535660) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399583387) (lf 1135043453861691436) (lf 103916399583387) (lf 103916399583387)) (node (lf 794709) (lf 8117306057544056471560) (lf 794709) (lf 794709)) (node (lf 2056315) (lf 8707800041680603316260) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9463472261) (lf 3178773) (lf 7674755359649806499890) (lf 9463472261)) (node (lf 10773348921001831055364) (lf 7822122127965194256400) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7047012421) (lf 9298167939321234718810) (lf 7047012421) (lf 7047012421)) (node (lf 1990885) (lf 8707529812508821061644) (lf 1990885) (lf 1990885))) (node (node (lf 702640716170477700) (lf 3539277) (lf 7674737355146901635140) (lf 702640716170477700)) (node (lf 4094009357) (lf 864776895462899740) (lf 4094009357) (lf 4094009357)) (node (lf 131405666967755) (lf 1004400584578973734) (lf 131405666967755) (lf 131405666967755)) (node (lf 1941613) (lf 9002947933666353479692) (lf 1941613) (lf 1941613))) (node (node (lf 10537312403) (lf 89619861700624) (lf 10537312403) (lf 10537312403)) (node (lf 1098981675520786580) (lf 100060658843692) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 51132995624981) (lf 122609505992784) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187077582389332) (lf 7453232293481722200100) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 121506572230805) (lf 107214598144054) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738221912093) (lf 963875879145537600) (lf 35738221912093) (lf 35738221912093)) (node (lf 8191345281055680184474) (lf 765686710423339016) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2072701) (lf 9002839861568947552294) (lf 2072701) (lf 2072701)))) (node (node (node (lf 79187223900077411688054791) (lf 3227941) (lf 846777891995222072) (lf 79187223900077411688054791)) (node (lf 1384489) (lf 963849490866208784) (lf 1384489) (lf 1384489)) (node (lf 7047094281) (lf 1004418174752014344) (lf 7047094281) (lf 7047094281)) (node (lf 7852597349) (lf 8707610877302113878028) (lf 7852597349) (lf 7852597349))) (node (node (lf 1171591) (lf 3318163) (lf 9003002007648207601732) (lf 1171591)) (node (lf 130853293572238) (lf 8265105201110486532124) (lf 130853293572238) (lf 130853293572238)) (node (lf 5436465169) (lf 1004410480989077554) (lf 5436465169) (lf 5436465169)) (node (lf 1135039063399416036) (lf 6567806583544469602324) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14429642899) (lf 1116999919636250640) (lf 14429642899) (lf 14429642899)) (node (lf 1107986125593821334) (lf 1080969471201902636) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 121510330785941) (lf 6272523563778688778248) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114389) (lf 7305712384087305895972) (lf 16712114389) (lf 16712114389))) (node (node (lf 8117414157133615939724) (lf 1008913531800387648) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16980091037) (lf 9298276011418640646208) (lf 16980091037) (lf 16980091037)) (node (lf 68725987057749) (lf 9002839845076273135624) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664527069) (lf 945847188192903206) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 9731907717) (lf 3162419) (lf 936849884542795832) (lf 9731907717)) (node (lf 7046897705) (lf 954842291477512208) (lf 7046897705) (lf 7046897705)) (node (lf 44535388921925) (lf 1004423672578670604) (lf 44535388921925) (lf 44535388921925)) (node (lf 1892455) (lf 828739304229896204) (lf 1892455) (lf 1892455))) (node (node (lf 114909770817673) (lf 3244397) (lf 945866979402203210) (lf 114909770817673)) (node (lf 12282388627) (lf 1116985074618040360) (lf 12282388627) (lf 12282388627)) (node (lf 132505178595473) (lf 1004411581171810364) (lf 132505178595473) (lf 132505178595473)) (node (lf 1974385) (lf 7305757411287486660628) (lf 1974385) (lf 1974385))) (node (node (lf 101165808386184) (lf 92363473387560) (lf 101165808386184) (lf 101165808386184)) (node (lf 12953526441) (lf 981901273039798316) (lf 12953526441) (lf 12953526441)) (node (lf 5839151127) (lf 7305577260705321746440) (lf 5839151127) (lf 5839151127)) (node (lf 16577781943) (lf 846766896878944292) (lf 16577781943) (lf 16577781943))) (node (node (lf 1826967) (lf 954876383787122766) (lf 1826967) (lf 1826967)) (node (lf 614467) (lf 1080981565829988428) (lf 614467) (lf 614467)) (node (lf 123709890928797) (lf 8707745983091911983112) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023663) (lf 9002857878166480322602) (lf 2023663) (lf 2023663)))))))
set_option maxRecDepth 524288 in
private def p32169 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49a63798712a4cf086c083526583220762931c8ad122d498610b83f6a4bf08741fb525da3ca245a92dc6730835496636c86db0cb1495e40282d504054956038868f0871494e11a87b10f560c2a928c0df01b600a2927c0190c820322926c777249705641ad52498bfa18a253bc2e305ca29da923c5370aa21534784452b881214aa922c0d722b5490e1178043242a18ec064524184120ed40c381b2a47f066c0698202a47b082c47681b3109f2294427523ba476290c1748a4ca4770b9c1798afca473086c0ba4419808a106291bc6ef0dda196291ac15906ad48ce0c68028a46348c491981ad035e356a919cd85035235aa918cd7b1ac206ac6f551df8cf6477a5d8cf110a724362295c7370a552b1620484030ae92aee5d88ac515760ecc55b522f8c3e431c90a877d0b1d48b610f81788a57049c295522ba4562b9c2ee8ad0a45717842f58c0ea453101c35d865897632ec45b083b516a1489e324801f04b9488e30d9222a44b07bc0fb8174a447087c3144877912e21da910c1f503fe05d2907d20f243f084c0fb81dca43b0474296521ba422485290cccb30a6632c290bc30b00520a7c0cc83aca42b019412e52138c3a187c29352118d1a1a2440242f9845a0be2907c21302e92ec61dc83bf17614836204811d0a55482e3d883aaa4132f1c56883b51769481e204852a87eb08741ed83f4a40b1ec41d652038d76028415252018c02142a735c2c1055239aa8ffc2d923fb1bec37b8658a3f708ac045829c90db0adc4364ec9a3f647f474e84891d9147f68fd91fd090e3a828fec48d23f73adc759849f1d2d47e63fc879a982b301c60a85cd181947de6d7826d1c4947d60ad858ca1bb123c24590dca3e700dc8f651f183de07dc0bb51ef8456023c14e51ed8cce103a436c4a30cce1aac1fd822b011600dc14e886d081d22b646f88aca3d707bc0fb817ca3d3044c01c854522d2479e8b18132a3cb237c42151e387f612840d5916f234247864578845912e21128efc0510191477632286470f79431e34790c6a3b708941fb51d987ba0fda8ebc80d07d94756309881309f218928e9c22107ed467633280312339474633287c70da9473e33486ab0456022c8bd829b239b450c42d51cb8c5a20fa8e4c4050c42187c21c51c7844609228e2c551026521fe047829a8c5b247c43f410982121b1c3648c1082132db43628b98820704240f9810282ff186c112862c82f705ec0f8817ea387052c2bc51c1824e14ba1a4c3e7069146fe202806b01c610e28dec049019146ee04b8476a373187c37391b78052063410151b58c2618940d891b391c621264938848a363056c0be47ad8f5a1eac32c51ad8442092606b8106819308bc12440c5818a004c064512d812e11e2863c23122590de61bc83f89d5f3abc86991ad218d3abe757848b09123af2757d0fd09463aba8d7c1890b6546b624884891d31132e31080e3099546ae04b847a8a431ecc29085c0a3532284474c8eb11d1469e0238117005146963d4818b072d468e30d85ff0c51105e027841683c7035c110810083c307840f781e2a30f18e48c386d4a34315640888134847f198c11f519f843605f2415c85d124220aa8cec22723370b1c120519981f603028cbc1a10c1946563d88804a327075c0635191844e08fa8c7c7c5094a1b52075c02d093a03ac059518d8fca1b8a8c5c277054e08f28c4c6410c7610d28c3c8fd123e23ba8c2c7c50aae1d1a8bdc227006a45ea8c1c21302f1460607d80c2a2ff22a447fc91b11fd45f60e580f9017d45de3e3874690db45dc436481f903e24543a3517b859209028bcc78102ca0d6a8bbc91f114d45d637f8506a2e700940098416a2e305b40b38202a2df19ac01d8559081d45b62a2916b822604d28b4c66d0481459e3c081650b19459609a916390c221064838840a2c3012c20b515f83e607c416e87ff06b9457635a8659004a0a928adc6f305b945668ac82bd057635ba8accd5d0586368a36bc095017d1b4e30d862c8233101c08c46318dae18c436951578d52123436a41198d76028423c41178232045c10151558ce63e9a8a9c4030ce6105a265c6fd0995454637e82dca29f100c25e84170c7a11e28a6c6210dfa133a89fc009000644fa8a5c15906e205d28a4c6210995451e8988202a27b44f443648b1923e22c28a2c159040522ee48688baa273100c89c5143923e21b2801c15b040523ee35586a92005232e40f88ca9037206c47d4883903e220a8a0c4030cf6105a89fc6a908dd44f648f88fc90d32484434513b8cf619d487051398cee15b420d48b58806105a411c8231169219e48f8866a26f2204438c91b10e144d64738839921a20e2899c215017a076a373c15f02c600a2371c6e70c7a1b8a0b0c16102ba00a2898c15702aa00a2897c7af03261702896c07104b944ae447892f1245020603d8081005144a615e82bb054e39aa83ccfab0586395a835c70b0e0e4222832d06520d6122c83c5065891e1284832507da25241f42519064a2531244245906ea24f101c20191272152128c84851278922122c84c51258cbe1e3439f423d844e08f2546ca8d224713a427984dd17cd2a362758c0d09ea2a12275c4e709d6134c546512180d201b4101511f8096106a715d11f224200b40188e2aa243447c6b980351ab5447e01780330072357288ec21107d9) (ReplayFast.packedGroup 6 0x4c4e0ae8356a623230c47351a5911e469247cc1650b1d222e44588f8a55b202c956530fa4a20b722dfc409080e16fa986c0e305b94c2e3b78348a613132c9019248a3d347a40be817b029244c28f4c07d010644c48f48028a60f065c101530586ea0fe2981c92b036922464268890a56b061c3d292b503694c0640d88eea5ff11c425c52fd8a36459a924c0e324914bee025925aa5f3010497bd1d700514bd602284148b631a2c21b41ed912e06243d181ed0afe16c2979c84d11414bc60328028a5df02f48dc52d7830e4b5a976c18d031e00a2975c19504054ba60ad858ea5af0ef496b520583224812973c83512094b963bc8804a5c71ed41d587318e622012970c72310b14b7e109817ca5bb061c1da81b4a5b7179c4058612a5b31fec1d652d78f4a0e62801c61f200547ce0a081390051475640991f323a94b560258414a5a70b5c16e86f705494b460fe8174a59f17cc31452cd8f5211942d952cb82c20d72964c7bb0b894b1e10e92c587160fe2961c5c50b864b0628d860ea57f1e940c385e71016082c47088e3111e212448a8399036a1f448c7808b0d5602ac36888fd257b450c14d52bb810a4ae610d8100a56f011c06043098f6a065418483aea5431b1440485ef03121e8c23287d1254216ca429c84910a54ad63e8892b909e24aa733c2c91ccd4ace0f981fd02ed4ac60ac835ca55f202c2f186cb255b47cc30952ab8ce6104a954c2190c0218aa953c2190da54a960c985c2a5471a3c21b52a1912e24a2949c20b25254a7e109814503b54a761cc829705b54a6e41d88a0a533035c16d52978c024a0294ac7610fcd4a4e8ea91b303694a4606b926ca51f46a4309528d82b205e2945c18703694a2604b80c6a50f06d48d98612a50b1bac20f84baa507088c3695281843218a293fd1d7010d20f641e88dca4fb230441b526d8de60b6a924c6fd05b548fe06b8086a45f20e4425521b8f4616c290bc1fd02f947ce3e891ed922a238a43bc87710ad47a609e8178a3c7085c1fc51d780c2018c1014855904221528e7c21d07f147160f688f6899b1bc426651b58f4624328d7c6f10e2d468637982d8a31f1f3c33287d0a31708d490b5185846249b28bec231245d45a6118921aa2bb082c8da4bb1a48e2ec2735c2bf1cd5447601791c4a1bb08cc8ae4a778cca461249bc66d22ed24d6332918e9267186c924493185c229da497c61d247d24b624890dc924f128c8f9492587c6475a490c22723d1247e1fd91ec923b0b248e7491b8076478a43fc6ad10fd243630a91ae91d700e48b4423f844e08fa46fc03f22f9236e01d91a08c4b198c8c54239844e08e214cc22b05310a76115829c853708ac14d447387fe11ca309c6130c490d2e1f3834a849b08a4126424f8452093a237c3ff08dd0d1e1f383468477089c11d4241844e090217dc22d05f522961f1911c87db0f8c1f6440f87f6103a28bc4010a2d16be30a85ae8b6718542d944b98c3212e2414c8a51051228e45288a291172294445483d914a20f20f6c8eb03d92136475884c917b23ac45e48c591d6231244bc8eb11b520ee475883a801f225c0074865912e219241ac8971069208646f88209067237c41948cd91be233202fc90d00bd242e486890a9187243446148d1923a234248ac9271249235e49388d69173249c45c4879924e21e2479c92f11e5209e4978826904b24bc41248d5925e2352460c92f1181223e497888e910f24bc4434907920e245244ac907112921f648d887c905f246c417488d9242223243dc92110f5216648f88589033247c40c48c9923e23223fbc9330fed23e649b87f691ef24d43fb48f592621fda479c92d0fed18e647a863891e323cc31c48ef91e218e242cc8ef0c71215e47c863890ab23dc31c41ed90ae07b2428c85503d920a642c81ec904f21440f6405f9052017a412c82700bd003e412800e90432084007481d903a003a40cc819001d466e1138665233549ee027856908350e5e1f2839687330f941cc45b18c2a16c22c0c6170b0112de30c84b6896b186425a44bb8c3212ea238c3ff08e114662008518a4b7100c92d5243850a490a20cc403083149e611283f8a42b08c490a511f8806447a8fac61f23e948a61199228a43b102490e527787020fd28eac20f23a947be35691eea377101c8dd51c18e6e47028d5c407235545be1fd916ea2f719a48bd51a38432468a93ac067231146961f291a4a25b101c89644178806105a8b0c40322c1148630e8520a2ab19ec8aa512f8bf644ba267c621099d16f630e85bc882b100c20a441b8806106a209c403082511f6203847c88ef101c23b4475880e11d2264c6210991133631084cc8a4f1024293425d84620972152c233054914be204852e8a5310242944437880a10da2c8c61f0b21163e30f858e8b1b187c2c6430b846a0c2a21cc405087110d62028434886310142184433880a10ca23cc40708f111ee203847a8a5b102429645898c3e16222c5c61f0b1518a630d86288b8b18742e245c18c3a17022dfc61d0b7d170e30e85c28c57186c3155255880a4952926c37d2499489e33a91bca427102490952038466480a32bc657244d476610b91d8a2cf187c8b35273809e44e2938c6f30e2d49be4888744a4db097434482da90a7214c0f6484391be210c099522f82b648bc0bb4889923a2222935d2630e89)) (q (ReplayFast.packedGroup 6 0x1a6629b8e40847f00ac00990f7047e118434c446f811a1aa423746998c7a196c6c48d731b16356c164872122f6216c4318861119220cc48387470e8a24dc3df87c50f1a35ec6c28d79061a35dca0b85a708f618346c081a1011a124405b423f8c7a196c31d802b002600440898ddf0e4250c411f8da31aba1a64464891128691a6620085170a3215ec2d3843708f636646cd8681011a1aa424889eb084e215211fc72102261004113943b1ade08fc28b85190af6169c21b847b1aca359c34086a90b5218e46b5890710821d1c8b687bf232d08fe11388cf119623244328911047e23ac3a387450d321b0c31c543b8e4250ec46788c910ca244411f86a10e8950eea1d87210226145c2bd84370afa382aa1dc72122f650e64308907277950c632d87212862245c9de5431822650c2a1bd1770352245c8f2916ca3f71aac15b91faa86b1c849de5431a3ca44729cac34d04b9395e422911c9bbf196c0158ddf1ae2044c72b827b2729377e089865b0056377c7d58e2904f64e547d54ddf822618f432d802b002611846d282c922f6216c431885f1192479447f8135034206ac7118ddf1ba6505c2d3847b0c1a38443df86a909221b526efc1131b4a45ec43191e5026a06a46f8830d1bbe09e46d282c9052a2bd2237c49108dd43de32d863b0056004487b8f311e663b4c71e94310af610dc2be8f12a8631c848bd885b10c2232448385170e8a24dc08a878f1e063bcc1868ef8a1ef43dc21b857b286e50d4a18911aa86f50c47665435822650c47d49433a3ce45eaa18c1130e42145ca17c8cf27ab211409950f7a7aa3aac7c990f521ee50b61648920a7ab044c2be844b1c4a389c6d08d6d0e42089c164851727aa23aaa15c5390a6e3ccaa14c7630fd1509e04f80a107594cfe3c0933ea84b18f431d84bd086a006c23c541d822a0beca0e8240a8470084063542185f6236c1de8746a83f19b4391919105f25076316885aa837209c44c5417822a505aa0cc66f007a0902a0bc7250a31505624486a90da92ede00682fa957b2edc5dc85cf1579504e4838900a82318b4449540f8c7a19343b3540d915a45baa05c1a1018d5026433824ea80f1e5c3c68abaa80b14e409954038042005406154018036030a9ffc015004203029fec40f22ff45fc36853fb8fca1b928bbc5450e4245da9fcc78d0e894fde164823c926b1aac49a53f58b5211c28abc0b70bb6455a9d5c39527554fce3959206a7e3074406348778d5a21dc8f740a7814e20629f7c6450dc94fb632286dca7d718ec32286e0974f0d8c5d353e98d6644b29f3c6710fbe1d9a9f2c08b01654f8e3558858a7c3005420d53df8c8a11e29eec5a915954f6e08893d724ba44729ebc65f27ad4f660888132a2eb12bc0729174a7af1c8c9de53d5919a218a8d5c6b323554f4e298841aa7a319cc20b53cf803603029e6c85b10c6217c458883311fe11bc05984e50da14f2e4318833016d4f2625e8118a78f013c2b48414a78b16d48d553c380ce10da9e0c67708254efe38286cea77b1e2c2a88744a777128c9cf53b38cee4eca9dcd38d02ed4ede01c8132a76b1cac3b353b38ace447a9d8c1270e6e0c2a9d7c78f0e894eb647f86cea757000c002829d226e0bea9d4c051274f19ec20d53a586ca4e8e099925d0e894e8632e939f8e0a1b429cec0850722467a9cdc3950d5647ea9ccc82f10bd4e5e01c93958266458c8c853938e4a045428b539184821d149c7c90710c14e3602288b4a7170e249c4c14b02f14e1e27d86d2899b13fc266538587ca1e944794735846608c416c47318e6a1cc29c1c7a50fa10c1e18381290e560cea9c0c03904714dfe055820703694df633b9160a6f71d443b091fca6f3088c28086d2a6ef1ad436e537582b605da9b9d1f526e31ffc389536f91d2225c30981e50b654db641591908b8306743dd85c0a6d71d5c3cc536981a603540145367831e06349b2c07f00f200a29b1c0a7030a06d29b0c1870f4a0e5a87cc5cb08ca135487c535f8a0e1b4a9aec76f02a60d2a1c6c38d07f14d6e1e283bd169d4d662f381b4a6af3e0413a8deea6ab179c95a535384420fe28f6d1ed0fa94d461c183f8a56b0ef495a4d939b260a0413a8f709b27376c13b8d92a62b0ef498a534f82c200a417f835aa34f025411991a6a68b02540634109a68a04245ca534d85860af4729534b85860af472353499d020aec7b953479f4e0aec76553458212311c3658c0ca6874d0c844878f22354d0e3c5879121194ca60c383bd0f4a4ca29a0d2030466171404e8197054a193c014533f82ca1642865cec9125a432c2519106a67b04940908202a6771b243628b9e95cb178c2f285cb15c94ce69258159062e05e299bc221266b0e041fc53338022006c063533187b24982997c38102e94cb60c883d303b14cae0c88202988b06441d64a9b828a05da278c4f118892a465488c45153a138c6114a91952213e42728c2095232a6c2708a90a617054c985520587ae4812994c88f07312a1e27984f19826135461144ed89e22a6c54e84ed150d13c627884ef09f2304a278cc4509e2303a993c0df04b20b72992c13d029200a2991c03f017d146e28d858ca61b1bf4986532185ae4c7e0fe835ea63b1ae4152531b841613b496d53198f461f4298bc89103654c5636292b495cf4c5457385ef181d4c562f385e315a1) (ReplayFast.packedGroup 6 0x341a69fcc390e252a5654a8d351a7e346c60dcc39183534fe245847f190234fc07d845718c530e610081f50ce64e348b081009837200c3894a958c3a188423a8477151618f400988b51a352a0630d86211502141469f4a8b8c3a18848dd8d911902128c6aa4a818c36187c3108c1b152a2a0426a8a8a9837187c3108c1b09c613bc5f14c1b8c36187c3108c1b09b22ff25ffcbff0c36187c3108c3918362ff426b943098732ffc279861b0c4250c260ec5590a86355c8e58d4497ff186c30f8621187230745ff84d52863140c69f542f8c42187c60e861b09b630e21c5c2f105d60bcc57b838b16b14ff630d861f0c42306c26e8c38a7eb187c30e871b0e4231f49ebc11d0a5d4f366bc8c80a5471f7c30251fb8c3e18746ef51cb8e56484a8b6c1d90c0d377e08e85289ba310248e04dc583aa18226d9c34105f1366e63b925518d5364630e86210d6611d26c0c61b0c3a1f943024d798c3e188422c843f18a231dc6bbc067086535ce5b98b6d0b9a2daa4f7c7bb033a0eb2466c6a90cce4ff243ac21d26a1210e118822f0519208e03892a28b830f54905446f86f60d72216c1110e4604cc158d1cb05f5013e15885c1286a10b40288045009e35cc08987210a62004c00888431b4621d446688230a32145c2d3857b08f6366c237857d095e50fa421c84310eb245c0288045009e35cc3908da10cbe4ef2421c051008a013c6b981130e4214c4075802b00224794466943122da146428b8d95034206ac2d3857b1b3e1f9436e860b1af215f43778d99086613ec38b42b1a86a21d44f782b10a6200aca1942b1856200ac43a85c10cda50d429889ef10a210b439080eb008a004c421866d10c6245c3a387bf0dca377ca1e8dee908714c442142b1805621d42e0943513de10b40758045009e004c49082c9056219b429888510e4214342b9884310c6221448b87470f7e35dc37282fb1bbe35fe1c982a49aef37146e8943b1b6535d602e824e93df17043368721286a14c4022804f00560aec4f74875885a1704a1a8013009e011408981151aee21d433687210a6200ac4f7c9ef048121d616282b11af650f46ba442d8b821c84a1a8531008a0144027802b085a044c6b9866d10ea27be43089070e8a1e2c6c348758cda3642216d4350b8221d43908531008a0144027802b002227bc6b98d81044e19b4046842d10b63642216c6450d4a100446488591032145c2bd842d1afd36468bd82411b120ac435a8d7493df50d42e086450e42011402889ef1b2235e4464891127ae36826c8c5c1057624824f7d3cd23f619b4028804513de364435287210a62100446788570a2e109400886450af610dc0228e0b0d6a36ec1588920a79b00ac29893d4a3f719143908531005650bc6bc4f1f811a123c9fa4d798a62011402880111af2145a6c8c2270456368c35a8d8e93df21d43268645008a014401580150022143433294371e3e47ec1138d9b1b1e36446ca849107360c2c8b38d7913dd47ee33286a50e4210048fd93cd10b1510616488eaa79b00ac43a86450e4214c402280510022100446485170af610dc9e68819085a50cc6cc53cd811a10947014f1f8d4a0adc78f82b70456216c47593cc9e3f022c95e48758d4a1c84298804500a2013c01580110d661aec78f8874a79b0144022804f1ae647ee298802b23cf20fc0994f1f809e011435d86b31e3e044c6c4891d1ae93c7e298866d002200ac02287210d661aec6ef82270d4a100442d88591192191428b857b086e3c7c48e857d1b753c7e6e08e0b011610b440c4ddfa2f609041588dc090eb35cc6d18d8f0226199415b822b011621d414d4d798af615f46bc48758c8a1a94200887510e2233441088f10a2e15ec2168d789ba70bec89b91fa9af310dc6cc45c1808a00ac0278d8b022601446d294350a621704a198e288b83011478f8e1100a236940278d8b022650d429880eb0056004c28686b308f6169c6bc914311921464a0b86370c66374c4288df10b82377c6e1808b053535e6a1a804500a236940278d8b022603ac015885b107e14c409a81ab1c4635e4a204f1f808a013c6c580511b4a50d429880eb00564f3471491e71c463c7c71351e7811a044c0d5848f0b5204d441f88b1119211c431b85189e3f044c6bc91e71e3d4f3602280511b4a00ac1648669288645ec248885b10be4f3445888ff0d32385aa21c2c91066218ca20cf1f1c4d4f3604686a92799377e16482b11c52370c35a943c90a30b146ef405f80be21428b2d16522f550fe2198d989aff10dc6bf51978a1a171c8cb45c18d6a50ec2e082a4a87b0e6c152543b8fca45d29e5c66d058a4f2c120543581d6104aa18c1a922d950ae3d785bca32f16f42d4848f17e145d635a86e4a1ef1ad43704d79856235e435a8dc29e3f198c1204ddf835245941204d858d6611e26bcc2c50dca1f946f84d6b8d7611ea075c04b008a0144027802b002619dc3398411047e14e40754d5b893a1c0c36846998d521244237869922ea1b4234cc08d092202ca075d42b01d614dc6c540eb8c7a196c34c80eb0a6e3c7423c844d1e2a12f422f8f2290ab18140c9860e8d87064c2e240eb81d614dc79a40eb81d614dc76b40eb89221aa4046827b059208f442d886310be22c441988ff08de11c407580b3016e1b4436a84af0b4e174c07281a10dfe1efc283860d1e3d))) (q (q (ReplayFast.packedGroup 6 0x1004045822b063e338c08a87250a2e003c42c857d00aa19fc8e48d208c4b1ab43128d130b5222ca312c6ad091e198401b840f114e22bc45888651e3e0ccc3128cb0993f334c66b8cd919b6198401b85a91b8a229c4649417063e333a640c5650ada14c46408c9f1a36344c6878d150b521aa4459cf1f1166232ca0b831f19bd346e22a812e99d30b241998cae99cf02343548f1f08e2339c16483331961339e0469156993f04bc69b8d4d1a8e347424585a90cc200dc20788a71192505c18f8ce8990319c40978c810ada1594052861f03ea07ec30e81df08aa344c6878d1519fa16a40d78add0ebe512a640c7e122e9318e30e8621237530fe30d861d0fbe182a618d3b30c3607d40fd861d24e645b25ffc7e30c092a062828d3f0a05246e31e82a48a7b019c8e4412fa4b6186c30e8a81025e18143038bff18c510a63fe861b0c3a181430381d70fd104be54084291a8a246c6ab812f0d7e50bc69a87fd0c3a352c3f3853d0b521f146184a818852351448d8d57025e1afca178d3515021ff430d88010c3a1e5463185691a961f9c2d487c51886166c61f4c638852351454081ff03ea05dc2be84271a5110a6097891b1aae1994201942f1a6a1aa41ff8a8103fe187c0fa861d238245ac6738c9f045a1c8c0888c630a62156c6a58177091a29dc2138911122e34a4458885923ca10a489f813298c7187430f8529242618fc9f0491b923635142b091ca92372a040ff81f50afa34a4213927302ed109e30f86211aed04be6aa812f1902109c3388c6322c2346a40fc81f1155109e2138d4b1236496e68d8c6398c610f46944d078c764fba48dcd5528a2246a213c12f190235542138d1b106319cc8b044278b8e109ca178d350816121c0a58d1b1aae14c430f861d193e15dc01d916f081247044578ce7108a4f62213c12f1902355430f861d084e351420491c123f614a490991cb19ce327c00a801d0c8e1c6c31f8d57239234a44188d4b0aae50bc69a8a810c42106c68d8487083e2f82418c61b0c3a4beca2486050c0e346c3df81a10cd61d1c92e88da884f04bc6408d550c3618742138d570e4220c46a592fb0c0a181c68d87bf0342074c3358541193e00ec60181369063109c6ab942f1a6a2a042d4853d289d109e6aa942f1a6a2a0430d861d084e352c2d485330b3230b2213c61b0c3a4a8a097cd55285e34d430e88311a0e352c247925b1a3604bc8e58d450b5214ec5f8412fa4b6346c01b942f1a6a341c6a5808d07fe2a0430f861d0a624ee46a28409238215946738c9f045a04440d5812f107e206463184271a514ee6683925b029614342b8525b950207fc30f81f50c42496c2b0856d1a8a05dc2be8d771a51496e6838671285e34d46a5848f014a187c0fa81fb0c3a106c9398015193e076c29481ab27ba3512683c61b0c3a1f7c6838d1b0ace1812683c7df1502510c2ae8d450afa318c6944cb58fbe186c30e856b0c0920c66aa8d571062352c9dc944d23f63514a288d1b0a8250bc69a925b196a19b401a8d071b895146339927a9b8b122c2074d07806a19b48fd8d450e42186c30e88af1156219448382410e8e0b143df8dc51a0d496e8fd8d450e4250bc69a861b0c3a013492d8d1b091600dc3358541081e22ac48387470f7e050c304544f8c36187461688010f2a166c617544d82964ee66ab861f0c3a327c01993b928925134a2784092382156c6738d1b02224f548b7544fa89a15d448dc1ff03ea246aa26c0a50c3607d40fd861d0c0e36040ec54498c3e187429885590a8a346c6a2925b002a14a29dcd42f1a6a07fc0fa848b1a36246e33993b89063355ca178d35011a123ca26891b289e327c0d580b710622104a24544d806600dc64f944d1a35246e6ab891b289f5134a278d45029647eaa27c5c70a1a15bca178d351aae346c2a9944ea89b50bc69a848f150245ac6a285a92899513e3fe9196a89b186c400861d0f2a301430e859b1811512e30d861d15c2166c571516b8ac647ea48dcc9f1236346ca2582bb1969246e2ab81ab285e34d4247891b22de339c4578c37108a45ac6a2544b83fe07d48ef838502f1512601981ab0aae04daa17d42f288e351249ac2b71269511e30f861d0c4211dc23a80210c9a14ba9ead3d5115d511619687eca887186c30e8604a87f15a4303543d8c3a188405086bb08f950c63f18608a85f2a042be8c251a51318e30f862108ae10cc0338c62a7fb01448a0522187be1fa26e8c61d0c4211dc23a80130c7a106a67bc7f30c25034606780d1103130de30f861d1ba1309630f861d0c4210c42198645003611f260ec4a1081d306e0998c03a4ba1d1a5fec14f03b92a2e3b287fd07be1faa540ca8b03fe07d45409388952b187c30e8bfb0b9a300a545c61b0c3e18745458a951a96306c61b85d117f9306e6a5861f0c3a17742e48bfa98334ff4279942e952b2a2c540861b0c3a18143038a951a362ffc97a922097ff1ff493d81d524e619cc3f44a95952a187430d86070c0a33dc30f81f503a647ec0ea8c811a8a341c1f885411aae1f7c6aa84a307d62efa545ca8103fe07d45458d1b25ea05f2545cbff1a6a187c5458bee97ff187430f8c250c4230642328bee952b307464f4a8197fe200c5408717152a306c68d861f100608043108b69286203ec63184411a52495416e543199020aec15f8cb50642) (ReplayFast.packedGroup 6 0x144c42e881b08aa11b468f87398f161a8a288d45108aa1442289c0350cc60aec13b823c8a23186c310845b0013140c688400786be189439c8037000e514469a94511a7e28d2003c12f10061c4c01b802b194a20d40038cb11952344a003ccaf0cba00dc0048003000e187c687846d0d52124438282c3273e23f4458885908e21c8428985111a3e15ac6144caf805a15a49d48c55084e11246564835995e32ea39cc35f0c4a04bc41a87391976013422a8caf9a3a32a62b493a6920b0cb46844739920a1cec1af8625194a186c30e8caf0e720afc65481d50fca182a39cc7fd03f62004026832d0cea032418d83ab0e72351415f82ab19a13516401820121ba095416e4d3599560cb415f8cfc99f7140c6974caf86be241439d8625025e07d44008cfb1a7e122c657832d07ee34041938cf10f2e34d269fd45103ea32ac19683f7065a33f439d812f10020c9c3cb8ced1a6b0fac3c68b6099f704bc482873b10021e2c3ca8b70920b0d7c312883519f62412694ccbd1a170cb46854cfb9a36514451accb51a3d241665d83331ab120d6312835f025e200c35f8713106a241429885690ad634e468f84910e0a0b0c4664905994a28d43828904946b32c41998d48920b187c30e82c317062e2c2878b90906b200c35f8713025e0d7c3128ca5146a0b0c41a8d31195e013438293a71a1e15045c14835825e1974354849119f620d4482939e99f71244046861b0c3a02dc0d0860699d307543034a35825e0d7c312856919d20b0c51a4ce98d5211546874a3586be18942b48531025e19746528a351a62343c2008705094645fc4934a3590021cec1af86250f2a15a440186bf0e2604bc65283ff0922115432e8d1308da1c843c5939f0e0a23f451a885899cf0ffc42d8863115a37146898d1f08da1c8442c4ce38c361874431885f106623fc05b86d503421efc3044ccd999a15ac6528d3110c622b46718c311a1d338e2008535124d336e341805704e2093a66cc32d0fd1333e2458d1c999b075430d861d0ad650c2665c6630cc2197c65583331a3d331e6a4878d19e5330e35a82a4994b157c8fd4c9f8d5a21625f0c6830d02329492a8cac8c4b0d7c64b8be10c49318611688590e4a1c8c64d855d19452ffe18a832f191a328c11692e097c32f84649843f025d2f865408be097c7186c30e856717fe30c2540c8030c3618845404be199321214258861b0c3e18845f18be70afa326c2c9855b17c11b3638286cc98a7187c31084590866019c6294625992a07fc0fa842702ed0d7e05281f503f618941af8c9d192e076c6304c898c3e188434186811912495464a4c61891e328c097861b10021e543c58c81185f2b442e78c0e95c711842248c53084e32521afc62513d60d7c5718c61091e45ac400861d0f2a327c66185a90a6630ba661cd490a922fda64fc61b1902303c0a285cf15a1320630e8c0898c327ac312835f15c6123c8b5812f0f16186c30e8d490b52301430f861d0b362fea5d5c78b0f2233ea571c12f08c2112462e84271a4128ae30f86210d061a0466392551a41145628a842b10311c6e00982a488db187c31086830d02330c92a8d0c86bf27ac312812f10021e5468d8d0f1a3e15243c58ae318c2330c2368cc303fe187c400861d185e28ac2b791c119be0d7c0b88bab068633b2236c68304521e2c2a4865f07fe16a468991fb15ae11b438d85ac98c3187c310925517df112468645ad90b249ba2d5c5ad0b564712571c12f08c2316256ac61f0c42333492a8d2c88db186c310846d1842173c0a28ad495af187c30e93d693d704bc2308c61084e112469348b3844e08b4659831b19c920b630f86210d061a0466592551a4d1896097862515ae49cc640882d1a2a122c01b812f0cc2472c6a1808d07fe187c30e862115c62fbc5f88be113d6103c289851508da229c40c885900aa10ac4594ae3a39614d46a148a982021422416cc810ffa327c3308ccf0a8e22a22eac61b0c3a175441648a9891e472c05288a915c6351a667c53b232d327e24791cb014a1ff430d81f503f6187468985a9232e30142ef85e118162b2c0ef87e11a3a2dac19982c9195532068e580a51a6234cc68784a10a76320469b8ae38c3607d40fd861d17e22fcc2e685cf17f22b8c5634c81a39634c46998d0f0a7612846748b6695c71f840ef4ad7a39602940fa81fb0c3a327464b81db193616a4571853315ad2b8e64b8c9d2396326c2d4848f0ffa465c30d861d105b17846024625814a04bc0fa81fb0c4a327464b81db193e02342478531105a23245718c870cc600d46678863106622b405b840f035e324c64885610632326c6408c8c95c71d7c19783291922323c0d78791156d20b63af808d091e1874416885b199e321c19783291922323c0d780b7006e324c2b08c9b0b521e445714ccf8cc600d41204c9f8c4a327c15f8c90993f0cbc15d8c86990316a4a0b48a9894a00dc20788a7115e22a4458883511fe339a312c12f0a6215b42b28c81193e022c11586251a8634cc68a84010d5a198401b848b081e229c45788c9063e339408a87250a2e003c42c857d00aa22ce33f91c91a4d189609785310ada15946408c9f011608ac3128d311a1e198401b84a1081e229c45788c9116618dc667831f19c5333e2b28d31080214c430f8621022a145c007857d00aa10cc69048b39192)) (q (ReplayFast.packedGroup 6 0x4bc63485ad0666321409781d518ee329463e861f10021e543c5857d0a6e30aa0eac515190604bc31286210c3e495463585ad0cba329463e840127ea14dc114891103aa1e2c39f41d58c3618743df87c70c12075463842298d0608a432e885906be1aa4636943d18f116b62b48d7918e514569e6945118e50d7e115865d27c501463fe805106be51141af80510b5a1452312c333190916b619985ad1ab2353c3e58d0a8b5b16b43e287c9120916b66a687c7065a341229dc5a919e114561af805110061c4c097880106660c9c3cb81f507f214543828d5919f21e345cf82e917bd145629d861b0c3a310428a8c468a7735346a78cf50e0a1e3462545158b9630521afc051000e04bc3fe861f0c3a18846348c891942327432e835f19461f9c3e291bb192e0ffc354848d13f627f460585a919364704646872311e223fc366435f80a2001c6348c9d1942188430e91bb192e12343fe861b03ea07ec197832903ba32443f683f10f9635cc5e483bf15a50146003812f0ffa07d40fd861d00a231a464e80492356325c28a831d065e0ca464683ab03ba324464783f1018e0d7c04a8c9b191616a41ca82a91699145600380510c3a31a48d58c9707fe489c12f8049193a04bc64486751002328c32f8515062a0c846468c8f0f2e08b4391878d0a760f7c37187390dc914ee3c6865f07fe322430d80c724562b9c04a91251916327c4884515800e01446518c69009232743fe81f503f6077464880c7012a322c1d6853b0a2a3232028c7fd065a16b431283330fd60144196812f100236446808d390f920c9c3cb8cf10f1a305a028c5ad065a04bc3fe81f503f6200418d832707560fc43cb805118e2077c6428c6f0f1a4822028c801064e1e5c19687fd0fd618942d68675046e04bc30d861d00a21b946b9864d0d6a2b5c41a8d290552337241ac61d0aa620d43c68cc719d616a43e48c0a906b186c30e8c09185e053c5fb46258b5a0cb409787fd03f62004682833306360c9c3f58d4f07561e5c67a878d176a2dc41dd8c168b5b0cb433a812f0ffa16b41ff862518fe20b4459922706660c6c193825f0fd6353c6728cf50dc61b9432f87230f1a1ce637f86a526021a8a312c333065a1ff43f585ad090e04bc400861d064e1e5c0288c7318e23214637916b0f921e3463e85a91885014633a86e50d6a014497d8c39029e03122d6cd91065a04bc3fe861b100218746998d0106660c9c3f58d390f2e33c43e4878d1892172c621453b994604bc3fe81f503f6200418a830f03ba32441d68c8f07e2501a28ac7fd0c3607d40fd861d07621f241ca81dd0fd62af21afd1cb0ebe1e4455d4051865a07ec3fe83ad025e20046698d1519fa0ccc18d83271a3e1e5c3f58cdf19da1f241ca878d1775001e0038d9106be1454003812f0ffa20040288ca30f2a1e2c29d8c9d0fce12943e28c168a77328c3c5943d19161aac1158c890cba101c31285310a76156c64d84010e4216b229dc5310c3e1874649857507f6249c8e088a718c23232028c00706be04bc02886250ace1442028c0ed06be321c28a8007287a322c355812f19121974203861f0c3a014464d91c123963234298856119260fec493886d114e0e5429d405186be03b464386790a1a1ce42b8805111691ce61af8007025e18966e885118a22324a29dcbff19210d7e28a80ed000e50f40978625194e0d7c6598455195645ac65892190e7214ec65e47398cba1e2c390893528261ce21afc35f08aa32aa312c12f0a2a001c30e86210c4a346c23b8475003619148e48bee8e731f1439f4625814a04bc400853b1ba215a43ca87391a9e12943128d4f0c3607ec640929f185d1ce629d8dd1014a04bc31288010a761e543fe85690fce19ec09788030e26080430d81f50c421ce49c688a88e73080430d81f50c4204145488d3d0f8a1c146254625864e2eaa29dc56d1ba114560978007184a1124695451198a610fc64a435f8ad23742076c0071b2204bc289885f11fe0aec3318007287a200c30d86210e2603b46458ca10d56356c2818c9881db200c389812f01da0d7c8fd851310be23fc43188ad057600d4331861d0c42374423a86a50a2235346a38d1d0a763072288d39f0946129468a435f8a26217c47f885b057600d433182270c3e1874310944708ee11d4044801b0d4a19148e4835f0e0a4e7c5c58b9116f226cc2528d430a2a349a1afc53110c622b443280350cc6089c6a68d471a56307420086811a3a215c2b687211ab103b64018713025e03b42b488030e2604bc289885f11fe0aec331861b0c3a188423a86a50a06200c38980a5025e080430d81f50c4204145468d4127763442076c51310be23fc4318833057600d4331861b0c3a188423b86070c0a11d404481a10f7e1a9405880e501da14249df8d40800f04bc30d861d06be189400382270cc600d428882bb0a26218c4198a350e7234dc41a86070ffa0234a2187e9034202dc6188cce906b186c30e8ce88e7304bc1138663006a0aec289885d103609dc38288351456333439c8d38946b15a422a8d0f1a3a20d624886a9011a329467185310ad215ac6734511825e1444a288ca50c36187465a8d810c0e068468d851310b60aec01a8663044e18743108d0f1a2611b468f8cfd07fe02343908859279611a6234846716ed1446a28812f0cc615ac28886ff04ee) (q (ReplayFast.packedGroup 6 0x12ea571c8130d8a47b498d4adf8042005407e81cd01812a6e1098a9a95bb01bc2194ad78d6e11f256ac687086929f63ff861f02c6163c27ac06b040513ae27584f51506137c5f344f589ea136c53e4ac980e61e5c33c8a9184fa364a51ac0cd09c612da21dcac908762a442268a3488772b2421d8df7088a37f2564cad515222b2451a4ad5887637ca564ca9108be42fa51aca3521a12a462298a90957b1a0c1274a9188b211048764a3588be111c860443b8876384c21f8e048877114421d8e0894570c4418681dc93f74844890825c926b188406c820291e307dc478492f8462101434787ac920b1aec05085fb08f51bd637a865891e308540ed9133017644c2459c2250c5122a604a82a490af1fec3f34851843624bc9b2861d260d20d61d581f706ad20b63af879c8f9706040fc929c8e7f062439cc20b03691ab610492dc8d4b0ba41798a628c6b120c2588be885f31c8c17c462f8c3e18742f285cf17f5172e30d861f0c3a2b2456e85cb15bd184646485168a7b0a14043405188920142214d2fb085111a633b856708350d7e11388eb239a21fa028c05108c21f2a0eac677223d03b68b193b680a3109c0768cff08d232b422d8d2303aa0144322863b0c3a188429e80e501f61ce400382bb0066144c431883306be1f8423a938d22ea34846868cd509164f9229ec42708b6348c30d86210a0903b6213846901da32b2234c42708d103b6028863b01da1ce401f8455116a3432076c1d500a2191c33180ed0a7a00e44288531239614e442b453d8c3e187408581130a5e215a236c1d1256d0756028864915aa11b421381d488db187c30e87210e46215c8e0882c83ab11a46568227198a019456a865f00a2192c32486470c8a11b429e8611000e144439c804115ae075442b8d21080221643568cd5012a00a4085811b0d4a20b2308c469195a2b5401c865f04ee50e48c845658ab21d1229ec65f12224ef4488885b0cbe014431d851104ee01048c8803d1a1a05c439f878d27a61d12234ccc500a218ec02fc28500860322028c53d198a017c4168c370c5e215c39f8469195a0144142831d15aa1e342b291df1a19159639081130cc200ec2a193a288d3017c416862f0e7e09e43318227186e215c200853d08da184466a84690e72318c69086ad0aca144418f8ad50e42216418b885b19fe0abc11d446980be20b4317873f04f2198c61b885701da00d4234461180be20b4317873f04f2198c61b88570a7a331403282310aca001c28887390082046c04a80290806343401e919110c622b43088535081d1846a1e8d2108fe121c6918d2703a6182601f80952331159602f882d186e215c317873f007209e43318469a322218c1a2d1e5034b044ca0240cb8a86371202fc53d198a0194039860908da200c10081ff0c22200430e8621045a0bdc31a873f06b6097412f8285195a0b6c331943d1a420ffc41a8ad50aca044401c919110b6218c31691e5106622a442b872510b20be417d86a5068a1ce415d808d103211a405b80b3030e0694065805e8d4b50f469083ff012a18b4116885905f61a946bf4565998a0a14656866304be0bdc116846d000e144439c856510ae1c941988095287a34841ff87fd03f633fc1d582b90476216c42c86a5054920d666282850e7e200c30d88010c421cec3c6879706760cdc09580070e7202540e8932301f6348c38b870b09e118d629e8cc50d9a20d44598cad06522b5432f8cc50e4618d43168911277922ce41a811106823314331803904ee4644a0f885b10c62b5431691e50c6a1c9442b88a9a39614c4099486d966a136c592483582e21442416c61f0c4222a231ac341069a338408882f88c13187c3108c4f24aa3132299d38f232111b634086830a662b543c588010f2a11b441a863500a214443048385029605c4595827b0f9518d63408683106a19fc09581ff03ea05dc1c28371084e4854662462f884e33141438065272914ce34086830a66215c8e58561116514ce23688350d021a0c31786350cfe0ca419583130c12322401c8113026620fc420862d10c2464413d87cb084e33146708db30d9911b634086830a6220b456a91cb0a66215c29a846c905b1a0434185370a92154442b882d194a1442299c5310d021a0c8e588570a7214cc003882d27661ce241ac6810d0621b4003873911e2215c41a85330a6a14dc416846d27662b5241ac6830d0223c442b873f10da014430482790a22001c39c80470c5e18d430d861d08aa11b46318a2b22722b5441a8911123223244329191000a14642d4882d03a650fa478c86d0a2245ac459c45508d922a66709255197d21b60ff81f5025605e242bc61f0c42332492a8d24906b18bc31a93f88f97187c3108c5b24aa315a39fc61f0c4233bc92a8cc08e73187c3108d9a8d9b0a1c90a46258c9a18fc37246098c3e18845f045ad84560aa443f45658aca47ea28ad3cd18e51446571812e83ab1874310809708f90146097805103aa01248a0851080a307540248051046e04bc30d81f503f6200430e8ca503a614546c89451065a30fc18d83270c0e182c0638ccb0f2e17041f885310f7e006c04a8bab157634a46818cd11a021c843a4840104561ab448888590cfe1a048e48cfe8a2b01440ea81d30ffa186c30e86070c1615ac66c435f9006186c31082298e26140a0eac051000e) (ReplayFast.packedGroup 6 0x2c6a5a8c46707e61ffc5a88f811ee60fac3cd879116c12d4612287ff0cf21e5c3fd87e907e62d446488c9d19424d0c57f4ca985a23112650c26d04fe3ef264ec6790ffe1e5c5a887fb0fd2190416883ad03320654655827f0502377402192f0992331dc640869d05de2d82640caef16020edc5764b51a17641843c6827f15fd211604a80c288cf0e1423344bf83de07e40804467908a119c382870904da0a0465984bf05820ab479c82d11e9d12fe31e8b51190219dc25f8495090612747c38caf1c9512fe33b863d0ec6328463b8f3b1e82122425f8f3e99031fec40187e9173a31dc3e38f491b4a2f766408c8496a318f437e8b510cee3ddc25184891c9244b47bd4b518ffe3e0c3ca878b17351c2631e87fb19122bf459087e9193e0b0415686771eee3d3c244849511523dec25f8f7c88cf21143fd8f8116a2119c3858bdd16420aa43848f590fd219dc7c686fd08fe04647cd4b519f021fec13682811e8e0b447ac82a916a1119e4228f9f1f021fec2338c9f05523d6404a87090fd219dc7c6897b08b2368a384c845193e18f47c082a91eb222a43848c9106262b0a648c7fb192e2c0e0c8888b86260eaa384c8451f020aa47ac863d193e025416988a9197232dc1b086410ff6200c374867d1f56012c06380c324c2064410a88af07564cac174870905ee0d3c3738b1d16062c4c3e0876f11164c2a233c7fb2852119a643cda312f703ec477c03f018512fe3fd84bf284e11e2233c8451f021fec5808cab19522bb41d58313108a3e0465587fb160232a457683ad07562f743848f9f0cfa3eac205831108ce368c64880451991119e5808f810f921f0465587fb19522bb41d684671caa23bc0748a4291df39547c08ed503522a7c10a81d888cf0b447a3868312fe25ec5788cb9196e196c37480a5095a22dc37e88f319b62bcc08c871d10d23e6c23388ee908b1fec33d86790fd2321c3858845191209b46598495193a0b045ce8c770f8e328c7e74cb396de0b841718bc523a62a1264ec63d092a12742418e85195e4242644ccc515f92116643870b0ff619e43f483270cf618f46448c9d04da32cc15f82a9061e2b0c65f82a90c7a0b447359007108a11fc37e912d202132ce3fd86790fd219ec5b78c7719463f3423f8cb2993b32d457e4c898cf6114484c4c878ff619e43f4867b193a1c1464482c1195a2dbc5ce8c7704da1f1c6518fcf1fba128c6438e609913327438287fb0cf21fa465d82c3055a3314136828119123f146d48e5b1f5a010c664c095230132261688c891b6d331659086cb167532ee382867b0c7a2dbc57e826d050232ec7e08fc50912128c7e18cc11cb532ee5b7867b197632246f04cbb8c7a12242518cbb198a358464d8cc7887e3a1a662cc8919823792644c7fb10063222660c4bf225932ee31e8e8b214632be37e912c993b1fec33c87e90c7a32bc64e82bf055232d4172826d05020c3c5618cbb197f397c4548fae99770aa43fd880305a232246e04cb5996a32ec65ec30f158532ee3fd8c97192706446494cb596122cec1dd8b0a96130ba464b9261163a0eec5844caf8ff619e43f4867b193a32b41368caf16de31dc6518fdb1f9a321c72f848b19670c3c56b8fd6995f1fec33c87e9193a1a7c656c7fb160232a45768c9319572c046548aed03de06441fb8c8c99530edc1de8aef24c22a7a64ed0ad0cf6426422c843f193a37ba647c06708692f767c087fb15fa09b41408f4716a3323c5a887550fd12b0e3fd83ab03de06441fb88af05c22f741e28ac2915f2cec1e08b18908b3b9c80d90071fd245bc3918111114e22bc316884505f60ee446d4ca78e46044417d4ca3861e3212650cc770626321264fcc9f05820afc72a4c9f9c920b0c7c04c9da142326e261927499332cec1e28aa4992f0ba41758c9507ee088452883c51471325658e83c51541324672a8ed5192206a454f4c93861e0eaa648d26115de48ec1db80ff24ca2bb25a8c63b1b4601949ca82d1190a3da47ac8395169e1a745a84c8f8c76368c032939505a232147b48f5918ee31fc1ca82ef168d0be608882f8990f1fec33c8049061e0ea41d5809503de064405f83f701f63234136828123ee36c43828c86991b2c0454f83c315dd322e1768b5e99130dc48b44c77973a2d3c63b83b724c22d7a643c7c717392b5e3fd94270756067437e8ad6990b1fec16883a899030d348b44c7f87ee498463b82f1044228ec52a83bd14d131f60f783aa98ef2ad49ad8b9c98df18fc31d834d272a00741854c6d98da0b04154901498db42b41568ff898d71c94a0e4c69806a4592631c035286521de1ff887698c31fec38b40cb8076032a62dc665286d233624488cc98af4d349a34c5384164d62627c37126711cfe2e7873e989b00d49fb4c4b80724642624c0371b89311e11394409887199ca0a4c41856a4e6a61fc21d265d30c60c592cc985f13749424bab856e2eaa2eac5eb0ba911be0ac846e98530ef49b04c2584164b6a60ec21f2361249e1fd892690ff08ac43f48eb844e23aa452c8171149133606c84cc97ff18748974bfb86fe0f825fbc2b9054e3fea5f7c6810d063f425f3c2b9054e3fe25f0c4d9019a0834492929b01e12f7e025928897771c1457e4bb59b2609cc13f8da09757022c355829a96ef16d423d48f98f0223e25a6c09501220b6a573c6132622))))) (q (q (q (ReplayFast.packedGroup 6 0x1f0683687c11cfd0d0e3ff86410ff6200c10d924b197e332407d916920fe3f641a1904c99931fec4018175244a27ec65d4cbf967a0bbc5754cbd848a2c6a65dc1fd22621b5e04a82d6839707cc0e586d705ad1e9e3ca8c928da32b5c3828835048a19e43ff879717361a9e3508afc88e31a9c06680f1097212ec248808d0d021b4447e88b110b21e9c2384cb986d2473c5af4cb7842e031265aca5d05e62d5a56bcad7106a19e43ff879726862e6a657c1fd020132b68d488a4995317f43f34ad78cf21ffc41a879715ae4d4c33c82452686328e5b082ef15fd2b5e1228ad699331bf42844c9396c22c0e1798a6695af473c58d488b9d7a03a470a48358642000a3c3c1d701891c2699e852e88cf2d545ad8b530bae119488340b98ffe1e52001c4670e12000c05c82c11efe0ab416082c307e618f43fd87ff0cf21fa43cb905f1d1e3fec45482d11f8e09a43c3888b048a32441b28b0705fa20d2445c24516311e1e16082c31d1e0fcc38382e905d61b1c64c90ab14f603ec14940b988ce1c2400183f301721e1c5af8f7f07d63dc2435c14b067d1e1e7bf800307e61fec7b883eb0f0e50a45b147879ee20fac1f9878688df094423740b987e61fec3ff86790fd21e5c05c8b5f173a2e6c43583eb0f8e422a435d05f06d2091457e40b987e602e41228c8481731b141228b5080071fec05c86791efe0b04001886b16be0fdc93081ef156a2b5c445935a90d719e47bf886b15af1d8c5ce486b8ff61efc1e18c7716062ad2001c0b9000621ac33b86791f163dfc160876315ae394a435c0b9000619e43838f9d1efe0b0433b8f8b0c7a33047cc84890ec62dca417c2f114751f062518b5080bb035c08040038f820dfc3e0825f0cf23dfc36287071f3a0b04651828719363d147c9805d0d0a32a4729882f01ca000c5a9482f8d0a017436282c11926295c001c3c3049e000c417886a995303ec6498a58994719e47bf86c505820a3c3fd8b5307860edc5568ca916911f0633c8f7f0d8a0b0492f8b5081731fec3f487c119460e1465640b588ae3672001c0b9000602d2656c2c1195a2e7463b87c7195e497c5af4caf95fa190431f87fb10060f0c1768ab514ca31140c8821501ae0b4410183ab1e920d3c08f831104d607646d280bd23ae462a656d25f058231f46424ca38f823dfa650c2e705c62c6264cc2e905d61b1c1728a5123a62c7264bc4571b29324e1798b52990b2c043e182ef23a62d8a63fc49516dd31f63628b5096372c6c52b82ef14852d465a982ef15e12c6e17882f315dd1f063fd87e9048a1f02584c79517352b5e2518b728f8319ec31e83270f820b0c16082ad1d1e42e484b8f031ff622a41878393204a2b5c3918111214e0bec2448b088f830c9c33d863d0ff6497c3e08b1b195a0bbc5ce8c770786324c55a4b1ba172425c781803b0ab22c6c46690a70dfa44b474784a316dd2c6e1778b010d8a2bc23e1cb0105e229a23e0cb5f16c61e1e3628b528e13119c85b8c7d0e123e9c122908907d61ffc3cb911b1aa2354c1f987fb0fd21ba463f82a920320b447f186fd04d22c3c58e8b1b16321f0c3e08787161a1fdc26b8b5098ff42241f587ff0f2e4d0c5b04c7d8cf23e9a384c4670e1209147d34ac388ae3e32457c0d705ad1c263fd87e908ce42dc320863d0e120aa463e8c9f1f563d6404a88a905a23d1c37e82d318fe2b0c1d18303192e22bc1708c84992f0aa47ac8c9f012a498499b93231b4609ac64c4c8590062c64498826b1b4600fc07c92f698ff0aa47ac8c9f012a1fec40182e905d60b9464b926103222c3408c8a47163a2c3c1d58f9b017a08543e4846504063e9458a86e70b8a17e42954c7d85520afc31e8cb51d9640641728cbd11511c2623390b70e123e9a5a8c90b0e191c263fd87e922361c245ce8c77061e0eac0f7819107ee2ad41e18b5e8e130c9c7988cad227618f43fd82ef05e21c247f1826b1c4a0c3c82c8b5107ee31f463f4b5194ae1bf406b8b5505ae2d447658b53023231be245910896a3044439188a901f60e4c88882fb09ae2c26a0688848e1332b41688ca3203231bc63f8b47072a4162233c46716121c145a882c1055a321433c8f6b1e9e09fc168828d0e113216584846716a20ab416087050ff61ffc3f48797190a3e0c7b58f4f0f1a09fc64e8b38990b09143ff8797055a0b0438283f3190a09fc58c8b3906ca1e345838fff02b20b441ae4c85855a0b043828feb05a23ecc1368cc496a31c141f98b5f16a219e46508f6b190a0a343fd8763173a31dc1e182d1188a2ad2642c67907e62d7c6508f6b0ff6200c57e826d1b263cdc8b4876318ee0bf46424ca18cf209fc57e828d0eba2e6c1b2825116852d4638283f316be1fec3ff87e90f2e2e745cd8b5107d631dc3e383c31eea2ad41228c4515fa0b441368fbe96a31c143508afd048a3e0c3c68f6a9613119c1f98b51161219dc33c8f8d1f02327c7b982a904fe0fac7ac82d1051a2c6438582eb1f3e116452380fb1b452c265a8846707e61ffc3cb8b091f023dcc7d582a904fe0fac3c68f5916363276168828c9613091464e82a90ff61fa41f98b09115e09fc65082d11fe52c263fd87e907e6190440182e905d60b945848c97148e0644622821501ae0a7c1018247226132ae83784591bb932763ff879707e642ec830878d04fe0914648cb3905d2) (ReplayFast.packedGroup 6 0x131c0428376898f000c0678707098e016a59ccb391f1929f67a982ad1f29131e64d832114fa200c01f817302d6141c263820301263362383c0cf06ee000c383805a951b2a741738bda8e0f0a1c31d870689db13b47c6470786421bf45468c57191211146478706951b1f0437e8321100600fc0e5816b04061b4c1698a8d197132663838c57087e3374276c2c31c950dde02d8003019e0c841bb8c9b09da03ec53ec7071263112462b47079c9a0b0c7ca44ed997a0dda1f7ca7d12620ba41758a4686ef0ddc00180cf00b6035c37e832107de03e4383806519d62b5422d84431f250fbe62b845b19110dde31e800300b6033c190869d14fa32a41c7837718ae326433b907902fe1e2c276437787de200c01f83770f8205ac1018cef81b6030a654ccb919fa322404a83cf2645326664c82c308a2392a64cc4511f1932267cf82c31ca12ce61568f50906b2f6c0f1c5a517ad02d605a845d089e365a05ac0b51f11033e41a805b019e18ec1478d09195103be2268e4c819f2ce4077883500b6000c31e863b19120fbc0f180cf19de0b444548095135e0f3c64c8cd29913000c07780d700b620d459c86fd1a0a499c3e0864110063224693805d0406012c65d4d2781fa33fe62b846122b133be6778281198b33fc7d340cfa35a017431e863b1a1622bc4d788a9019e0f446624d1f9b1a09b46d04d058c760b4468291c719d621b41708d159796136c5eb4b3981de20d402d8003266e2ce21a8c06d06a133a622c8f8c96731a7417282e90c76342c59c4c998096031a59ccb39044626bc58686c9019d2ce637e85030d3903be41a800300b603bc59c828f0dfa094c1688ad51a052ce668f8a7d149a2ce445987871a292ce668f8a7d07de326453e817f0dfa2a3467440ef906a000c02d8b39051e18ec1688cef01de341465c4c89864a19f259cc2e31a3e1ffc53e86fd164a349c28488b316421e1c0568c571caa32243f1879520f21e2c59c4d2785c605fc59a84e31b3a11847ce4d258f0e4a040624d1f997a1a7268acc5705024562685c63b1a130b44682cccd1a0733bc06782ad1eae11347a94d019eb20aac72a4cff855a3d5a67ecf9f19720b0c4548e5099f30ab47ad4cf581861b5e06d86d699e30f640624cef9b460ab46c74ced85860ab47224ceb85a232e2674c63b1b3a3e7465c844d05a226bc7c84cb99f3e0ab47aa4a8f99722a3c2698a8499730b9c26f8bca99531bf4147825305a22b5406782ad1eae3d5422f8d8e99431fec65447c183f21f0416b4a7d994224c452649fb8dfa140a4d7c6fd14f920ee06b86fd042a11c628181068687141c21d40d18446140a02dc00300b603441a18cb908e24b1c5af4471876227ec65c8821173620441f18073135e26cc32d86e9051a0214532820d0dfa09445bc8b430c32137c1b2876d1ee63dc41f688a1113220ec462847111e532e657e8821173632e45cd8afd0d423dc2672c7ff0f3527ee14a89fa959316945ca49fb95fa27ec5cd8cb91b2527ee3ff8ac917690d0e068800313f60d0c1bf83b116be0e1c5cd881106c21ba43ff808502d601f4532820d07da1bf44508b7915aa231406684df0b1e339425d434381a2000c02d834313f5339e1f780d706ee1c1a1a1c38115fa2d7c1768a650dfa2de457e87ff06862e6c0b5807915aa1a842c78f9319cb107c5c549fb870227ea671c011279d27ee1c289fa99c3171c3f349fb81a22d7c001832501a22bf41768a6501ae016c320863b100619f41b8821b00ba012c4fd8ccb1976080a66ecfa71f2a10fc7c64cd5a6762dc24fdc7fb100627ec66a825c99b707440624cd9838202fa66ac011199529f656a84310036037c53e92d3073e0b5a65ec6fd0a0d1c1e40188af02d6080c04e870686ef1fec401837722d11c1e65e88ae87170e2c52f435186a2097234eccd50e0e1a7266acfa70e163e7a669ccd31b2e10f46cc4cd38896115c7c24cd1a52a2bd2667c16b0b1d333626180710869332e04981c1018d32f61cf92d298ff141c453c21f0da5033e7d380cf1b451a763828f9c81a303448e780d100b6229c34e4c4f8b4a2d72466c5951709229e14a8821114e19dc466869b1f4e3e2c3838f9d19362b5e21e8f92914f229c14a867d119a29dc382878f1f5129de8aa878d1f5523360428c928d3b29dc001805b01a22084651869d1636086c3ff8f7106ce233253bcaef1636016c06880031042086c65187ff0d363dc41b288cd989e32fa453cf730e0a3dc2410c7ff0eba1e62368c24705de2d5420f8b58848f091c57940d18702000c02d832501a23e9c33e83850ff6200c58d80d706e2086c368805d02d645a410188af0f830e7c04e92d28da32c6c06b87071f3a18f431d804b19822d447cc848d1f46075c063801b012a097416b4343864a02e2123c41f15ed03463828fab01721e2c1c28ca2819f11347ca405b8006016c19091ce80b7091c3688ad700062d7c33c867b07621ffc1228321065a0c5457e87971736204465c86fd211641b477c901f16f215645c1805b07da22941048b9523462ad202dc03b0ab223344d789b30dd2228463f88c5109a04443918559007612e425a805b019e0344410883f114e24444428135124e29dc35682fa848f20d48e7883515ae1b440018cbd0cf21ffc3cb87070cf60914123832d062a328c1a187c1249632fc1b3836515dd)) (q (ReplayFast.packedGroup 6 0x32b2215c7fb10062f720dcc6fd16aa138440980d70dd21ffc10a80bb017a09645a88cbf0d8a178c3868909121e222447488c526ba184c5ac81e70dce2472090c0a50f86000c57e856526a61bf4579812108562d4494b8c9d153e06e4577876307aa215c57685f319c22be442388d5186110ae3e1800315fa15949a9812104461bf457980d70c7e18f43fd8803160210ac54f8c8d0f420f845a8912d25422be40ce85c50b864cf42f89003240d1e8657e88bd15de082411186fd15e6035c40a80a50c7e18f43fd880316a244b436292a1256a42d457c8aed0be206742e28203267a056c903442b9602088c9a986fd15e6035c320863b100602ec05e825916a21b1426b87a1085607041018cd919751e8611180d715de190431d83eb19024cac37384310da241da215c0d7017a02ec12c90ad01f6050c66441218dfa2bcc5778815014a2bec108812108562a7c44f87a111c621243568aed07aa3272215c0d70c8218ec4018215017602f412c8c9d03820f5c10181e599b24b4a090c6fd15e62bec2708aef042220544bf80a5046e089c32d87fb0dd22c040908a9f191a179c6128b3b11c2238c01c88c1109208f439f8c5310b62be40f581810306061457384b91032118c21585c50b864b0457b41218dfa2bcc2708aef0422035c40a80a50c8218fc31e87fb1006085405d80bd16a244b436285e30c26238c45c84ad0956102c2328af90cfa064c2e282030b8604842ae86e7240d06e63fd85c70bd633420dbc1b703ca06e245ec5ef15e115963e193370ac9227e3fd85c70bc233423d0c4e10c2633142f0876115e9159657e86fd15e62bbc40a8361014a1f0c001865b0c761ba411d8861120e29141d8832516162a7c10483ed1142226c44f884d117a24544858b5109ae338457683d516021b142f7870d0fa21f540dc84ad0d361e842b24ce18ff60e4c3568ce107c133162708613184a171c42b8b009617035c10a80bb03820f4c1a892d2948b291457d87c315fa32746428aef102a0d845858a9f191a08241f6889f12160e24651869b198a33ae11184d10da5331657788150dd232b663e870c96171f0c1118afd193a321406b8641100602ec05e8b510d8a0e2465191312656320434d90b684b3200c0b0932b04064b4c0c682590051291657e8c9d0dfa2bcc1b084e1148a2c2a64ec7fb28512c2e54f8aef190a32346568c24948b1f0c06b86411006085405d80bd028644c4101936723e11f0e0018c9d148a09843e182bd22520aec1688e5e8f871f0c37e8b1b14ca2de467883f324f20fe45ca821709c62ad41d88a65079a0f6c5a78b9d257e309248eccc509751f0e52286fd16360b941788a5b19d620bc1c083f324f20fe4531820509c20ec41e683db14aa1f0c0c387a50bce309495688e111c6223c42492d7123a314a522c6fd163633c41f9927907f2081410b8a44949b02ac5784a4587622c6c1e683db149a20bc58582bd05760bac5228a4b14a2204c9aa4b0b94862c2c57d8aed0f86179c61281870f4a238494991d5111e247496b4cf187022c6a675cceb07b22c6a675d25f1635331620e858e99530ae415e82bb1d210d463fd88030ffe0d4492b4b3b8bce30948d981b89617290c2728af2949b2bf45928a4d16762c2c5528b35057a138c3d285e72559327658d8cf11636322e93080c4905f322c172882e991728e41758a9e96370fbc58d8afd1916299253ed255237e0b5a067c43501be0b5a02dc0710dfa2b52001c003258e000c067805b14fa091464e837697470e6c19d4a7d99522e8c07d800300f6016c06782450c760a34675828d0dfa0b4421a8cc5088a29f25d1c05b019e000c1228ba299f30ba41758a7097471ffc14682d1198a2e8c3cd8791151a33be17482eb14f12e8e7b982ad1e9902060ca8080839700fc677803f108a0b5a001cca9019e016c00181cb239e0fbc3ff8ba318ae33f46768c9b193219dc3cb90790f1a3222676c0d7196f086c0824ba387de035c3ff86790f2e0c546448ced196e1f041ac821b200633e458382e106ce2e8a583cb1906ca2c1a67cc2e905ca16745894cb78ffe32da676c7ff0cf21e5c6448d0126861e2c1618e7e8397033c8e781ca94ef0ba417284dd161d072e001805b019e32a40e5803f0c82200c1f780fb01e603e46768a771a112ce613f82691e8929de1688ceb198a29dc33b8451167129de66287ff0f2e19f46448a770f1a33e2676c03f0c82200c7b982ad1e9a0b4468241cb8c761ffc67683f926a60f640e54d0b8ff6200c3ff916900ca4d3a676c3ef01f203cc01f8641100633b4684c8af1a0b1f0404a914699db1ffc18a8cb78ff6200c92591689953033c02d8ca9239e33b465b4d019d060b0c8464cb7996e0fbc02e822313f533f69a58f72996f040c1f7829305a209141bb4ca9819e32a41fc9353196d072e0f88049017e072c18a801b06b60972654c0cf195233b6122829499d341ac840870520fd337658784e1162d3366036825c997b32f46ed826d1b4d32f6140826b1f7532e610d84709953016c1f780d7019e000c320863b100632a410d81071a161f044d782031976012c6694cab9f4e33a46d14ca987de19043ff8049065a0c5410d924b19913246454809507a6031a644cc9105c20b945ed47078e0e0ab47f88db508b23fb2383ccab2111131e1e682a486ef33b468040cf819e) (ReplayFast.packedGroup 6 0x4bd42068ea08d5b0aec15e91290dfa046475b826105a61fec1748b0f161a135c2328ebd162a170c0688503193617c475692f5087a3a821a7c1210f86000c1a78b5f15fa09cc13086fd01ae2de45b7864101a2134c3568b950446041464d842b1716107c43688990b2a18a45c185ff0bfa2ad45ce888784120f0c492486d8dd2221c460935d096a2d0c232815910a22e421a7c6fd069e0bbc5aa87c301ae2d44090863d01a2086c03c810515aa140c21586d116b216543148b570be217f423a8b5b16c6119436290e881a304040688102869f1f0c090886d15f6035c111810500ba326c5a886fd15e610ac57b85950c522bd42f891a30bfa2be454f834f25422c02436c6230dfa035c2818cb6869f0ec41a746c191ae226a356c07915aa18ae21585658b322e2a215c7ff25d10d46592886d1d7a326c07f8ead083e400c597434f993a3232090c34f024109662b28dc083a310f470541218006048415382bd05721f0c31e863b04b2088c0e8827304c209d4356803f01f618ac2158c9103ae0d447f9442b9ffa0b447e441d18f860964111812100060a9c15e82b90c7610ac0e8928301f61b020e8c0d70c82200c0e8485783124c0c98c46c18d8222bc4d78095018e012c412c7a11c1610f46ff47a188ae112c86146c18c76092c1688ccd0d5a1596806844d203110ae11180d70dfa18f43fd88031ffa22a404a842b164a44b459090a908ca2ccc0ce85c30b8a0eac10185f102b614aa215c6fd0c7a1fec1748b0f085603ec6f7912d161a42a42328b15033a170c2fa80c70096119e22b909888571bf453b90ac84b3048437e8003054e0af43e1825908ce10ac2b2827704c20b8413a86ad01f61b0404a8d1520291b0601f8fe30c821fec401916906e2342a356cdc105a236ba2b2c0030f86048412c846708561bf415c80a5044e196c3748b19164a266459a8aa50422205c59085e509aa184c471884926c606dc0da8039189607ac0c1885b15ce108c40c442b8dfa0af415c80a5046e18f43fd82e905ca10ac58b8aa11026082c8968b0d0bca184c471884911721cfc0da84ad162a060420585c30cfa1cec3f18ae31639119e06b86fd054e0af415c8ffd05a202547e4826108ce031c01f847088cf03f4856886d08570ba466e42598f86048406b8003054e0af415c86411006085405d80bd04b210ac0e8c1c103ae07444788202885702f410a80d70c8218fc31e87fb10063ff4454932b03220eac08f918b00c620ea1a8c0c7199602541a888ae824304841a7d3370f850d1e1fb8ce726a5061643a8ab68243000c09082730f8608dc1a381850446364c0f2c0fb0da506161a38003024209cc3e1818516be2e5410888170dfa2de40f28bdd076206e447641e596be1bf45bc826104e62e7444f83b1114a228447488bd01ae190431d8803042a02ec05e81c103ae080c12c8b6f19b2178c7dc418584c209dc13980a505de2d7437e881316aa13841a783b1030a29140dcc0d70c8218ec4018215017602f40e083d7040609640f2418587621bf45aa84e110260294320865b0dd22d8c0dc8aab0416309459d88e111c6239c01c88c11092242c120873f18a61c3442d81eb030a1b1436088b125fd0d3e17786fd16aa1384409826104ee09cc32086e912fe2d8c0dc856515550d1e001812104ea098413987c30f4210ac1a3891d10ae2d7c55a820907621bf45bc89b3014a089c32d8b9d124a228444c884d16de17bc9b181b7036a00e40f581e90306090442d8819084620921a3cc9d0f8610ac0908b5f01ae1e84111800304c209cc05287fb10062e742338ab504120f0c492889d114222244268cb30bde1ab40da8b4f03d206041d5820305ee0d3c1a38b4288cf10ac09086fd0f86035c3d08223000609d411b86410c7a200c05d80bd196644b423381c3228d119e11187fb0c5603ec2338c77032228ac1d54467a6ae37942468dea88571e84001812104ea09843e182ef19d610ac48e846710af088c31e863b0ec60f5442b88a90be622bc1a88093199600540cf446795560ec437e8b55044618ec5b183e116a21b149508b5b033a0d447ed80fb1b5d10ae2158c9d190910ae3e18003024209dc3d082ef19d6088c13a826104e608dc2338aab05de1bf45aa863d12120ef45a3842b01f633045a886c51b5e383c168846513de2d6a215d1c708563f62484d28301f631f49ab446790121bf45aa80d70c8218f440186e9017602f412c8b51225a32fc36284d70e1a2424444935d16b21b9c10181c30326119a3d0c003024209cc3e187a116162d7c5ca8211102e1bf45bc8bdd07622474476c3ed156a228447488ed0ff6171c2f087e70ec22e0a5eec7fb0fd21d843aa8b830b422e6a585c0a505de2d7437e881316aa13844bf83b1123a2916555820b16a2179430988e310921ce40c383d5168d25fe3fd87e90ec21d545ab85a119451e86001812104c209cc3e187a116be2e545ce8211102e1bf45bc889f07620fb445088e9123a22f655a88bd1849247631d8b0a913f1bf45bc881704222e74320889f156a0f0c2f383ed114223a4476c613117b13545b7489f8dfa2de406b881704222e744018215017602f412c8cb3168613542f1861311ca23b444488a326ba22945c58c770dce4caa3d0c26104ee09cc32082ef16ba2d8c0dc8aab0dd21bf45aa84e11026159661288e71216))) (q (q (ReplayFast.packedGroup 6 0x3e1413b90c089bb103445f82771f0906e600186710ffe1e5406884dd06a2242c0dc89318dfa31fa485c085151a078e0f182e70b4a2a6226ec35101a2000c33887ff010a1bf43ca8b9b0b4a31fc5ca4351800619c43ff879509ba0ba41a886fd05de18ec0688c8f194616742158af689bb0d4437e80d10006137417286710c761ffc647842b162616744d947a7881a107c7c290bf057603ec74a44dd8ce21ffc3ca863b191e328c215859d16b10d4600186710ffe06e41a882e90f4e0d440dc84dd01a113de94b86e289bb0bcc17486fd0c761ffc647859d25d2297a1a8c0030ce21ffc3ca81b90dfa13dc00186e30a0e4aa4062835105d633bc5378a6d147a1a6c26e80af1d750d46062835116a6295c6498aab0d3602ac75d48ed89ba13a45b248bfa1a23e2c07d82bb1d3d213e20685eb1d3913de00186710ffe13dc0dc884f0f2a33ba427c2eb05d2169453a44f7800619c40dc84f6907709441b7828c89ef1ffc27b86a50b4a1e9a27bc7ff16ba169464983910f2d06e604280d0830316945b640d1800619cc33a86710d7e1ffc0688b1b01ae13dc41d89310446471c02e84d10dc6029447682e1164206e455289b3077e08241708803102224cc59485eb121622fc42788a3036a06041f641b98c861fec30081b891db1ffc57e8b6f16121a8449988ed170524c6068891d163506060c09145160d247637e890981ae32e241dc4f701a22c6c00186730cea19c43ff8b5f163220ec11186e3178a26cc3508933179e23b6206889f9f1609d46fe483b8006227c27b86fd1a2a13dc0688b5f1912000c58c86fd0cea1a84281893089ef034458d80030ce21ffc47684f704461b8c3ca82e905de247465144f781a21bf427b8b1b000619cc31d883b13f6040c21d86d7018e004421a48ed81a22c6c00186710ffe242417288ed0dc626bc4d9c795191126be11189330b462c42476c0030ce21ffc3ca88ec9213000c33887ff0f2a24224ccc40d218124260688b1b000623b411189090dc525fe10583b9251506e60dc87ea92633e7413a8e1289ef0b4400186710ffe1e540688b1b000613dc17482ef1946169457d82230dc6247649985a315e913de0688b1b000619cc33a88ed04461b8c48482e519122c3434d893309ee2c42485c40d0bd612b2484cca31266168c5ab48ed81a223b417288f19912169458b48ed989e328a46fc817251e229244fc671017113de2069005054e3e2a068c0030cea1f0a001c64301a2000c04284f691174db403b44f78c8613da43ec44d2019219e1d18202906f13f4941478d970e178c5b3470b8246080a34ac4492185137e83e8e811cea122473c4423971e1b145b444218a9a0a3e244891e849f06740ca852c8243112c86040038dfa000c0688121046e093c15e912905760b4431d8c57051e323c2248eac871705941ae424f8a0e093a16acd5f1cca1134734424f80060344090838b049e29945bc84df0c76097c11b865b09ee323c210828d0846313442d885d2286219c40d82d517de1a8c0b986d31591108e75384491d75108631d8c8f04be196c1688251050e2d0c2118c4d10b6217c42e914310ce21f440d8bab05aa0bd47f784212011108e3ff8ea71d7639ec21f8e990cee1e5c75f878d17350e2e1278a6516f2137c283838a88430d9434086a2871718ec888888b191e1124877424fa58e093a16ac63b191e43b45d5901305a20b547ec424f8716093c37e82bb057a08dc31d8c8f12623ab2127c4210e0a18ec1c586fd191e0d4441b825f0cb61a542118c4d10b6219c2838fd9049e43b2211c7050dfa0d4421146958e0a1bf41a8825f05a2227a211c5071d75108631d838b0dfa323c1a8883704be108433b870b050e141c75e91111fb643bc28986950846502442d470b8ffe1e5c9a18c92884318ec1c586fd191e0d44283870a849f108c210824e91af4064803843f201921b67658ea1087e3ab2385c70b222210fc877438b846e21b41c591288cfb1d8c33e48bd85e62962436c6fd06a2097c11b865b051e0b444368705113f141c75d9013189a47345d5486d8dfa08dc147825315aa141c70a9111089a43ba41bcb5505e6296a090c12126620312410ce2521c2110487a470ba1a61c2c87042d3a75a217a090c6fd0a0e190400180d1024221b441b82b9057a0a9c03e88210dfa2a3c1694837854e0af411b86fd0a0e1bf4547883690db048437e8003054e0af415c80d1046e190417482eb14de1374436807d1042141c169c03f100642b480a809505a6237c8a3486d8dfa29bc26e8507106f40541c5c2d1051d048605286e90ffe13dc039812116be299410686fd16f2033426f80f1106e230425d841d083e4ba45c5412189ee034400187ff0dfa0e2c03e8ad508de141c0904821807e024c9199322824308dc090828c869f44d407842d58d0a35d2090c12119d20b54168807d0dfa0d4401f825f0c82196c410823b1926216c34d8365228643b48098b55083e0d3c5ac9323042646e21c5c6fd0ffe0e4403e816b19262b542c7859d07151f0e1c282948d5b16745c544f781a2000c11b8295070a03421a8c4f709ba296a1a7c87f0112025c14d86ab21f9048659e82f314a503463e1933702421f0c00187fb069e0af489482bb19520b4416986fd0f82397c08c82611d6e1ab45908b2508ca2ccc2e186fd164203441a885f11652) (ReplayFast.packedGroup 6 0xe1437a8c1d05260a54411824308361bf437b82d10dc21c1c2ce8c23182630d420f840d21860ab4800470785d230f45d483650e0d2f562388085258e2ed437a8bcd979a16742ca8bd0979b2f542d18bcc990b16745e94ae3a2622b8c0144a738b3a29ca640c21302860e1490781dd010601f40c6818f005208bc11a833498ff06ec0634c7d968e15d263bc9df13a613544ea4be797ce3df41548f5498a707e41d74c4b879a476a451c1f111452fbe895938297270dfc1f94b8d8de611ba5bfc00308dd2dd664c82bb10d92d961568f4e91cb4d2c9a4434b8416184c47288e3111221241a581e90e71266e5b289e305c2266a5b2c2e505d22622417c233046208d499040d1905e0342599d37915f50dee0ac837b249605d418d829495fb107c51586a11c112b265648b970b3e2e12564c5a315912b8e09d8174851708c4117828a959316945c049b996ea2d9c2328b7e879350441e44931a37a03240218102924b07f408348a383fa041228ec51d0b191be60f783f68deb0e145ee46ad8be218a22cbc6af0dbd15960c883d305fa0eaa1acc231046a0d62292c7fb2441148661483bd030e4c5a237c6af0dc1108e37c86f48723000c3798565072226c44da91fd0846148437989b1136a47f437e86fb0ffe2e6c5b286ac884715941c880030de626c44da91fd0ffe2b8c1c884230de62e6c2cb8b828847108c06b86f30aca1bf40429267176a140a211c6fd0de60e445bc8619000626c44da91fd0aca1ffc53280cd08464b1c2378b5f16860f8c1068afd1716054c2908b9b06ca166c5ca821f0c5224cc8d185f1173a2ad45c883c3124a0624a0d45218ffe312a211c6f3072229945c1842307221bcc2b285250ffe000c4d889b50a41149637e86f307222de40668003136226d48fe85650dee1fec37487ff17364b1c2378b5f16860d9410688110eda14942cbc59717151b4e18283aa8a4b087c36984d107c618648fa92e90a4a1cac20e8b910976231c46188a30fee0fb43d183b116662e72410cab507862e72211c6f307222e0c2cf8b948723108c2b286f70df6000c3ff893101ae2c1c042839102f6050c41049ad9e4e14d4787482195c6196495d86a580320094063452195c647f2211c6a50aca1bcc37b86fb0dfa000c49880d7160e088c56486290dc226b42fe85210d36167495d8085176a45842188423104126b65da88cc8a431bcc37b86e10df61bf45bd89b9135a2dc45c68cd523462e7c5b08ab707864a842f78b930be2148485a819d07c12f8689891b6971b4dec65049318d4a1bcc4984b0ba5d2323c60e499f83221702180c36f06011a962b28ac9133e2d74352847181ae1bcc37e8470933f159437b86fb00061ffc4cf8b070b3e16942cc8b8d17c22c2c4d4839117de47f25c6cb85135a2bf45c6430184a20c024cfcac90aca1bdc37d80030ffe267c2cf85a5196a324c625c39117df1d343cc4471843602142384be182b64e725eec14b02f50c06180835897af1ffc571c3870e9e1e5a4cfcae305e6267c4d0865896cb14740b1c58d0b12058c21a4b51881210142c44b47846a102439b865895934b1c2b2437586ea4c14128915e87eb0dfc1fa49ad936e26e432c46d1935626b432c45658de6000c3ff87a716362c1c36889b523fa15945ca8bb517162b245cd87950e9a16545c14ac98de61b443d38b1b000615945ca8bb50d59159637985650de62c1c4da91fd16ca26662d28b9a8da31bcc3d38b1b0436000c37d86f70dfa2d1c5da843115921b44177869f0dc22d4487a86c516c624cc4cc8b5695931bcc3d38b1b168e2ed456487ff15ee2c843ca874d0b2a2bd24ccc41313312ed610d80d70df61bf43ff900325d218a464784350202004400d8b898386031a5a3cac90f4e2d1c1778b5d17122d845b2859916b12e263d38b4705de313a5a3cac915f62d1c5b2859915ed2d963ff815b0f2a1cac2c64b4795f61e9c2d28ca295931bcc3d38b1b160e1bdc37d80031592196417789a0966b05641be919e96671b843f44b2986e61e62590caff0b3a2bda58acb15172e16645c64b158b4a16745c448cd962a16744664b1596fa168c5c64b0b9712167c5be4b0989a62dba353c69b0d4d2c1e1198231115d2bf628e91f4907b20f40784ae3928224fc32c4ac992fa26048fe4aa580061b82548ca9117692a662ce8a5e80071bcc0014a8f87121e5a2eec5dd0bbe2dca546c5c503ee164253bc7a303121f3c495c92b036529be23287a326324dbc4944a4584ee09846d64a4194823e741308fd8948309dc1368f4094570a0413582751e890dde894837693f702ac1e18be0936717ec95249afa4fa03c2485c2fd22f1000e3d38002917f17940558eb88f4f0e048e7462b8dae4b4a068c0d1154913763ff83830f2d0d4691e86128373094414640d1956a0b8c520400383721bf458d835101a2000c33986750c76323c26e862b04461b8c45f82e1164a2c84215893309a62cbc3d38b28917f000c0dc8b1b0c561b8c111863b01a21bf464783510ce619d457e8b7916de10ac49988be8c57137431d80d103721bf464783510c560b8459a842b0b322cba315c63b01a21bf464783510c562e5226ec63b01a206e437e8c8f16360d4400186730cea2d7c58c8bcb043610ac5e9841f12162f5c3718bc51266134c26e8bce921710ac2cc8bd2917f2e0c5c5840d083e)) (q (ReplayFast.packedGroup 6 0x1d6c3a686589ad7159c9e0419b833635aa6a2c03f1a8936060ad8d7f842605da6bcd3030f9d35d60ce87bb075535ce1c783f29aa3101c3388d509ad7065c0144d5b871205ea6abd38d02051ede0ce92c88f671ecc3db86589aab1bc48a44d53882e15ca6a8c6b30cb1353e0e992b69a9b157c90e4d4b84be08ea6a2c0970051047608e80289a871dd48fa4d3f8b7214b4294877925d134f603c919e9a6b1f1c33286ce91bf084446f453d8086019429e4d338eee2012695c5010e2d34a60508d6a9a4f13fc06b915b1a1701c46854d1f87be1fba68ad001200a11346dc4d0b8d1e10d267cc6f324d2476c93c836d06fe0f6c1e68d0719d6330c67c4d098efa163a682c3a126391ca6379915b0e520b62448c18725ae22449bf4d038cda4e42680c187262e4b5a67ecf2d1e1e121c78d4cf985b20b6c678c0df04b933ae00d80db04ba456a674c11919ba11e2673c7330e5e2012670c779100a1ccc2c84cdd81b60b6a394c0db05491c9e3948727100933563d883ae827f04fc0a692508ee31dcc3b8865899a30e0c8f14ccfa4b21dc43a58796999b142c9844ccb89f646ba664c66b11b61c8c6014c4587a63112662c68b100929ce41182dd0dfa29ca0c7c14102724944101818f23e5330639a802924a2019416e4cbf84c209cc7dd4cbb84620b7a0bac15902e932e601c9191179f458c09643078ca61954183802895271cac2934a7194e22f3c17982e7170529c65498a70953b2a741738b9a95272a4c1748a5c979f2d5c67c8bce97b72d846778bda996f165450a4cb58c8e0d1a44ec3350e5a0c2a444c63b27d90d26033808684731ac436f41e9913a2264444888f03d20d22028c051025d04de07482bb047201da098c137000a04c2487c1f322b51c3623286eb10121b142eb87a30e1a243c44b88c50b6607ac25c4ac182260444816492b92562b02659d06708aa41fa62dc66522ed31360198c5a948b1c3c5224c238cde308a28ec7790a390c063bd83009267087c49949b38cd23132214d3b3085118563d789b287171e041c545ab8c2a16aa0f6c61503d9228e45193888987130c56a4caf866a1f8419d4cad8fca1f7c19f4ca99d5e11fe23f8495093a120c74b4c1f9f7242141338f6e97d3010c58246b7943e28a42878a12890b1adc23a447f88fe121424b90ce88ff3a8423f8eb689b7136c85f844921a1136e22a843d21d9134e60f912309a6136c5f44ca380ce2b52650c43d08aa113c8764bb19762491c2a785351e51307e8918c0d09a7448c27384d3183d3276339938c985b17642f28c2c9937151474d4c7d9f823ddc1339096960b19d4064427b86ca2c12138cc7d04e209ec1328fe09933156c9d442b7856e0acc73342b79ca20adc7aa4c9395de2bfc1b28aea9843135c6104c91924a467a646c21b191324940bb4c859eee122c7bd4c7d9b56367c1338e1e948b19cc23742719f4609c47a14a2b9456291468f4239905608e261ec36906ce2cf261ac21b02ed0d3619f834d0679308e33386611f4d304e33186690cde43825f7cbef1afa360c2a08d8a97df2fbc2ac85431c392fbe70085451bf12f6600a942297ab1c843a34b318b3a168c5064b2d8ffe2cc40f1447188e216742d28b2c96631d643ca445388a637b46f084511bcd114e229845f08b2424a229d09708a642aa589c23516252c2639b8b3091db23b45848b7897a7173c5f84bb9845e090c0144ae9a67a14a255ccd6d1d3e1104755492b92560edc1e18ab892572ee41da8ae8824f049c2ba47d18f4a061c28dc92b0fa10e5e28d860a814707dc0fe80a3226107a60f48396976b083c5da492d9d92432c49684a50942433a5dac0ab0bca4a1a5d6cbef25ad2ea68b08a9696272c4c014434f869e184a5c4d22f01e12cee898817c9663049c2964b2f82560cea573c80b15cd2c6608e856e951b1fec3ff8a8c9627200c08f870a8103066404043ed90220fb2560cac1175a0ef45ec4b0f8eca1d4c2934b0b8eca1faa21cc68708712bf62458f0e952f2a5c22a84611bc12a5e84b84571bd929ce3438430924b07c4657491d83e22492484c72d18f920d6383883514611c1e2d28706906b166451047078b3a286a350c20b167510ae35b847883cb024c048820283c707940f183910de61e9c1f7434780d610d20f2c1e3072207941f486a10de632241c886f305d20b8437e834700f22b5421546a1872207941f481e30de63224379839105c20ba437e8909176a0d1e2ce8b2e83cb086c0f18391000620d4383807f00f2032437e86f3176a0d1c56a8c8903ca0e44001846f18ae29cc3508b1891e3024c5c44707906a078c00186f30dee2ed438386e1266e1bf437d843103c61bcc1c88c8914e6096458c8bcb17a60b4457e483583c620d437f839105ca086c48e834711e1247641a86ff123929ce1728b0f16261a6c20f8f93057a43d241ac6f3266e20d212ccd03054e0af412c4707843646f402e4471966e1664598437b991e333a0f1c6f3072211c4174837b05ce2a743ff86fd03c61bec1c28b0b0b3a2a5a238c37b258e0e442388cef0ffe0bac37e838503c61bec5858a7288e30e140f186f3258e2f6c37e86fb0ffe2c2c64241e387221bcc963837b08e20b9c17481e3153911c6963837b072211c41758a750b4a33ba238d2c70de620d21bdc6f30722000c3ff821b010a11c41bd8bd505d2) (q (ReplayFast.packedGroup 6 0x3e2a40dc27704c23f2a3b6c76d04ee09847ea476d9f3209b479f470d84da394a351c1f305b90bfe17f91788d072d34061468183463cdc1368f708c73078c38b456795e22d4c1768a58834709dc65f410f8346043c09a45238ffe1c5a086c10d276d0a761ca8bb705391466661809905b913063ba879a897b035c16e447ba86a1052208c0d90de213fc8a442f589ae1c3215bc6b5115109361f3876d11ed08a60ac8cd882531ee41d7400f801e128c35f849120521294817849d205604a417a801b056e08a481380a11fce11346e38173203a10441268fb08453189c25e84c304510ade00784a3092240a417a80a11fce04a42608dc7056e3ec402b8522856f003c25181290982371c2489029093a40ac15b847a89831244251800f205204a424e902b098210447d844c18252003c251849120520bd404f809b19be080c0b5901d014209347f3447b889a409a200c67901910bd600784a308f63ec4094849d2056124481482f51b8e015c2268523204e4f247f342f5801e128c23d8fb1092240a4094849d205610042898f5d0a320a2480e824d1fce04642609150849b09b438282c30d0619745d5886f10d2206c43d824d0d460d9417a44018252128c24e800f20561244814885b22862eac7f393c908011466094800f094611ec2489029080e1274815822f0086159c014808702aa14622b3c00f09463ec4248902900aa01842918fe722a20462291c26d175621bc4348abc8a33101c07b8851047d11ee09484910946003c814849d082240aa23cc20302e60d6a208c2b70803112481342b7897a342a11fcd29249211da094c4a3001e40c2075c09b098211da053c57d204d022e29b9032801f1294248800f014e03ac225808a81d703ac779856920a9029e224808b801e127424884a50116029c02c904b278e3bba053ceeb278e40e2045d043278e3bb202cd425097a22d4008801327be10d2007c49d0922003c0098059011622d481d904d284a4112045c4a50922127411f800f002601640538531006602949fe88b50cee1004050808b284a413c7b182b70251022e298808b08f63d7a200c0330a323d82094c78b0e42340a053c8b5014e156c81b9049284a4102053c1292095016602c93fd08010166053823f00b2156c164844912424142200c0a70cca08fc02c855b07fa003c29884911eca3d8408987210afa028428b8f4b119608ac35586390d023d9a053c23f00b2159c224905a80b312942249054801f08fc24e8491094a029c3228411001e156c821904b0802148a007c0a70c8a124402c800f208211e481b84018802453a23cc44b0821003e20880a70c7a191411f8491094a003c45a80110896022c21a84bd2086159c823408ba072159c81e400f8822044c053823f0a6200cc248872118c611e49fe8f611ebe1aec7a5822b0116003a23cc63d0c8a4ff445a8f610803004425e843480b308fc298849d2092044c63193fd1ec5003e20080590afa003c4678516882308fc25280a70c7a10442ad8567271a372c02788b488234e346e640a7847e12940538411271a11e46e6855b1b9511e6208823f188e156c2528491093a39948208479097a112c81b4c47894a124424e84111cca410c23c84bd0a451046053849d092212942089043209611e49c684bd1b9a148e2259038882308fc0898531093a4ff42088c631ec5104611f856727fa029c45a804f08961244208942d208e366c81e44119ec2366c7af40a7893a124433b80a7208e413c82d94251ccd029e11f849d092212940538e650822156c82a8449025110468209051284a3722094d043284a40e2053c403047e104432181290052015433d8531093a12440538f611ec6509473040a7822610040198227188e31a4053885a825308fc33b867b0c7614c40198491094a148c09490411ec2411428cd04708f71c84164878b1a0504a600e810b025611ec2d3812902be10dc730851920b6399e224903c9cc33d9c2248f5e8a33311c42d88c90a3241446e4c449206d148e2ad852308f6410a11fc23f002a105211fce691b92398403993a902561afc05284132782105411f846120a137267358e671cc212446e48461208939ae73084a508c24152734ce67092212942a885391cd239ac6e493c1208d39ae9e090569cd34f048294e678c7e104a732d04b207e2ddc8244e61892212940754dc98b6a14b2075c41325ea105431e8dcd1b92004c0758b771b95397e12882dc9cb70ad436a913d23dd39560c383bd0369215e2ed88569ca3187c9724e2586da097270ec3cd17253856398830a9c0b18fc36e4ded8cea0a526eed27917f60fda08ec04102391b4e3da86d2976b13bc5da4dd181ae22bc16d82030df633626e2c1f703b136d63ac879c93a3274c4e88028892f36d424b84a3222136d6870849d21a136ce32886430dc936c60828daf83fa05e2330c6670cc219ac88d4dab8a6a153476240b1806a09049cc80b09b53194432186dc9b4f193c32086dc9b4b18ec21b4cbb846632ea385c15d0e161ddc1ad435785fe0d5a6cfd2ed03b1367691b8712816703a405940b7806606a405b4b3f967e2d4c1b28b709b3712f423c49ad935a153c29c90d69b331aac36a45338cda14cc5ea4d93808e4fc26c6c1130a8a146639085189b0700f401d8ed0832f141467c85068253065c094475b832608642fa81dc8e9b) (ReplayFast.packedGroup 6 0x10242df85bd03f21fec16d43d1804a193c3fd87b1032f0a9416d4151832e0544320864f095612cc370801f0c92129c2c883d109520fcc1fb9395121d1646013801f004a193c3248729054a067c12e926d03e608040fe83f906a6495a253c0250c9e1ec43ee82a5094e0fda259c407081250aa255c6410c9e1b920cbc1510806101c496898b05c6268a0a8cebd0806101c0a881970c82193c1fa86e4894f07cc9364197925a27dc37981970e2905460a886ff0c82193c37084a689530f4437c920a894f100c203892d07ea27f20a8c6ff0c82193c20184070f7e1b7c49682eb134503c607886f31ddd03c675e89d51292101c20489d301e2270c3db84aa81e3129c4ef89491d7a27544e980f102a2279c25489671dce12ae4ed84651d0222ec2018405080e3a9474b843f1d6912a64e98949004a100c00c81a101560304427893313ad054607884a713be252475e89d513a6009400c84070f4a4a044b380c1040e02ac2f783bd146a3acc4238465111e1f2c2df89da81e3129c4ef89491d7a27544e98403080a101c204815113ce03c410389671dce17fc4ed89d708ca0f9620690bd083e350c4ec41519292274c01284030032101c30085f30bfa259c06089db13ae02ac232840d1d2d03c62e383e51d7a275426c80cd0c32101420384090f4a12a44b380ab030e0ef44488a35052e211c425888f11aa209c41c8c3102a203c44ed87cb05b217143fc859113b2054c4de825100ea2622254c5c707ca3af44ea84d9019a186420284091dce276c2328c310316236446e88291186054425b858b11cd129e4a48ebd13aa274c26c86530c82100c20284070812083c45f85c70956276c3db89c3094e12a44f3880b0f4a184c4718849122a203c25988b713ca28d44b385f913ae1d9c39e87cd0912431251ac0ab1ca922de7778ebd13aa22fc2e3894913a6136410784a913ce202c30988e3122a238420484070956276c3db89c3019a186445b89bd1da2102420387b713860f940a988270b26061c4eb85f912cd22de3bb88b6901f22fc2e389491d7a27544e984d9041e12a44f3880b0c26238420484070956276c3db89c3019a18645739385101e239e20f89d8916f22dc35f9268916f1e943e6873b1651203e3b48b508953102420384ab13b61edc4e1861d117e171c4a4820f1d7a27544e984d9019a2ffc3d785f712ce20142e289d70156061c0f781f709522794407834f22ba01cc095817689531dd42c989d8894f12ac4ed88bf0b8e25241078ebd13aa274c26c80cd004a00642038409116e129c2548a351016239a51ac9491d7a27544e984d9117e171c066820f116e129c2548613069e238446084411469239e4f38bff0bee03044eb85351d61129e75e89d5129203344e984d9041e22fc2e388b70956276c3118403080e029405589670bf2275c25386bf1e3d129e20684a6895722fc2e38949041e3af44ea89d309b203342328f270d7e22dc25588bb815a268245bc8b7117623044738cf709713c9e75e89d30c46100c2038e811e3f14146544e81804a006406148bf8c463af44ea85051292274c26c80250032101c87c89db1d02259c06088be9ddf278c4a482eb13413b9e2fa8e809dab277c76a85a513c93b562cc8ed19d5e2762764c027003e009400c8ebf88ca274275ec6fd080a101c75cc0e3099d3abe3ba8b509d4f10142048d4382b6162a518c4090b3e168c2ca8a311a86286a740c1930b7d39ae071914c9c9f084c0a181dc999b122c4f64ba38c76191c6ce4217842e0f640ee4b1797460cfa525cb171495131e2d28afe88f3084c9954349869249a42634349898e33bc21383490c8a1a2c3478729232a341a1a6caab05da28ea1a4cad5098e33bc2138c8f261a038c92490c70d6a393c0b28349054a0d341cd839f08f10d366479249261a431c7278ad501c6131c6778735069205945f48405199a05c42c68e810699333635a890b05492cde54182ed17852c9e6668b370b462c9a666c5a50b3e2caa56ac823261a35da1a4c427080a004c7358348898f109c20284c7261a038c92486fd1046431c7358b1b080a109c263930d01c6208c37e90c7249239ac1b8890b24f23332263c067086a342c56a86451d3a0b6406d80d716360e0426383f29cd7059473591669d3b4c3456a82dc9d331f6c4024397872e183a740c72b1cf719c45274e6b843601fc101933d013a3302734c75d0f39399e673852c9ccb4e1c6474e6189fe1c62727c68b0f024f0a6e6c7dd1a0d041606c84ff0209372e0ad93889b934b0c3054b398bce082c95646818d02393c01b8f868d0300d401e8e968347068c59c86809b3716dc3de476d90361db4245870d9b3609843864d9b9cba09dc7214cef8de2328a66fc6af0d62201258bc2e7162d32fe395833c8d471a8c1fb4c699636078c25e4c47859e4bac6614a7986e2473a527d1fd0cb21ad416d486794f2293c1708a6686ab0d544334bdb8d5e1ad494c442ba61a10ac5ed4c2385461bdc94c4bdb82320b625dbc72b0a591d566098c231f1a19747c5474b8e961d5432c4bab83e60b6a581c13b02f12af6109818f02f12a765ed8a9d19de2c0a47bd0690a6e41c22a4cf110a923c2a465c5a7282d125e24b8ecb092e232c75d487b892a21ea465c497092a3a7a43dc483219921be307860b0b6a15d2434c0030b2d206e40d8f3b04da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f3a2d9c1a5004e16642d945bfa19215f485e45bd880a101c2048f8f0afa3e5a2d7c403080a10242d745b3880610142038409144a1edc2fb89cb13ea28cc1de84b50aca122c2d7d0950afa423a0d2c1a50b5e3af450245af834a3a9c2cc85919d7a28022b2c40508123a1c2be8e8c89af0f0c51b875f02960e2419f41a58b4e068475380270b8e182c18b8a1b13ea007c23284b50ca619043278649034912d62028407081242742be90a4862f100c2048317096a27e218bc01f09aa11941058189102e184c47088d509ae230418b44d78806102451084b58eae12aa18bc5b30b5e1fd42be84b484e70efc4d441b388ca46d20d2c3bf0da1032e20384092482029c4e487b71431029e10481890365022e3d1880d0f9d001648880050c21009e013808b0196052c18b8ea7141a029c20284070812167421e90351ebe40dc737903d0cde1c849358c48814f100c2028409014e40b2013c0cb158a009c19d808b134e0e1400f82e1131d009e562808b004a193c01383d5054a09ca013c30d0ca6009c2038409034a1014204933f02b228340bc821f099316645084273861a32b41bb89a6834b0c2c3db83d30c19032e0458331064a0c6420184090992032c2be84d71eba39b4774901d006a2b040d2883f1192145c3198273272d135e264843d0197100c2028407206a409c7af8eeb1cde360c33780cb23c20692264c403080a1024816843d206d022e204808b0a6a153c264833106323bc2264c08b0a9a14d4201840917620c5c829408b880610242648bb1062e100c204808b20591326201840906620c647748539205912ce08a82fb872a0bec89b91ee8957052c2ba44a7807a150429943e583ae46621e8c1b7040e2e221ddc40908060dfe0a5857086eb2cb494c42e58dd6093675e89e8832f050c0ec4151828626b2078c405080e1bc427d84c8803f100c202840708123af40788151049a4cdc4ea896713ce065c4f1880906ea007c4e187a513a6369c2f786c52542135c5d689db16720a5c4ef84a7253217c454689d713b2103420f90c2803f0dd412680f102a24cdc4f3819713c63af44ea8967004e007c0128019080e10243db82e513b50dd60788151049a4cdc4f38967078a2682172d2a113a1093607893371daa03c411186291d7a27544e9822513b611942fe89d713a627542018405080e10241f242258be612ca0cbc0f1266e065a0a8cebd01e24cdc4ea80d70c8200943278407081226840a8824d13ce0b9437992911cbe34ac15289d30dca493c4ef8c770f6e1b2c11285e31016276c1d88a6e85cb03c40a880d7004a0b9412884bd25a61fec2b242e581e24cdc4cd89a0849b1904327824d0dc203c406b83d102a2009432782e4849b03c406b83d102a20094327824d05cb4a442b282a4849b3af4078933713aa274c0a889a101ae00944f186c9049a0f5c4cd825125a50546078933702a2065e3798d2b1da905460a880f1266e268475e89d50c82193c4f1819713a61b84364824d880e18544ed89a113a6119426b90fd2152100c20390cf080a43a415f8eb701f61104707419781e24cdc4f181510c82193c4f386df01e24cdc75e89d513421b1c2018405080e10240cb83bb13861edc4ed89d308ca0bd4874843f219d065e07893371d7a2754012864f080e1024854824d054a4a643fd86c3032d093675e80f1266e2754013801f004a006420384090f6e3afc4ed4225934200943278407081208947c090a9054e09347fe4225880e102415c83bb1f3608944e1424d854a08963db81979d92276a0a8c0f101ae007c012864902a209741e992d282a30094327815107a60a920a8c0f1266e4a643ff929113c62684320864f165a279c36f86c703c60e1c3cb840308121d7c19889ad13ad03c60788151049a0b941a0801f0c9208940cb825d22b607cc99a41978de60094327837f1c3a065c1fc4225844a4cc44ba82eb12c5065e0f9819685cb03c412682e526622592172ca7901e109ae1a9825c849b03c40a8824d258e089417281a1004a006405f85c704d602ac4d1426b9302493c75e89a5019a26ec10386530c82193c32482f1136a33e436884e310160d3c13582751c8629e432b42e5844a3af41728cf9258e0dd4171899486eb171c1ba82e313190dd6054820709c60b8c2038409133a0f1461288e31092395439f89850f6e2642172d2c70342009400c80bf249e190432786df004a101c2048377054a1edc62581a10c15093693b80f0844b09344ac8cf9044a4cc449c4225a3b608941ed8960844b009400c81a1017e25048ed86410c9e1efc36f83cd044a00943278ddd054a493c1bb424d849a2574255801f004a193c3248019128202fc1728729054a49b40f983f707f20dd43f28bfb1c490dd6190837685cb0f3492f424d895624e41058ebd129e171c40984e10c26238c424824d12be2504172894506ea0ec46b943758812101c3db89550312171c2de42e58b8e0b92126c941049a251440985c7095624e41058ebd129e138430988e310920b962c8897e849b204c2e384ab1272082c75e894f09c2184c47486eb0c3225042df82e5127a0dd412689428b7f102420387b712aa1e8c93b896083df07bc1f845bd8e721646057894a89573344255895e82a303c40a8887512be22cc4ac84ab8b363a9c4a9415181e24cc40788025003203040a844a7880e) (ReplayFast.packedGroup 6 0x61e30c80cb030e13240cb8613044a194c2328595062f254441b89fe832f1864065818709920c5c320864f0806101420386810b7a065c2d785bf015e1b743ef866f0f7e0894329824110c2241c287859d087a1d24875450f8b7e101c204850f0a9a440a30cc0cb030e13242fe86139b4e135620184050c2618642df849109aa15f474a464994161b1450445bf8806101420384090b7d18662518489032d184e20285af0c0a122c21e8eac8c0b100c202840921ae15f486145b38806101422a86948993100c202840701e24de44a78595083e25442f8895508ca132218bc31726f224e42ff859512a10c5e2d98da7062e1b0c4bc8975127217c4362883708fe16bc232896a862f17fc77386530b2a369c2bd8951142e20dc3248618830f032c0c383170b2a3af42bf45b3a52e17f4361457f93fe17fc4b543178196100c20280ab09aa15f418b44d5880610142048ea9087a3a6a0c3c0cb0b8e101c20484d50f6e17c41128ee70d8602ac10380cd0c2e10142048595083e271c50b8ea918ea061c51a857f10a5135606583b708fe11942018405080e107c264d0bd08aa439a23fc9710bfe194a1dbc403080a02ac20f83179d2a11547554197880a101c2048ea50afa3ac2065cea70806101c20480cb141a0c5c50d819712de3b9c50c89f102a203c45008465081a432429c81431e0d054694b8a2313e2100c2048a1f1b4e1b140a84197862e286c0658a0d004e0bdc2d18a21032e0d461a8937912a627c4055840d076d0d464f88a0d114e1904327840d06a220dc50083b708fe449c30286dd08ca089450c447f941a168c5108403081211fc5d883230f3911fe50f8a0d0806102419887e31446369c36289ac876f100c20486131d0a3a6c19885391c690d4675e8506862f032c2cf8a0c832f0ec400f83c314461d641c483368197032c0cb851b144220d451188070762171c2018407081217fc2f8896f13e228643d18189034a254c10380ab10ae35e435f873b0f1e15d419184de834b27c45118403080e4de450f8da7254232a427e8a00832f0ec42e38403080e10243f187e50c0617f42fb857512de286c50c89f10256082c0c4847f06a2205c00f40cb803e27c40cb896f034a288418b8a230786082429880270b8e101c20480cb14321edc2f889c914361e9475e8a0109aa4abc4d440cb8786082440882f70196221c1b0878f14ee04ac19a40cb83120f0c1048403080e228444d884d122a032c0da93190222318c6424317834a17f441a41a5832e25bc01385c7080a101c3c2801f034a288c2fe85f7143628644f88317102e28042d9895301b22cb426741a585ee0f0c20184090ebe15d419b812b06c2032c9798886832f17fc3758834804f009c75381a5076e25bc0cb85ff106a1bac0cbc4c91446065c00f83c1135116465988a20832f27c45068605032e3b9c50c84650b2118162018407081218120cbc213099221540cb44c98c0613245064605a14a14d484844c982864a5c50d85a11442100c204875917610ede0d280270aca0edc264860512d2180c4fe4605834a009c2b283b7099218144b9851b0b3625da302c027034a15941db84c90c0a1efc29881450da22b143af89f88c0b13244b485c7042617e40a289f513e62b140ec880b0f461cec0c887cf138a469449144c993ea164c4f643b7804e06942b28407081212d426483b70a62164c3028a330f6e1b221dbc4c9004e12d41db8657142d0ede01381a50aca12d435b84c90da21be451b8145042607640c883b7139d1be601381a50aca1adc375c14f0ebe2b12368c59b142228cc0a2821303b20644364c9cb076f0edc00f44c9804e06942b286b70c0628c426446b792e6164c2cd896d0a3625da2b2c5650d6e4a5c361c59512d91ade2b286b70b2a285a35bc59d0d6e27e44b4821f0712050c6e2922c8d6f159425a85950caf007c1e089a68ca7165450746498806102423289ff1412143c3628ec30916435a30cc403080e10242d786c50d6e3ac425190c88b5f101420384090b5d15962ff85648b5f44042be90e88acb146c2ce89768a37100c204875f095506960d2859d0a3512d625a8565091616ba28dc1a51d4e009c28d87068b6717dc50c81890b8e02ac277915d02561d94562451b8a36288c2fe8b308a37100c20284070f7e27c428d895326f2287c6d386c50d364384637886c8a37146c26b89f08a370f144d444d78156100c2028e87087a3a120d2cea7004e101c0d284d70a3628342fe85f113e2288c50c85211d7a280423292a11d12287c055937912a514861e1801e8a37146c139c273003d146e20184090a4216cc84a90211dfa14dc18f909a89af146c26b801f077e16544d34615924a05f2309c403081236ac74d85371d45135e28d81a5004e17f426b801e8a37069401384b50aca16bc245861313f21d7c2f885fd080610242ba812b003e27cc0c489fd0f46171c104880d0a360b0c4d146138b5e16cc66684b48b67102430941a59d4e009c20481a50c2216cc25a85650b5e122c4f686138a4214d42a690231e020c7c85845b38342101c2048613003e0ed42d989c68c27068420384090b26007c1da85b3139518465188a0c8b671edc30345218806102429c854f2129069675385c7080e10240d285b31436286410587b70bee272451187a51852202c1de8521111e04ac4918ac50e76)) (q (ReplayFast.packedGroup 6 0x367a2dfc019198116f600c92ee8b67006497645af8032333a2d5c0190ee104fe00c813e831f00640c7459380324b2a2c8c0191675160600c8b1281470064051457f80322ee2040c0190101159600c8ae28a6b006464044238032108a290c01910a1146e00c93648a1f00649b344f980324da2277c01923e5139600c932489c700648d344d7803247f226ac01925f1132600c91e88977006492c44b78032462a25ac01923fd12ce00c91b8895700643d6416180320582242c019226111fe00c86e680530064014446380321962203c40720f108fe00c8b4d17c24c8a08cc119047e121466e441f8e6616dc297441d8f8a18c2204c2bb057a3a82203c2bb057a3b3a202c5a513550fc672c82671cfd0ede31f83b68367175c0d943e5807e0f921abc1571a7905760ae835687cf025468243e38032005c92843dd877a1f421dbc647121108ae1158876876717ac6164393a49229f21bfc48d1bf5083e1098bfc82a71c949d58c6a817f07c41f84017846208cc4578016804748d44c14017802e0edc1bf84050a11005e2038017160e0f7420484e3080a256a00bc3e7002e08c41198b0723420b5c49d895b03e64b144a382e9127d005e0a980e507ce08c411991a105ae07cc107898707ee08bc32180230ca208cc00b933107b602fc4be86df06ed083e1c2884282a70f9c203841f05e60e4c1f48409080a265c1d980cd041e08c4119873505ae1ffc37487fb03f207f441789c102a60d844214153902e0f8c45288df1142171c46284bb09721074231858f0b862874513876f02a616aa20fc2f3046a08c4119873523420b5c3fd8c53139910261db823104664684503440786fe0f9c4c98405145e08c41198b0705ae255c0f982f3258a2772202c231046646821f3c231046646841f3440387be393a1f3c3b7160e0f9c20183dd12b6138c5034403846208bc52043e7960e0dfc1178231145e29041eec37f076e0f9c1ee895687cf0dfc1db84f909ca280a1eec4e112990eee7de908904ce3dca1d9c9b113c20ecc4e643b781c61bf465d437f960e08c4986823323420b5c0f9935e86a32d947c0434f9c920aac7a74317854e0aec73142f58faa1fc43e941ef8ff20f340f783aa85cb0f743f64273981e2fac27084f0849b1c3c393422583e607e430083d703b9082e3b9869083db011404341d181824adc01f9374836b082c2f284ef01560d3a08ec01903fa0374070817d023a05e20cbcdd7087e376a078c88d10b9032e22c900a814b419473e408b8ff21faa012cb2d0979007e596871280333a9c045851b004a00649118a110b2a007a045c01f03a200641dd40278b9e082c4058a76804b166400fc0190806102400f837f1419007e00c859f2446286a00ccea70196166400c8ea703690066013808b26f2006400f80a48033009400c85ff0181029675381970195007e75380cb0b2a022c9bc80f1004e02940128019018206842ff8ee7254e11fc2bf895109a2007c23280cd083e08342df84b708ae26ba0e8c59d196d022e0f68ea70196009c01284030032101404585fd0be217fc6d380c1250620dc07d81d1044a28b4514841f0d8a1e8470541d19b4e100c20286490c0a1e840e84225880a101c23285bf083e09ca045c1ed1d4e032c01380a50b8e009400c8405080e229c04580c10d86039407d801f041209345098317102a107c112865308ca16fc139c4571c05089620384090f6e08944e39315142d093675385950195022e75380cb0b2a07b494b8da71d4e032c77381a108fe284c50b86c50b660bd4045831683db07b475380cb0b2a146c4f641ed93f23a9c2ce80cb803e009c05285c7019607b40a5851b0bfa17c456285ff1442288c50c873b12de20440c487a304120f0c6bc41ed8b22032c0138025114e1a940e9897b1ab5079e47b854d0a6a420a0d2c7250965032e3838a210a361842013cea7004e188c0658834830f084c0ec815183ee05e2065c51b004e032c0c38ea702a1061e2c9859b1429054650685a11441032e01386231d5e166430840278196009c4fa81510196009c7538a1b0c82193c0f341518196009c7538a1b080610244fa84d50fbe12aa013c5ff0bfa17c40a880271d4e25bc51189f11432007c1e181a509ae254a013c187004d05460138151030f100c204832f095505462fe8151096a146c2ce89f882a315940a8852113f905462b286410c9e135436e80f109920edc00f83c31415032e0658151030e07b412689ed096a007c1df89a6849b061c0a886410c9e27b49fd84d483db061c0a886410c9e25b494b89ed03cf1b9426a41878b2a05467538a0d02a225bc1a88ea704e505462018405080e3b9c0a88a1913e203c42068a0108ca42f422490cc819728c45084027830e032c013857b036b20d4518851b1421061e2cc80ca822b0e240d140a788b64302045c2f3003d009e0658027030e165404585fd13d9022e17b85950b3a185c2e381970bfe17c44b489f913e627f492688a703121e8c4df84d107ce054c3b780a712964de441b89f713d20b94404841f11e623d43fb88471132248c46888c30b0230bc08a872503ce022a053c24d040e1dbc0a983e70f4606242ca8617019a107c0f68829104e228449488d3118e211c2c084bb022a1c943f9808b803e0f0c443808b014e463c0da80332749065e2ca89ec830f032c0c386bf09a9) (ReplayFast.packedGroup 6 0x1c4f581ff03ea346c62c856902ed0e66230812e86331b4c23142e5a7fa07ee097845503f5075633881d4842f00841524201800e2f8c4f54153872a054a0fdc4490c3e188468684611aee31620eac6b50fc21b7a0c5c0351a05053e8b7803b27a904261b48ba680a3186c30f85a5001316746134007800e171c3fe81ff0c3607d40fd861d001207545b68c05042e30dc0848201076201442e08a8b0d6e1d940c58bb3159a2f0c0a782e52716303a0a7c61b1002053c5478c0e829f082430d861d180a1ea41f68899111e0e6414b82e725222a0a028c1d50c36001c100810916da01440a783d917860ecc1c282e1163d0b960ff861b10020d841b2835b1749080608485c703ea07ec1008bfd00a108063fe8b0a8213171c0fd82010806042210bc5c70ffa07ec10b82e50fd61d94201820085cb085c1ef82010296085c2e383df04021d942b9421783aa186c003861d180a171c0ff81f503f6200431080510212053c10b81dd03b62f0c8dd857306321d7c1928c0f06b62e941b2853b19e5062e0c4818b159a0f5c5d941d5800e171c0fd861d05ca0754172800908ee200c30d8621090202142828716890307fc54d447785ca171c0fd929f001207fc54d880308ea03ec38b4475807e500404343b383fe07d40bc438f8036021a0eac40303a90b9617285990b950b962cc862e8213001c30d861d03aa301460885d317e500260848143001107560ea85df0b92302a0eacbf90b9a2fc2084c00902960802004c0070b8e07d40fd800903b604240ea8aad159e014400386eb040220041748abf05ca166c56842e5871e4daa0eac5c703f607d400481db0c3a001c08485cf180e2dac02882010ffa0ba435b8bc08213171c0fd81f50012076c0288511000e186c5b68c0d159a06b40d58c7107b60eca028c0070c3618740288c11180a176c566405185ca2b4c2e68aca80131444004861d000e171c30d81fb00a2075460a810918222db460285db159a085c1d9c2e9178504262e3800900a207540038a95100204242cd83b30b9a2a3c60b43b3900218745478c0885cb173c2f38c0a8213187c30e8a930ebe04220eac7fd0c3e187458787e68213187c2cc85a518010146004861d0c4246ec2e387fd00a20b9469b83b30c3a18848dd800703fe186c0848c1503aa1b1c6058bed0b9e138456984771a5d0b96004805105ca001c0ff861b0c3a18842d48c07180a2f945b584e108ea302c2f386c71596350423bc50901f62a6a23ac5c70ffa0eca172c5c70ffa351c17283b38eca1f9a172c00703fe186c30e8621021230540ea86c718162fb42708d3b0b9e142407d8a9b15a507565b585cd16e5014600480070b8e07d40fd861d0402077402883b31a8e07546a380070b8e1ff43f38d490f8a155c5fc41d58c3a001c1d9832f19620b942aa81d51a250b9630e8621057a26e2028c2010c3a18848dd80070b8e1ff430d8d310a7e2fc45b38bf317ea17345fc82e505d22ef2004c5c70ffa1b8c00487eb07be01421d9c5a90a7e2fc2028c0510012171c30f861d17b214bc2b98201800e18741d982010bc22f4a100cacb0b922b1a028c64d0c7e1b82004c803040219c437086b500a2092c16f400788ea001c30d862109261204243800908ee11d424980070c361884281848f0902194223bc475000e186c31085030ba911d630e86211b2211dc23a4493800e186c310849b1a1e124c67d449b800e186c31085030baa34bc418849b18f1128633986e0800f200c38988030e2e1454310861d000e11d430d84a10df2343a250c5150c4218740038475025e186c2508c790a0a03ec22c8c5c8a2b121c247848110061c4c097861b0c4214546398d110a0a03ec62c8d27089a343228ac61b0c4220c437c8c7a800f174400385150902123c2438d110ca320c463d45158ba21acc0038d2f093631e424988311a1d001e2e886b30c8a145432880071a41194630f8621086117960089400800f174432286510c9a12ec35985150d6a335c003812f0c7a458421f8d0e800f171c30d81f503f6187463c8007055604ac0d581db15ca2aca28ac5d10c36188424785e50a2a1be661c85048bcb1744418812f0c8a121c30d861f0c4210c42828d0d01f6113462c45d58baa12642468d2e8bab34dc2408d408ba318f4328864d0bc911de31e861d0c4246ec23b91730ba234742528c728ba3127c2508c828767186c30e83b315b22b342e88ae08767186c30e85d507662fca375c62f0b951ba6042879d052a0ccc0bd46e78c361ec43274301882a104c008918883df1b743cc415d907609441808243048a057426b8616817f0db40f780bf06b5178e2f188de8dbb1d743a784628da31c8c33287c70d561d1c48891430c5a0a72364c66b0aa6127c3e2881f123d08d621b843a804708d41188022880b10144db415184264a7c0a281508d0f176c34346c3887a3aaa360c48502ed13d603784f48d6f1d941ed87ea86a70d4c3c140e181c200a2352c37125191a5610981f703b202ec05e8484841f17e40c9820e8d0f062490d86c1110d0006000800b02651a06023866f812631fa32cd12d0f6d195e3ff87968ca7157c906464f8d0e331200cc0191579192600c8a4e8c83006473d463180321d2a30cc0191745185e00c930e8c2700643a6461180323512302c0190f65179600c8d9c833700640cd45d78032))) (q (q (ReplayFast.packedGroup 6 0x1942337c6bb240616045a383aa86a30ae43a683508cb3035c5ed877089eb03f427a42e9950a0ba45364651947a0f1453d4641964a0b8499b8bca8c371ffc00181e30d5e165c31887968b03025435d92030cb211f21e0cb4d11dd0efe64a83bf07822a9a1a7c4e109020cf2040c081057e0ae4729834f08c235721a7c2b901020afc7298c9f193a1d2a18bc4e10c810206040930d0572327c1a786b51efe0c5c2c08d95192e11347bb8f79148a1ea416e85190f6217341a345818572327c64e8f77057211547bf431785721cfc7bf40818572327c7bf83171ef2113421f80811b290c5e15c8f7f069e0b441678c9f0d6a005c3478823062e325c7bb86730f52186c229c4ab1ca10c5e15c8c9f08aa020664e8f7680f71fec00b803f01f201ec040858107550ae615e82b9062e0aec74890b708a619bc06b82dd00061944392466f85720c5c15e90b7054e3ff415d8e91012a19bc3ab87388cdf42dc22d90ac88a70ae418b82bd216e0a9c7fe82bb1d22025416782d108a619bc07d84611bdd19be32890990096005c856844508be42846f780710d1e4f0c68580f909662f7c8a4465188a2116485680fb1bdd13d602384f50cde148211fc213047d114e15e82b9054e0c5c7fe82cf216e0aec7488095002e1d5c84c843f08b242846f78071104600fc99185b3094d0c5e2298831062d14ce33887030dc90c5e18b82b908a60254299897b152d129e109900288a70ae415d84a708a6456c0fc930d062e1ad439492450de63a3c29983d90a0a19442308d608ca3005c32886db09764e34373875c8ca31ea43728e8524ea331a299d27108a5129e22983170d6a0aec15c8e8f094e14cc6938e870ca21b6c226843f1ac24e3474246518f521cc2299c453094e0ae415d86511d1d129e15c82bb1d1e09dc22986f3062e1ad400b87150f7e1b6c93887031d261e8c12a84bb0956138c3f58e8d0a66129c7424533a71a49ec71585331c651e8e22986db0de60aec15c80170f4635842268e8710461a3c4978e5109751c0e36d824d0fae1c0a38ac2b905763a3c15c82bb062e1ad438a87a98ce61b923d1c2bb057201941a481ed0ebb3a1c398c43f1d09114e18b86b50eba035c3b8873110621d7415c845301f62a5a299c5450a65114e39883170eba0ae41688831012a005c229803f01f216fc24285ca8f43035c07c92150b7e065431a479988b23a123b8caa505b91d7618b82b90e6220c43ae930d0a0e1c2c229475d8e620c5c15b8095059e0ae46458831002e2c6c3ae8453052a1b8c06287b12402267c18987ea8ebb00fc991848508f11cc618b86b505760ae43ae82b905761cc23aec4a11d090c5e15382b924920c5c3ae91a11a163fdc5fb8831087e3fd23aec75d05720a9c18b88311fea49242838be708a22fda3b7cbdb0dc11d765ed8aa525311d5e02588448e9f11147bc474d85520b047ac474b88aa392a1a7c34f05520afc72247459efa117c6ca473f88b63df239ec68d091d1ce684c845912f637ba398c4551d1d194674584510ca23a12393c48f1a0d1c968b090988e2b1154742471188ae3dda385c03f10891c2636e86568e0f079406147038766118a37ec79b0f3a19c42d546f98b66080a375c485230503b60769380813f4ba458a409b813e026c24946d3965a0f82363c6ab1cb5170e30285c28d6f06642efc195005116c649585a51575161e2c385b08377011c0b3816d03ca177c06081bb07ad15862b093c08cdb091437246518e3220c43398d56858b084c03c850f0406034c07984ef03b5040610a80d7058a0402327c1f325a118d60ac82028c5f04ec0a383e28c43086c06b82028c3f0dc496f40bf85fa0f3405f461d853e066496c82da8c3719cc32445e184ea09dc71345df802e079402384ef0181176e2c185b70b720b9400384c28bab087c2afc15b02f114860368069040514562af8dde88030e8c101437d808610021aac0ff01ee05641be924d0406148428a83550a1e02740cf45d3813a080a2e8c75f0b9f0e1c3ce44f581fa10a2003c00709e91736003864e849b001c126423f800e08fa2e5c007188d17260038cde8b5f001c7334479800e11e22d4c0071d310066003801886ab001c1aa453f800e385229dc0071ba11456003870a8a23001c57444f1800e33820c7c007031d079600381e489c7001c67344e1800e1c9a26ac00724fd126e0038d328927001c8b8448f800e4652240c0070e6111de003932a8853001c2714427800e4cf2201c00709a90f6600392e287af001c8eb43b3800e48421ccc00722d1045e003811685cb001c4024203800e080a162c007017a02ec242821301ae080c23c85b304a618aa139c00719ce1c22100c7590f361fe43b985af0fd107ee00384f5086904be1cd82da80a30f0c46f400783f6001c64e81fb1502001c213812f00a21124691405183f60144400879510062a04388812f0c36188410087031ab21e2c1398a87184108060fd800700a220043ca880315021c4409784270c361884278878b1a5a356431a8d39288e30642be8d48816306a416280b083ff166461541f58d0a2162028c20103f5001e1cc83b3000e319c68d93c118b1001e0ff81f502ee0b9462a866d0766001c4f58ca518be1c8429b80510e8a246443281fb05ca315400389eb08525144628917b18c9014600389eb194a317c29b80508767) (ReplayFast.packedGroup 6 0x477c54b40bf80f6040400b80bf044a0a8602180c90006185c16e801d247d089605f930d0582089403d810123be0d4441291bd0c76000c1a382dc817f0894934807b054202fc99b853c817f0a84160822500f604048ef8351104a46f48638d0b0c7a02fc454924885430afc16082a9044a01ec08091df16360a8402192430692032412d82290c4221b446b863d0006024c3d088a885430b04112807b0202477c1a88825237a0bac86388230c7a22a41b8890a844b089403d8101160a004c00882a107060fcc1fb830f06da07cc12e926d198612a468342a180f604045f491df152e0a84112807b02022c140268be905a2193c8ad42d18542089403d8101160a013400a8675244e0b4418c867517b61b92150c07b02022fa48ef8a9700f60404112830f08a21bcc91382a105b2456c28c81f9027e17041df42a180f60404112830f08a22c14008922704d60a8418cc3bf063204fc35a926c85430894379807b02022c140098be9244e19d424782e5198624bc150431980f619d4372422580f6040418c83f3044a2c6a18cc07b02022c14009867517d2489c18783ad07de0c641c143ad97b611bc1d686de88a31bcc582801317d2489c33a8bdb075a1b921a8c2c1057e0d421d6d299097e482c66142eb8b0e13d41d682eb08a203ec636458785520b0480c900708a2116463680fb1b8112ce2428620896307cc90b44a780de161a233c21303b10bae25983ad08ce11642e542e98486425c224908e848710f422a909e82c3300c09a40cb9a2a05840658dba82c310fc2208dbe820301ec122801701fa0584389807b27fa01ec0808243002e091407e84bd17260b7416c8099261a058428382e9085632a2121c017048a03f425e82432806185a080c07b27fa0584080807b050a129c175846705861e6474744a780f64ff403d816102020b0415f828506a335bc1a1cecb08b23a82080c07b048a0a145d4807b050a058415482c1020240649248dc11a1621f2080c07b002e091407e8b4d0486030c03d8285020105860b0801700f6091407e82dd05b207e428c82430c2e0c0c35a84b082c30d0c03d84a704860a1412a816124da49241a382a122a62a5a150c2a9057e0b520b0c07b04aa0a0c00b82450d6a0a849fe816085431b742d5879682c3005c03d824504aa0b3c3248253054205841a1828304a20a1425380fd152e008431c824d0a7e0ce40a182bf0d6a0fcc00b8abb0dca12ac7288823157211243c88e768687005c03d824501fa090c1a8801700f60a0c23e82850c024a649248d0b27fa0d0a300c07b048a43da21dcd0b0875129e1218017047e2d3430084a7018518065a6825504a60a842bf929928050e0e1f9838303c61a8a2e5c2ad1ff516ee2e485a90dc913d67fd82ad216d12ce6f782ad1b6d0eb67fa82ad213102061d687b901010bae6f782c31ac10ba617482e705d62f12258c5c10dc90d4616e861703f20b641a885190606170223ec6fb0c3504fe00b81f903e604fc0ec43518cea4dda18ccb050022004c187838306da078c12e888909520fdc6618baa85a31bcc00b86d924e214cc19c848108c61a3412d848f0a7d0ae617382e301522a82135c68d04d5058630e81610afd0a862bf8cc302c3065405a406d8092035c8de863b0c7a000c5a69299018e0a940b0806d08ed08fe00180fc844b19d43b74191832a080a07ec1e317ae135a05ac2a10103005c122831880f70ae404080b506a2025403d8191058203f44bd8d9481fb0ae404080b506a203f40c882c10eae1c420c8c08100f602d41a880950572321c15c8081016a0d4407e8757158503f603d80810572035c07d80fd05ba000c8b0819105821c446ca4191810201ec06b80fd05ba000c8b080fb016a0ae4655416184ba16cc0b0820281fb020403d80d7016a0d4404a82b9044a03ec6ca80fd002e3dfc64b844d1eee3de40258190844b020403d80d7016a0d4404a82b9002e0b0407d8da301fa3e9c655844d00963e540c8c0c7104601c42de4101812a005c08080c680f7020405a8351012a064401f807b0185072e00e85be80f70894986819103960ae406b82dd194601ec3a78f7e80f70ae405a822501ae0b7400192450df602041a880950c56064403d869d261a1fec23e8ca303960b043208f9509623e6a112c081032200fc05a8351012a005c16782d100ca089411f9322844b02040c880f90322019405a8351059e020401f81cb012a0ae400b84b305823dfc22884451eee08947bc44b380ca00fc7d38451088a3e347ca822595aa342c2598bdf0995072e05a82b91efa0b047cf4191816a0ae40c882c10e8a3dfa0c8cda31f3e117c7d340b581020ae44188191261a1b5c25381cb016a172c28280c3018a46848ad8011008e0adc1128cd31a0e10d2253d2450cb1064604085bb032200fc07d897b108a02445a6926d16fd064604084f50b7620c415c8601018a334c4118d0b2492038c15b8191094d18064188d2719a513d604085bb16fe2d3427a85cb8dc6142c28380c3018a0864300924901c6011c90f8477056d13d60408b7f0b7620c415c80d717b64a6407e84f50dc20adc3388cd310460cf41d190028b7749c405a808116fe2d344778b4d007e16fc07c9299056e172c0ca811f24161b8a05ac08110620ae405a4581839a070c101447d8d7611f42c085bb0cdd0efe1df82e105c6)) (q (ReplayFast.packedGroup 6 0x24740bb41db83b6499a11fc04702f5076e06a80d303b6193a110c4f924cd07be23e8f2e83b7051c2b241cb89c2138c2ba4191890a06420c1c0f301f200fc28780bb070504be2d5879480f701ec17240ef817636cc2de40cba76215da05fc1e5018d01ee2e684370ef212ea036c007086d016e10a81da800702fc001805b00da4684948853d0de6072c043803f03da12a202dc0bf00060d24036807b00b621d40f181cb05b2021c0f6853d007e18aa03dc0bf000601b400b8b1b253222bc3ff87fb03c61bec37b81830731016e94c88af04424d4c0f186fb06f21b32001c05b00f60f6c065806d017e2c6c94c88af00061bdc37081ee80b7016c065c06d2492468468580bf03de03bc8ef922701960aac1a840ef80da46840f792491a160db441880ef05760aac15f82a7089a363a02dc06d00b61b8c0f782d9025e078a0f7c06d249202fc68581ee80b701b405f8b1b253222bc434805b03df0fbc8ef82ac83830f04172418386e607ba097c01726a207cc16b82db0d121bdc36e84dc80db0704036887503c6072c0c180bf069208fc04381ed007e010c09741cb8036072a0e0c06d14f201b4125818310ea078c05f807b19fe0cb40e083cd187e0b740ab825d0c76191438d80c8849701ec04a823f08da0f9c036887503c6092c1e788a90c8a19346c083188497031411fd33700db060c934806c825f2dd416182bd025d070631783210c9d01b605f80171636035c10d806d257208fc0e08635013a146c09d86a4847f02fc58d80d700f61f0416e8c690c4205ac67241c186924854921863b271a18aa036c0bf1636086c0c1801700f602540e08bd9018e4ccc28d804b008e012411f914b00d908fe05f8b1b0436035c03d930d0f820b748018439062d070600b81c1017a12ca036c0bf218e2c6c00b821b00da02540c180c700960c5a112c01705ca0b741e0868d04b9060e03d82250d6a02fc0c183d50fba0f6c661801b047e2c6c87b8b2d0c760eb428c423f802e1bcc36d823f0e51060e3d38d070dc601ec11280bf03060f4c1098cc301b618d46754183875e1ad437286710cea196c37186f300f6161c68382250d7e0a5c05f83b107c203141cd83a10b7e134417287690572060c17082e314f628f45368a75015e179c405870d0d42092c095833b06c20dc41a58a6a83070b540c18a4a8573087c27d857e830701ec1d8818305ce28e452480af0bc61a841b08b2e8307202c03d83b1161a291c55085ef176a0ae461281830d42238c43c88b9122a0b3425682f50ab24e5a2dfd2710dc515fe0fd862a8a97358c22a8d6c89530d2431543af9a0e1b8c03d8225017e49141d6c2290c410c561d9825c85ab2c741738a50847f0b941d983c104b904be2e58e4a817f02fc097926d03e64b1411f42a79c9a0aac7a9423f817e49a405f812f24da07cc948924900f608fc93887e50c8108fe25480bf025e49b48d0825104aa1b3411f806903fa005c03d801907c103be16a82a7057e03bc6ae423f817e04bc8d0825524da07e43798017047e33549348481097508fe05f9269017e04bc8d0825104aa49b406d86f3062a08fc36680830b7e07e400b862f06060ebc19d867107590c5605f812f23420954936806901b607e400b807b062a01ec09780bf234249b40fc8295061a0ebc35887a906d90c5633a83150a9615fa328c30d075d0eb635887b508c504be00b80bf025e49a436d86b50de601ec3ee82e5078212a43288729050a095436683ac8ca301ec1ea812e8c8318a428241cb8022072a0f5ce510efa118a0dac1eb036904be09780bf048a45d4934412f817e04bc934462b8c020aec30dc61b1d2a112474f412f80f6089441d84a9017e1bcc1c2828d059e124c8ba863f0ce204ba30dc4550d8518063008f8508923e2a300c45515ad172e726843f1ca512a603d84a90f85161e3399174855b032c1568824847f005c142823f05b1152e18483af0f72118a2a1c049108915062a185591d8913d671a8e410a8238e2276c32d0af112fe57e8f1a81fb38d471f84891c6d02fe03d80bf0642005c12280fd065a12fc14282dd03e636ba25fc07b017e12a6190832d02f511f62a785510a96437a228c5cd0869101e6ec907f089a41ca1fbc67521ed0f063bf877b08c502fe96380be873f005c14f839f0707121410140bf817e1f0c1e0838318ae101c3ce845507ee19dc3af8418880f0e1c1e0438387061f0c1e08407007e3394341440787061f0c01f828719e90f061c180bf153a0f0462b84070f222392203c383017e0f0462b8a9d00f61e2c19284068783078c3e1838307811026198879c87ef102427643efa492342c12c431799a60af441240bf817e0a341288255002e11f43e1807b062e0b6c1dfc1f303fa18bc0bc4317862e0eb61ea8225059e330c24980210a7e32ba18bc017044a0b3c9bb8317092618fc097c33b025e0c2c0108cc2870702143e140bf870e1f0c14381e300f602fc175436da492342c66982a701950d4655c84610892359218cc78305c90bae28c82d885a31ad423142c1825e0cea15fcf570556394a154ce7f0f163a0a150c2e5075e12043c14225873e027466141018fba0b9205fc3d50dc501ee00b807b02020aa415080bf04490aa603d81010552010c29e92430192035c12d82290c4218f400182db013a0a940ca85be855302fc03d8101044b) (q (ReplayFast.packedGroup 6 0x473c2c9879d0e7610240018afb15de205c1088db51602050c54f83c30bce009c1ee8af9063e35d457645b98b2616e410d8b3523d6166429d45b98b2621d42dc45bd88c237ca2dccb1b26e21e6c2c944eb803e13aa2d8c01f0a09166611984b102f64ae48cf8047012a12122c9c17b0b0e052c593458782f6161c0bd814b0863000c564435d871610c456e868b06b9164605780ad147110362068366872f15d42bc8583072d162617285cd0f05161e2c3879c85bf07e416f43a3823e0c2a0cfc3a3033d161e1998a908aff1d2431987428aef208c2b3d167218e16242c5868d19b1065e22b819687570ea41d5829f0bbd07be0f78366897f12fc21b4565a4a61faa25bc11f096d147e0d781a91e1512fe8ee85cc839f073c0e28202897b0dec25e4123a626047e08f8122890f456c58d41938eee1e5202dc19300b509861308fd2814b4194052851f090e39e202dc5f900b503f607e84bf0922128c783420b84b6082a2a4c0d7115d151e1bd92988937126c18a41278236049a294c5291761136e00184da8a571ddc2e4451fa0ca39d2278c4f120da10f483a44f1889211548314215842a0c5201ec03d09e114766ba8d288a03481c5d844ff90de133a27cd249240639aa152c349014d085635c8d05042a0a92278c035007238d226ec7fb165a0ab226dca5915e20bc45b740d780ca035c8c244c7982e2f1c1e18ad08977193470243cd8af215d42f8852e87271a3c1c943878a620f321b7c0030acd08061c3820082bb0dbc0ae411d83e6047225ac0170c9112a600b85d6831f084c0c7413784ea04da23ec0170d2911de39a861688db156466443b78c9a0eda229c0032741113600b84b485171ed4145441f81b61872202c1590c3d0fbe36d86d9002e118a09bc031026d04960928d3e877b0ef468043e796ae2bd41768a5c875f11345b04391883e2d620f7c54703dd0d9e23e8548821304245d0836717a107be2a681ee871f15d42bc85f90a5d0de6009838e86b3504c367431b8b8a194c2e142f586b2164a171c44b20c509ee595827b1621048e09182028013002461942bf802e13e215ec15b06f10a2e18283a8842b0e9419e41ff873637242bc40b98c321c4c37680b883d707ac6b384891add07ae251848b1c1d076e2cf85a503fd027e15f8578803f086c04f800303d6007c0428215013e007c042828b0436076a00fc01f00062ccc001801f03d6131a10ac50107dd07ae04f86e926f2027c00f800315f616642608af682eb1b6c22984ba81ff03fc07b820282bf08c415e40c783d60b9204fc389003e000c1c28aff0b4a2cca00fc01f0436097c17a809f1522057c063937102b205d418d835a818f097c00f821b25221bcc06b92b9237a2d3402480c6813f0dc417a82e3003e097c00190c726f2035c95c821526e2027a063c477018d08563799291042a341c39e82b685eb0b8c10d801f04be000c51584a90a020fbc17a837b80060e421aac21b22950bd6389825f003e28ac193821b244e3222171c2e30462007c12f838915220b340afd22702bd085612e821526650b8e00f8a2b045e0e241f3801f1456097c26d871302bf2494582804d247103be19d83d50615007e0778003003e08c43798d2b0e2e1c4c27f86db0db214cc685812f02bd090e11887f907820e620afcb15013e1fe40f5401f84be03bc00f8003034605ac1c4937915922c5428e840504861c4c0af84ba84871ffc677809e803f2fa400f41158b5604bc082c7d705c903be08a8003020a1bcc695821b00f201fc077824311f22c52121c25f020a1bcc695821b00f201fc077811500060974346809e822b1bcc12f810504621c5c3898d07242a0d5494840ef9a161a3c077410580060e4408a807f04be000c695810508da068c27f8be904860322082c7a71a56045403f825f000604145f480c91cc2090e9b89275013d0416695811500062c54082825f02bf0d241534105843601e403f811500062c540828ac902d60dec21a93710a46057c07b8c9d1b66080c17180290a1e06642d8824318f904161d780ef820a03bc7304115822a1bb437783890cae0bd40d1411584be1c4c5f4811489b7097c3899227145513360c08b70895b0f6c5c044a98e32489c081446d84be11b438c44778c7618f46758cd908ee0a92236c1a30cea24c210ac2152522035c9228ceb19b211dc661444d956e0f0c5cf4439871220b220fcab107862e3a208c811101a2e7a0a3c147027600a21f8c1950a350fbe8d88b1486c730f45b0836316890f9e37686ef0e110f6e2ee878c832300fc0c8802883bf005c0ef81e1008216ca1e7c33d079b14ac5d843a18f260e821d7c42f09990e862e486dc873715e42ba81c50b72182a1c1c4e10ecd029e26d8ca10886029a1bcc4f11a12118a153c77d0d21057e0af82a686e73ed47b6826720d90db613782791e750d2e1f88e4685c701fc80187a705c50c5e018888a85eb08bc36e4117822e109c2ba42e789063ad2159d01305663e72171c0790a1e1adc1f042e18c76191c3b3423f847e164216ac4850052045c0bc42cd8c324dc438987970dda1b72161c75f27810afe20f8574857b095c0e040f98cf64582077c0f301f2133420893c301de4a220e0c6d90db612ac0e040b98c6202e215dc38506750ae698f915a829f15640a742ad8ca20f82155c09d05490a9e28f858a8497) (ReplayFast.packedGroup 6 0x174a05fc0b10126066405ec017030502c610d8093028a0c3405e80bb0d822a6c0aa82af26ea11f40bd8655064a0e3a049c2af043602c4049815903ca02fc03c807f010a03cc064822f0052064408f854101a60ca408b40d38a660d6a064c0b1017e03cc0498159043607941b8802380fe01e410d82d5046202141a0821b0246068c011851a817f052c1aa8093855e02c404980fb010a0a9204fc661013e438c33290e0813f197432f90e481272f7400b80b104360e14049804901920c9c360863b003618ca049c0b10436024c0ad9375029202fa049c14b070a024c157801f07120e0415686e3097a431c54b882500060e442ce84c726762e6a049c14b012501de11d882b00ed024e0588093010a03ec15782a4812705ec0a580b1012603cc0fe8c34812702c410d809302d601fc05f4093829602c4069809501260084157821b26ea0e0419291c3013e09cc2ba40d38162364c157821b26ea0e140bb815502ae0c9404f8315097902c610d8199002e02c40fe80d301aa1922058c1990436372c0cc821b07b202c495c808500fe2c142948199003e10e411c886a8163066410d80b107b305649c440b1a572021403f819906ae14a4157821b01620df4064814b067218fc0bc812702b6027c25b40b1833214a41f992b9010a01fc294801703320abc10d801f01ca000c0a5843902f20f641b184850eaa3dc473f8ef920be022405842398ce21d9411c40cb81960ce2294c30d0a5203dc310453b82961752294c5f7033214a418692791266021403f83e1073f086c31a839f0a7514a618685f70a52056407f86208a5314a4310c1990436228a294c30d010a01fc2fb821b003e140c00b86210a764c3424280a10a5117de0fb819904364e221ecc3d90c8113761318fca87b31a9c1ec419986e20c340b58621002e0c340b580d78332035c25e4311839e1244866430d82963232156c765067a0c442bc4273855a13742fb8272861719ec9c642af861a4ff431e82af02960cec9c6863f010a086c352817902aa0c2c58b85488c9313940bc43f187e2307a30acd77191e1df48fa430d861a03e431e80270c7a0a52186c21b0c7a18520c6c479061a07740c68371061518f60a5863c833f02740cf46418d4e2bfa31ec385043618f40bb864122c218ec11484bc8c8318f4646404f88921184703804f1ac918f6042807906e24e3431d863384ba12f206bc085242a035c3108645055515b60018b1487e33e8c1318fe0833306641f842398b2e222411c42af8ada19dc8b0938d1919072e0e582ae85030a0444f46319c52127c711437f9bfe0dfc6fa462b893e122478b45e99bfe37d42488d628b1303140e6870687b70f6c2f48b98863749b467882d8862315d42fb8311024e14ba157c31b0af20abc2ba45338ffe0b6a0dac1b51769135e1df926c855f182c2db858882a70abc0a9420b8df6082a100c0170401057600b815c89770ad436843cf843e39921d5c6b109ad0b4611982d0863314c41e740b5846214ca040c0b5010108e625d823906310c1618283aa8c3f1de490e41af835606bc0d68e3083573bd482e81ab1ce518765a988bd16dd18660558a5c8c2f174c6ba84f88c0b500c0629205061517e610b82e48be3298c5ca82f316b917be20f830a8bbf421c3c590848b6701940f64529a18e39aa27ac4cb1a150f4605583d08337066c27a41d1a00607942d981d088bb0054020852880ef00c403b444d889a118422b90cc889b380c706843f1be90c262b785df0a5d033e92480ce81bf29cc06f80e308650b5e226830905ad033e22e8d0b0c76033a2ebc5d705b9177e58c857885af0f8c16b45dd822e0e3a2ebc62f25650a0614082771b2d174e9248d291cd5172e3c5874088bb4924685844d196a0b5a211c1f903e607621dbc3e305b50d4e22e835308aa11846fb435388ba434422b8e128147087c05140e18ace0d4a06ec0dd01c10a9e21182a686230c441db453f823e14fa051c0a302ed17162d1859518750a9e21782a68b8707240bb445d88ba113c22d8dfc839307240df820289af1f6c3998d9a87534a5c28542df82b6122c2c6424f93de2c241d483a70e66093a145c01705160e9c26b82de89171fe43ff80c68013076c00443a5961232fc29641cf8916128c88441c7839e183a0a6c0c5029a071c38342178d720e9410b853e8a830054010891b019113d630285c485230a44013427b89ea150464d8ea28213042413d45bfa7621eec58445b98d961d1a2ccc007040607ec06e80288b270f04958459196822e141b28b56813302642e9454b8a96115c2308e9e86bb0e941ae45878b222a8c0548a488857028421544e18526009a204caab0156295a077c0ef067d0e5e3a8876108c50c6e2ba8585072d0b8e0f280c0832f065c1718dd485a71bcc23b404d85a608f2013c4090b0e009c00b804d0f3a33948fc879b0dfa19c427087730eea1acc36c91eb02f6488c2b5831b02861832026c0270b0e000c93c8c1d23d605ec258821f02fa18d4665862915ba51440268a9115de2bfc575836509e101360268b048b0f49a4204c027043e05f40ab84b123d618d493c8b1b097a16648c2436386c6324a1ecc69f17350dae91483d9240503c61b580f1232102be20480af015a28fa204cac7015229fa1eec01f1a490d7635c87bc8423342c1ae402782f604ac2c385b90d7e))))) (q (q (q (ReplayFast.packedGroup 6 0xfb20c2c67102ee000c5b386db170e19d4268833f076205a43ce81850f4e1e742c88b570bc617545c041858006060e47c927509f62b220bbc01f014505a614a8026820f041c5f48026820f04ec0518283020e2fa48ef9249087504ee33a813b171a0baa09dc13b008605a419084e082d304ec02184e10cea0c3c083828a827719d416b86b502761bcc370413b8cea0b5c35a8b0508ee065404285c10cd9009633a8017244e01240b4813b056e1ad404a87b107aa05dc01280c282ef094c12a830508c505a6024867502d22d34371801f018505a637985968277012433a837528062e341db41258c2a350a07fc5b10a0503460688aaf01fe2adc2ca813b156103fe06885a3155d03460118a3b01a22aac07f82f3156903fe01180d101fe0e141bd92690046034407f8aab02ee2adc0b486f5077e327416e84f1024a09541e74177804603442e880fe81a3061496380230b4a2acc67c80d082df0b9424784ab04aa1ca20b4c36502ba2aa20b0c0a30e250546391811102c104ee1bd877505ca0e248fc41258b4a2aca08fc6930e81021e0118086801300240ed85c4822f037c735410787ee03de00f80e1a4e2028e070810706260c940518371070a4c3486380f6803b005400e808682131c3c0ba410780a6041c051850506e20e1408487dd07324c32084c053014614141c28be906f205ac0b88173067a492407184011985041e02980e106e2341c366930c81c31414051c05301460e1423a40d58aca0cf2051c05306e2028c9f586cd07120e041c28c688147014c64e837106c21c3c27d8381070a087c0b8837901464a5c9968d07198648548d040a386f2361410f862917d2005c05186db12661f7c36c87e50fb616a424583190732000c1b7876d15e9028e1bc8d8517d201cc683921500060dbc07f876d14862bcc57789fb1601014e0518053018a03542858505049a0cac19280e10fbe47c472740e18ce2341c07040a380a60354062801702064a5c1268d072502468c1d093e680a7035408387d70eb2014c338801701461c3c36c80c70ad9041e06a80a3049a19c40298d070a0a038616892488147142c029c38501aa041c08480d5049a0c94338832b0652005c68386e505a20e846a885c901c2014c05140e1a3b635ac2b0862901c207cc243410981aa1b8c083c7df2445036622a84570211035606c80c5020603541ee83d30a0a0adc92440d586e2036406a8385244d035606c80d50206041c282870f0bca0e1419e930d04d617e4924410782061c3c4189403018a13ec3ad91a304324a0494b93e90b5e070c6838bb103f6000c4dc844c81ff000c08340d981aa0dc41c292b3024a03fc09d870f0712045c06c926d023e1f741ea83b319d6330a08fd2b31a0e08a40bb821f0426141408f8430822f2c14008801324da09ac12e87271985036606a91f108ce0dc41c292b3024a03fc09d870f07120cf41a7800324da17e408b80d90db6087c282811f159104ee8a993fd0022004c10a926c81ff0e0407f412581aa0e141c092b3090d001e8f8821f000e13ec10f93750865048e2bc83ab0ae9047e2bc81cb09fd045e168868d0bf1042621e8e08820f0d3454f4103818a13dc28540d581aa052c1c4843081ab0c8c8ed838501fe1c3c1b8838902de05a4001814b0c5e175c10180d5119903fe1c28b1a81ef185c28240f5840e02ac0d840d98a4209aa05ec22301b213f408340b19b4a22d2049c09309ce13a45ca409396da13cc5b7408580420c0c661407f90422d7a03cc5790b0211fc2ee405d89020d74172405b8b061a2c39787828047016c07a8085004603ec97a82a4804703d403f80790046016c10d809300ba059c09c80ff03be0b140de864b0c8624d40fd8419014d017610d809300ba36c2049c023028603d407b805d010a01fc03c80230436007c25480bd07be024c2879003016203d4042805d00b612f41d6868d0f360b82058c21b01ee008c00f808500f201fc25483df0126143c31a805b016204248638e9c8163490c25e4093846608bc0588092817b016c97a405d81ea008c05e805d19d903d610d80f5049103fe15f81c881af1fec3f4409d82aa2c0a011c09d00b64bd404e808500460a9204ec0170046040c04e80470276088204ec0230436092a011c0f5010a0d2407a80f70436008c0ad900311f2035a011c0f500fe016c20a80f501ee017410d80ff022e008c31a809d0a8d045e07a80f7022e124c02e808500fe0d5c10d801705aa02742a4411780b6017407a808501fe086c0bc8155021207dc03f9337022e005c259841f1139045e02d805d01ea021407b80ff043605e408481f700fe0d5c00f8549073e005c2598c2303aa0f84369867d0fb20892084c79d06760e1c08492790011042608484f081ff02141be879d00b6034a07ac05d004e086c8d8817b09620d5c02d80f508520a4c14a832d06662e4c1c9879d004e0a549d48a97032e0fac5e640f580ba3242079c3db0959017602e816b01fe0dc406bc01701ad03568638567024a488a05fc5cd086d017602e80f5043602fc02d821b26ea356c069c0031199017610d805c817f05a43408202817707ac2f440938462024a058cda906ed024e11781a312f9016e0498145017e02c403f805b0176005c375405b817e024c0a2821b1b62086c0498145017e157c02d81510bfe007c28180c981be) (ReplayFast.packedGroup 6 0x4584070d3fd1ca501de35f80771d6a0c4413380e100ee3ad425291050d7e0c441648d6b1d6a41ec885878f031e14c42ad818b0e4243fa0c7d2f5278e05ea09bc53717a9038603b8eb5094a441435f831101c205c402292f506163c64234855b1f32442ca1690fe81c301dc75a84a5220a1afc18893c700ee3ad435f8311094a44147068f1927fa3e646b5910b0aa2318c005813680ef038487d823b219a127c8828077031e07c422b8e0c83e30124011828902d605cc17181c301e5063e0118543201e0934355804905163c642a78017031e05e42428089018a068409892bd107d063e011804903e2162203bd0cd05163c640118f99018a06840eb90a7058e063a000c00100ed0a2e0e981ee84774b5411d814b1e3108ee13392d504760684001828b26fa442a145c531030a23aa11dc23b04cd09ce28b8e57119d08ee07090fb0476383407d80c4847719a496a8531018a03b6072800304ea01dc00580ec81c321ec26880e104764b52135c6650e4215146c688cf1192219448885b911d5099e9fe8f98849b0ad43c390a68497156c96a424990c600e41a2423b890621ec24c91052766442c2ad90ff0ad23c649fe8f990473000c49040e181c2127417340e181c23aea118c4bd090d07b601181ec8453008c42242258a621172111c65f0b95085e3fd821682c3058438b4189843e1ab207ac0cd0312119407a88471182235425c87f5121908862c380d1149a290a10dc21b20ea111c6ed421b888a117c6eb41afa61a03fa0d5c1af035639f40d48ef6843316342c5868b0869085600183e6841f13747c5420d8a621402102c147067d08069fe835283ff0cec58b93b083f74f142da864d01d614b456f842683a300d41064103895e142202cc0fb020500d60ff8f3303f6362c01a8e4100b203ec2858507040a060e07d8017008a019c05884c502b6087c0e84035806a0166791845b1e6500d60fd8d8b03063b5c01a8f330cc6327479a82c9040226cc42d886310be22c441988ff00b23c542248f328403008c0fd8d8b03063b5c799825f04ce16cc76e41ff83fe07ec6c541ff84023c540ff8c9d24d1080679981831dae198c001820f0402390478880350a26216c431885f116220cc47f8215193a016479a4215993a1c62107ccef04023c444188712841b0804788420588923c52101c55b26e5080622a8f3283ff3c4421f8f3283f71184799418380863ccc0fd81ff160a060c79a41ff83f63ccc1448efb00461e749638003153a1a6c5af836502ba2d0a0fdc01f0a7a04ee09d926883cb007416941838046060c58d83811df5016602c86991e39038624890fa8197032c9fe86db271a007c07082948197007c06587e50bfa080431c81170a0906c620480ab076a2952065c38503621eac3d887d70fba1b6c00b86d903ca052c06541b18eca06c427687ea836307ec38786db0db2005c14683b307de0e5c27181b083f71b6436d8639002e16ac9b541f78cf6105a0f7c023018907ae0a180c483d304ac085817b26ea07a4903820f0a5d07a6560831321b1079623182570b2506b60d6855503bf00ec09a91e1081d076645482ab03b1076e1098143071247e4622817b265a008c38541d580920cfa0e5c36d06e507263358746838f1acc25041bd804614b4293921d003a4dd20cec0230a1505be8fc8ce5093505360fe814d0e0e00fc95941178db21b6c00b870f02de122c06f9249261a032408b84f904aa06741ea836a818f229c06386251a0e0214168801f0146135a063c8a70e1e005c36d87df0db21f6c2fe812f018e034a0d8cd530add067e1b886cc83330efc16e418384fe060a0cac5b51a5106461448be8831f153ca0c8185a2c604c20c1c003177505de0bb8e2708aa38020bbc45708c2438a0b4d1431125059606b8712809b19a4026412799fa18ac785848d1e0d046e77684891dd103ce01f80fb09a903be30c8b66810b008c051816501e619d433886430c7e05a41468065010a463419b833f0236010401481b90bdd021633a816902ee02140b68628810b059401180f30cea19c431f833b0372049c0778507010a49220bbc02301e6142a0b2c0f30dc6008c013801d06f219c40b280f30cea190c2858507043e4b3c314918d195a0cdc201819f24910596011812701e60ea2093c6e301e703cc0a180f30cea05dc0b486710db6007c3d3814b024e1e74039812b0006168c068801f09a20ebc5338b71173e17ac05583d10d4203345cb84fb16f5049e00180c50f3a03445c28a5d16ce02ac0ca85910551048e0b3818e81e719cc33880f30cea05dc3ce86db0e1e18fc31d833f0676049c0b2818305fa048c1728781071e1e9c1f04183867e0e6c19d85790aea4ec458b83d3073a21bc0ff82a082cb0cec09385790c7e0f34313855e81e719d40bb81690ce21e7436d8673067603cc001833f16e22e145d88387030623e40b29275098a13ec0e3840c83074ec458b84d681e705dc33886750ce61b6c19d8169000603cc5d8838703064ec42df8b17188a175430781ee83071e740c140f38ce205dc00186750e1e1b6c268833b067e0ec400f86bf14ba2e1c5b3818503220bf45a587a5032a49e41fc80f3170208149564195800629745ab883b05da2bd20c8c67100062df43b58675067e0ec417b879d0c7e18ec3c18b4105ca1e7c1ce8b4b0f4e16445ab81e9041a)) (q (ReplayFast.packedGroup 6 0x378415a8db8800b008c29e40018d7e023c11b800118ae01dc244849100023a7c005808f0d5200149e38e3c800b00146b58ecc800b23ac124885b10c63b0445891e50ab64bd46b6911d001a04447388b090b4e11cc257844b06023aaa000c023003600ac0478077091200140238f0d00060054871803f0062425c334824110be23fc3548d350f8e2184483886323ca1544098810d021e24dc2bf81a70e3e1c743c48dfd1a32345c334823705021c0400080e7238900c63c3800a802b0014005808f00ee1224011803900ee12240478005003600fc11b828100ee1aa4244808f0cd2002c002801b0022005401580471e1a00fc6fe82410096218c8f2803100ee1224047800b000a006c023803f0906434400a802b0022008c7868dfd0cd2090443191e50d52012c01a812d0342015430787bf009a1bfc28540559e1a37f4120886323ca00d49f98bb70c4e112c2ed90c08097216c458800d022643542ae8bb70b4e16dc23984af089611448604039858e1e1c84b40358a624eda018d40521a9006e03b8489011e001424190d10006002c00d8669000600c407d80c5200a19a40e981d71e1a425c01c824110b6450c2d6403181f6005c04a86091a9e06840e181cd1e1a0f5c01c80290482042c5e7401b811e01dc24480051bfa00c400d90e30906434400586690d52090442d885f116223fc01a80551e1a15ac198831f0046425c8188d4f012a012c802815321a9015601a808f0cd201dc24480051bfa00c4120885f11fe216c00d90e30906434400580550cd237f4018824110be23fc43191e510b622c411b93b7022643542ae804b01ca0a040004055916201dc24480051bfa006c871848321a2002c04786690a6214e486a8023009703049ff808927e6012c31382e30b0a048201ac08f0cd201dc24480051bfa00c4120801b0016074c0e681d71e1a438c6fe886323ca00d40d082750a7232e486a872b03d100d60d08130803701dc24480050906002c047801b1e1a00d46fe855103de06840eb9097030a4672025c6a90c1e181c3df85a70d9e11cc37f8102806b3c342a890d101f6031478680390342075c84b81852335006e145800a800b01dc241800b27660014889804b011e08dc96a85690ab63c848868039049223ac8cd82b3215602548c940058016023c334800527664f1c96a80350ab6445c29c811300364e5c9d985e080374ecc02592f501f603b4298855b006a445c089801b211605cc0b582e3038603cc12f939680374e5c12f82630b663f92002c00b011e001400d92f50ab6015407d812480370014005801b00aa018c1258e1880c7112c96a855b21e1015611c808e803700142a8808f0072012c0058669044e01dc1ff916125aa18ec2ad8063104610dc02a801b00d601bc099826b02260924235881d11d6241c3658bd4826738647ef858104ca0304072831680c7002c96a855b000a023c2bd8063004604962a881330072466c3c390ae80c7154433481130e42092428b88eb11921b2c4888136800b1afc047800b278e001496a85310ab63c940318d87004605a48ce812482d31c844308907126e04963c38f0280c7458431d92d5024a4f0a002c08f0cd2002c9e3822700ee1aa41ff8f1300c6361c97a80fb0a62156c79287210afa001442d886110b2241c3428edb0b660a1c9d78ef8800b1c8433481691e06466c002893682d303ec1f283790006352a031c00b278e112c789400b80ee1234241910f09223b1c00580ed00c6387a076c0fb0375018e03b848d0912436c005808f09223b1c0018023006201cc93991190cd208dc22592d521e614c42b18063222a08f43908861120e24dc66d90b280c7097c2bb8270801701dc244848d21b61244763804b1e56002c97a841b0cee44642a880ec801701dc24684911d8e122486d800b26fa4462005c5310e7615cc03b848d1e56002c047873b0072122486d84911d8e012c241910f0cd208dc05890550e6e03b407d80632322218c43091e5120e04c42bf81a10f1e177c0b5817305c5018e07d825f03da16cc031806119c60fc4109818c81db01dc246808f09223b1c70f82750cd203b401c91910267218c8f2818f0261002e047803900ee12442468ec70906443c33486cb11d6218c8f28133001604c40d081691c3e03140728275062d05a6304835f202d023e03b8489091a023c86d93fd1f4502c608887231835023e03b8491091202c47c58e9f011e3c34070c02303d5023e03b848909223a7c0709097045e1afc0118543200a0ad40c5906d011e19e40b487bf0d8a0c7481881a5072a43542ae824f276a0fcc16683eb175d05a68368543200a0fac0b48395063a40c20b4d1ef02d20f1a047c0770912124474f80e10046062c84b8543200a0ad4871906d011e1aa414d83eb0f8e150c80282b510e622541e5818f834203120c5c329212e150c80282b521c6060c18790308307044439182fa81c3008c3c340b180ee120c05893fd1f3902c603b849101c202c49fe818b0ab615a429893b30d7e3b4c6d08fa91f4203ec9c681130e4218ec09293c31f2615f428b88c91222316c3c38f7e824b03ec2ad8d43024a060c101850a83174ea497a8da081634f1c03b80b127fa3b4a058c49101c2062c33d844b1f264ecc7d492d50ab63e8439081130aa202c42bd82728163012c058806f00d61604999418b8922) (ReplayFast.packedGroup 6 0x2c00d805527fa0ca404f8033006b4f6c8704033868606a4088855903be00d44128459092e073c9e490188063005419493fd013e01dc02a801b001e00042a587c70aa200ca00dd3fd001e0c8454b400b800201dc088800f002a0c84187832927fa023c0058df1006e37842ac801b0072358401880871bca068424481de80730444251814e8037003c9fe8321001637841948df1000201dc088814f011e0c84005800f1b6e1aac9fe8de1065237c4000803b00ee1c8c3648deb002a00dc24a84a30912379c6b08de50092006c6f492891be237842ac83fb0e4608b40d081cd0386236c41f88c910b24e4c33f857b084a01b46f1401b8092003c005832127fa378404783291be2000401d80770e461b246f58327045e01bc944400b811e4ff400080770222003c00a8321061e0ca4193801b001638040598dc300760ad41ca86ab0072012c0318135107e450c14c40639c02128c6b8853100f22fba025c00f06520c9c190800100ee023c00d800b27fa380400a8111061e00e433380968073002c6e18395056a4ff47008111016606840d48d7100920232005d3fd0e4619943e3800b0076156423684bb006607240d08d5f122e0124456828f251236f2005c7c70e4604446dc800b09760e540c185310aae2fbc6e980611bea37ec2da8d630342018c303401b811e4ff400080770222003c00a8321061e0ca4193801b016619943e380b708da012c6fd81e1007102de0d08087246102ce7008e230c62199c0d6401b8036015204bc54f03bd0156007832927fa05da00dc08f00ee000439186650f8e006c48885510e8d006e04793fd00ee003c00a80010c5a2324653800d0036358c62680551bf1006e3e387230ab2072400d846d12260ee447f8c431ace34a40ca85a71b1a35a2047d3fd00ee003c00a800106420ca47148def1bfe025c6e0808f08da236c3e4883f1082388446488ab22de003405d8d29032a169c6c68e1a812f0ca400a800f1c5200049fe8dff0ab201dc39183211bde0e5401a8ca71ade2214316804923ca244446d81c903420f140c192891c1d023e0d081a9010e35ba02ac195017601546fa404b8f8e199403b800f002a0004190830f1bf6155c25d8db900620dfc025408d91e24a241d38e1109122d22043c049268901e624a84891c2e07ec7084033806606a40a84077a7fa0c3c00780771b9e115c8184077861e003c23084551b8d01be0e680970b6a4f140fd80eb0c9a01e2031c0492376025c05e80c080c30f24653405585961aa404691d125ce02da026c283218d00b62ac802c8073155c01c87c502a2408473682cb01a1012e23681510e4600bc3a38dff1bea37f448986a911fe114a01cc033005e00ec6b140378cca19ac84c4035835200cc0888723072a0ac409a402d8cd604443919420801f0e0414483712486010c0438061046100061c4802d01f20c9c0078001002a362478784591e6100b6194832703a2000400a8f31001e362471f800301d2008c3c58a66802b0e140118106801f4ff4000832703223cc422a8f0e80030ca419381d1002a1f1c007802d0002153400dc6650e8e498c4934001864e0c3c0008e2f005a0ca40e88015003638b42a684ba80370c9c18780011c5e00b4205800f00360ca40e880150f8e000c1908d2908560a0c01a827b0aa616d471d40358b4e074433286bf0e8e244448988c911fe505c71c85b51c761fbc24f841d009a2c8a016c02d064e00049fe8e34805b0c9c9fe8f0d064e0ca419086bf002a07443e3800127fa00b41878ee9001e006c1118911228623246208ee10d7602845bb8d291e122ec4465402d83c21fbc1b3851f0af22b6a007c00106520c9c0e880150f8e000c332830f0c6e1c8c717800f0daa2404483802d0afe1e2c779402d86520c9c0e8830f0e4614c401a93a91dd1006e0008329064e074400a87c70006199435f830f27fa03f400d86370e461b547178eed1dd2240c01b88ad0841006e19386bf00024ff407e832903a200543e380030cca006c3a38917122622b447f86d50d5238dc4938f0680370c9c9fe832903a2006c2a68f0680370c9c35f800127fa03f419481d1002a1f1c0018665061e0ffc35486d511fa240c41980351c6a3ba4046822d005a461c6be867f05120d240cf8f0500363b6201ac329064e00e2016c02d01650006194832703a200543e38003061e012c02a80010cf6326488f800d0a62018c0378eed1de21aa439080348003012c194832703a20054001830f011e000408d800d0e461f1c33280e51e0e3b8447d839500ee08ac47e8911023e34d2072c4891dc61aac03b88fd0e0a34d2047c04b06520c9c0e880150f8e000c332830f001a023c0738d9901ca23f48a1887f1dd9039e76f8ee31dc20fec391822d0f8e19943548c43230e240448386970e8103963e386650d56366447e8077a28618b403b408f9de63c6477283950d8d01de391829c80ab0c84194804b064e005400180f900a901be3e38723097600d43548ee280c71c1477284bb1de5015635f87ef03a21f1c0938b72809b0bbc1788bc9266e2a22025c0970092008c06140398a9a074201ac66506b21d1a018c6bb0a3a22a200ac32706420054144804300623bf40438067087a3bfa018c30b002900ae033808680370ff40fa401586420c9c6bd93fd1dfa0c9c19084591e05003601185428017))) (q (q (ReplayFast.packedGroup 6 0x8c00d927107be180c9d48025048a018c09f90f705b5018e654802e804b0124a0180250a860f8c06b82da809f17ec48292490231012e94b920101fe045c0b24047870a006a01fca6305da2bea00dc03f00360f7c022403f87be01a40b280f700d1006e00d83df008e012419f802323b2015200dc03f07be008c02581430036018c30181cd00d201ac051822925f618142c485e50c8e013c0ad823480d70f7c0b240698046476458d406387be050c0258001007e008ca0180d48097050c01f83df0046006c19f92271a3e14942a181cd240a14fc1ef833f244e347c01181fd0b1100fe1ef8023002e012c0fc81f303fa00fc1b880630b120772031c09107be074c277808b00d20bd201fc03f0809012e1ef83710096011c0ea404b802e018c0ac804a80c7008c2f2405586f6058458d40538db21bf200ec775003900f6336828c805b1c3c237401da3ea4ba410f92230bb6229a003c0230426001c940803d070a013c1c483710702014c0b885f50bfe00b494b801d038a0c9426a821506920154112401d86f2007400083a50846018c5d8821480c70b8436692d280a7001c01e816b02e2084c0118479029a4cb2027c03f0386135201ed281004600f44538507018e49a201ed2810bea0234064402d800e468c97a4007a50217fc2fa800702b6018c2c78d430c3e3602003c5ff000e076c069401581b2005422584491bf900562de90c0800f050c10985ff0bea01ac94b802302f647c4027800706a600546ad940f00a6000419281d904b2233200ac2130bfe17d403591f1009e2ec401e800702f64a5c03781d723760054016844d104a26e400082c70c0101be10985ff0bea01ac8f8804f000e008c1a9817b06a20e240298001104a23341648600809f4b5420a8413278211ec31d806d009e43c42258e18807b332c0bd803d07d20e140118b1a800f35fc0ab835302aa47c401e83e90bea17fc94b82130046001c03684c3097e18ec32381db07060834538403da66200f2035c51525661442031c15b002e084c6bf85c3027205040df806b01ba166410c86471a9900f60a182130bfe00f41c48bcd1b0217d41c2834900ab056c2c5858f0ef206f201ec5f50bfe02345e681db252e084c0a1817902ae12fc0aa817b25ea023c00b91f919ca1e6c73485ab007a061c3088055005a1af201ec4f10f3a1e1494b81d7065e1804016803d182603c412f816f00c601ba047cbbd0b2a2efa046c1430ba9022636d86d90229021e011850680f30dec16d407781a208241038a5680df0dcc0e5820e80c701bc031807709463e9c1378f4680ef394c1378e4280df0eec251834a80c7098c13c8e5d09463f8a030c21b080d015604a8023018a084c11980c3007e08fa026c2ed05de29a400f8b9c808b050c0c3403b89d6134a018c2d9091e1464934402f805e0e1401840398ea61d8c2314031805e00e414a802f00fa005c01d8123000600c48d185d516ce16545b440318006005c02680310d6a1bf426640318062492407f927080770114026802f010600e4018828d01b607f40fc825500fa005c02a803b07dd015600b802f008a036c018804d24e2020c01c828d04aa038c1a383e3059e07e464e807d258e000c5a98b7301a20f0c17483e10606051c09480b505750116017803900620134146825524da011493883cf00aa1ad402bc0850dc901560268039005e06e464e92c7000636d459f84f0808b005c018804d24da1ad437e804480a3026416a404da4d200c2025c2130df1011600184cc8077051c1834039806200bc01c8285027500e601780310526095401c92691b6a19d431284b1096900e69fe802f00620a4c12892c700062cfc5b881971a16332c0c0403782f6020c16a4033843e1322018c0230062000c30e4031a58e00be01987a70062007c01780370b4a2cda01bc031005e169458f40358bce0142018c01f19f20dba017c03106de21d4017403389b600c6018801f00062dbc177933716a500c60018af0805f000c5b8402d818e1b8a015c045005500a601780330052000440d402984be00a4011802f006a4c34000802d069200c42218507148100d612f8029008a008c0f240338052097c017802d069210f4000803184c23e4a017c25f0346477c017826904be00a41a484f0805f097c014802d06923f2c21e8fd2805b09b413b827f04be00a41a484491e7a00047db4029945600b413f8028805b00b45158dad04d200a2016ca2b04fa00a60008cbc80370cf40008338802b0054225843d1bc1005684784571bc5003e05780ef01a1003603e80830051002e1c2828c80030004005805500ee4f6c0058457005a006c02a8015001e01dc000800d194e220443887c7000601840d08087200a1aac14c400d805a003c00d8077072a0034802402d8036015400a87c70cca01dc000800b005e4ea429880b0802b003c02a801b0002002c03b8015001a00b41ca93db203100b601693a90a6201dc02a8001001600bc216402d801e012402a8077000200c401680890066329c44291e52816236a019c00f00ee006c0058015072a003422c9018805b0154000801b001600bc03b8111002a11040168057006618b417c8ca706820e54006900d009a3eba019c559005e479a016c3fb022208b440c881d107e2444441802c8063005403b8055001600d4000400f802a00c4000800f00ee) (ReplayFast.packedGroup 6 0x1acc02b401f805211c200dc01b001b00340058c9d014d006e006800b003e00ec3878c9d010a006c07f927900d6189c30d8007001600bc0088003007613c400f840907d60ba4a1d8083013a0eda00dd22301fd0036005803b00d20132005c011007600c410886f1001a0e2c3c0800b02be00b2006c8230055002e01d80310422002c00b803322ce45e439b800d08c61acc00d400d80760bfc8b380170cea19c46f6811d001a0cfc04d8d548063002c00b80310d1e01c44118d0b019e1bc407186b502ea015c6aa80a10d6a005c01d86250dca354433a8204806300ac01d8293002e00f432286b3191e00c4291801b009500c601d828d007a4ff41498645079e323c35986b10db200ac260800b009201146778067008619d400b84c505ca00c40cd860b000601541c183330ae101568e18ac8807b00ac01d829319de0a3433a801709160b7c01e84e308c610bc07f85bb244500f601d828d002e0a4c677806718c201ec336402b8076005c1498067086e191437e84331996341c010c0cb0011002e005803b004e00ac010805a80170084005882300b2148c8fa400b8016008402e8cef00ce005c01d867500be3184291807b007a341c02a405d804200ec1008294804300ec02e80630042208c1494021a7863734010406380ba00ec02688231aee00840148ccb23f211c202ec70f00ba0404016403d807a47d202ec77d002e042402b86b5019d00f62c185c900ba00ec01e405d8076040467784e080b3160c68586f1020200b438b40378076327401b92aa809b00ec01340378196009a019c64704ae0162016c5c900ad008603380be80274f0c8f5806c801f003c0ae8010801f00ec5a18073172a00441bd801724f22d7c03a80d10412008c10f800f06ca2e6c9118199077e171c129825500f201340198b9d002600dc15186dd0b9d004e14b80170256051c1de829f169d003e0398b950046299403a80d100262e0c010812b005a018c2f9800f17222dbc062805d16f2492469493c709bd018e0399223172900ce91188a70eea17cc031402d825603440398b9524f22d7c5ce807f0bda221c450884d005a06da010c07501a201cc5ca8013170617542ca8b8a802701cc5ca927916be00441bd8017006624cc0098021173a0edc4438297053e22649948b4e80eb01cc0038b9480e7266421c859f170500b601680a916dd01be19a872d0745012600f804906f61a0a035c0070189017626c805c80b3192c02c4061834206c202ec5d901e9016e152835280b318ec1534055a786208c270404f85861e72026d1f905c900d6001803514a500fe00185f0803b005c0a484e5027a007201dc385002100d659e82f3168500c63ff805b099d00b605580ad01a1003e3ed87df006217f494b92ab006a189c04284f1005a031c2e685a9094e05f427893c300b2323c2c1804f09fa079c0074035806217f4955803a806300c401a803b0ce64ff49c681c7052213d4030403b9966113c22d906c806b00c48d7803b20fe118422a8dd9193a419a018c031002e067436d870f0db216a4245856c80631f7c3ce4025843a0e3200ec099076d006e08e8d5480330b041f040118f4e008c00c8b1b002e0dec38986d90db600440e0825b078200c2008c01d00320154001836316360dec389802f004a006c00b803502ea037c01f921504ba065c0089152807f037c001930d005200fa01ac37b0e261b6401280030036034401a930d006200a43be868b007f091c1108e76806b431c1d987dd0f621f6c27c81ab19d24f44052401d80322c6c00b837b00d5006600e82151636006400b837b0e2600d43bb81930a56184c105825b01be033c15c92fd00b900d60378b1b00320dec3898085003a085400b8d070e260c6c35a8613025d007600c80350006167c01f85310006165491180070c1a007452f82ed15ed00d600180350b3e2d7201ac0030a6200642ca9223000e2d6400e860c8033000c01a801915fd00d604480198b4601d401a801906d2022200cc00300ea085403b8159006a0d840a5922d007e0fac1bd93270822005c026801901a101360018a43029605ec03981b5005d00d603b8075042a01bc2688b1b0006013457f8b01011600d4068408b80062c04046808b15ed02360ac800325fa459c47c808d15f1013603b815900ea08540018089009a0bb42ce8a5f25fa459c47c8a61011b14341a486871536034203bc00300ea01dc046808905da2a62046c07700062c82045c0070b3600fa03bc00306c601d410a806f09a22c6c04580d100ee2c0401ac035110e00fc45084fb0312225c0178af303662be203bc06f1636000c02682ed00ee221c01f88a109f6062444b802f14b606cc530408b80de2c6c0a282131b02157c1a492e901464dc203bc62300de1344001804d006a03440a2821322fa06ba03ac00316c201d40018007189d01d60018a5715de2d8c10a806f09a22c6c068807701162d7427d8189005e2d545ad80ab00ea033441e81b28117000c2d28b60809b000c0268b628113000c43382ed16c101be9388b1a80d7022405c4069852a4ff400a40638192141a028c56f09c60c22012c01f0049013e73a84551cfd012e0b1858d03fa3552023c16d00a10096062801b80361d943ac92970861006e00d802507be14d2012c023004a0f7c025801a804b0dec1ef8047004a050c19f4025809e)) (q (ReplayFast.packedGroup 4 0xf840374005800600441bd819904aa0efc16d800900160fd4010800f00621d941518005001a004a007c0090022002c0018001001e0dec0cc8253077e0b6c00f808302ba0cec0ff8b17042e4d040ce80870baa0322001c01106f6066412a8003052a05ec8f58143065a03840fb80d107e602042a58a97005600ba009c5a100450026008837b001200940098023105a167c0024013802e095410f84c1009e1e741df8013004e0b6c00a82a3001900762d28022801f00440019271052a005c0dc806501060074007809311da087c071924909960284014401d80060dec0bf821d162a2b240ad801d0abd003e001800f004200b434d907f06ca168c2ce85a516b2164429d8b5c802f0a340008292801b005c0064031802e00e2011c023007d00b601180348057008c0304029802e0b52013c0170db900860118a9c800b008c5384001800200141bd8198803f005c0b3801e80130024389401f8082011a00dc00926e21c4c3cd81e2801b020c10f807d05a9002e9348009801a006c0148037002e00ec02986d90db613ec378800b057a007c17285bb020a1ebc0288008803f00a436c800d0016005c36d801b0de20af401d805309f600840138243003d008601486d90db6005c006800b00361bc415e803b00a613ec010402980361bc40058eb9001a) (q (ReplayFast.packedGroup 1 0x574003833b067e2c5c00c82130a7d001e004800700360082003c01b002205741bd83bf05b6000c0cc8253003e001400e8001077e001c10f800d053e) (ReplayFast.packedGroup 0 0x11070a0044963800500220dec0cc8253077e0b6c001801f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32169 : (runProg 6 (evenMask 217) (s32169,get4 s32169 0) p32169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h44 h76 h86 h87 h88 h90 h100 h102 h108 h116 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s32169 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3258 127),Z7444,(R u1 Z3 1)⟩,⟨(R u79 Z755 79),Z4628,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5805 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2390,Z6847,Z2390,Z2390⟩⟩,⟨⟨Z179,Z3557,Z7671,Z179⟩,⟨(R u24 Z989 24),(R Z4870 u102 102),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1926,(R Z6092 u116 116),Z1926,Z1926⟩,⟨(R u49 Z2597 49),Z6980,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3814,Z7806,(R Z400 u88 88)⟩,⟨(R u90 Z1265 90),(R Z5207 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2076,Z6504,Z2076,Z2076⟩,⟨(R u24 Z2863 24),Z7122,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z618,(R Z4192 u86 86),Z618,Z618⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5399 u86 86),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2215,Z6740,Z2215,Z2215⟩,⟨(R u127 Z3063 127),Z7246,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3325,Z7578,(R u65 Z28 65)⟩,⟨(R u79 Z792 79),Z4688,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z1771 36),Z5833,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6879,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3618,Z7703,(R u65 Z239 65)⟩,⟨(R u87 Z1064 87),Z5062,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z1942,Z6164,Z1942,Z1942⟩,⟨(R u36 Z2667 36),Z6999,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u65 Z447 65),Z3868,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1325 90),(R Z5282 u102 102),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2115,Z6572,Z2115,Z2115⟩,⟨(R u49 Z2920 49),(R Z7155 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z671,(R Z4272 u86 86),Z671,Z671⟩,⟨Z1482,Z5601,Z1482,Z1482⟩,⟨(R u44 Z2254 44),(R Z6761 u116 116),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3125 63),(R Z7280 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3417,Z7606,(R u65 Z63 65)⟩,⟨(R Z889 u26 26),Z4765,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u36 Z1822 36),Z5867,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2528 113),Z6900,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3680,(R Z7738 u116 116),(R Z295 u102 102)⟩,⟨(R u24 Z1091 24),Z5144,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2007,Z6248,Z2007,Z2007⟩,⟨Z2755,(R Z7024 u116 116),Z2755,Z2755⟩⟩,⟨⟨(R u76 Z496 76),(R Z3988 u86 86),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1341,(R Z5345 u86 86),Z1341,Z1341⟩,⟨Z2144,Z6648,Z2144,Z2144⟩,⟨(R Z2987 u26 26),Z7181,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z705,Z4458,Z705,Z705⟩,⟨Z1515,(R Z5720 u102 102),Z1515,Z1515⟩,⟨Z2344,Z6791,Z2344,Z2344⟩,⟨Z3184,Z7343,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3493,Z7641,(R u65 Z115 65)⟩,⟨(R u24 Z971 24),(R Z4794 u86 86),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6016,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u49 Z2544 49),Z6931,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3758,(R Z7766 u116 116),(R u79 Z344 79)⟩,⟨(R u24 Z1193 24),Z5183,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2038,Z6416,Z2038,Z2038⟩,⟨(R (R Z2802 u86 86) u102 102),Z7072,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z555 79),Z4048,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1394,(R Z5371 u86 86),Z1394,Z1394⟩,⟨Z2170,Z6720,Z2170,Z2170⟩,⟨Z3008,Z7219,Z3008,Z3008⟩⟩,⟨⟨Z722,Z4542,Z722,Z722⟩,⟨(R Z1550 u86 86),(R Z5789 u102 102),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2361,Z6829,Z2361,Z2361⟩,⟨Z3221,(R Z7392 u116 116),Z3221,Z3221⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u63 Z3266 63),Z7454,(R u1 Z7 1)⟩,⟨(R u15 Z761 15),Z4640,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5809 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2397,(R Z6853 u116 116),Z2397,Z2397⟩⟩,⟨⟨Z194,Z3575,(R Z7685 u116 116),Z194⟩,⟨Z1010,(R Z4875 u102 102),Z1010,Z1010⟩,⟨Z1930,Z6108,Z1930,Z1930⟩,⟨(R u113 Z2633 113),Z6984,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z405 u88 88),Z3828,(R Z7815 u116 116),(R Z405 u88 88)⟩,⟨Z1280,Z5247,Z1280,Z1280⟩,⟨(R Z2080 u102 102),Z6528,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u24 Z2877 24),Z7131,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u15 Z622 15),Z4212,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5404 u86 86),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R Z2236 u108 108),Z6746,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u44 Z3083 44),Z7250,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3345,Z7589,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4700,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1782,Z5840,Z1782,Z1782⟩,⟨(R (R Z2503 u108 108) u128 128),Z6883,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩⟩,⟨⟨Z261,Z3635,Z7710,Z261⟩,⟨(R u24 Z1078 24),(R Z5075 u86 86),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z1946,Z6192,Z1946,Z1946⟩,⟨(R u49 Z2706 49),Z7003,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z455,Z3878,Z455,Z455⟩,⟨(R u90 Z1329 90),Z5295,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2131,(R Z6592 u116 116),Z2131,Z2131⟩,⟨(R u113 Z2943 113),Z7162,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z688,(R Z4292 u86 86),Z688,Z688⟩,⟨(R Z1495 u95 95),Z5640,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2300,Z6768,Z2300,Z2300⟩,⟨(R u63 Z3140 63),(R Z7291 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3452,Z7612,(R u65 Z67 65)⟩,⟨(R Z913 u86 86),(R Z4775 u102 102),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5871,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2532 113),Z6906,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3697,Z7742,(R (R Z299 u86 86) u102 102)⟩,⟨Z1095,(R Z5159 u102 102),Z1095,Z1095⟩,⟨Z2024,Z6272,Z2024,Z2024⟩,⟨Z2769,Z7032,Z2769,Z2769⟩⟩,⟨⟨(R u76 Z500 76),Z4008,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1364,(R (R Z5354 u86 86) u102 102),Z1364,Z1364⟩,⟨(R u44 Z2148 44),Z6672,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z2991 u26 26),Z7187,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z710,Z4492,Z710,Z710⟩,⟨(R Z1525 u26 26),(R Z5724 u102 102),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2349,Z6810,Z2349,Z2349⟩,⟨Z3196,Z7351,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3500,Z7646,(R u65 Z126 65)⟩,⟨(R u24 Z975 24),(R Z4798 u86 86),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1879,Z6032,Z1879,Z1879⟩,⟨(R u49 Z2548 49),(R Z6943 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3762,Z7774,(R u24 Z365 24)⟩,⟨(R u24 Z1197 24),Z5189,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u36 Z2042 36),Z6444,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2806,Z7097,Z2806,Z2806⟩⟩,⟨⟨(R u76 Z594 76),(R Z4156 u102 102),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1412,(R (R Z5384 u86 86) u102 102),Z1412,Z1412⟩,⟨Z2180,Z6725,Z2180,Z2180⟩,⟨Z3018,Z7225,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z731 15),(R Z4592 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1606,(R Z5793 u102 102),Z1606,Z1606⟩,⟨Z2365,Z6833,Z2365,Z2365⟩,⟨(R Z3225 u128 128),Z7421,(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3271 63),Z7466,(R u65 Z19 65)⟩,⟨(R u15 Z768 15),Z4660,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1758,(R Z5813 u102 102),Z1758,Z1758⟩,⟨Z2401,Z6862,Z2401,Z2401⟩⟩,⟨⟨(R u65 Z221 65),Z3595,Z7689,(R u65 Z221 65)⟩,⟨(R Z1020 u116 116),Z4881,(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z1934,Z6128,Z1934,Z1934⟩,⟨(R Z2645 u116 116),Z6990,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u1 Z414 1),Z3842,(R Z7830 u116 116),(R u1 Z414 1)⟩,⟨(R u90 Z1317 90),Z5261,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2089,Z6544,Z2089,Z2089⟩,⟨(R (R Z2906 u116 116) u128 128),Z7136,(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z647 79),Z4236,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u76 Z1440 76),(R Z5409 u86 86),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2241,Z6751,Z2241,Z2241⟩,⟨(R u44 Z3091 44),Z7258,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3376,(R Z7594 u116 116),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4716,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1812 u100 100),Z5846,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2510 49),Z6889,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z268,Z3661,Z7722,Z268⟩,⟨Z1082,(R Z5082 u86 86),Z1082,Z1082⟩,⟨Z1978,Z6212,Z1978,Z1978⟩,⟨(R u113 Z2731 113),Z7010,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z3883,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R u90 Z1333 90),Z5301,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2136,Z6608,Z2136,Z2136⟩,⟨(R u113 Z2953 113),(R Z7170 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z693,(R Z4302 u86 86),Z693,Z693⟩,⟨Z1500,Z5661,Z1500,Z1500⟩,⟨Z2318,Z6778,Z2318,Z2318⟩,⟨(R u127 Z3154 127),Z7322,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3460,(R Z7620 u116 116),(R u65 Z71 65)⟩,⟨(R u87 Z948 87),Z4783,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u36 Z1830 36),Z5956,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2536 113),Z6910,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3719,(R Z7751 u116 116),(R u15 Z318 15)⟩,⟨(R u87 Z1168 87),(R Z5163 u102 102),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2030,Z6308,Z2030,Z2030⟩,⟨Z2776,Z7040,Z2776,Z2776⟩⟩,⟨⟨Z512,Z4024,Z512,Z512⟩,⟨Z1375,(R Z5361 u86 86),Z1375,Z1375⟩,⟨(R u44 Z2152 44),(R Z6701 u116 116),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2997,Z7192,Z2997,Z2997⟩⟩,⟨⟨Z714,(R Z4518 u102 102),Z714,Z714⟩,⟨Z1530,Z5736,Z1530,Z1530⟩,⟨Z2353,Z6816,Z2353,Z2353⟩,⟨Z3201,Z7363,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3521,Z7651,(R u65 Z130 65)⟩,⟨Z980,Z4852,Z980,Z980⟩,⟨Z1896,Z6060,Z1896,Z1896⟩,⟨(R u113 Z2572 113),(R Z6968 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z375,Z3767,(R Z7784 u116 116),Z375⟩,⟨(R u24 Z1201 24),(R (R Z5199 u86 86) u102 102),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2046,Z6464,Z2046,Z2046⟩,⟨(R u127 Z2840 127),Z7101,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4172,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5388 u86 86) u102 102),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R Z2184 u108 108),Z6730,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3045 127),(R Z7235 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4600 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1653 u88 88) u95 95),(R Z5797 u102 102),(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨Z2375,Z6838,Z2375,Z2375⟩,⟨(R u63 Z3232 63),(R Z7431 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R Z7486 u116 116),(R u65 Z23 65)⟩,⟨(R u79 Z788 79),Z4676,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1762 u100 100),Z5817,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6871 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3614,Z7695,(R u65 Z232 65)⟩,⟨(R Z1045 u23 23),Z4898,(R Z1045 u23 23),(R Z1045 u23 23)⟩,⟨Z1938,Z6144,Z1938,Z1938⟩,⟨Z2656,Z6994,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z437 65),Z3849,(R Z7850 u116 116),(R u65 Z437 65)⟩,⟨(R u90 Z1321 90),Z5265,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2108,(R Z6559 u116 116),Z2108,Z2108⟩,⟨(R (R (R Z2911 u88 88) u116 116) u128 128),(R Z7149 u116 116),(R (R (R Z2911 u88 88) u116 116) u128 128),(R (R (R Z2911 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z658 79),Z4243,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1471,(R Z5414 u86 86),Z1471,Z1471⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6755,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7269 u116 116),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3395,Z7601,(R u1 Z43 1)⟩,⟨(R Z885 u26 26),Z4751,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1817,Z5857,Z1817,Z1817⟩,⟨(R u49 Z2524 49),Z6895,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z273,Z3672,(R Z7731 u116 116),Z273⟩,⟨(R u24 Z1087 24),Z5134,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2001,Z6227,Z2001,Z2001⟩,⟨(R u113 Z2744 113),Z7018,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u76 Z486 76),Z3980,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u90 Z1337 90),Z5310,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u44 Z2140 44),Z6628,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2961,Z7177,Z2961,Z2961⟩⟩,⟨⟨Z697,(R Z4308 u86 86),Z697,Z697⟩,⟨Z1508,Z5704,Z1508,Z1508⟩,⟨Z2328,Z6783,Z2328,Z2328⟩,⟨(R u127 Z3165 127),Z7339,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3467,(R Z7630 u116 116),(R u1 Z92 1)⟩,⟨(R u87 Z960 87),(R (R Z4790 u86 86) u102 102),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R u36 Z1834 36),Z5992,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2540 113),Z6920,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3738,Z7758,(R u79 Z335 79)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),Z5174,(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2034,Z6328,Z2034,Z2034⟩,⟨Z2781,Z7058,Z2781,Z2781⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4036,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1389 u95 95),(R Z5367 u86 86),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2156,Z6712,Z2156,Z2156⟩,⟨(R u90 Z3004 90),Z7200,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z718,Z4532,Z718,Z718⟩,⟨(R u90 Z1538 90),Z5749,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2357,Z6822,Z2357,Z2357⟩,⟨Z3210,(R Z7380 u116 116),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3528,Z7663,(R u76 Z172 76)⟩,⟨Z985,Z4857,Z985,Z985⟩,⟨(R Z1920 u102 102),Z6072,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2576 113),Z6974,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z390,Z3774,Z7799,Z390⟩,⟨(R Z1259 u26 26),(R Z5203 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2050,Z6488,Z2050,Z2050⟩,⟨(R u127 Z2849 127),(R Z7115 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4188,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1427,(R Z5394 u86 86),Z1427,Z1427⟩,⟨(R Z2188 u108 108),Z6736,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3056 127),Z7239,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4616 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z1657 u88 88) u95 95) u128 128),(R Z5801 u102 102),(R (R (R Z1657 u88 88) u95 95) u128 128),(R (R (R Z1657 u88 88) u95 95) u128 128)⟩,⟨Z2381,Z6842,Z2381,Z2381⟩,⟨(R u127 Z3253 127),Z7437,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3260 127),Z7445,(R u1 Z4 1)⟩,⟨(R (R u79 Z757 79) u95 95),Z4634,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5806 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2393,Z6848,Z2393,Z2393⟩⟩,⟨⟨(R u76 Z181 76),Z3559,Z7677,(R u76 Z181 76)⟩,⟨Z998,(R Z4872 u102 102),Z998,Z998⟩,⟨Z1927,Z6096,Z1927,Z1927⟩,⟨(R u49 Z2598 49),Z6981,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3816,Z7807,(R Z402 u88 88)⟩,⟨(R u90 Z1267 90),Z5236,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6512,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2871,(R Z7125 u116 116),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z619 15),Z4202,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u90 Z1433 90),(R Z5400 u86 86),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2229,Z6742,Z2229,Z2229⟩,⟨Z3068,Z7247,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3326,Z7582,(R u65 Z29 65)⟩,⟨(R u79 Z793 79),Z4692,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u36 Z1772 36),Z5835,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2454,Z6880,Z2454,Z2454⟩⟩,⟨⟨Z244,Z3619,Z7705,Z244⟩,⟨(R u87 Z1065 87),(R Z5064 u102 102),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z1943,Z6168,Z1943,Z1943⟩,⟨Z2669,Z7000,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z449 65),Z3873,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1326 90),(R Z5284 u102 102),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2116,Z6576,Z2116,Z2116⟩,⟨(R u49 Z2921 49),Z7157,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z677,(R (R Z4280 u86 86) u102 102),Z677,Z677⟩,⟨Z1490,Z5605,Z1490,Z1490⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6762,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u63 Z3127 63),(R Z7287 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3418,Z7608,(R u65 Z64 65)⟩,⟨(R u90 Z904 90),(R Z4768 u86 86),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5868,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u113 Z2529 113),Z6901,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3684,Z7739,(R (R Z296 u86 86) u102 102)⟩,⟨(R u24 Z1092 24),Z5145,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2009,Z6256,Z2009,Z2009⟩,⟨Z2762,Z7025,Z2762,Z2762⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4000,(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1343,(R Z5349 u86 86),Z1343,Z1343⟩,⟨Z2145,Z6660,Z2145,Z2145⟩,⟨(R Z2988 u26 26),Z7184,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z706,Z4472,Z706,Z706⟩,⟨Z1516,(R Z5721 u102 102),Z1516,Z1516⟩,⟨Z2345,Z6792,Z2345,Z2345⟩,⟨Z3190,Z7345,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3495,Z7643,(R u65 Z116 65)⟩,⟨Z972,(R Z4795 u86 86),Z972,Z972⟩,⟨Z1871,(R Z6020 u116 116),Z1871,Z1871⟩,⟨(R u49 Z2545 49),Z6935,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z3759,(R Z7767 u116 116),(R u87 (R u79 Z346 79) 87)⟩,⟨(R u24 Z1194 24),Z5185,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2039,Z6420,Z2039,Z2039⟩,⟨(R (R Z2803 u86 86) u102 102),Z7074,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4128 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1399,(R Z5372 u86 86),Z1399,Z1399⟩,⟨Z2171,Z6721,Z2171,Z2171⟩,⟨(R u90 Z3009 90),Z7220,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z723,Z4544,Z723,Z723⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5790 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2362,Z6830,Z2362,Z2362⟩,⟨Z3222,(R Z7395 u116 116),Z3222,Z3222⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3267 63),(R Z7458 u116 116),(R u1 Z9 1)⟩,⟨(R u15 Z762 15),Z4648,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1712,(R Z5810 u102 102),Z1712,Z1712⟩,⟨(R Z2398 u102 102),Z6854,(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨(R u1 Z200 1),Z3579,(R Z7686 u116 116),(R u1 Z200 1)⟩,⟨(R Z1017 u88 88),Z4877,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1931,Z6112,Z1931,Z1931⟩,⟨(R u113 Z2634 113),Z6985,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z406,Z3829,(R Z7816 u116 116),Z406⟩,⟨Z1287,Z5255,Z1287,Z1287⟩,⟨(R (R Z2082 u100 100) u102 102),Z6532,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u24 Z2878 24),Z7133,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4220 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u76 Z1437 76),(R Z5405 u86 86),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R Z2237 u108 108),Z6747,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3085 44),(R Z7254 u116 116),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩⟩,⟨⟨⟨Z35,Z3352,Z7590,Z35⟩,⟨(R u49 (R u1 Z830 1) 49),Z4704,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1783,Z5841,Z1783,Z1783⟩,⟨(R Z2504 u128 128),Z6884,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z262,Z3637,(R Z7715 u116 116),Z262⟩,⟨(R u24 Z1079 24),(R Z5077 u86 86),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z1948,Z6196,Z1948,Z1948⟩,⟨(R u49 Z2707 49),(R Z7006 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z459,Z3879,Z459,Z459⟩,⟨(R u90 Z1330 90),Z5296,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2133,Z6596,Z2133,Z2133⟩,⟨(R u113 Z2946 113),(R Z7167 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z689,(R Z4298 u86 86),Z689,Z689⟩,⟨(R Z1496 u95 95),Z5645,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2303,Z6775,Z2303,Z2303⟩,⟨(R u127 Z3151 127),Z7292,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3455,Z7614,(R u65 Z68 65)⟩,⟨Z917,Z4780,Z917,Z917⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5872,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2533 113),Z6907,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3703,Z7744,(R u15 Z305 15)⟩,⟨Z1096,(R Z5160 u102 102),Z1096,Z1096⟩,⟨Z2027,Z6280,Z2027,Z2027⟩,⟨Z2773,(R Z7034 u116 116),Z2773,Z2773⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),(R Z4016 u102 102),(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,⟨Z1366,(R Z5356 u86 86),Z1366,Z1366⟩,⟨(R u44 Z2149 44),(R Z6692 u116 116),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2992,Z7189,Z2992,Z2992⟩⟩,⟨⟨Z711,Z4500,Z711,Z711⟩,⟨(R Z1526 u26 26),Z5729,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨Z2350,Z6812,Z2350,Z2350⟩,⟨Z3197,(R Z7359 u116 116),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3501,Z7648,(R u65 Z127 65)⟩,⟨(R u24 Z976 24),Z4827,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1880,Z6040,Z1880,Z1880⟩,⟨(R u49 Z2549 49),Z6944,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z366,Z3763,Z7775,Z366⟩,⟨(R u24 Z1198 24),(R Z5195 u86 86),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u36 Z2043 36),Z6452,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u63 Z2814 63),Z7098,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u76 Z599 76),Z4160,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R Z1420 u12 12) u26 26),(R (R Z5385 u86 86) u102 102),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2181,Z6727,Z2181,Z2181⟩,⟨(R u63 Z3024 63),Z7227,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4593 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u24 Z1617 24),(R Z5794 u102 102),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2366,Z6835,Z2366,Z2366⟩,⟨(R Z3226 u128 128),Z7423,(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3272 63),(R Z7471 u116 116),(R u65 Z20 65)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4664,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5814 u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6866 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3598,Z7690,(R u65 Z225 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z4886,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z1935,Z6132,Z1935,Z1935⟩,⟨Z2652,Z6991,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z415 1),Z3845,(R Z7831 u116 116),(R u1 Z415 1)⟩,⟨(R u90 Z1318 90),Z5262,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2095,Z6548,Z2095,Z2095⟩,⟨(R (R (R Z2907 u88 88) u116 116) u128 128),(R Z7142 u116 116),(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R (R Z2907 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z648 79),Z4238,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1447,(R Z5410 u86 86),Z1447,Z1447⟩,⟨(R u44 Z2243 44),Z6752,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3101,(R Z7262 u116 116),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3378,Z7596,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4720,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1813 u100 100),Z5848,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2511 49),Z6890,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z270,Z3666,(R Z7727 u116 116),Z270⟩,⟨Z1083,(R Z5084 u86 86),Z1083,Z1083⟩,⟨Z1989,Z6220,Z1989,Z1989⟩,⟨(R u113 Z2732 113),Z7012,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3884,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u90 Z1334 90),Z5304,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u44 Z2137 44),Z6616,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u113 Z2955 113),(R Z7171 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z694,(R Z4303 u86 86),Z694,Z694⟩,⟨Z1502,(R Z5676 u102 102),Z1502,Z1502⟩,⟨Z2319,Z6780,Z2319,Z2319⟩,⟨(R u127 Z3162 127),Z7332,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨Z87,Z3462,Z7622,Z87⟩,⟨(R u87 Z949 87),(R Z4786 u86 86),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨(R u36 Z1831 36),Z5960,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2537 113),(R Z6914 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3724,Z7752,(R u79 Z328 79)⟩,⟨(R u87 Z1171 87),(R Z5164 u102 102),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨(R u36 Z2031 36),Z6312,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2777,(R Z7050 u116 116),Z2777,Z2777⟩⟩,⟨⟨(R u15 Z531 15),Z4028,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1376,(R (R Z5364 u86 86) u102 102),Z1376,Z1376⟩,⟨Z2153,(R Z6703 u116 116),Z2153,Z2153⟩,⟨(R u90 Z2998 90),Z7193,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z715,(R Z4520 u102 102),Z715,Z715⟩,⟨(R u90 Z1532 90),Z5740,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2354,Z6817,Z2354,Z2354⟩,⟨Z3202,(R Z7367 u116 116),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z141,Z3522,Z7653,Z141⟩,⟨(R u24 Z981 24),Z4853,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1897,Z6064,Z1897,Z1897⟩,⟨(R u113 Z2573 113),Z6971,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z380,Z3769,(R Z7791 u116 116),Z380⟩,⟨(R u24 Z1202 24),(R Z5200 u86 86),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u36 Z2047 36),Z6472,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 (R u87 Z2841 87) 127),(R Z7104 u116 116),(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4176,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u90 Z1424 90),(R (R Z5389 u86 86) u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2185 u108 108),Z6731,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3049 127),Z7236,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4604 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R Z1654 u88 88) u95 95) u128 128),(R Z5798 u102 102),(R (R (R Z1654 u88 88) u95 95) u128 128),(R (R (R Z1654 u88 88) u95 95) u128 128)⟩,⟨Z2377,Z6839,Z2377,Z2377⟩,⟨(R u63 Z3234 63),Z7432,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3320,Z7488,(R u65 Z24 65)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4680,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1763 u102 102),Z5824,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6872,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3615,Z7696,(R u65 Z233 65)⟩,⟨(R Z1046 u23 23),Z4899,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1939,Z6148,Z1939,Z1939⟩,⟨(R u36 Z2664 36),Z6995,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u65 Z440 65),Z3854,(R Z7852 u116 116),(R u65 Z440 65)⟩,⟨(R u90 Z1322 90),Z5266,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2110,(R Z6560 u116 116),Z2110,Z2110⟩,⟨Z2912,Z7150,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z659 79),Z4244,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1478,(R Z5415 u86 86),Z1478,Z1478⟩,⟨(R u44 Z2248 44),Z6756,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R (R (R Z3122 u108 108) u116 116) u128 128),Z7270,(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R (R Z3122 u108 108) u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3397,(R Z7602 u116 116),(R u1 Z44 1)⟩,⟨(R Z886 u26 26),(R Z4752 u86 86),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u36 Z1819 36),Z5858,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2525 113),Z6897,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z275,Z3675,Z7732,Z275⟩,⟨(R u24 Z1088 24),Z5136,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2002,Z6228,Z2002,Z2002⟩,⟨(R u113 Z2745 113),(R Z7019 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z3982,(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨(R u90 Z1338 90),Z5311,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2141,Z6632,Z2141,Z2141⟩,⟨Z2965,Z7178,Z2965,Z2965⟩⟩,⟨⟨Z702,(R Z4312 u86 86),Z702,Z702⟩,⟨Z1509,Z5707,Z1509,Z1509⟩,⟨Z2339,Z6784,Z2339,Z2339⟩,⟨(R u127 Z3166 127),(R Z7340 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3488,(R Z7631 u116 116),(R u1 Z101 1)⟩,⟨(R u87 Z961 87),(R Z4791 u86 86),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5996,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2541,Z6921,Z2541,Z2541⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z3739,(R Z7763 u116 116),(R u87 (R u79 Z340 79) 87)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),Z5177,(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨(R u36 Z2035 36),Z6336,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2790,(R Z7065 u116 116),Z2790,Z2790⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4038,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1390 u95 95),(R Z5368 u86 86),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2167,Z6713,Z2167,Z2167⟩,⟨Z3005,Z7201,Z3005,Z3005⟩⟩,⟨⟨Z719,Z4536,Z719,Z719⟩,⟨(R u90 Z1539 90),Z5750,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2358,(R Z6826 u116 116),Z2358,Z2358⟩,⟨Z3211,Z7381,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z173,Z3546,(R Z7664 u116 116),Z173⟩,⟨Z986,Z4858,Z986,Z986⟩,⟨(R Z1922 u102 102),Z6076,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2577 113),Z6975,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z392,Z3794,(R Z7800 u116 116),Z392⟩,⟨(R Z1260 u26 26),(R Z5204 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2064,Z6492,Z2064,Z2064⟩,⟨(R u127 (R u87 Z2850 87) 127),Z7117,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4189 u86 86),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u76 Z1428 76),(R Z5395 u86 86),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2189,Z6737,Z2189,Z2189⟩,⟨(R u127 Z3057 127),Z7240,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4617 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5802 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2384,Z6844,Z2384,Z2384⟩,⟨(R u127 Z3254 127),(R Z7441 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z7450 u116 116),(R u1 Z5 1)⟩,⟨Z758,Z4636,Z758,Z758⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5807 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2395 u102 102),Z6849,(R Z2395 u102 102),(R Z2395 u102 102)⟩⟩,⟨⟨(R u76 Z184 76),Z3560,(R Z7682 u116 116),(R u76 Z184 76)⟩,⟨Z999,(R Z4873 u102 102),Z999,Z999⟩,⟨Z1928,Z6100,Z1928,Z1928⟩,⟨(R u49 Z2610 49),Z6982,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z403 u88 88),Z3817,(R Z7812 u116 116),(R Z403 u88 88)⟩,⟨(R u90 Z1268 90),Z5240,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6520,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u24 Z2872 24),Z7128,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u15 Z620 15),Z4208,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u90 (R u76 Z1434 76) 90),(R Z5401 u86 86),(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨Z2230,Z6744,Z2230,Z2230⟩,⟨Z3071,Z7248,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3327,(R Z7585 u116 116),(R u65 Z30 65)⟩,⟨(R u79 Z794 79),Z4696,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u36 Z1773 36),Z5838,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2478,(R Z6881 u116 116),Z2478,Z2478⟩⟩,⟨⟨Z247,Z3620,Z7706,Z247⟩,⟨(R Z1074 u86 86),Z5070,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1944,Z6172,Z1944,Z1944⟩,⟨Z2700,Z7001,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z450 65),Z3874,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1327 90),Z5289,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2121,Z6580,Z2121,Z2121⟩,⟨(R u49 Z2932 49),(R Z7160 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z682,(R Z4284 u86 86),Z682,Z682⟩,⟨Z1491,(R Z5621 u102 102),Z1491,Z1491⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6763,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u63 Z3128 63),Z7288,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3420,(R Z7609 u116 116),(R u65 Z65 65)⟩,⟨(R u90 Z905 90),Z4772,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u36 Z1824 36),Z5869,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2530 113),Z6902,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3686,Z7740,(R (R Z297 u86 86) u102 102)⟩,⟨Z1093,Z5146,Z1093,Z1093⟩,⟨Z2010,Z6260,Z2010,Z2010⟩,⟨Z2767,Z7026,Z2767,Z2767⟩⟩,⟨⟨(R u76 Z498 76),Z4004,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1344,(R Z5350 u86 86),Z1344,Z1344⟩,⟨Z2146,(R Z6664 u116 116),Z2146,Z2146⟩,⟨(R Z2989 u26 26),(R Z7185 u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z707,(R Z4480 u102 102),Z707,Z707⟩,⟨Z1520,(R Z5722 u102 102),Z1520,Z1520⟩,⟨Z2347,Z6807,Z2347,Z2347⟩,⟨Z3194,Z7346,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3496,Z7644,(R u65 Z117 65)⟩,⟨Z973,(R Z4796 u86 86),Z973,Z973⟩,⟨Z1873,Z6024,Z1873,Z1873⟩,⟨(R u49 Z2546 49),Z6937,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z353,Z3760,Z7768,Z353⟩,⟨(R u24 Z1195 24),Z5186,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2040,Z6436,Z2040,Z2040⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7079 u116 116),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z557 79),Z4140,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1401,(R (R Z5382 u86 86) u102 102),Z1401,Z1401⟩,⟨Z2172,Z6722,Z2172,Z2172⟩,⟨(R u90 Z3010 90),Z7221,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z726 15),Z4548,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5791 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2363,Z6831,Z2363,Z2363⟩,⟨Z3223,(R Z7396 u116 116),Z3223,Z3223⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3268 63),Z7459,(R u1 Z12 1)⟩,⟨(R u15 Z766 15),Z4652,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1723 36),(R Z5811 u102 102),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2399 u102 102),(R Z6860 u116 116),(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨(R u1 Z201 1),Z3582,Z7687,(R u1 Z201 1)⟩,⟨(R (R Z1018 u88 88) u116 116),Z4879,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z1932,Z6120,Z1932,Z1932⟩,⟨(R u113 Z2635 113),Z6986,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3830,(R Z7820 u116 116),(R u1 Z408 1)⟩,⟨(R u90 Z1315 90),(R Z5259 u102 102),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2083,Z6536,Z2083,Z2083⟩,⟨Z2880,(R Z7134 u116 116),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z645 79),Z4224,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1438,(R Z5406 u86 86),Z1438,Z1438⟩,⟨(R Z2238 u108 108),Z6748,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3086,Z7255,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3372,Z7591,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4708,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1785,Z5843,Z1785,Z1785⟩,⟨(R (R Z2505 u108 108) u128 128),Z6886,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨Z263,Z3639,Z7716,Z263⟩,⟨(R u24 Z1080 24),(R (R Z5079 u86 86) u102 102),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z1950,Z6200,Z1950,Z1950⟩,⟨(R u49 Z2719 49),Z7007,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3880,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u90 Z1331 90),Z5299,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2134,Z6600,Z2134,Z2134⟩,⟨(R u113 Z2947 113),Z7168,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z690,(R Z4300 u86 86),Z690,Z690⟩,⟨(R Z1497 u95 95),Z5659,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2304,(R Z6776 u116 116),Z2304,Z2304⟩,⟨(R u127 Z3152 127),Z7296,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3456,(R Z7615 u116 116),(R u65 Z69 65)⟩,⟨(R Z939 u23 23),Z4781,(R Z939 u23 23),(R Z939 u23 23)⟩,⟨(R u36 Z1828 36),Z5890,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2534 113),Z6908,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3704,(R Z7745 u116 116),(R u15 Z309 15)⟩,⟨Z1101,(R Z5161 u102 102),Z1101,Z1101⟩,⟨Z2028,Z6292,Z2028,Z2028⟩,⟨Z2774,(R Z7035 u116 116),Z2774,Z2774⟩⟩,⟨⟨(R u90 Z502 90),Z4018,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1369,(R Z5358 u86 86),Z1369,Z1369⟩,⟨(R u44 Z2150 44),Z6696,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2994,Z7190,Z2994,Z2994⟩⟩,⟨⟨Z712,Z4502,Z712,Z712⟩,⟨(R u90 Z1527 90),Z5732,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2351,Z6814,Z2351,Z2351⟩,⟨Z3198,Z7360,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3517,(R Z7649 u116 116),(R u65 Z128 65)⟩,⟨(R u24 Z977 24),(R Z4850 u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1885,Z6044,Z1885,Z1885⟩,⟨(R u49 Z2550 49),Z6961,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u24 Z369 24),Z3764,(R Z7779 u116 116),(R u24 Z369 24)⟩,⟨(R u24 Z1199 24),(R Z5196 u86 86),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2044,Z6456,Z2044,Z2044⟩,⟨(R u127 Z2834 127),Z7099,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u76 Z602 76),Z4164,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u90 Z1421 90),(R (R Z5386 u86 86) u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2182,(R Z6728 u116 116),Z2182,Z2182⟩,⟨(R u63 Z3025 63),Z7228,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4596 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1629,(R Z5795 u102 102),Z1629,Z1629⟩,⟨Z2367,(R Z6836 u116 116),Z2367,Z2367⟩,⟨(R Z3227 u128 128),Z7424,(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3273 63),Z7472,(R u65 Z21 65)⟩,⟨(R u79 Z786 79),Z4668,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5815 u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6867,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3602,Z7691,(R u65 Z226 65)⟩,⟨(R (R Z1022 u88 88) u116 116),Z4890,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z1936,Z6136,Z1936,Z1936⟩,⟨(R u36 Z2653 36),Z6992,(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨(R u1 Z426 1),Z3847,(R Z7837 u116 116),(R u1 Z426 1)⟩,⟨(R u90 Z1319 90),Z5263,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2096,Z6556,Z2096,Z2096⟩,⟨(R (R Z2909 u88 88) u128 128),Z7144,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z656 79),Z4240,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1452,(R Z5412 u86 86),Z1452,Z1452⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6753,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z7263,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3380,Z7597,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4721,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1814 u100 100),Z5850,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2515 49),Z6891,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z271,Z3668,Z7728,Z271⟩,⟨Z1085,(R Z5085 u86 86),Z1085,Z1085⟩,⟨Z1998,(R Z6224 u116 116),Z1998,Z1998⟩,⟨(R u113 Z2733 113),(R Z7013 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3885,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1335 90),Z5307,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u44 Z2138 44),(R Z6620 u116 116),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u113 Z2956 113),Z7172,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z695,(R Z4304 u86 86),Z695,Z695⟩,⟨Z1503,(R Z5678 u102 102),Z1503,Z1503⟩,⟨Z2326,Z6781,Z2326,Z2326⟩,⟨(R u127 Z3163 127),Z7333,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨Z88,Z3464,(R Z7627 u116 116),Z88⟩,⟨(R u87 Z950 87),(R Z4787 u86 86),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5964,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u113 Z2538 113),Z6915,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3733,(R Z7756 u116 116),(R u79 Z331 79)⟩,⟨(R u87 Z1174 87),Z5170,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2032,Z6316,Z2032,Z2032⟩,⟨Z2778,Z7051,Z2778,Z2778⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4032,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1381,(R Z5365 u86 86),Z1381,Z1381⟩,⟨Z2154,(R Z6704 u116 116),Z2154,Z2154⟩,⟨Z3002,Z7195,Z3002,Z3002⟩⟩,⟨⟨Z716,Z4524,Z716,Z716⟩,⟨(R u90 Z1533 90),Z5741,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2355,Z6819,Z2355,Z2355⟩,⟨Z3203,(R Z7374 u116 116),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3524,(R Z7657 u116 116),(R u36 Z160 36)⟩,⟨(R u24 Z982 24),Z4855,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z1918 u102 102),Z6065,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2574 113),Z6972,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z383,Z3771,(R Z7794 u116 116),Z383⟩,⟨(R u24 (R Z1204 u23 23) 24),(R Z5201 u86 86),(R u24 (R Z1204 u23 23) 24),(R u24 (R Z1204 u23 23) 24)⟩,⟨(R u36 Z2048 36),Z6480,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z2846 127),Z7107,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u76 Z612 76),Z4180,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1425,(R Z5390 u86 86),Z1425,Z1425⟩,⟨(R Z2186 u108 108),Z6733,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3050 127),Z7237,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4608 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1655 u95 95) u128 128),(R Z5799 u102 102),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,⟨Z2378,Z6840,Z2378,Z2378⟩,⟨(R u63 Z3238 63),Z7434,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3323,Z7568,(R u65 Z25 65)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4682,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1765,Z5825,Z1765,Z1765⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6873,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3616,Z7697,(R u65 Z237 65)⟩,⟨Z1048,Z4901,Z1048,Z1048⟩,⟨Z1940,Z6156,Z1940,Z1940⟩,⟨Z2665,Z6997,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z441 65),Z3861,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1323 90),Z5267,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2112,Z6564,Z2112,Z2112⟩,⟨(R u49 Z2914 49),Z7151,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z660 79),Z4252,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1480,(R Z5416 u86 86),Z1480,Z1480⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6757,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z7275 u116 116),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3399,Z7604,(R u1 Z45 1)⟩,⟨Z887,Z4757,Z887,Z887⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5860,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2526 113),(R Z6898 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z284,Z3677,Z7733,Z284⟩,⟨(R u24 Z1089 24),Z5137,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2004,Z6232,Z2004,Z2004⟩,⟨Z2750,Z7020,Z2750,Z2750⟩⟩,⟨⟨(R u76 Z489 76),Z3984,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u90 Z1339 90),(R Z5341 u86 86),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2142,Z6640,Z2142,Z2142⟩,⟨Z2977,Z7179,Z2977,Z2977⟩⟩,⟨⟨Z703,Z4428,Z703,Z703⟩,⟨Z1510,(R Z5718 u102 102),Z1510,Z1510⟩,⟨Z2342,Z6785,Z2342,Z2342⟩,⟨Z3175,Z7341,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3489,Z7639,(R u1 Z104 1)⟩,⟨Z967,(R Z4792 u86 86),Z967,Z967⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6000,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u49 Z2542 49),(R Z6929 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3741,Z7764,(R u79 Z341 79)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),Z5178,(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨(R u36 Z2036 36),Z6348,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2800 u102 102),Z7067,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u79 Z550 79),Z4040,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1392 u95 95),(R Z5369 u86 86),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2168,Z6714,Z2168,Z2168⟩,⟨(R u90 Z3006 90),Z7217,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z720,Z4538,Z720,Z720⟩,⟨Z1542,Z5751,Z1542,Z1542⟩,⟨Z2359,Z6827,Z2359,Z2359⟩,⟨Z3212,Z7382,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3547,Z7665,(R u76 Z175 76)⟩,⟨(R u24 Z987 24),(R Z4868 u102 102),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1923,Z6080,Z1923,Z1923⟩,⟨(R Z2593 u116 116),Z6978,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨Z394,Z3810,Z7801,Z394⟩,⟨(R u90 Z1262 90),(R Z5205 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2065,Z6496,Z2065,Z2065⟩,⟨(R u127 (R u87 Z2852 87) 127),Z7118,(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4190 u86 86),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u76 Z1430 76),(R Z5397 u86 86),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u44 Z2191 44),Z6738,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3061 127),Z7241,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4620 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5803 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2386,(R Z6845 u116 116),Z2386,Z2386⟩,⟨(R u127 Z3255 127),Z7442,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3265 63),Z7451,(R u1 Z6 1)⟩,⟨(R u15 Z760 15),Z4638,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5808 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2396 u102 102),Z6850,(R Z2396 u102 102),(R Z2396 u102 102)⟩⟩,⟨⟨(R Z190 u100 100),Z3572,Z7684,(R Z190 u100 100)⟩,⟨Z1004,(R Z4874 u102 102),Z1004,Z1004⟩,⟨Z1929,Z6104,Z1929,Z1929⟩,⟨(R u113 Z2632 113),Z6983,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z404 u88 88),Z3823,Z7813,(R Z404 u88 88)⟩,⟨(R u90 Z1271 90),Z5244,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6524 u116 116),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u24 Z2875 24),Z7129,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u15 Z621 15),Z4210,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1435 90),(R Z5402 u86 86),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2235,(R Z6745 u116 116),Z2235,Z2235⟩,⟨Z3075,Z7249,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3340,Z7588,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4698,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1774 36),Z5839,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2495,(R Z6882 u116 116),Z2495,Z2495⟩⟩,⟨⟨Z256,Z3632,(R Z7709 u116 116),Z256⟩,⟨(R u24 Z1077 24),Z5072,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z1945,Z6176,Z1945,Z1945⟩,⟨(R u49 Z2705 49),Z7002,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3875,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1328 90),Z5294,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2130,Z6588,Z2130,Z2130⟩,⟨(R u113 Z2940 113),Z7161,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z683,(R Z4288 u86 86),Z683,Z683⟩,⟨(R Z1494 u95 95),Z5636,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2295,Z6767,Z2295,Z2295⟩,⟨(R u63 Z3136 63),(R Z7290 u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3451,Z7611,(R u65 Z66 65)⟩,⟨(R u90 Z910 90),Z4773,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u36 Z1825 36),Z5870,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2531 113),Z6905,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3688,Z7741,(R (R Z298 u86 86) u102 102)⟩,⟨Z1094,(R Z5158 u102 102),Z1094,Z1094⟩,⟨Z2013,Z6264,Z2013,Z2013⟩,⟨Z2768,(R Z7031 u116 116),Z2768,Z2768⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4006,(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1362,(R Z5352 u86 86),Z1362,Z1362⟩,⟨(R u44 Z2147 44),Z6668,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z2990 u26 26),Z7186,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z708,Z4488,Z708,Z708⟩,⟨(R Z1522 u26 26),(R Z5723 u102 102),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨Z2348,Z6808,Z2348,Z2348⟩,⟨Z3195,(R Z7350 u116 116),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3498,Z7645,(R u65 Z118 65)⟩,⟨Z974,(R Z4797 u86 86),Z974,Z974⟩,⟨Z1874,Z6028,Z1874,Z1874⟩,⟨(R u49 Z2547 49),Z6939,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u24 Z359 24),Z3761,(R Z7773 u116 116),(R u24 Z359 24)⟩,⟨(R u24 Z1196 24),Z5188,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u36 Z2041 36),(R Z6440 u116 116),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R Z2805 u86 86) u102 102),Z7080,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u76 Z593 76),Z4148,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1403,(R (R Z5383 u86 86) u102 102),Z1403,Z1403⟩,⟨Z2179,Z6723,Z2179,Z2179⟩,⟨Z3012,(R Z7224 u116 116),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z728 15),Z4552,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5792 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2364,Z6832,Z2364,Z2364⟩,⟨(R Z3224 u128 128),Z7413,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3270 63),(R Z7465 u116 116),(R u1 Z18 1)⟩,⟨(R u15 Z767 15),Z4656,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1737,(R Z5812 u102 102),Z1737,Z1737⟩,⟨(R Z2400 u102 102),Z6861,(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3589,Z7688,(R u1 Z213 1)⟩,⟨(R (R Z1019 u88 88) u116 116),Z4880,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z1933,Z6124,Z1933,Z1933⟩,⟨(R u113 Z2636 113),(R Z6989 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3831,(R Z7827 u116 116),(R u1 Z411 1)⟩,⟨(R u90 Z1316 90),Z5260,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2084,Z6540,Z2084,Z2084⟩,⟨Z2888,Z7135,Z2888,Z2888⟩⟩,⟨⟨(R u79 Z646 79),Z4228,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u76 Z1439 76),(R Z5407 u86 86),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2240 u108 108),Z6749,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u44 Z3087 44),Z7257,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3375,Z7593,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4710,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1808,Z5845,Z1808,Z1808⟩,⟨(R u49 Z2509 49),Z6888,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z267,Z3641,(R Z7720 u116 116),Z267⟩,⟨Z1081,(R Z5081 u86 86),Z1081,Z1081⟩,⟨Z1977,Z6204,Z1977,Z1977⟩,⟨(R u113 Z2727 113),Z7009,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3881,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u90 Z1332 90),Z5300,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2135,Z6604,Z2135,Z2135⟩,⟨(R u113 Z2952 113),Z7169,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z691,(R Z4301 u86 86),Z691,Z691⟩,⟨(R Z1499 u95 95),Z5660,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2317,Z6777,Z2317,Z2317⟩,⟨(R u127 Z3153 127),Z7305,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3458,Z7617,(R u65 Z70 65)⟩,⟨(R Z940 u23 23),Z4782,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z5918,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2535 113),Z6909,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3706,Z7746,(R u15 Z315 15)⟩,⟨(R u87 Z1167 87),(R Z5162 u102 102),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2029,Z6300,Z2029,Z2029⟩,⟨Z2775,Z7036,Z2775,Z2775⟩⟩,⟨⟨(R u90 Z504 90),Z4020,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1370,(R Z5360 u86 86),Z1370,Z1370⟩,⟨(R u44 Z2151 44),Z6700,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u90 Z2995 90),Z7191,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z713,Z4508,Z713,Z713⟩,⟨Z1529,Z5735,Z1529,Z1529⟩,⟨Z2352,(R Z6815 u116 116),Z2352,Z2352⟩,⟨Z3200,Z7361,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3519,Z7650,(R u65 Z129 65)⟩,⟨Z979,Z4851,Z979,Z979⟩,⟨Z1894,Z6056,Z1894,Z1894⟩,⟨(R u49 Z2551 49),Z6962,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u24 Z372 24),Z3765,Z7780,(R u24 Z372 24)⟩,⟨(R u24 Z1200 24),(R Z5197 u86 86),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2045,Z6460,Z2045,Z2045⟩,⟨(R u127 Z2837 127),Z7100,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4168,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u90 Z1422 90),(R (R Z5387 u86 86) u102 102),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2183 u108 108),Z6729,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3037 63),Z7234,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4597 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1644,(R Z5796 u102 102),Z1644,Z1644⟩,⟨Z2368,Z6837,Z2368,Z2368⟩,⟨(R Z3229 u128 128),Z7427,(R Z3229 u128 128),(R Z3229 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3274 63),(R Z7483 u116 116),(R u65 Z22 65)⟩,⟨(R u79 Z787 79),Z4672,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5816 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6868,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3613,(R Z7694 u116 116),(R u65 Z227 65)⟩,⟨Z1023,Z4891,Z1023,Z1023⟩,⟨Z1937,Z6140,Z1937,Z1937⟩,⟨(R u36 Z2655 36),Z6993,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R u65 Z434 65),Z3848,(R Z7841 u116 116),(R u65 Z434 65)⟩,⟨(R u90 Z1320 90),Z5264,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2107,(R Z6557 u116 116),Z2107,Z2107⟩,⟨(R (R (R Z2910 u88 88) u116 116) u128 128),Z7148,(R (R (R Z2910 u88 88) u116 116) u128 128),(R (R (R Z2910 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z657 79),Z4242,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1470,(R Z5413 u86 86),Z1470,Z1470⟩,⟨(R u44 Z2245 44),Z6754,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7266,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3392,Z7599,(R u1 Z42 1)⟩,⟨Z864,Z4732,Z864,Z864⟩,⟨(R Z1815 u100 100),Z5853,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2518 49),Z6893,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z272,Z3671,(R Z7730 u116 116),Z272⟩,⟨Z1086,(R Z5086 u86 86),Z1086,Z1086⟩,⟨Z1999,Z6225,Z1999,Z1999⟩,⟨(R u113 Z2738 113),Z7014,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z3886,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u90 Z1336 90),Z5308,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u44 Z2139 44),Z6624,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2958 113),Z7176,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z696,(R Z4306 u86 86),Z696,Z696⟩,⟨Z1504,Z5701,Z1504,Z1504⟩,⟨Z2327,Z6782,Z2327,Z2327⟩,⟨(R u127 Z3164 127),Z7334,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3465,Z7629,(R u1 Z91 1)⟩,⟨Z952,(R Z4788 u86 86),Z952,Z952⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5968,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u113 Z2539 113),Z6916,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z3735,Z7757,(R u87 (R u79 Z334 79) 87)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z5173,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2033,Z6320,Z2033,Z2033⟩,⟨Z2779,Z7052,Z2779,Z2779⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4034,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1388 u95 95),(R Z5366 u86 86),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2155,(R Z6708 u116 116),Z2155,Z2155⟩,⟨Z3003,(R Z7199 u116 116),Z3003,Z3003⟩⟩,⟨⟨Z717,Z4528,Z717,Z717⟩,⟨Z1536,Z5747,Z1536,Z1536⟩,⟨Z2356,Z6820,Z2356,Z2356⟩,⟨Z3208,Z7375,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3525,Z7658,(R Z162 u12 12)⟩,⟨(R u24 Z983 24),Z4856,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R Z1919 u102 102),Z6068,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2575 113),Z6973,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z386,Z3773,(R Z7795 u116 116),Z386⟩,⟨Z1235,(R Z5202 u86 86),Z1235,Z1235⟩,⟨(R u36 Z2049 36),(R Z6484 u116 116),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 (R u87 Z2847 87) 127),Z7114,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4184,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u76 Z1426 76),(R Z5392 u86 86),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2187,Z6735,Z2187,Z2187⟩,⟨(R u127 Z3051 127),Z7238,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4612 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z1656 u88 88) u95 95) u128 128),(R Z5800 u102 102),(R (R (R Z1656 u88 88) u95 95) u128 128),(R (R (R Z1656 u88 88) u95 95) u128 128)⟩,⟨Z2380,Z6841,Z2380,Z2380⟩,⟨(R u63 Z3247 63),Z7435,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3324,(R Z7575 u116 116),(R u65 Z27 65)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4684,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u36 Z1770 36),Z5832,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6878 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3617,(R Z7702 u116 116),(R u65 Z238 65)⟩,⟨(R u87 Z1063 87),(R Z5057 u86 86),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z1941,(R Z6160 u116 116),Z1941,Z1941⟩,⟨(R u36 Z2666 36),(R Z6998 u116 116),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u65 Z446 65),Z3866,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1324 90),(R Z5281 u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2113,Z6568,Z2113,Z2113⟩,⟨(R u49 Z2917 49),Z7154,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z669,(R Z4270 u86 86),Z669,Z669⟩,⟨Z1481,(R Z5417 u86 86),Z1481,Z1481⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6760,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3124,Z7276,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3412,Z7605,(R u65 Z62 65)⟩,⟨(R Z888 u26 26),Z4761,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u36 Z1821 36),Z5865,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2527 113),Z6899,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3679,Z7734,(R Z294 u86 86)⟩,⟨(R u24 Z1090 24),(R Z5139 u102 102),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2006,Z6244,Z2006,Z2006⟩,⟨Z2753,Z7021,Z2753,Z2753⟩⟩,⟨⟨(R u90 Z491 90),(R Z3986 u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1340 90),(R (R Z5343 u86 86) u102 102),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2143,(R Z6644 u116 116),Z2143,Z2143⟩,⟨Z2986,Z7180,Z2986,Z2986⟩⟩,⟨⟨Z704,(R Z4436 u102 102),Z704,Z704⟩,⟨Z1514,(R Z5719 u102 102),Z1514,Z1514⟩,⟨Z2343,(R Z6790 u116 116),Z2343,Z2343⟩,⟨Z3177,Z7342,Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z113,Z3491,(R Z7640 u116 116),Z113⟩,⟨Z970,(R Z4793 u86 86),Z970,Z970⟩,⟨(R u36 Z1837 36),Z6008,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2543 49),Z6930,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z3756,Z7765,(R u87 (R u79 Z343 79) 87)⟩,⟨(R (R u87 Z1181 87) u95 95),Z5179,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨(R u36 Z2037 36),Z6412,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z2801 u86 86),Z7069,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z551 79),Z4044,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1393 u95 95),(R Z5370 u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2169,Z6716,Z2169,Z2169⟩,⟨(R u90 Z3007 90),Z7218,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z721,Z4540,Z721,Z721⟩,⟨(R u90 Z1545 90),Z5752,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2360,Z6828,Z2360,Z2360⟩,⟨Z3220,(R Z7385 u116 116),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3553,(R Z7670 u116 116),(R u76 Z178 76)⟩,⟨(R u24 Z988 24),(R Z4869 u102 102),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1925,Z6088,Z1925,Z1925⟩,⟨Z2594,(R Z6979 u116 116),Z2594,Z2594⟩⟩,⟨⟨Z397,Z3813,(R Z7805 u116 116),Z397⟩,⟨(R u90 Z1264 90),(R Z5206 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2066,Z6500,Z2066,Z2066⟩,⟨Z2859,Z7119,Z2859,Z2859⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R Z4191 u86 86),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R u90 Z1431 90),(R Z5398 u86 86),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u44 Z2193 44),Z6739,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3062 127),(R Z7245 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4624,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5804 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2387,Z6846,Z2387,Z2387⟩,⟨(R u127 Z3257 127),Z7443,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32169 ok32169)
