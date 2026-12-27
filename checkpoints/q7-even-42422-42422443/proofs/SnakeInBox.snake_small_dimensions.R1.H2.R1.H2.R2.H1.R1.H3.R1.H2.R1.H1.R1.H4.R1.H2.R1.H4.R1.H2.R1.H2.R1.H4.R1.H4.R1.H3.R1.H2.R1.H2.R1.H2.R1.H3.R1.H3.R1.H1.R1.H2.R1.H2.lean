import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s29023 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117659288232022) (lf 127557845221480) (lf 57349)) (node (lf 128105521160359) (lf 1134992876326813724) (lf 128105521160359) (lf 128105521160359)) (node (lf 104576584825608357357895706) (lf 12818546700) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445859000902036996286) (lf 945864778902454284) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5033517067) (lf 9297861653864642740240) (lf 5033517067) (lf 5033517067)) (node (lf 2007219) (lf 837765199745728558) (lf 2007219) (lf 2007219)) (node (lf 7852564517) (lf 91265841053734) (lf 7852564517) (lf 7852564517)) (node (lf 3522847) (lf 81371108966420) (lf 3522847) (lf 3522847))) (node (node (lf 14295408787) (lf 1134986279257047056) (lf 14295408787) (lf 14295408787)) (node (lf 516151) (lf 8265006131814288850990) (lf 516151) (lf 516151)) (node (lf 16040943791) (lf 127556167499880) (lf 16040943791) (lf 16040943791)) (node (lf 3342675) (lf 91265639514150) (lf 3342675) (lf 3342675))) (node (node (lf 1319063) (lf 1080981565829988376) (lf 1319063) (lf 1319063)) (node (lf 50033618231379) (lf 1135012667536113728) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781975) (lf 118756383358984) (lf 16577781975) (lf 16577781975)) (node (lf 3441023) (lf 1099005860212703280) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1204363) (lf 954865386523361338) (lf 1204363) (lf 1204363)) (node (lf 102815948431499) (lf 927837192024866862) (lf 102815948431499) (lf 102815948431499)) (node (lf 12839492374438441861204) (lf 1004400583371014164) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17248821441) (lf 14496399372) (lf 17248821441) (lf 17248821441))) (node (node (lf 9731956871) (lf 837764098355052560) (lf 9731956871) (lf 9731956871)) (node (lf 100617327796375) (lf 100067101835318) (lf 100617327796375) (lf 100617327796375)) (node (lf 16040911015) (lf 118760075051058) (lf 16040911015) (lf 16040911015)) (node (lf 3326251) (lf 4966449188) (lf 3326251) (lf 3326251))) (node (node (lf 12282159239) (lf 113260972589080) (lf 12282159239) (lf 12282159239)) (node (lf 1153027620231119008) (lf 9298239972726016966702) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 17248952553) (lf 74774038544392) (lf 17248952553) (lf 17248952553)) (node (lf 3318163) (lf 1098969576329019430) (lf 3318163) (lf 3318163))) (node (node (lf 2214830097) (lf 1008898685977493532) (lf 2214830097) (lf 2214830097)) (node (lf 1089990970954113170) (lf 9298140915524447191126) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 8389615723) (lf 118757188075532) (lf 8389615723) (lf 8389615723)) (node (lf 1080953530431176720) (lf 101162318118968) (lf 1080953530431176720) (lf 1080953530431176720)))) (node (node (node (lf 2617319431) (lf 1080980466318344259) (lf 2617319431) (lf 2617319431)) (node (lf 91277957943850287122169870) (lf 981886984623177786) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12987084341976450695200) (lf 12818186276) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3260681) (lf 1044916484390027284) (lf 3260681) (lf 3260681))) (node (node (lf 9731956873) (lf 8264925050528321617936) (lf 9731956873) (lf 9731956873)) (node (lf 67623924949035) (lf 1008919577772163150) (lf 67623924949035) (lf 67623924949035)) (node (lf 128108541542568) (lf 14967046218) (lf 128108541542568) (lf 128108541542568)) (node (lf 3359035) (lf 101161244229668) (lf 3359035) (lf 3359035))) (node (node (lf 6107144219) (lf 131952938975256) (lf 6107144219) (lf 6107144219)) (node (lf 117661570228358) (lf 8855446061760190873654) (lf 117661570228358) (lf 117661570228358)) (node (lf 16846315699) (lf 74774038741000) (lf 16846315699) (lf 16846315699)) (node (lf 3244397) (lf 118759201587248) (lf 3244397) (lf 3244397))) (node (node (lf 1335331) (lf 7084333436405832597532) (lf 1335331) (lf 1335331)) (node (lf 1098997070630109332) (lf 105012487553032) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 68727732084829) (lf 828753594659684364) (lf 68727732084829) (lf 68727732084829)) (node (lf 1134996726765027356) (lf 108858899513414) (lf 1134996726765027356) (lf 1134996726765027356)))) (node (node (node (lf 1677860873) (lf 927820693310210064) (lf 1677860873) (lf 1677860873)) (node (lf 1369155863667154990) (lf 113260972933198) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1925349) (lf 14497079332) (lf 1925349) (lf 1925349)) (node (lf 3293461) (lf 1098959680723877908) (lf 3293461) (lf 3293461))) (node (node (lf 14161207443) (lf 864770301345923088) (lf 14161207443) (lf 14161207443)) (node (lf 2072763) (lf 123156846018656) (lf 2072763) (lf 2072763)) (node (lf 1639378441600868458) (lf 1098993770618060882) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3457353) (lf 115454895603748) (lf 3457353) (lf 3457353))) (node (node (lf 51129237020685) (lf 864793387331960856) (lf 51129237020685) (lf 51129237020685)) (node (lf 12322920488879339945998) (lf 8265096213702441074752) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443662549) (lf 8560090965708674318344) (lf 16443662549) (lf 16443662549)) (node (lf 3252619) (lf 6174621744) (lf 3252619) (lf 3252619))) (node (node (lf 10847144912193109418018) (lf 8043708243428550230044) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 9076798002144061472918) (lf 122605478772748) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 115457138689183988937637950) (lf 14495907852) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (node (lf 131952670539843) (lf 14496399434) (lf 131952670539843) (lf 131952670539843))))) (node (node (node (node (lf 548869) (lf 131952939393136) (lf 134148204101724) (lf 548869)) (node (lf 127555698237606) (lf 105564660367424) (lf 127555698237606) (lf 127555698237606)) (node (lf 1126021967331868826) (lf 127550328922124) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8658067553) (lf 1098987168514752524) (lf 8658067553) (lf 8658067553))) (node (node (lf 15944059559947) (lf 837761899331797008) (lf 15944059559947) (lf 15944059559947)) (node (lf 134152768077972) (lf 963865989312331822) (lf 134152768077972) (lf 134152768077972)) (node (lf 1892455) (lf 122607492284464) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 91262686642212) (lf 3260709) (lf 3260709))) (node (node (lf 954848892909928580) (lf 864776894657298456) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564855) (lf 7822347324439237607470) (lf 1564855) (lf 1564855)) (node (lf 8855513644349823500462) (lf 134155384815724) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3424599) (lf 972886382303821862) (lf 3424599) (lf 3424599))) (node (node (lf 1269911) (lf 1080987063388209176) (lf 1269911) (lf 1269911)) (node (lf 102158438002440724053245970) (lf 9298140911126400680014) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528440393833) (lf 1044909887320719368) (lf 66528440393833) (lf 66528440393833)) (node (lf 79167186206736) (lf 1098976173398507570) (lf 79167186206736) (lf 79167186206736)))) (node (node (node (lf 872488965) (lf 927847087293972544) (lf 872488965) (lf 872488965)) (node (lf 8633913991695816810658) (lf 1080959579355742254) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1826911) (lf 1004418175557320724) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 134148203970572) (lf 3195139) (lf 3195139))) (node (node (lf 11745222791) (lf 963864887921655824) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651826838) (lf 1008908582655885370) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076870068535266164902) (lf 1099000916571226162) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178801) (lf 127550328537124) (lf 3178801) (lf 3178801))) (node (node (lf 13745439023113) (lf 131952670539800) (lf 13745439023113) (lf 13745439023113)) (node (lf 1876181) (lf 7896071254737473241142) (lf 1876181) (lf 1876181)) (node (lf 7852679251) (lf 666607516607741960) (lf 7852679251) (lf 7852679251)) (node (lf 3473761) (lf 972878685990748202) (lf 3473761) (lf 3473761))) (node (node (lf 4362346521) (lf 783720903631814684) (lf 4362346521) (lf 4362346521)) (node (lf 64327135158293) (lf 8855446081551400173658) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599027) (lf 1098959680723648524) (lf 16980599027) (lf 16980599027)) (node (lf 11543273496) (lf 945857084065988664) (lf 11543273496) (lf 11543273496)))) (node (node (node (lf 10134560903) (lf 1135026963804553306) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971431) (lf 927847087629516864) (lf 131403384971431) (lf 131403384971431)) (node (lf 15101272225) (lf 105015708942372) (lf 15101272225) (lf 15101272225)) (node (lf 3244301) (lf 747678908178284564) (lf 3244301) (lf 3244301))) (node (node (lf 1543675923) (lf 7084369458605781860368) (lf 1543675923) (lf 1543675923)) (node (lf 11585104751532957843482) (lf 1008922876307046484) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8255283307) (lf 127556167467082) (lf 8255283307) (lf 8255283307)) (node (lf 3522875) (lf 108856617779236) (lf 3522875) (lf 3522875))) (node (node (lf 10537361547) (lf 837765192095219736) (lf 10537361547) (lf 10537361547)) (node (lf 7047012361) (lf 9298239977124063477814) (lf 7047012361) (lf 7047012361)) (node (lf 68727597867123) (lf 7748398197666958622728) (lf 68727597867123) (lf 68727597867123)) (node (lf 3285391) (lf 101160036270128) (lf 3285391) (lf 3285391))) (node (node (lf 417827) (lf 783712105122873372) (lf 417827) (lf 417827)) (node (lf 12618104422856248672278) (lf 891817738707189768) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926889492573) (lf 1098969576328445964) (lf 70926889492573) (lf 70926889492573)) (node (lf 95668786282531) (lf 118760544108614) (lf 95668786282531) (lf 95668786282531)))) (node (node (node (lf 79174032212100) (lf 1008885487810838544) (lf 79174032212100) (lf 79174032212100)) (node (lf 63225878470707) (lf 1135023665605214292) (lf 63225878470707) (lf 63225878470707)) (node (lf 1990887) (lf 6376095780) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 828743702544842772) (lf 3424537) (lf 3424537))) (node (node (lf 7748434236364146507923) (lf 8855391997673941401616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581213) (lf 138550008840312) (lf 1581213) (lf 1581213)) (node (lf 7584211051) (lf 127558315868264) (lf 7584211051) (lf 7584211051)) (node (lf 3244363) (lf 14496268324) (lf 3244363) (lf 3244363))) (node (node (lf 10478164980977407000588) (lf 954868679756480536) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1843407) (lf 8265105220901695832128) (lf 1843407) (lf 1843407)) (node (lf 16443547861) (lf 972878683709046792) (lf 16443547861) (lf 16443547861)) (node (lf 3473785) (lf 118761349333040) (lf 3473785) (lf 3473785))) (node (node (lf 96218610196615) (lf 954848890963263516) (lf 96218610196615) (lf 96218610196615)) (node (lf 123159866687700) (lf 105014500835340) (lf 123159866687700) (lf 123159866687700)) (node (lf 2105567) (lf 134148203610124) (lf 2105567) (lf 2105567)) (node (lf 95669054717987) (lf 134148203970634) (lf 95669054717987) (lf 95669054717987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543707715) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127555698237576) (lf 119858311528538) (lf 127555698237576) (lf 127555698237576)) (node (lf 53332555816989) (lf 134153237331980) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034753) (lf 127550328750092) (lf 8658034753) (lf 8658034753))) (node (node (lf 1206980094170578948) (lf 963862688898400272) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 65424767508519) (lf 1135002775152721966) (lf 65424767508519) (lf 65424767508519)) (node (lf 7047274535) (lf 122609640030256) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 1044926379994693668) (lf 3211559) (lf 3211559))) (node (node (lf 3691192343) (lf 1080949679992307736) (lf 3691192343) (lf 3691192343)) (node (lf 70922862534705) (lf 8855392014166615818286) (lf 70922862534705) (lf 70922862534705)) (node (lf 70926084186217) (lf 765686706262343688) (lf 70926084186217) (lf 70926084186217)) (node (lf 3359067) (lf 91265639727142) (lf 3359067) (lf 3359067))) (node (node (lf 1237135) (lf 1135039055815114776) (lf 1237135) (lf 1237135)) (node (lf 118211795902611) (lf 8265123246295321624660) (lf 118211795902611) (lf 118211795902611)) (node (lf 13872528070710259515496) (lf 9003056017858387312648) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 94567663951888) (lf 1098976173398786098) (lf 94567663951888) (lf 94567663951888)))) (node (node (node (lf 2483134469) (lf 1080969474624847936) (lf 2483134469) (lf 2483134469)) (node (lf 1417386) (lf 864791195288076342) (lf 1417386) (lf 1417386)) (node (lf 778319) (lf 81371108728852) (lf 778319) (lf 778319)) (node (lf 3260675) (lf 747678904554389524) (lf 3260675) (lf 3260675))) (node (node (lf 1187857) (lf 94567664648208) (lf 1187857) (lf 1187857)) (node (lf 66524816023607) (lf 927847087897952320) (lf 66524816023607) (lf 66524816023607)) (node (lf 66528037642341) (lf 108864469549126) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195187) (lf 118759201587236) (lf 3195187) (lf 3195187))) (node (node (lf 10330320810210796666888) (lf 100067101294616) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 15302557828) (lf 864791192066850870) (lf 15302557828) (lf 15302557828)) (node (lf 7718199347) (lf 666607518889443336) (lf 7718199347) (lf 7718199347)) (node (lf 3162467) (lf 1044928579018244138) (lf 3162467) (lf 3162467))) (node (node (lf 6510092321) (lf 927836091707932700) (lf 6510092321) (lf 6510092321)) (node (lf 14564368595) (lf 1135026961187274842) (lf 14564368595) (lf 14564368595)) (node (lf 16846315739) (lf 108856349065228) (lf 16846315739) (lf 16846315739)) (node (lf 94568469258268) (lf 1098997068683182136) (lf 94568469258268) (lf 94568469258268)))) (node (node (node (lf 13355835527) (lf 1135039058432458864) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260750) (lf 1008911880922333248) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 942181) (lf 108858027065380) (lf 942181) (lf 942181)) (node (lf 3375377) (lf 828743699055116308) (lf 3375377) (lf 3375377))) (node (node (lf 5570224147) (lf 9297978747454954586128) (lf 5570224147) (lf 5570224147)) (node (lf 16845856939) (lf 1008923975818674262) (lf 16845856939) (lf 16845856939)) (node (lf 16040943787) (lf 134153237332042) (lf 16040943787) (lf 16040943787)) (node (lf 3440961) (lf 108858899480612) (lf 3440961) (lf 3440961))) (node (node (lf 12550627467) (lf 1008901980485435416) (lf 12550627467) (lf 12550627467)) (node (lf 22012559368) (lf 864793391090106426) (lf 22012559368) (lf 22012559368)) (node (lf 112434676557187077582389332) (lf 74771757137928) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3482023) (lf 1044936275599491120) (lf 3482023) (lf 3482023))) (node (node (lf 160531180961796) (lf 8855256896282189807644) (lf 160531180961796) (lf 160531180961796)) (node (lf 119311441748119) (lf 122610043125768) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020102025499227553884) (lf 1044928579017981964) (lf 14020102025499227553884) (lf 14020102025499227553884)) (node (lf 105564391079971) (lf 1044943972181180486) (lf 105564391079971) (lf 105564391079971)))) (node (node (node (lf 92368641532036) (lf 756690508969115664) (lf 92368641532036) (lf 92368641532036)) (node (lf 12282388627) (lf 1135026964140097626) (lf 12282388627) (lf 12282388627)) (node (lf 1990819) (lf 127550328922148) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 118757188517908) (lf 3391773) (lf 3391773))) (node (node (lf 15944596496389) (lf 963849493148254224) (lf 15944596496389) (lf 15944596496389)) (node (lf 1417373) (lf 9297978763947629002798) (lf 1417373) (lf 1417373)) (node (lf 7449927759) (lf 14967046252) (lf 7449927759) (lf 7449927759)) (node (lf 3359055) (lf 127550328897572) (lf 3359055) (lf 3359055))) (node (node (lf 270363) (lf 1080969471201902616) (lf 270363) (lf 270363)) (node (lf 15101190289) (lf 8265123235300205346880) (lf 15101190289) (lf 15101190289)) (node (lf 8121147495) (lf 945830694042025992) (lf 8121147495) (lf 8121147495)) (node (lf 3219847) (lf 14496268336) (lf 3219847) (lf 3219847))) (node (node (lf 127004935774343) (lf 8855419025868775440412) (lf 127004935774343) (lf 127004935774343)) (node (lf 15034163412) (lf 12818399244) (lf 15034163412) (lf 15034163412)) (node (lf 2056415) (lf 891813885987192844) (lf 2056415) (lf 2056415)) (node (lf 100067102187574) (lf 118761349414994) (lf 100067102187574) (lf 100067102187574))))) (node (node (node (node (lf 1335429) (lf 1080959575597277230) (lf 1335429) (lf 1335429)) (node (lf 10994736874783047434250) (lf 138550009200764) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 68725987057749) (lf 81370236092436) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249050865) (lf 115455969345548) (lf 17249050865) (lf 17249050865))) (node (node (lf 3154255887) (lf 92368641392656) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407855638) (lf 954863188104085558) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577798375) (lf 12818677808) (lf 16577798375) (lf 16577798375)) (node (lf 3326247) (lf 1044928579017981988) (lf 3326247) (lf 3326247))) (node (node (lf 3691175943) (lf 95668786282520) (lf 3691175943) (lf 3691175943)) (node (lf 96718788228421268019740704) (lf 8855446057362144362542) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13577380161132323242088) (lf 945830694041518088) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3244381) (lf 1044953871946678310) (lf 3244381) (lf 3244381))) (node (node (lf 1826959) (lf 819747501627588636) (lf 1826959) (lf 1826959)) (node (lf 1089990970954121427) (lf 9298167936022699835476) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 13872528070710259417144) (lf 828743699054886924) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 837759150552727568) (lf 891813888537444408) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 1220741) (lf 1135012670153392192) (lf 1220741) (lf 1220741)) (node (lf 61026184060971) (lf 1135007172930797622) (lf 61026184060971) (lf 61026184060971)) (node (lf 1827023) (lf 1098983322371915796) (lf 1827023) (lf 1827023)) (node (lf 3350935) (lf 81368826806292) (lf 3350935) (lf 3350935))) (node (node (lf 26939175837705) (lf 7084333429808762830864) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416639145) (lf 1008911881190768704) (lf 12416639145) (lf 12416639145)) (node (lf 132506789404841) (lf 108858899685446) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359031) (lf 891813885987192868) (lf 3359031) (lf 3359031))) (node (node (lf 10330428900450345582600) (lf 116559775957016) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 5302181895) (lf 954863184614424630) (lf 5302181895) (lf 5302181895)) (node (lf 16443662547) (lf 945830694041714696) (lf 16443662547) (lf 16443662547)) (node (lf 3309923) (lf 118758665191466) (lf 3309923) (lf 3309923))) (node (node (lf 12953329809) (lf 1008900885000749084) (lf 12953329809) (lf 12953329809)) (node (lf 14295916693) (lf 1135039055815180400) (lf 14295916693) (lf 14295916693)) (node (lf 16846119099) (lf 6174310412) (lf 16846119099) (lf 16846119099)) (node (lf 864780749122306076) (lf 1044936275868319800) (lf 864780749122306076) (lf 864780749122306076)))) (node (node (node (lf 1122313) (lf 783705503086870544) (lf 1122313) (lf 1122313)) (node (lf 62126769446959) (lf 963883581229940814) (lf 62126769446959) (lf 62126769446959)) (node (lf 942187) (lf 14965882916) (lf 942187) (lf 942187)) (node (lf 3522833) (lf 118757188304916) (lf 3522833) (lf 3522833))) (node (node (lf 10403094675) (lf 7896071233846752313360) (lf 10403094675) (lf 10403094675)) (node (lf 12953542829) (lf 1080983768879988826) (lf 12953542829) (lf 12953542829)) (node (lf 68727060930661) (lf 115455097012306) (lf 68727060930661) (lf 68727060930661)) (node (lf 3547567) (lf 127550328750116) (lf 3547567) (lf 3547567))) (node (node (lf 1286173) (lf 864791188308672536) (lf 1286173) (lf 1286173)) (node (lf 12175328519691862294538) (lf 8265069192104676802624) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13724936101522781798484) (lf 74774038839304) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3178869) (lf 118760543928368) (lf 3178869) (lf 3178869))) (node (node (lf 1315106069256880132) (lf 8265006121918684200988) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 135804116164759) (lf 105012488142856) (lf 135804116164759) (lf 135804116164759)) (node (lf 1056887) (lf 101158828245004) (lf 1056887) (lf 1056887)) (node (lf 117659019796566) (lf 118761349333066) (lf 117659019796566) (lf 117659019796566)))) (node (node (node (lf 2885787659) (lf 8043483056850111528976) (lf 2885787659) (lf 2885787659)) (node (lf 8929061901273685835922) (lf 131952670605424) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7852597349) (lf 134153237332004) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 972892978165727252) (lf 3359007) (lf 3359007))) (node (node (lf 10182981044251920580612) (lf 8855446040869469945872) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1135012671697289372) (lf 837765196256067630) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 16175194343) (lf 12818677852) (lf 16175194343) (lf 16175194343)) (node (lf 3539279) (lf 1099005860212703268) (lf 3539279) (lf 3539279))) (node (node (lf 221199) (lf 981901273039798296) (lf 221199) (lf 221199)) (node (lf 1974417) (lf 1008911877701107776) (lf 1974417) (lf 1974417)) (node (lf 7986798647) (lf 1098953083654324232) (lf 7986798647) (lf 7986798647)) (node (lf 3539325) (lf 127550328897584) (lf 3539325) (lf 3539325))) (node (node (lf 8486285992611741450374) (lf 1008892086491807772) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51133398212635) (lf 14496030732) (lf 51133398212635) (lf 51133398212635)) (node (lf 2023615) (lf 101161244229644) (lf 2023615) (lf 2023615)) (node (lf 105564659540032) (lf 1098993765584830546) (lf 105564659540032) (lf 105564659540032)))))) (node (node (node (node (node (lf 90117) (lf 119858311487578) (lf 1099005866923688040) (lf 90117)) (node (lf 128104447402121) (lf 95669055717422) (lf 128104447402121) (lf 128104447402121)) (node (lf 138003407855771) (lf 6376095756) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105473) (lf 118760543928332) (lf 2105473) (lf 2105473))) (node (node (lf 11476787339) (lf 94569275457552) (lf 11476787339) (lf 11476787339)) (node (lf 1515669) (lf 864786797510000686) (lf 1515669) (lf 1515669)) (node (lf 16443580645) (lf 122610043371558) (lf 16443580645) (lf 16443580645)) (node (lf 3178789) (lf 1098959680724238356) (lf 3178789) (lf 3178789))) (node (node (lf 117108525670533) (lf 92369445945368) (lf 117108525670533) (lf 117108525670533)) (node (lf 516143) (lf 8855301942174068244526) (lf 516143) (lf 516143)) (node (lf 16040911055) (lf 127550597431391) (lf 16040911055) (lf 16040911055)) (node (lf 3391829) (lf 828753595867791398) (lf 3391829) (lf 3391829))) (node (node (lf 1319055) (lf 1008926169741606936) (lf 1319055) (lf 1319055)) (node (lf 63228026183699) (lf 8855392031758801862734) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577781943) (lf 1044953869933412360) (lf 16577781943) (lf 16577781943)) (node (lf 3473791) (lf 134148204101680) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1335435) (lf 981886984287633466) (lf 1335435) (lf 1335435)) (node (lf 129204227498123) (lf 954858789789138990) (lf 129204227498123) (lf 129204227498123)) (node (lf 12839366271999406669852) (lf 1004411578487455764) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1157563658807279808) (lf 134154915053580) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 11745239183) (lf 864785696119324688) (lf 11745239183) (lf 11745239183)) (node (lf 7010591510958326464662) (lf 1135007173199233078) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577781959) (lf 122610043469874) (lf 16577781959) (lf 16577781959)) (node (lf 3359023) (lf 115454224236580) (lf 3359023) (lf 3359023))) (node (node (lf 14429642887) (lf 116559507521560) (lf 14429642887) (lf 14429642887)) (node (lf 581699) (lf 1135002771931463726) (lf 581699) (lf 581699)) (node (lf 140753663541480) (lf 1098953083653816328) (lf 140753663541480) (lf 140753663541480)) (node (lf 3375457) (lf 93463454810154) (lf 3375457) (lf 3375457))) (node (node (lf 4362346525) (lf 1080956280015552540) (lf 4362346525) (lf 4362346525)) (node (lf 1744981) (lf 1008923972329013334) (lf 1744981) (lf 1744981)) (node (lf 8389615707) (lf 81370034634764) (lf 8389615707) (lf 8389615707)) (node (lf 1134996725959720976) (lf 1098979471933390904) (lf 1134996725959720976) (lf 1134996725959720976)))) (node (node (node (lf 4764803079) (lf 1008923975214694486) (lf 4764803079) (lf 4764803079)) (node (lf 91277957943850287122137102) (lf 1008908582387449914) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12987084341976450695200) (lf 14965669924) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293449) (lf 81371108507668) (lf 3293449) (lf 3293449))) (node (node (lf 10805715081) (lf 8855220860888101011472) (lf 10805715081) (lf 10805715081)) (node (lf 67623924949019) (lf 1080977171810222158) (lf 67623924949019) (lf 67623924949019)) (node (lf 131957033582760) (lf 12818546762) (lf 131957033582760) (lf 131957033582760)) (node (lf 3391803) (lf 1044936275599491108) (lf 3391803) (lf 3391803))) (node (node (lf 3959644179) (lf 11543707672) (lf 3959644179) (lf 3959644179)) (node (lf 126457663250566) (lf 1008906380142968886) (lf 126457663250566) (lf 126457663250566)) (node (lf 16309182643) (lf 1098953083654012936) (lf 16309182643) (lf 16309182643)) (node (lf 3260781) (lf 97862709297200) (lf 3260781) (lf 3260781))) (node (node (lf 303139) (lf 7822203199355556839452) (lf 303139) (lf 303139)) (node (lf 1761367) (lf 74773166325768) (lf 1761367) (lf 1761367)) (node (lf 68727732019293) (lf 945847186716147724) (lf 68727732019293) (lf 68727732019293)) (node (lf 11544100899) (lf 972892981521170502) (lf 11544100899) (lf 11544100899)))) (node (node (node (lf 9739988966106397196292) (lf 954842291477086224) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1369155862660497424) (lf 1008922876038611028) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1990885) (lf 14496292900) (lf 1990885) (lf 1990885)) (node (lf 3326229) (lf 828743700263141396) (lf 3326229) (lf 3326229))) (node (node (lf 12013756563) (lf 9298023783451228373008) (lf 12013756563) (lf 12013756563)) (node (lf 12550774941) (lf 1135030262943416416) (lf 12550774941) (lf 12550774941)) (node (lf 1639378441399517284) (lf 14497079388) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3490121) (lf 1044950569250865188) (lf 3490121) (lf 3490121))) (node (node (lf 85837127537679366701088780) (lf 1080966172666970136) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12322920488879339913230) (lf 8855392024062220468288) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104664461525) (lf 801715507710803976) (lf 139104664461525) (lf 139104664461525)) (node (lf 3375481) (lf 127550328750128) (lf 3375481) (lf 3375481))) (node (node (lf 10847144907794593103878) (lf 8043735265026314502172) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9076798001593970114710) (lf 12818087948) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105595) (lf 6174408716) (lf 2105595) (lf 2105595)) (node (lf 11275272227) (lf 134154915053642) (lf 11275272227) (lf 11275272227))))) (node (node (node (node (lf 155655) (lf 131952938975299) (lf 1099005860212736104) (lf 155655)) (node (lf 127554691580040) (lf 113261241761870) (lf 127554691580040) (lf 127554691580040)) (node (lf 137453853434010) (lf 12818677772) (lf 137453853434010) (lf 137453853434010)) (node (lf 8658067521) (lf 115454224449548) (lf 8658067521) (lf 8658067521))) (node (node (lf 9887580933094851559428) (lf 864783497096069136) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1499191) (lf 1008901985586118702) (lf 1499191) (lf 1499191)) (node (lf 7449944167) (lf 108864469516336) (lf 7449944167) (lf 7449944167)) (node (lf 3309861) (lf 828753594659684388) (lf 3309861) (lf 3309861))) (node (node (lf 1237015) (lf 954848888546885656) (lf 1237015) (lf 1237015)) (node (lf 1564847) (lf 927837188803641390) (lf 1564847) (lf 1564847)) (node (lf 1974385) (lf 666607512983797768) (lf 1974385) (lf 1974385)) (node (lf 3473751) (lf 891803991859052582) (lf 3473751) (lf 3473751))) (node (node (lf 1269903) (lf 123153356161048) (lf 1269903) (lf 1269903)) (node (lf 102158438020455122562727954) (lf 1008919574282502222) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528440393785) (lf 74774039199752) (lf 66528440393785) (lf 66528440393785)) (node (lf 79169333690384) (lf 945853785531105330) (lf 79169333690384) (lf 79169333690384)))) (node (node (node (lf 1409359877) (lf 963875884313002048) (lf 1409359877) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 95668786888750) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 794719) (lf 118760074805268) (lf 794719) (lf 794719)) (node (lf 3219847) (lf 127550597431308) (lf 3219847) (lf 3219847))) (node (node (lf 13892706439) (lf 981879286431170576) (lf 13892706439) (lf 13892706439)) (node (lf 9076653868811560468630) (lf 1080966176693944378) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1908841) (lf 118760075100216) (lf 1908841) (lf 1908841)) (node (lf 3211569) (lf 7248150564) (lf 3211569) (lf 3211569))) (node (node (lf 18143619751945) (lf 11275272216) (lf 18143619751945) (lf 18143619751945)) (node (lf 1745029) (lf 8043645207327418089526) (lf 1745029) (lf 1745029)) (node (lf 7852679219) (lf 7748299118475156291592) (lf 7852679219) (lf 7852679219)) (node (lf 3490145) (lf 828755797172748330) (lf 3490145) (lf 3490145))) (node (node (lf 6509830169) (lf 819749700650844188) (lf 6509830169) (lf 6509830169)) (node (lf 64327672045589) (lf 1008926171352268890) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599019) (lf 91262015537164) (lf 16980599019) (lf 16980599019)) (node (lf 105564055535640) (lf 118759604584504) (lf 105564055535640) (lf 105564055535640)))) (node (node (node (lf 11208302727) (lf 1080987066810892384) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971407) (lf 954868685393788992) (lf 131403384971407) (lf 131403384971407)) (node (lf 1153045214564909216) (lf 101161445556260) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3260685) (lf 747678909252026388) (lf 3260685) (lf 3260685))) (node (node (lf 1812111379) (lf 7896026197850478526480) (lf 1812111379) (lf 1812111379)) (node (lf 12550824107) (lf 1080980470345105492) (lf 12550824107) (lf 12550824107)) (node (lf 7315742795) (lf 127550328922186) (lf 7315742795) (lf 7315742795)) (node (lf 3350935) (lf 118760543928356) (lf 3350935) (lf 3350935))) (node (node (lf 14698127515) (lf 864786790262095896) (lf 14698127515) (lf 14698127515)) (node (lf 22012559430) (lf 8043645209526441345082) (lf 22012559430) (lf 22012559430)) (node (lf 68727329415253) (lf 8560054936911655288840) (lf 68727329415253) (lf 68727329415253)) (node (lf 3375473) (lf 945857082320945200) (lf 3375473) (lf 3375473))) (node (node (lf 1368227) (lf 7084369465202851627036) (lf 1368227) (lf 1368227)) (node (lf 12618104422856248573974) (lf 105012487864328) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329366109) (lf 828755793682972684) (lf 68727329366109) (lf 68727329366109)) (node (lf 95668787241006) (lf 1044953874094161990) (lf 95668787241006) (lf 95668787241006)))) (node (node (node (lf 756683911430455428) (lf 1080943082922508304) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11289920813158002606098) (lf 1080981569588297814) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1892515) (lf 14966030372) (lf 1892515) (lf 1892515)) (node (lf 3490073) (lf 891794096254402580) (lf 3490073) (lf 3490073))) (node (node (lf 1220629) (lf 954842293893496848) (lf 1220629) (lf 1220629)) (node (lf 2072769) (lf 7084369475098456277038) (lf 2072769) (lf 2072769)) (node (lf 7584211047) (lf 14496399423) (lf 7584211047) (lf 7584211047)) (node (lf 3260747) (lf 127557845188644) (lf 3260747) (lf 3260747))) (node (node (lf 10478164982626875768844) (lf 963875879145439256) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1974479) (lf 8855401031261475225664) (lf 1974479) (lf 1974479)) (node (lf 1135041812513980628) (lf 828737104401334280) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 3506553) (lf 115454895603760) (lf 3506553) (lf 3506553))) (node (node (lf 127005338443943) (lf 9298113862040845713436) (lf 127005338443943) (lf 127005338443943)) (node (lf 123159866687700) (lf 12818186252) (lf 123159866687700) (lf 123159866687700)) (node (lf 2105535) (lf 97862709297164) (lf 2105535) (lf 2105535)) (node (lf 95669055676462) (lf 127550597431370) (lf 95669055676462) (lf 95669055676462))))) (node (node (node (node (lf 1106053) (lf 138550009159804) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 123156846411872) (lf 1400875) (lf 1400875)) (node (lf 68725718605909) (lf 134148203995148) (lf 68725718605909) (lf 68725718605909)) (node (lf 8657969249) (lf 7248363532) (lf 8657969249) (lf 8657969249))) (node (node (lf 1206980094371930116) (lf 981877087407915024) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 30239992635415) (lf 837769597792239670) (lf 30239992635415) (lf 30239992635415)) (node (lf 7986798631) (lf 14497079344) (lf 7986798631) (lf 7986798631)) (node (lf 3227943) (lf 91266713174052) (lf 3227943) (lf 3227943))) (node (node (lf 5838675991) (lf 85769960259608) (lf 5838675991) (lf 5838675991)) (node (lf 11806208975238511067168) (lf 954858786567913518) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 62129722695729) (lf 74770012012552) (lf 62129722695729) (lf 62129722695729)) (node (lf 3391835) (lf 945847187387596838) (lf 3391835) (lf 3391835))) (node (node (lf 1564823) (lf 138546787581976) (lf 1564823) (lf 1564823)) (node (lf 133605361361107) (lf 9298140914424935563348) (lf 133605361361107) (lf 133605361361107)) (node (lf 113643749955258445950943288) (lf 1098953083654602760) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 94568939913232) (lf 891813886255743032) (lf 94568939913232) (lf 94568939913232)))) (node (node (node (lf 2483200005) (lf 105561169854499) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 1008906383364194358) (lf 1433647) (lf 1433647)) (node (lf 1843423) (lf 105013293449236) (lf 1843423) (lf 1843423)) (node (lf 3285391) (lf 81367081975828) (lf 3285391) (lf 3285391))) (node (node (lf 26939175854093) (lf 1135001673762045968) (lf 26939175854093) (lf 26939175854093)) (node (lf 66524279136281) (lf 954868685662224448) (lf 66524279136281) (lf 66524279136281)) (node (lf 7584161893) (lf 108858027098182) (lf 7584161893) (lf 7584161893)) (node (lf 3277107) (lf 1044932977064558628) (lf 3277107) (lf 3277107))) (node (node (lf 10330428900450345598996) (lf 102266124582936) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1630279) (lf 9298023804341949300790) (lf 1630279) (lf 1630279)) (node (lf 111830139851395719213236274) (lf 74770012209160) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3195235) (lf 1098971775351996458) (lf 3195235) (lf 3195235))) (node (node (lf 10805813393) (lf 954857689472204828) (lf 10805813393) (lf 10805813393)) (node (lf 134704738771155) (lf 1080987063925211232) (lf 134704738771155) (lf 134704738771155)) (node (lf 16846315707) (lf 4966350860) (lf 16846315707) (lf 16846315707)) (node (lf 94568940011548) (lf 1044936275599786040) (lf 94568940011548) (lf 94568940011548)))) (node (node (node (lf 11208417415) (lf 702640708586242064) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664227982) (lf 1080969474960392256) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 827427) (lf 122608834625572) (lf 827427) (lf 827427)) (node (lf 3440913) (lf 891794094777827348) (lf 3440913) (lf 3440913))) (node (node (lf 5570453523) (lf 7084387473004291375120) (lf 5570453523) (lf 5570453523)) (node (lf 138001260044443) (lf 1080981569856733270) (lf 138001260044443) (lf 138001260044443)) (node (lf 16846250155) (lf 134148203995210) (lf 16846250155) (lf 16846250155)) (node (lf 3473729) (lf 1098987168514752548) (lf 3473729) (lf 3473729))) (node (node (lf 14698111115) (lf 1080959575597105176) (lf 14698111115) (lf 14698111115)) (node (lf 12175328519692063694914) (lf 9298023806540972556346) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13724936103172250681444) (lf 118756382998536) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3506545) (lf 101162317971504) (lf 3506545) (lf 3506545))) (node (node (lf 160535408844834) (lf 7600923335263932383260) (lf 160535408844834) (lf 160535408844834)) (node (lf 135804250415303) (lf 105012488011784) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599029) (lf 93465736462348) (lf 16980599029) (lf 16980599029)) (node (lf 105564391891008) (lf 108858899660870) (lf 105564391891008) (lf 105564391891008)))) (node (node (node (lf 1138699) (lf 774704907478597648) (lf 1138699) (lf 1138699)) (node (lf 16308953267) (lf 1080987067146436704) (lf 16308953267) (lf 16308953267)) (node (lf 1089999768121016482) (lf 12818677796) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3473693) (lf 81370035077140) (lf 3473693) (lf 3473693))) (node (node (lf 46731190542357) (lf 8265123208911926280208) (lf 46731190542357) (lf 46731190542357)) (node (lf 2072749) (lf 7084387489496965791790) (lf 2072749) (lf 2072749)) (node (lf 7449927727) (lf 134154915668084) (lf 7449927727) (lf 7449927727)) (node (lf 3440975) (lf 7248511012) (lf 3440975) (lf 3440975))) (node (node (lf 270359) (lf 105561169854488) (lf 270359) (lf 270359)) (node (lf 16174932113) (lf 981890279936835648) (lf 16174932113) (lf 16174932113)) (node (lf 8121147479) (lf 118756383211528) (lf 8121147479) (lf 8121147479)) (node (lf 3375485) (lf 127557845188656) (lf 3375485) (lf 3375485))) (node (node (lf 100617059360903) (lf 981870488727535644) (lf 100617059360903) (lf 100617059360903)) (node (lf 1794139) (lf 6375948300) (lf 1794139) (lf 1794139)) (node (lf 2056383) (lf 101160036270092) (lf 2056383) (lf 2056383)) (node (lf 100067101401142) (lf 118761349546066) (lf 100067101401142) (lf 100067101401142))))) (node (node (node (node (lf 1138823) (lf 864791194952532022) (lf 1138823) (lf 1138823)) (node (lf 102816082665643) (lf 819750800967778350) (lf 102816082665643) (lf 102816082665643)) (node (lf 53332555767837) (lf 122605478903828) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050849) (lf 1098993765584617484) (lf 17249050849) (lf 17249050849))) (node (node (lf 5301739535) (lf 1134999474738790416) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407757334) (lf 963870387358842934) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15638257863) (lf 7248535600) (lf 15638257863) (lf 15638257863)) (node (lf 3162411) (lf 97859890708516) (lf 3162411) (lf 3162411))) (node (node (lf 5838921751) (lf 100066832859160) (lf 5838921751) (lf 5838921751)) (node (lf 12953526433) (lf 1008901982096457774) (lf 12953526433) (lf 12953526433)) (node (lf 13577380161132323242032) (lf 118756382703624) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3277149) (lf 118758396756006) (lf 3277149) (lf 3277149))) (node (node (lf 8191210140627507527822) (lf 864783497901375516) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 981902380739747986) (lf 1080980466855444564) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 13872528070710125199416) (lf 891794094777597964) (lf 13872528070710125199416) (lf 13872528070710125199416)) (node (lf 864780748316999696) (lf 118759604437048) (lf 864780748316999696) (lf 864780748316999696)))) (node (node (node (lf 1105927) (lf 1008919577168183374) (lf 1105927) (lf 1105927)) (node (lf 26941189316623) (lf 864793394311331898) (lf 26941189316623) (lf 26941189316623)) (node (lf 1843297) (lf 1099000914557960212) (lf 1843297) (lf 1843297)) (node (lf 3449251) (lf 945837291111481364) (lf 3449251) (lf 3449251))) (node (node (lf 26940249612301) (lf 7822203192758487072784) (lf 26940249612301) (lf 26940249612301)) (node (lf 106115288719529) (lf 1080969475228827712) (lf 106115288719529) (lf 106115288719529)) (node (lf 132506789388457) (lf 115455096930378) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424567) (lf 101160036270116) (lf 3424567) (lf 3424567))) (node (node (lf 1269787) (lf 117659287601176) (lf 1269787) (lf 1269787)) (node (lf 5839052807) (lf 9298113876334496874550) (lf 5839052807) (lf 5839052807)) (node (lf 16577880275) (lf 118756382900232) (lf 16577880275) (lf 16577880275)) (node (lf 3342691) (lf 1044928579018391594) (lf 3342691) (lf 3342691))) (node (node (lf 15100813457) (lf 1080958479038808092) (lf 15100813457) (lf 15100813457)) (node (lf 16443449557) (lf 14967046207) (lf 16443449557) (lf 16443449557)) (node (lf 9298289549712696230074) (lf 127550328438796) (lf 9298289549712696230074) (lf 9298289549712696230074)) (node (lf 981874339434151964) (lf 1098979471933669432) (lf 981874339434151964) (lf 981874339434151964)))) (node (node (node (lf 13745036271623) (lf 819734300642705424) (lf 13745036271623) (lf 13745036271623)) (node (lf 62125695688721) (lf 981897979739455566) (lf 62125695688721) (lf 62125695688721)) (node (lf 876611) (lf 115461539381284) (lf 876611) (lf 876611)) (node (lf 3391763) (lf 81370034864148) (lf 3391763) (lf 3391763))) (node (node (lf 12013707411) (lf 8043645186436697161744) (lf 12013707411) (lf 12013707411)) (node (lf 16980123835) (lf 119858311135322) (lf 16980123835) (lf 16980123835)) (node (lf 13429788193594314408036) (lf 1044950575089516626) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3293511) (lf 7248363556) (lf 3293511) (lf 3293511))) (node (node (lf 15944730714125) (lf 954863182198259736) (lf 15944730714125) (lf 15944730714125)) (node (lf 1695823) (lf 8855365002464456196160) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250566740) (lf 1098953083654111240) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3277173) (lf 108857825738800) (lf 3277173) (lf 3277173))) (node (node (lf 1368103) (lf 8855301932278463594524) (lf 1368103) (lf 1368103)) (node (lf 9076798002144061571270) (lf 74774039224328) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007735) (lf 108856349163532) (lf 1007735) (lf 1007735)) (node (lf 123156577935456) (lf 115454895603786) (lf 123156577935456) (lf 123156577935456)))) (node (node (node (lf 5033271307) (lf 8264843985735028801552) (lf 5033271307) (lf 5033271307)) (node (lf 1515699) (lf 1135039058768003184) (lf 1515699) (lf 1515699)) (node (lf 7047258149) (lf 134148203995172) (lf 7047258149) (lf 7047258149)) (node (lf 3408159) (lf 945837292856688660) (lf 3408159) (lf 3408159))) (node (node (lf 10182981046450943836164) (lf 9298167898639304491024) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564735) (lf 7600923345159537033262) (lf 1564735) (lf 1564735)) (node (lf 16175194319) (lf 7248535644) (lf 16175194319) (lf 16175194319)) (node (lf 3162451) (lf 134148204101668) (lf 3162451) (lf 3162451))) (node (node (lf 188431) (lf 1008922871206674456) (lf 188431) (lf 188431)) (node (lf 16175079569) (lf 9298167925027583557696) (lf 16175079569) (lf 16175079569)) (node (lf 7986667575) (lf 945830694713180168) (lf 7986667575) (lf 7986667575)) (node (lf 3359103) (lf 7248511024) (lf 3359103) (lf 3359103))) (node (node (lf 8486322021408760414342) (lf 9298167905236374257692) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 50033349713947) (lf 14497079308) (lf 50033349713947) (lf 50033349713947)) (node (lf 1958111) (lf 1044936275599491084) (lf 1958111) (lf 1958111)) (node (lf 113261241720910) (lf 127557845188700) (lf 113261241720910) (lf 113261241720910)))))) (node (node (node (node (node (lf 155653) (lf 123156846370912) (lf 134154915053676) (lf 155653)) (node (lf 128105521160329) (lf 100067102228534) (lf 128105521160329) (lf 128105521160329)) (node (lf 137453853434066) (lf 14966030348) (lf 137453853434066) (lf 137453853434066)) (node (lf 8658067577) (lf 108857825738764) (lf 8658067577) (lf 8658067577))) (node (node (lf 11476885643) (lf 783718703803252752) (lf 11476885643) (lf 11476885643)) (node (lf 2007225) (lf 927837192293302318) (lf 2007225) (lf 2007225)) (node (lf 1908965) (lf 105014501277734) (lf 1908965) (lf 1908965)) (node (lf 3195173) (lf 1044916484659019796) (lf 3195173) (lf 3195173))) (node (node (lf 14295474325) (lf 94568469200920) (lf 14295474325) (lf 14295474325)) (node (lf 1581247) (lf 864786794020339758) (lf 1581247) (lf 1581247)) (node (lf 16040911023) (lf 1099005865245966440) (lf 16040911023) (lf 16040911023)) (node (lf 3359063) (lf 972878685722312742) (lf 3359063) (lf 3359063))) (node (node (lf 1564833) (lf 119854821228568) (lf 1564833) (lf 1564833)) (node (lf 102158438020456222141603906) (lf 9298113889528636407886) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577650871) (lf 118756383490056) (lf 16577650871) (lf 16577650871)) (node (lf 3506559) (lf 972878686527619122) (lf 3506559) (lf 3506559)))) (node (node (node (lf 729663413244969092) (lf 1008908582051905594) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 129204361715851) (lf 963865989043896366) (lf 129204361715851) (lf 129204361715851)) (node (lf 12839492374438441861148) (lf 81370236403732) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3162371) (lf 127550328897548) (lf 3162371) (lf 3162371))) (node (node (lf 13892722831) (lf 927836090902626320) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651925158) (lf 864793394579767354) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577781927) (lf 1044940128856637490) (lf 16577781927) (lf 16577781927)) (node (lf 3408175) (lf 14495907876) (lf 3408175) (lf 3408175))) (node (node (lf 14429905047) (lf 119858042454040) (lf 14429905047) (lf 14429905047)) (node (lf 614467) (lf 7084387493895012302902) (lf 614467) (lf 614467)) (node (lf 1990771) (lf 666607514057605128) (lf 1990771) (lf 1990771)) (node (lf 3408225) (lf 945849385739485226) (lf 3408225) (lf 3408225))) (node (node (lf 6509830173) (lf 92369446699036) (lf 6509830173) (lf 6509830173)) (node (lf 64327672045651) (lf 1080981566367072342) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615675) (lf 1044916484389896204) (lf 8389615675) (lf 8389615675)) (node (lf 11543011352) (lf 972892980581646392) (lf 11543011352) (lf 11543011352)))) (node (node (node (lf 4765048839) (lf 1008926174237950042) (lf 4765048839) (lf 4765048839)) (node (lf 91277957943849737030778894) (lf 1080966176425508922) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1585337444088922144) (lf 105015306240036) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3178765) (lf 1098959680723779604) (lf 3178765) (lf 3178765))) (node (node (lf 87970662170760) (lf 783705508053106704) (lf 87970662170760) (lf 87970662170760)) (node (lf 11584834533905444192282) (lf 113261241368654) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 131957033566376) (lf 6376095818) (lf 131957033566376) (lf 131957033566376)) (node (lf 3440955) (lf 101162317971492) (lf 3440955) (lf 3440955))) (node (node (lf 6107389979) (lf 138550008840216) (lf 6107389979) (lf 6107389979)) (node (lf 126458200121478) (lf 9298167919530025418806) (lf 126458200121478) (lf 126458200121478)) (node (lf 9224480056519836713138) (lf 747672312182259720) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3309933) (lf 97863783039024) (lf 3309933) (lf 3309933))) (node (node (lf 319523) (lf 8264925057125391384604) (lf 319523) (lf 319523)) (node (lf 65426781003847) (lf 122604673597448) (lf 65426781003847) (lf 65426781003847)) (node (lf 70926889558125) (lf 91265639432204) (lf 70926889558125) (lf 70926889558125)) (node (lf 11544101027) (lf 945864779573641286) (lf 11544101027) (lf 11544101027)))) (node (node (node (lf 92918464454791) (lf 963849490866044944) (lf 92918464454791) (lf 92918464454791)) (node (lf 1369155863667154960) (lf 1080980470076670036) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 1876131) (lf 14967046180) (lf 1876131) (lf 1876131)) (node (lf 3375385) (lf 972878684514353172) (lf 3375385) (lf 3375385))) (node (node (lf 14161240211) (lf 927820696129224720) (lf 14161240211) (lf 14161240211)) (node (lf 16980074669) (lf 131952939040880) (lf 16980074669) (lf 16980074669)) (node (lf 1639378441600868452) (lf 14967046236) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3539273) (lf 115455969345572) (lf 3539273) (lf 3539273))) (node (node (lf 10478164982626875818004) (lf 102262634922008) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 16040714439) (lf 954868682172563520) (lf 16040714439) (lf 16040714439)) (node (lf 16980549861) (lf 9002812823478508863496) (lf 16980549861) (lf 16980549861)) (node (lf 3424633) (lf 7248363568) (lf 3424633) (lf 3424633))) (node (node (lf 10847144912192639614982) (lf 8265096193911231774748) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 123709622509781) (lf 6375637004) (lf 123709622509781) (lf 123709622509781)) (node (lf 2105591) (lf 127550328537100) (lf 2105591) (lf 2105591)) (node (lf 11275272259) (lf 127550328897610) (lf 11275272259) (lf 11275272259))))) (node (node (node (node (lf 155659) (lf 11543707683) (lf 155659) (lf 155659)) (node (lf 1044936279962468488) (lf 116559776645204) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 53332555817045) (lf 7248535564) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658034801) (lf 14496120844) (lf 8658034801) (lf 8658034801))) (node (node (lf 1206973497100812292) (lf 927833891879370768) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 31339772796967) (lf 1080959579624177710) (lf 31339772796967) (lf 31339772796967)) (node (lf 7986815079) (lf 12818399280) (lf 7986815079) (lf 7986815079)) (node (lf 3326245) (lf 118758396182564) (lf 3326245) (lf 3326245))) (node (node (lf 1677910035) (lf 981870486713761816) (lf 1677910035) (lf 1677910035)) (node (lf 1581121) (lf 7896161322331974303790) (lf 1581121) (lf 1581121)) (node (lf 62129856946225) (lf 74769206706184) (lf 62129856946225) (lf 62129856946225)) (node (lf 3490135) (lf 9002902911963730853926) (lf 3490135) (lf 3490135))) (node (node (lf 1564827) (lf 1135030259721961496) (lf 1564827) (lf 1564827)) (node (lf 120410953392339) (lf 9298239990318203011150) (lf 120410953392339) (lf 120410953392339)) (node (lf 70926621122665) (lf 1098953083654471688) (lf 70926621122665) (lf 70926621122665)) (node (lf 734172510832263184) (lf 1098976173398655026) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 2483101701) (lf 981890282822516800) (lf 2483101701) (lf 2483101701)) (node (lf 8633913990596238000266) (lf 1135002774884286510) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 778331) (lf 122610043224084) (lf 778331) (lf 778331)) (node (lf 3227907) (lf 1099005860212703244) (lf 3227907) (lf 3227907))) (node (node (lf 13892968591) (lf 1008900884195442704) (lf 13892968591) (lf 13892968591)) (node (lf 1515577) (lf 102266125090874) (lf 1515577) (lf 1515577)) (node (lf 66528037642343) (lf 122610043519032) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244337) (lf 134148203610148) (lf 3244337) (lf 3244337))) (node (node (lf 31338296188949) (lf 138549740404760) (lf 31338296188949) (lf 31338296188949)) (node (lf 1876101) (lf 8265006136212335362102) (lf 1876101) (lf 1876101)) (node (lf 7986896947) (lf 666607517815701512) (lf 7986896947) (lf 7986896947)) (node (lf 3514795) (lf 891806191956049962) (lf 3514795) (lf 3514795))) (node (node (lf 4362346513) (lf 837764099160358940) (lf 4362346513) (lf 4362346513)) (node (lf 12544308438262509879316) (lf 9298167939321234718810) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980599003) (lf 3221520396) (lf 16980599003) (lf 16980599003)) (node (lf 123156241842200) (lf 1044953873154637880) (lf 123156241842200) (lf 123156241842200)))) (node (node (node (lf 13355786375) (lf 123156242038880) (lf 13355786375) (lf 13355786375)) (node (lf 855780147877691534) (lf 963875884648546368) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 843877) (lf 122607894986788) (lf 843877) (lf 843877)) (node (lf 3293453) (lf 765693303735009300) (lf 3293453) (lf 3293453))) (node (node (lf 3422724115) (lf 8855256889685120040976) (lf 3422724115) (lf 3422724115)) (node (lf 16845856947) (lf 116559776251988) (lf 16845856947) (lf 16845856947)) (node (lf 7315742763) (lf 12818677834) (lf 7315742763) (lf 7315742763)) (node (lf 3375425) (lf 108857825738788) (lf 3375425) (lf 3375425))) (node (node (lf 12550627475) (lf 927837185984806936) (lf 12550627475) (lf 12550627475)) (node (lf 22012280840) (lf 8265006138411358617658) (lf 22012280840) (lf 22012280840)) (node (lf 68727597867109) (lf 765686710691774472) (lf 68727597867109) (lf 68727597867109)) (node (lf 3441009) (lf 118759604289584) (lf 3441009) (lf 3441009))) (node (node (lf 1400995) (lf 8043600157037493141532) (lf 1400995) (lf 1400995)) (node (lf 119311441748167) (lf 74773166637064) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792889672658419804) (lf 891806189405683724) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (node (lf 95668786454574) (lf 118760544239686) (lf 95668786454574) (lf 95668786454574)))) (node (node (node (lf 92368171745412) (lf 79172890460176) (lf 92368171745412) (lf 92368171745412)) (node (lf 11289920815357025861650) (lf 1008926174573494362) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1990891) (lf 127550328660004) (lf 1990891) (lf 1990891)) (node (lf 3522841) (lf 8560181044298291658772) (lf 3522841) (lf 3522841))) (node (node (lf 15944596496403) (lf 9298113855443775946768) (lf 15944596496403) (lf 15944596496403)) (node (lf 12953428125) (lf 7822239238048180518958) (lf 12953428125) (lf 12953428125)) (node (lf 7584211023) (lf 14497079404) (lf 7584211023) (lf 7584211023)) (node (lf 3293515) (lf 14496399396) (lf 3293515) (lf 3293515))) (node (node (lf 10805813397) (lf 981890277923356696) (lf 10805813397) (lf 10805813397)) (node (lf 1695889) (lf 963875881427320896) (lf 1695889) (lf 1695889)) (node (lf 2023543) (lf 828737105475076104) (lf 2023543) (lf 2023543)) (node (lf 3539321) (lf 115455969345584) (lf 3539321) (lf 3539321))) (node (node (lf 100616656707719) (lf 8043744272225569259548) (lf 100616656707719) (lf 100616656707719)) (node (lf 14564376788) (lf 14965669900) (lf 14564376788) (lf 14564376788)) (node (lf 2056439) (lf 97863783038988) (lf 2056439) (lf 2056439)) (node (lf 95669054890030) (lf 1099005860212703306) (lf 95669054890030) (lf 95669054890030))))) (node (node (node (node (lf 1138821) (lf 864786790463569966) (lf 1138821) (lf 1138821)) (node (lf 58827831894059) (lf 131952939434096) (lf 58827831894059) (lf 58827831894059)) (node (lf 51133398294557) (lf 134155384815628) (lf 51133398294557) (lf 51133398294557)) (node (lf 8657969217) (lf 134148203823116) (lf 8657969217) (lf 8657969217))) (node (node (lf 1171471) (lf 1008898685172187152) (lf 1171471) (lf 1171471)) (node (lf 65424633258023) (lf 864791195556511798) (lf 65424633258023) (lf 65424633258023)) (node (lf 6912794663) (lf 6174531632) (lf 6912794663) (lf 6912794663)) (node (lf 3260711) (lf 1098969576328445988) (lf 3260711) (lf 3260711))) (node (node (lf 3691175955) (lf 1134992876326060056) (lf 3691175955) (lf 3691175955)) (node (lf 11806492703664705568800) (lf 9298113871936450363438) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 70926084186161) (lf 828737101985054728) (lf 70926084186161) (lf 70926084186161)) (node (lf 3490139) (lf 9002956955159259398182) (lf 3490139) (lf 3490139))) (node (node (lf 1826967) (lf 94569275555868) (lf 1826967) (lf 1826967)) (node (lf 120410819158163) (lf 8855446078252865290324) (lf 120410819158163) (lf 120410819158163)) (node (lf 13872528070710259515448) (lf 81366276538380) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 94567664214032) (lf 972886383511781432) (lf 94567664214032) (lf 94567664214032)))) (node (node (node (lf 10000343173) (lf 105564055994432) (lf 10000343173) (lf 10000343173)) (node (lf 26941189349415) (lf 1080963977402253366) (lf 26941189349415) (lf 26941189349415)) (node (lf 1827035) (lf 81371108990996) (lf 1827035) (lf 1827035)) (node (lf 3293443) (lf 828743699055018004) (lf 3293443) (lf 3293443))) (node (node (lf 26939175854089) (lf 6715398548333900709904) (lf 26939175854089) (lf 26939175854089)) (node (lf 66524816023577) (lf 963875884916981824) (lf 66524816023577) (lf 66524816023577)) (node (lf 8121098345) (lf 122610043633734) (lf 8121098345) (lf 8121098345)) (node (lf 3309875) (lf 97863783039012) (lf 3309875) (lf 3309875))) (node (node (lf 10330428896601853558792) (lf 105564659515416) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 5839118407) (lf 8265096208204882935862) (lf 5839118407) (lf 5839118407)) (node (lf 16577896691) (lf 828737101985251336) (lf 16577896691) (lf 16577896691)) (node (lf 3228003) (lf 9002956957358282653738) (lf 3228003) (lf 3228003))) (node (node (lf 12953329821) (lf 963864888726962204) (lf 12953329821) (lf 12953329821)) (node (lf 119311307530389) (lf 9298240000213807661152) (lf 119311307530389) (lf 119311307530389)) (node (lf 16846250203) (lf 115454224138252) (lf 16846250203) (lf 16846250203)) (node (lf 94568469520412) (lf 101162318266424) (lf 94568469520412) (lf 94568469520412)))) (node (node (node (lf 13355901063) (lf 92368640606224) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 105564391538752) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 876647) (lf 12818399268) (lf 876647) (lf 876647)) (node (lf 3457297) (lf 81368826904596) (lf 3457297) (lf 3457297))) (node (node (lf 82814444134824463330082835) (lf 8855274904083629555728) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9224227823600260169882) (lf 117659287879766) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 137454927306922) (lf 118761350226002) (lf 137454927306922) (lf 137454927306922)) (node (lf 3506497) (lf 14496120868) (lf 3506497) (lf 3506497))) (node (node (lf 14698373275) (lf 95665565057048) (lf 14698373275) (lf 14698373275)) (node (lf 12175256455500754599946) (lf 8855392020763685584954) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13724936103172250681428) (lf 74772965097480) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3539313) (lf 1098979471933243440) (lf 3539313) (lf 3539313))) (node (node (lf 1315106069256880132) (lf 7896071240443822080028) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 119311441649815) (lf 74773166784520) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249050869) (lf 1098971775351734284) (lf 17249050869) (lf 17249050869)) (node (lf 105564391104576) (lf 1098987168514932806) (lf 105564391104576) (lf 105564391104576)))) (node (node (node (lf 1006739467) (lf 6420169578360718196752) (lf 1006739467) (lf 1006739467)) (node (lf 16308920467) (lf 123156577583200) (lf 16308920467) (lf 16308920467)) (node (lf 1876069) (lf 7248535588) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 81371108818964) (lf 3490077) (lf 3490077))) (node (node (lf 10182728842672787832836) (lf 981863891657768976) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 2072733) (lf 8264979110216524578862) (lf 2072733) (lf 2072733)) (node (lf 7449731119) (lf 134155385634932) (lf 7449731119) (lf 7449731119)) (node (lf 3457359) (lf 134148203970596) (lf 3457359) (lf 3457359))) (node (node (lf 270351) (lf 1135012667535654936) (lf 270351) (lf 270351)) (node (lf 1974497) (lf 9298140903429819285568) (lf 1974497) (lf 1974497)) (node (lf 8121147447) (lf 74772965310472) (lf 8121147447) (lf 8121147447)) (node (lf 3391869) (lf 14496399408) (lf 3391869) (lf 3391869))) (node (node (lf 127005875364007) (lf 9298140883638609985564) (lf 127005875364007) (lf 127005875364007)) (node (lf 51133398278219) (lf 115454224359436) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023663) (lf 945857082320945164) (lf 2023663) (lf 2023663)) (node (lf 102266125443130) (lf 1098997070428012626) (lf 102266125443130) (lf 102266125443130))))) (node (node (node (node (lf 1204359) (lf 1008906383028650038) (lf 1204359) (lf 1204359)) (node (lf 96218878664843) (lf 837765199477293102) (lf 96218878664843) (lf 96218878664843)) (node (lf 68725987057693) (lf 81370236190740) (lf 68725987057693) (lf 68725987057693)) (node (lf 17248952545) (lf 14496268300) (lf 17248952545) (lf 17248952545))) (node (node (lf 5301985295) (lf 783720902826508304) (lf 5301985295) (lf 5301985295)) (node (lf 101717107859607) (lf 1008906383632629814) (lf 101717107859607) (lf 101717107859607)) (node (lf 15638257831) (lf 134153237332016) (lf 15638257831) (lf 15638257831)) (node (lf 3195179) (lf 101158828245028) (lf 3195179) (lf 3195179))) (node (node (lf 12282159251) (lf 102265856147480) (lf 12282159251) (lf 12282159251)) (node (lf 17248559289) (lf 9298167915131978907694) (lf 17248559289) (lf 17248559289)) (node (lf 13577380161132323209264) (lf 74772964802568) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3293533) (lf 91266713616422) (lf 3293533) (lf 3293533))) (node (node (lf 1318945) (lf 954855490448949276) (lf 1318945) (lf 1318945)) (node (lf 1089988771796639890) (lf 9298239993616737894484) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 2056315) (lf 81368826675212) (lf 2056315) (lf 2056315)) (node (lf 927831143100301328) (lf 101161244377144) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 1006706695) (lf 1135020366734786638) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060967) (lf 927843789094633530) (lf 61026184060967) (lf 61026184060967)) (node (lf 1585337444088922204) (lf 105014500835364) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3383707) (lf 118757188206612) (lf 3383707) (lf 3383707))) (node (node (lf 10035172900632860393480) (lf 7895990169053459496976) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12953526441) (lf 105564659974208) (lf 12953526441) (lf 12953526441)) (node (lf 131957033582820) (lf 14497079370) (lf 131957033582820) (lf 131957033582820)) (node (lf 3506487) (lf 945857082320945188) (lf 3506487) (lf 3506487))) (node (node (lf 1946378259) (lf 119858310889496) (lf 1946378259) (lf 1946378259)) (node (lf 98531217821735768159698950) (lf 8265105215404137693238) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577880243) (lf 74772964999176) (lf 16577880243) (lf 16577880243)) (node (lf 3211625) (lf 1044928579286925354) (lf 3211625) (lf 3211625))) (node (node (lf 15101075617) (lf 94568469954588) (lf 15101075617) (lf 15101075617)) (node (lf 14564368533) (lf 74773166129160) (lf 14564368533) (lf 14564368533)) (node (lf 2072701) (lf 7248052236) (lf 2072701) (lf 2072701)) (node (lf 1008895937198424092) (lf 118760543961158) (lf 1008895937198424092) (lf 1008895937198424092)))) (node (node (node (lf 1677795335) (lf 837748699420622864) (lf 1677795335) (lf 1677795335)) (node (lf 62126769446929) (lf 1008919577503727694) (lf 62126769446929) (lf 62126769446929)) (node (lf 106994141370981130044981282) (lf 115455096930340) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178773) (lf 1044916484390125588) (lf 3178773) (lf 3178773))) (node (node (lf 14161191059) (lf 8265006115321614434320) (lf 14161191059) (lf 14161191059)) (node (lf 1532077) (lf 1135026964408533082) (lf 1532077) (lf 1532077)) (node (lf 13429788193594314408036) (lf 115455969452114) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3375433) (lf 134148203823140) (lf 3375433) (lf 3375433))) (node (node (lf 51129237069845) (lf 963870381587218456) (lf 51129237069845) (lf 51129237069845)) (node (lf 61028197556295) (lf 927847084408291392) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104664576213) (lf 7748434226463977652232) (lf 139104664576213) (lf 139104664576213)) (node (lf 3309941) (lf 108858899480624) (lf 3309941) (lf 3309941))) (node (node (lf 56628540203047) (lf 864776898415689756) (lf 56628540203047) (lf 56628540203047)) (node (lf 8191327264458147414166) (lf 1098983321566609416) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007727) (lf 4966449164) (lf 1007727) (lf 1007727)) (node (lf 131952670539811) (lf 14496268362) (lf 131952670539811) (lf 131952670539811)))) (node (node (node (lf 5033287691) (lf 8855139796094808195088) (lf 5033287691) (lf 5033287691)) (node (lf 12416606357) (lf 138549740404856) (lf 12416606357) (lf 12416606357)) (node (lf 7852630117) (lf 134155384815652) (lf 7852630117) (lf 7852630117)) (node (lf 3440927) (lf 118757188665364) (lf 3440927) (lf 3440927))) (node (node (lf 10182981046451145187332) (lf 1080943083460100112) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 532543) (lf 7822284274044454305838) (lf 532543) (lf 532543)) (node (lf 16175194287) (lf 14966161500) (lf 16175194287) (lf 16175194287)) (node (lf 3227987) (lf 828753594659766310) (lf 3227987) (lf 3227987))) (node (node (lf 86441664369572614215221262) (lf 1080980466318344216) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 131956429406352) (lf 1080969471739166784) (lf 131956429406352) (lf 131956429406352)) (node (lf 16577880279) (lf 945830695786921992) (lf 16577880279) (lf 16577880279)) (node (lf 3383707) (lf 134148203970608) (lf 3383707) (lf 3383707))) (node (node (lf 8486322024707295297670) (lf 1080949680529866780) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 67626072629275) (lf 14496292876) (lf 67626072629275) (lf 67626072629275)) (node (lf 1958079) (lf 101162317971468) (lf 1958079) (lf 1958079)) (node (lf 116559775957027) (lf 14496399452) (lf 116559775957027) (lf 116559775957027)))))) (node (node (node (node (node (lf 286725) (lf 131952938975267) (lf 127550597431388) (lf 286725)) (node (lf 101166412513416) (lf 102266125484090) (lf 101166412513416) (lf 101166412513416)) (node (lf 122060489244826) (lf 127556167467020) (lf 122060489244826) (lf 122060489244826)) (node (lf 8658067569) (lf 108858899480588) (lf 8658067569) (lf 8658067569))) (node (node (lf 93468824289419) (lf 819747500822282256) (lf 93468824289419) (lf 93468824289419)) (node (lf 2007189) (lf 954858790057574446) (lf 2007189) (lf 2007189)) (node (lf 2007269) (lf 105014501408806) (lf 2007269) (lf 2007269)) (node (lf 3227941) (lf 1098959680724369428) (lf 3227941) (lf 3227941))) (node (node (lf 14295408773) (lf 783712100156669976) (lf 14295408773) (lf 14295408773)) (node (lf 1564859) (lf 9298023799943902789678) (lf 1564859) (lf 1564859)) (node (lf 16040714415) (lf 134148204101727) (lf 16040714415) (lf 16040714415)) (node (lf 3408215) (lf 828753597075750950) (lf 3408215) (lf 3408215))) (node (node (lf 1826977) (lf 1135026961187029016) (lf 1826977) (lf 1826977)) (node (lf 102157552558725185994768402) (lf 8265105228598277226574) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1112522164304265398) (lf 1098997065461956616) (lf 1112522164304265398) (lf 1112522164304265398)) (node (lf 105564055560256) (lf 97862709493810) (lf 105564055560256) (lf 105564055560256)))) (node (node (node (lf 1089541) (lf 1135009371618508858) (lf 1089541) (lf 1089541)) (node (lf 6862972516324592599178) (lf 1008901985317683246) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12839492372788973043740) (lf 122605479215124) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3187075) (lf 7248510988) (lf 3187075) (lf 3187075))) (node (node (lf 11745222795) (lf 954857688666898448) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925142) (lf 954865387127341114) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15503777959) (lf 122607492759602) (lf 15503777959) (lf 15503777959)) (node (lf 3506479) (lf 6174408740) (lf 3506479) (lf 3506479))) (node (node (lf 963870385950048390) (lf 123156577386520) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 680003) (lf 7822284278442500816950) (lf 680003) (lf 680003)) (node (lf 8255348851) (lf 666607514862911496) (lf 8255348851) (lf 8255348851)) (node (lf 3440993) (lf 118758664699946) (lf 3440993) (lf 3440993))) (node (node (lf 2214797329) (lf 1134999475544096796) (lf 2214797329) (lf 2214797329)) (node (lf 51132995624981) (lf 9298239994716249522262) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255135803) (lf 81371108376588) (lf 8255135803) (lf 8255135803)) (node (lf 11544059928) (lf 945857082992246840) (lf 11544059928) (lf 11544059928)))) (node (node (node (lf 9597689991) (lf 119854821228579) (lf 9597689991) (lf 9597689991)) (node (lf 96218744414351) (lf 102265856655418) (lf 96218744414351) (lf 96218744414351)) (node (lf 17248821465) (lf 122607492284452) (lf 17248821465) (lf 17248821465)) (node (lf 3195149) (lf 747678905225494548) (lf 3195149) (lf 3195149))) (node (node (lf 1204243) (lf 9297942718657935556624) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957909018) (lf 981901278542774356) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925227) (lf 14966030410) (lf 1925227) (lf 1925227)) (node (lf 3506491) (lf 1098979471933243428) (lf 3506491) (lf 3506491))) (node (node (lf 10537361555) (lf 819750793317302296) (lf 10537361555) (lf 10537361555)) (node (lf 1035945575865442438) (lf 1080963974181027894) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 2007157) (lf 765686708410073096) (lf 2007157) (lf 2007157)) (node (lf 3342701) (lf 891813885987192880) (lf 3342701) (lf 3342701))) (node (node (lf 352291) (lf 8855220867485170778140) (lf 352291) (lf 352291)) (node (lf 47834326425623) (lf 860285394489851912) (lf 47834326425623) (lf 47834326425623)) (node (lf 70926889558109) (lf 91266713174028) (lf 70926889558109) (lf 70926889558109)) (node (lf 11544100931) (lf 9002956972751445442630) (lf 11544100931) (lf 11544100931)))) (node (node (node (lf 92918464454789) (lf 981863889643962384) (lf 92918464454789) (lf 92918464454789)) (node (lf 1466419) (lf 116559507816532) (lf 1466419) (lf 1466419)) (node (lf 1925351) (lf 12818546724) (lf 1925351) (lf 1925351)) (node (lf 3408153) (lf 828743701471100948) (lf 3408153) (lf 3408153))) (node (node (lf 14161436819) (lf 9298086833846011674640) (lf 14161436819) (lf 14161436819)) (node (lf 1581229) (lf 1135039059036438640) (lf 1581229) (lf 1581229)) (node (lf 1957999) (lf 127557845901416) (lf 1957999) (lf 1957999)) (node (lf 3162443) (lf 1098993765584617508) (lf 3162443) (lf 3162443))) (node (node (lf 10478164982626875817996) (lf 927847081589604376) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1071978770998018190) (lf 9298113881832055013440) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980549845) (lf 828737103193374728) (lf 16980549845) (lf 16980549845)) (node (lf 3449251) (lf 134148203823152) (lf 3449251) (lf 3449251))) (node (node (lf 100617059377319) (lf 8855392004271011168284) (lf 100617059377319) (lf 100617059377319)) (node (lf 123159866687700) (lf 14965571596) (lf 123159866687700) (lf 123159866687700)) (node (lf 2105583) (lf 7248150540) (lf 2105583) (lf 2105583)) (node (lf 138549740724348) (lf 7248511050) (lf 138549740724348) (lf 138549740724348))))) (node (node (node (node (lf 286739) (lf 11544060024) (lf 286739) (lf 286739)) (node (lf 1044936279962468488) (lf 117659288272982) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 68725987057755) (lf 14966161420) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034785) (lf 6174621708) (lf 8658034785) (lf 8658034785))) (node (node (lf 1206980094371930122) (lf 954855489643642896) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 31339772698647) (lf 95669055324206) (lf 31339772698647) (lf 31339772698647)) (node (lf 7047274567) (lf 6375948336) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 91265639432228) (lf 3162407) (lf 3162407))) (node (node (lf 1677910023) (lf 1008892084880637976) (lf 1677910023) (lf 1677910023)) (node (lf 35737953509409) (lf 8265096203806836424750) (lf 35737953509409) (lf 35737953509409)) (node (lf 62129856913457) (lf 747672307484426248) (lf 62129856913457) (lf 62129856913457)) (node (lf 3539287) (lf 118758396477478) (lf 3539287) (lf 3539287))) (node (node (lf 1826971) (lf 131949449314328) (lf 1826971) (lf 1826971)) (node (lf 133605092925651) (lf 8855401042256591503444) (lf 133605092925651) (lf 133605092925651)) (node (lf 66528306077753) (lf 1044909887589253128) (lf 66528306077753) (lf 66528306077753)) (node (lf 92369916657680) (lf 1044932977333436466) (lf 92369916657680) (lf 92369916657680)))) (node (node (node (lf 1409392645) (lf 1008911880586788928) (lf 1409392645) (lf 1409392645)) (node (lf 8633913991695749628042) (lf 837769597523804214) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 778327) (lf 122605479362580) (lf 778327) (lf 778327)) (node (lf 3252619) (lf 134148204101644) (lf 3252619) (lf 3252619))) (node (node (lf 7600842263877932630150) (lf 1080958478233501712) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35737953558553) (lf 1135009372222488634) (lf 35737953558553) (lf 35737953558553)) (node (lf 8121032807) (lf 1098983324787834936) (lf 8121032807) (lf 8121032807)) (node (lf 3162419) (lf 891810587452260388) (lf 3162419) (lf 3162419))) (node (node (lf 31337759285257) (lf 95669054717976) (lf 31337759285257) (lf 31337759285257)) (node (lf 15369674885) (lf 8855301946572114755638) (lf 15369674885) (lf 15369674885)) (node (lf 8255332403) (lf 8559955857719852957704) (lf 8255332403) (lf 8255332403)) (node (lf 3539297) (lf 93464662982698) (lf 3539297) (lf 3539297))) (node (node (lf 6509830161) (lf 864785696924631068) (lf 6509830161) (lf 6509830161)) (node (lf 1531287651155091476) (lf 9298239996915272777818) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 16980598971) (lf 101158828146700) (lf 16980598971) (lf 16980598971)) (node (lf 92369916755996) (lf 118759604715576) (lf 92369916755996) (lf 92369916755996)))) (node (node (node (lf 11208351879) (lf 1135030262339436640) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260774) (lf 981890283158061120) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 876645) (lf 108864469516324) (lf 876645) (lf 876645)) (node (lf 3326221) (lf 8560054943508725055508) (lf 3326221) (lf 3326221))) (node (node (lf 5570207763) (lf 819734305072136208) (lf 5570207763) (lf 5570207763)) (node (lf 12550758555) (lf 1135023665873649748) (lf 12550758555) (lf 12550758555)) (node (lf 7181262891) (lf 7248535626) (lf 7181262891) (lf 7181262891)) (node (lf 3408193) (lf 1044943972181000228) (lf 3408193) (lf 3408193))) (node (node (lf 14698111123) (lf 954858784151683096) (lf 14698111123) (lf 14698111123)) (node (lf 180326886850568) (lf 8855301948771138011194) (lf 180326886850568) (lf 180326886850568)) (node (lf 68727597867093) (lf 828737101985349640) (lf 68727597867093) (lf 68727597867093)) (node (lf 3457393) (lf 101161244229680) (lf 3457393) (lf 3457393))) (node (node (lf 1466531) (lf 8264961085922410414108) (lf 1466531) (lf 1466531)) (node (lf 135804250415315) (lf 118760074706952) (lf 135804250415315) (lf 135804250415315)) (node (lf 14020102025499227619420) (lf 945849385739436044) (lf 14020102025499227619420) (lf 14020102025499227619420)) (node (lf 100066833752118) (lf 1098997069622706246) (lf 100066833752118) (lf 100066833752118)))) (node (node (node (lf 92368641532038) (lf 1134986279256260624) (lf 92368641532038) (lf 92368641532038)) (node (lf 12550856883) (lf 1080983768611553370) (lf 12550856883) (lf 12550856883)) (node (lf 1925283) (lf 127556167467044) (lf 1925283) (lf 1925283)) (node (lf 3375389) (lf 891794097328144404) (lf 3375389) (lf 3375389))) (node (node (lf 46731190509587) (lf 8855401004873196158992) (lf 46731190509587) (lf 46731190509587)) (node (lf 16980123821) (lf 8855256906177794457646) (lf 16980123821) (lf 16980123821)) (node (lf 7584210991) (lf 14496399455) (lf 7584210991) (lf 7584210991)) (node (lf 3342667) (lf 134154915053604) (lf 3342667) (lf 3342667))) (node (node (lf 87971467575444) (lf 1008911876090232856) (lf 87971467575444) (lf 87971467575444)) (node (lf 16175079631) (lf 9298122889031309770816) (lf 16175079631) (lf 16175079631)) (node (lf 8121147507) (lf 891787499184635912) (lf 8121147507) (lf 8121147507)) (node (lf 3187075) (lf 1098993765584617520) (lf 3187075) (lf 3187075))) (node (node (lf 127005875314855) (lf 8265123215508996046876) (lf 127005875314855) (lf 127005875314855)) (node (lf 15034163414) (lf 122608834625548) (lf 15034163414) (lf 15034163414)) (node (lf 2056431) (lf 1098976173398310924) (lf 2056431) (lf 2056431)) (node (lf 100067101294627) (lf 134148204101706) (lf 100067101294627) (lf 100067101294627))))) (node (node (node (node (lf 1204357) (lf 1080959575597105187) (lf 1204357) (lf 1204357)) (node (lf 10994520702000933650442) (lf 11544100984) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 68725718605853) (lf 105013292859412) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657838145) (lf 115454895603724) (lf 8657838145) (lf 8657838145))) (node (node (lf 1140973575) (lf 1080956279210246160) (lf 1140973575) (lf 1140973575)) (node (lf 65424633159703) (lf 927841590339813430) (lf 65424633159703) (lf 65424633159703)) (node (lf 16040927463) (lf 12818546736) (lf 16040927463) (lf 16040927463)) (node (lf 3309863) (lf 93464662720548) (lf 3309863) (lf 3309863))) (node (node (lf 5838659603) (lf 11544100888) (lf 5838659603) (lf 5838659603)) (node (lf 11806492703664705503264) (lf 8855401021365870575662) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 70926084153393) (lf 74771756843016) (lf 70926084153393) (lf 70926084153393)) (node (lf 3178845) (lf 118758396624934) (lf 3178845) (lf 3178845))) (node (node (lf 1564815) (lf 783718704608559132) (lf 1564815) (lf 1564815)) (node (lf 133605361377491) (lf 1008922872817385556) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872496543863466164280) (lf 81367081844748) (lf 13872496543863466164280) (lf 13872496543863466164280)) (node (lf 819744752043212816) (lf 891813887463702584) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 1122437) (lf 105561169879104) (lf 1122437) (lf 1122437)) (node (lf 26941189349391) (lf 100066833399862) (lf 26941189349391) (lf 26941189349391)) (node (lf 1827031) (lf 122605479493652) (lf 1827031) (lf 1827031)) (node (lf 3318163) (lf 891794094777729044) (lf 3318163) (lf 3318163))) (node (node (lf 18143082815497) (lf 6862972500923845558288) (lf 18143082815497) (lf 18143082815497)) (node (lf 12953526455) (lf 981890283426496576) (lf 12953526455) (lf 12953526455)) (node (lf 13282196226605860044900) (lf 1044943978019749958) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326259) (lf 1098976173398310948) (lf 3326259) (lf 3326259))) (node (node (lf 10330428900450345598984) (lf 113261241024536) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 6912860231) (lf 8855392018564662329398) (lf 6912860231) (lf 6912860231)) (node (lf 16846332147) (lf 74771757039624) (lf 16846332147) (lf 16846332147)) (node (lf 3260771) (lf 118758665060394) (lf 3260771) (lf 3260771))) (node (node (lf 15100813469) (lf 981879287236476956) (lf 15100813469) (lf 15100813469)) (node (lf 16443416787) (lf 1135030259722158176) (lf 16443416787) (lf 16443416787)) (node (lf 16846250171) (lf 14495809548) (lf 16846250171) (lf 16846250171)) (node (lf 837759151358033948) (lf 1098979471933538360) (lf 837759151358033948) (lf 837759151358033948)))) (node (node (node (lf 13356032135) (lf 94567663861776) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622097) (lf 1135012670488936512) (lf 35737416622097) (lf 35737416622097)) (node (lf 942183) (lf 6375948324) (lf 942183) (lf 942183)) (node (lf 3490065) (lf 945837291111579668) (lf 3490065) (lf 3490065))) (node (node (lf 10134659219) (lf 7822284257551779889168) (lf 10134659219) (lf 10134659219)) (node (lf 1581243) (lf 1008926174841929818) (lf 1581243) (lf 1581243)) (node (lf 68727060930667) (lf 122610043732050) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522881) (lf 6174621732) (lf 3522881) (lf 3522881))) (node (node (lf 8043618171440365453450) (lf 1135002771930857496) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12175328513094792527882) (lf 981886981401952314) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13724918087124272316500) (lf 1044909887320358920) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3391859) (lf 108856617779248) (lf 3391859) (lf 3391859))) (node (node (lf 1315106069256880132) (lf 8043645193033766928412) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 135804250415255) (lf 1044940126038065160) (lf 135804250415255) (lf 135804250415255)) (node (lf 140754468946164) (lf 97859890708492) (lf 140754468946164) (lf 140754468946164)) (node (lf 113260973285454) (lf 9003056051943247773766) (lf 113260973285454) (lf 113260973285454)))) (node (node (node (lf 1812045835) (lf 7084252365015470014480) (lf 1812045835) (lf 1812045835)) (node (lf 133602945163411) (lf 1135030262674980960) (lf 133602945163411) (lf 133602945163411)) (node (lf 7315726437) (lf 14966161444) (lf 7315726437) (lf 7315726437)) (node (lf 3522845) (lf 1098959680724090900) (lf 3522845) (lf 3522845))) (node (node (lf 10182981046451145187346) (lf 9298140877041540218896) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 16979959965) (lf 8855274920576303972398) (lf 16979959965) (lf 16979959965)) (node (lf 16175194347) (lf 127556167467100) (lf 16175194347) (lf 16175194347)) (node (lf 3490127) (lf 127550597431332) (lf 3490127) (lf 3490127))) (node (node (lf 221207) (lf 113257751363608) (lf 221207) (lf 221207)) (node (lf 1843345) (lf 8855446067257749012544) (lf 1843345) (lf 1843345)) (node (lf 7986798679) (lf 74774039052296) (lf 7986798679) (lf 7986798679)) (node (lf 3416479) (lf 134154915053616) (lf 3416479) (lf 3416479))) (node (node (lf 8486322024707362447522) (lf 8855446047466539712540) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 67626206978123) (lf 115455096930316) (lf 67626206978123) (lf 67626206978123)) (node (lf 2023647) (lf 118759604289548) (lf 2023647) (lf 2023647)) (node (lf 105564660326464) (lf 115455969427538) (lf 105564660326464) (lf 105564660326464))))) (node (node (node (node (lf 1335431) (lf 864793393975787578) (lf 1335431) (lf 1335431)) (node (lf 129204361732267) (lf 864786797241565230) (lf 129204361732267) (lf 129204361732267)) (node (lf 68725718556701) (lf 122605479002132) (lf 68725718556701) (lf 68725718556701)) (node (lf 17248952513) (lf 127557845188620) (lf 17248952513) (lf 17248952513))) (node (node (lf 9731956875) (lf 819749699845537808) (lf 9731956875) (lf 9731956875)) (node (lf 135802102669479) (lf 1080963977670688822) (lf 135802102669479) (lf 135802102669479)) (node (lf 16040911047) (lf 1004418177570586674) (lf 16040911047) (lf 16040911047)) (node (lf 3309867) (lf 108856349163556) (lf 3309867) (lf 3309867))) (node (node (lf 14429642899) (lf 105564391079960) (lf 14429642899) (lf 14429642899)) (node (lf 17248559265) (lf 1080959576134516782) (lf 17248559265) (lf 17248559265)) (node (lf 16175194345) (lf 1044909887320064008) (lf 16175194345) (lf 16175194345)) (node (lf 3342685) (lf 1098969576328888358) (lf 3342685) (lf 3342685))) (node (node (lf 2214830105) (lf 981877088213221404) (lf 2214830105) (lf 2214830105)) (node (lf 1089990970819895442) (lf 1135023662652391508) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 8389615731) (lf 945837291111350284) (lf 8389615731) (lf 8389615731)) (node (lf 1008895936393117712) (lf 1044936275599638584) (lf 1008895936393117712) (lf 1008895936393117712)))) (node (node (node (lf 1543577607) (lf 1080980466318344227) (lf 1543577607) (lf 1543577607)) (node (lf 61026049810447) (lf 963872586113663034) (lf 61026049810447) (lf 61026049810447)) (node (lf 1585320401457348640) (lf 122606686879780) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3211529) (lf 81370034765844) (lf 3211529) (lf 3211529))) (node (node (lf 10035244966473436872712) (lf 8043564121643404345360) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 105565532897448) (lf 1135012670757371968) (lf 105565532897448) (lf 105565532897448)) (node (lf 1080992019110461608) (lf 14496292938) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3522871) (lf 118759604289572) (lf 3522871) (lf 3522871))) (node (node (lf 3959660571) (lf 123156845821976) (lf 3959660571) (lf 3959660571)) (node (lf 126458200178887) (lf 8265123229802647207990) (lf 126458200178887) (lf 126458200178887)) (node (lf 16846315731) (lf 1044909887320260616) (lf 16846315731) (lf 16846315731)) (node (lf 3178861) (lf 9003056036550084984874) (lf 3178861) (lf 3178861))) (node (node (lf 1008911880453062800) (lf 1135001674567352348) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 16443416725) (lf 860268901815189512) (lf 16443416725) (lf 16443416725)) (node (lf 68727732084845) (lf 134148203511820) (lf 68727732084845) (lf 68727732084845)) (node (lf 1080953531236483100) (lf 1044943972181033030) (lf 1080953531236483100) (lf 1080953531236483100)))) (node (node (node (lf 1677795333) (lf 864770297587499024) (lf 1677795333) (lf 1677795333)) (node (lf 1369129474381430800) (lf 1080977171541786702) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1892581) (lf 122609640030244) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 81371108605972) (lf 3277077) (lf 3277077))) (node (node (lf 12013723795) (lf 8855301925681393827856) (lf 12013723795) (lf 12013723795)) (node (lf 1532061) (lf 1080987067414872160) (lf 1532061) (lf 1532061)) (node (lf 1639371844329750628) (lf 122609640243282) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3424585) (lf 118761349333028) (lf 3424585) (lf 3424585))) (node (node (lf 51129237069837) (lf 1080963973643681816) (lf 51129237069837) (lf 51129237069837)) (node (lf 43435743043599) (lf 9298086860234290741312) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980549875) (lf 801715506637062152) (lf 16980549875) (lf 16980549875)) (node (lf 3342709) (lf 14496120880) (lf 3342709) (lf 3342709))) (node (node (lf 56628540137479) (lf 9298023790048298139676) (lf 56628540137479) (lf 56628540137479)) (node (lf 9076798002144061571222) (lf 81370235961356) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974959) (lf 115454224236556) (lf 974959) (lf 974959)) (node (lf 131952670957680) (lf 127557845188682) (lf 131952670957680) (lf 131952670957680)))) (node (node (node (lf 5033385995) (lf 702640714760290320) (lf 5033385995) (lf 5033385995)) (node (lf 1466517) (lf 819750801236213806) (lf 1466517) (lf 1466517)) (node (lf 7315693605) (lf 105014501130278) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 118757188796436) (lf 3490079) (lf 3490079))) (node (node (lf 117108525670547) (lf 9298239956233342550032) (lf 117108525670547) (lf 117108525670547)) (node (lf 516155) (lf 7896071250339426730030) (lf 516155) (lf 516155)) (node (lf 16040943823) (lf 134148203995228) (lf 16040943823) (lf 16040943823)) (node (lf 3277139) (lf 118758396264486) (lf 3277139) (lf 3277139))) (node (node (lf 1319067) (lf 116556286296088) (lf 1319067) (lf 1319067)) (node (lf 1728595) (lf 9298239982621621616704) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 9002956938666584981512) (lf 16577880247) (lf 16577880247)) (node (lf 3408255) (lf 127550597431344) (lf 3408255) (lf 3408255))) (node (node (lf 101716168335497) (lf 9298239962830412316700) (lf 101716168335497) (lf 101716168335497)) (node (lf 104576584825608357357961242) (lf 14967046156) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1827007) (lf 1098979471933243404) (lf 1827007) (lf 1827007)) (node (lf 116559775957059) (lf 134154915053660) (lf 116559775957059) (lf 116559775957059)))))))
set_option maxRecDepth 524288 in
private def p29023 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10c41b14355864a0d521acc32506b10d4e192835287170c9c1c550d38856110221ec42b087910fe215843ea17b06c485e4071886a01c2190c1bd0641426e0e5909aa1a306bc22150678c2e419a83ac54320e9433e23f81d8a19b06dc22546e7809a1b9a832c2ff20c941ae21a906aa06f0c2c81b5023890a408a127c30b049d0956185825486cf10e41b34227839a089a115c1cd045508a60e68228880b10d420242a586120a92154c30905510aae18482aa85ab0c1c16a41fb839607ea0fbc1cb03ed07f60e581fc845b073411650178106405a1f1c43707c50f8621b83e087bf10dc1ef42a386120a8a153c309054d09e60e78278845f073411743db886e0f6a1eec43707b9102621a8408880f10d4203440b886a102a826c43720994166184905889cb072c27250cb8266432639386698ece19a2863cead0b963a9a33dc67b02f91c36396870c8d771d9c35d50c589fa148a861c6610eb90d1e02b84a7068d43060e785af0b5209e285fc0a9014e009285ec42b0c2e110285dc617083603cc85290712173068c85bc13f02c942d6307841b214a42ce0d290b18e5e059433bc6d90ced42be0d8909c888b10ac22250ad806e0cc2855c49d098142a627c84f708e5429e39387658ece1d92852c42b034a106c220491ba14a247c158891aa14b0ad41598a30a14717942f685d6a143150c8504a37946e24aa850c0e70739427e20a841b175542762158617088241a418b46a1899a01e422e82190e761b2c3504a3794aa0abc51b43eb886e10cc1f5509b809607ea1ccc435086e0e62252c4a509421802135c1c904d5426612d8b04a12f03741ce46438e42190a84ac2a9024201b2849c49b068542460e5849d03ed1d2e28e86a38e961a8a847c0990485124e249852d052a11740f286390e75094e1858252842f071c03c8216a11b093c845c5050a0211ca190c6210641422634d8644a10f181c2e75085819e00cc1d4904f2107411c07c46618e421982331c6cb0cc535ee6bd83ab074e35fa6bdcd7b07523632840c46708d216ea80dc4a7203541fe277830304b60264120507d8c160c52221c42b0c26110a83dc02d202941e623f84cd038e01e40ec821920ef1a6c34146af8102086231ec76f0d5d18ee21587050e1218f431d87230de6110c0ba8362a0eb039c1d0429986020a62833c2fd20cd09de012811d04ee0a9a839c77d0d4541c639286718eee19c2837c5ab0b5211ca0fcc1cb03f1406e0e5901aa0db0c14190506b8b620e4c20450698daa1cae396872aa0cf06c418c50658b4e05141635063860e16dc27b8600889710cc225505b81463c160dc80c48e8302142358467045e0534012463f8d0a18be3b8863e83ab07542428fac83ab07546b48ebf20c63e6c23a8faf09964054343862f0e823c1482d84dc9e0b3ebc2438f051f61418e0168ebe9f4b18642eb4f958d1e1a1a7c2c7050efa1992732c5cb09c51b9e22f834283ab07543738f9a8c67117439f876f0e61075e28984de83ab121c7d881d508ca00dc01281d70a5214ac7d280e71f09075e75f8f951cca00cc2438fb1038611d40eb86890c661d6c7d78fab20c3172c1d585589f2b3afc2438fb103aa119401b802501b63e1429584751f5e074c06e8fa51f2a0e947d541d38386074a0ecc1c303b13e5634486330eb61564782c5cb1f55189e26584de83ab075475f80311bed07560258f050c4e0752794c2cf03351a3e3b0874083ab071423a81d48c4f00ec0268f950d06189c347804b1e0a071424781e320c23ca411a8f4ca0c33ebc2308465009a3e54247804b1e0a1a0c313868f007607140f18233045e1cc4191848708ea418422e84cb1f3541867d8852b05963e1282fc73f09bd4176319875b0ab141662c28125054d409e341901483ab075475f41d980620762373cfaf09960c9475f84871f6211d423180730042416473290271f56172c819873f0c4e1b9c1ac83f307ea0e7c7d250279f5e132c19284871f6211d41dc8fab1f4a172c1fa9033204e0d6282cd0591bed416e2898f4ca0b300cc2438fb100e6070c82786870c5e3eac324905782c2024282ac01b002a01a2829c6e70ede1a0a828c3a9019e03ea827c48103b141362c2812507bd412e0d2817d088219e43be8722a09303ec823c6890cbf1d2432f50458dce1dbc322504382c2024a820c1130ae640fe09b903d8b3240ee335872d0ed540e60c1818104a617d4154503789fa094a81ac301022215d414d85990d721df43b140718b5a1022037c071002601ba272c49d04020a7402981fa89c3139422784e0a067132c27140d781b2035c0cd5031890a3bda128c30b04a140be49b892f0d3310e428383668c7318e434c46db8e421b6a3a5c77d0e9540b63b786e68d371dbc34d473d800e000c26682188dff18cc37f462b8c561cf2359c6330d651ac637487610df91a4634887710d6140ae31b869ea053138c813c6e70ede1cfa376c7710d210936185824c8c6f18dc37650258c1a1652811c3bd066140863b7868ea03f1ca432ac7510ca9048e08f812300490476090811d0049407604c8257017d406e02b81fa862f0bf418b501980ca019c01250178396091c113501583860752809c25904ba22da808c04f00a6066a807c25904ba23126cad00f202200a40168d94a023403c69280311a15403e015802f00663432806c1b10629) (ReplayFast.packedGroup 6 0x103c48a51cd835604da8e5c5730b29472608881131535039608891bc81c30394070819aa38f291453d913d1345471601b806ca3870e341ed51c18372028c82d91bb20da0b5c17382b72382094c025909b08ce08b400a806ca383028c1249123237f005400d806ca37b183c893c1ab224d46ee128824d0bce141483682bd056e426a8dcc41706b146de10084c0820701848b040ff820603fc01251938236464a0b6c16d01ad46d616491b1062d46ce16491b18d861b3a879c1b121e5131636082c88987130c22f84c4a24306bc89080bea35f0e341ef51ad8856044c8218444a32f141c8cb51ab849a064415551a980c204da8d3c4d3045946962d185d0a34704dc33586bca30b46140b251a1806a01a28cfc361028f1bd439440ff828e03fc0b7519d883206ac83e519b824a0f8283ed0d320fa173a846c6092119466685f8252a32f02b4129519582f602fa8c9c57b053146460a9840aa25f44bc379518f8cf21be28c6c11b0af640728c5c2bb20da46262f285e722f9461e33b8166a30b19d436351838cd2196a8c0c21d04a145fe17f86c10c6a0b1c0858267054d45ee0f3824f049a17d48bd514f86c60d84247914f06b145f60f3825322f706441545179894e015c1a251778436435e05690d68d3f004434f51758a0e0df28b9c05903b645c6255820ea2df41f4869515f834a03cc8af90a4a2db19c40b3516b877e0cc28b4c7130e49459e18b81670cea1b52318c7050e461112087c14702924062086c10f021a09ac3598630a2cb084c89e5163828e05240125161822204da8afd0c9027145763278746a2b71bc41b051598afa18028abc4f506c114f629e8600a2ab13d412051538d0614ac34051518daa1cac222514f8c6e19f28a6c04d00d1452e269822ea04f18948135149827e059a8a3c60b062d451639391438dbe0d3a8a0c1a109e6399289fc60921a544f609f85a5059144ee2438330a2731d5c3675137888a44d61a891338dc21ca2898c737225f1c241e5512d80c202fa895c09502f243fa894c1af00c2449e22290c9026d040e081816ea10b184c84290d08a37185428d512580b2076c1055123849a094c280822ca243407c222511fa0e6194288ec31521be04da88dc11d0551446604e8362a22f03cc0994783866a15e62bd811b079513ce2d2813f05fe107430481a508561c8c39286c10ce21d5c16482c702ca059c2e885cf0f0601e4266852b019a137c39f869b0c7a1a0410c826b0af213cc39a509d84ba4272876c4ed21d9445604d836306921472889c4ef04b2146a3bcc21b04a1146e87d90e30a3519de33b8778a22305142d382c8a21f08bc118510d842608c2885c113026d44260a5840aa20f050420b84018b461002882c47f219e440e7ca84e2a1df0694877510181e6059287fc2c90426094287ec1a521a543ee0d190f98c2a0c5a87bc6570da943d60518250a1e7185c18b45638ac6175a878c1611cb943be868907102cd43b604d8360a1c3438428e50eb89061302874c74f0a39439e2d6840aa1cb13b419a8362a1c71b5c3aa50e1a1b2111286fc66b0da9437619a834ea1b705042d1838107fd436639587528cb3196405f50d78a0e094286ac4f504854256242849b0981423e2d183fea11b434c842c5d120fb1d5c3925061860a0c82827c7350e45412e04c80bea08718d43915039836a41b281ac0470092066a80ec17d0e71196632c8754a01b026c05f4e658c1228de20e90d2923713f4127478585921b26364872e8f07173c23e85d08d43071c3504277861209da3c0c42b20951dfe184909489270714249477d86164232220c60f08811dee01790428eef11f4830477588fa39923b8c2b320691dbe181908e8ecf246c51b476185fa41f23adc1c321091abe26786ae8ea3061481c472d8066413a390c47b202907460e181d086330bf418c42418606090210cc1c704311c560d6901c85370c0414d41e5838a07920f0c1c503c1078e0e281e284870c0c1214357864a0d5a122c303048909b60e4826c8db30bf4806431585fa0c52189c2fd06250e261938388867b0c8c19e4385864e0e121c3c327070d1006216840086c310c41b046798db219e236bc6d90dad1b2636c86c88d7f1b6435f466d8db219b232cc6d90cb105f6396817c8ceb1cb433a46f78e5a1bda371c72d0e29195e39686568d971cb4371466b8e5a19aa346c6cb0d19193e365864e8d6f1b2c35b40118e42004238ec7210e391936390864c8e9f1d443a746f58ea21bd2370c7510dc11c263b387088dbf1d9c36f45338eee14ca06ac77701a91d5e3bb87748e271ddc38947038eee1c0a361c7770d851cd63be87348c6b1df431a47118efa1c42382c77d0e091bc63be86f08d831df436046b98efa1ae23a4c7490eb51c6e3a4871a8e331d8438c46e98ec21ba2356c7610d5919263b086488d571dc435546818ede1a02312c76f0c491bee3b786fa8bc31e0c2f0473b8efe178239cc7850bc11cde3c085e08e6b1dec2f045338eae14ca22ec73708b91cce39a845c8e631ccc22e46818e62117233fc73b08b919f639c845c82fb19fc0be46798d0205f232dc67d02f918d633c817c81ab196c06a40118c6a0042318c631002118b631680108c5318a400846258c4a0042162c2ff05890b1e17f82c685930bfc16443ff885a0ffa1e4c42f07910f2e21783ca86c7)) (q (ReplayFast.packedGroup 6 0x1a2c3268ccd19f201ec0468091016202e40b08bd9187230ca320c009000e00c423d81d317d6001c01880090d0e1a3c62d8c0a80132f5c5f4830906162f2402581fd0912001c3208d0108fe070c0048c87196e0c8c0e986830d0232949198cdb0a520a046824bd78c82339c3208be906120c2c5e4804b03fa12240038d0108fe070c0048c87196e0c8c0e986830d0214c466d852b1a0a117c1d990ac979319046808641180e001c5eb802d08fe0024664807b17921a0c3458687205a193434783590122138c20b8cf69793433c003474b80f21a0c34586870d3619343478219011a137c27184ef0172181c3a5876e8013132c66440078c8231bc639800709963152003cbe9195e0c24185804b03fa11a46248be3005e305c92e8c4508be31cc6208059179211dc004800724361cfc340852b215a0efc63c4caf98922f040148be298b7486c2658bf098932f8c639864118de49546244c4fa2ba40ca624c64118de2fa46438c4f18aa132c633807b08ee137c3a2864d011a024405881610692305c5e08c39809646825e7c25b09bd2efe12d825d129519065f483090616424424e8203040207f4009803b20462efc5e08c49182e49240978c5b179e190432f80f90746483a5e7d26700c52efe8118be906120c2c8488203177e07445f4902306120c2c8488bcf090232bc23f8203177e12740fe80130d1630e45ec4bcf86122fa418590910406408c5df8bcf20292efe0199249177d2f3e9358be906120c2c24e81fd002642441018ce1179d49c629c839ca4df120c1dd8330979f2f74241833107762f3a670cbe9204649ac3458caf06120c2c924849d03fa004c61cc661090a0cc461c83a319e630ac1db812f24de335261cc3a307760ec461c8ce1025e49be06780f8995f0c241859091093a07f40098201195e120c19883bb195549ae242854706122fa418590910402408c24e81fd002649ac144923307820cc2935c48506122fa41858193093a07f40098c870bf20cc41d883e307de0dd425e52638996498a934c5cb2065408e5f48309061612740fe8013204649a41848be9061642441018bcea4d349ac016830917d20c2c934849d03fa004c8118ce319da32f4936c5cb18fd49ae5f48309061612740fe801320463182934c30917d20c2c24e81fd0026408c1438cf298b703340678c452466316a933cc4101722f8a932c2b3056a2a52931c50b09bd4986501825714111c2e37a870aa4bf18ac25b525d860e0c2406d8278a4b7044c8e59259a07604ca92bc25d04b62bf292ac5131881494e03c808c9793321c184830b0912123c0fe804b179149463468720a49f00b4390524da3fe1dda925c7590eed4926016802b182d491e218809d02f9490e42d82b110bd484e2f9818d07621022643c30906163216253805703f931fe23f9015187b3e548194be9990a30f45f4803124861a0c3458687205a19343478c8718fe11fc9099033248b01ec8dc8090a48730f45f490cf190d490603d923a899f02042678358a47f01ec048523d8d7a19ac099523b8d16193404852398d12154e3a48552a46f0bcc17a89aea46b14e42b55233860e0c24918c0e70a8609e2917c039204548b634784dca4570744914d2110119489e86786870d1e11fc26f522596fa0acc5975223957a2a541598934a4432af490fc2af15411ad629580cd243e09ac35a863d0cc21d6407c82b50aad487e15882af243b03e48618556a43711dc0eb52198eea485e8ae8090a42b01e40485213899631fa908c6490d0d45ae01c916aa41f1214198520d82c203ea904c6850c561a1c347847b0a264822905c51303a61a1c342868f0c56482626f8455096d481e01980f9208e4052902c3cd212d480e24383bb215945ae243916aa40340542ab91ff8e921a228fec039066147ee24390aca3f3121485651f785fe169439a51f58d721b322a0c1cd0396093a29ec5410a7947ce2d285d084eb09d407485390511460601290bf230147c601981d0a3df0944129821f03d611ca8f6c5730b21455e04e9156a3d717942fa8522a33f06bc04d919f088918fe31f9014a3d305542dc8408a0fb182483e51e7813e028401250f7a1ee0c628f2c13f0b4a0b1a8f1c5830555476630b91c1835e11128ddc57b02360a6a817c1130ae60f2254bc68d0cfd29a620e8a688f0b06ac3c1c44523be1afe35f872e8b2704740128271054d0d162ba82b30b250c8620b84151731089617580a303720c1482d91bb23820af48c5906d0642180c2f285e70bd2187c17482d705ce0892072c2b301c90896109822515c2250c5748aad137a06ac73285a5027e1e12112c0a304a6076c1098059044a08b4042819b021647641a28933120a251431dc13f034a3994262c5a50f090d160d59127088a0acc3918a931356131455142258146094c10181eb03b6019c03281cd0466089480c80e1068a0fbc09183e307b70db41a1434587b60d9c1a2812307bd0f6e1a183db23b22a5c817893b120a24c44a0894509da0cd43c1841d0c752a5e0d584450e4e1aec54b84b523c32a7c8efc2b3022215d414d4a978ee23f2c54b83351535477625a8a72a3b71d8c262c13f0b4a13128eccae123a724fc56f8a9d096a1dc28e0d05b2382028c8e951d7a3ae2b7420889bea3af103c20e89b6a3ab12d453e51d38bce094c8e8c04b2389473e09283e2922b) (ReplayFast.packedGroup 6 0x5fc0c580c4a5c7044c89352e1809a0d0a96fcacb15ce4b762a78ae4a5b714ac066826ca5b3408467052d78a0e4a9a96ac36d0a114b4e1a48ed08dcf0d9437352c588c2117c96252d1942a4b3e25a8a16a59b03ec965c00d01214b260d980c4a58f1d8c2ca52c5849207e400d822a8c8311fc3205029806240a2668c03119a146062a09180a3df422c8f751ad835646b25f1c47917c524563028914a33b18248ce4103834e040a889c61522254b0e0199014a46f0bac91b52478606491a190c411064142760d7909ca1b7105486d444188561102960c61f20d94a8e09092a2a39f121c8e75205876a48128a3c1a3228d39960d28e648d5f071c357472d83861cb236cc6170db127b61d489eca57f01e42668218a57b448c113519b8b0a466a95dc4970932180295cc1c3256f189434181d0a56b107484242998aea0a62959c38d2563052c2044fc39f923f0c1fa8fbca55f00dc03452ad8bea17bc2a290a8a55701541a052a9831206040b752a7893e0d0a952c05103354a8e0f682a8a54306cc050819a8e9713343a5529f819a4122790cf21201612440f1463f8c7e018a052c439014a066a94ec1a902654a6e0d181ad0352214a94cc7190df94456276809b0daa1b4c32b86f70e9e445405f529789fe11ca94ac09b09da0d8a949c1bd0c42112a0ebc35709960d6c0eb84dea523179c2f785d6a1ff04ec0c590fea51f2b242a78ae099cb183c8e549ed806627b24f0c52b04d518c630781ab0c6240ba1a3c347030e063c2558c8324fe2ffc66b811701d605bc255811719ca058421b8435087227846604c9f819e033464f528d886e10d429c83a0a507012c03450498066412480a5249a4922792881c3f522062f2a83bc1c30e5a41dc35746db8db61a2a8c7c3a719ad426e1d4855699070eec1f54c2f819a09aa1a3d285068d306e8ff901497c300cc07c4bbb83fe426a5d7c11717c1211e4ff8baf08222ed233ec58f15790e662948680870718941c1868083af142c1be411783ae045c6178c27187633a46168479073230a429483a5108e308c247867c908f10dc21c833f091219f600784cb186d0e6621b843507620e62214c0170661045e0eb8c1b1906463c33e8b9919d210a421a8bbb19ea335c1fa88472506045a8c7cc1b03ae320c5cc8ce90cfa463c67a847919ae14a41d18ce9095e003c941c4cb19e1463e67a85f10bd210d466b83a507ea175c9418cf0a26333d42c78cac9907330433ec3bd07d518de33281368aa3463c1b0448ba30604c21fcc09b2241003e1fa832517961bac31b86ff0cfa003c1c54117874a0fd42948479064a2f2c37586370e921bfc33e8551070a0e2c245848d091e17042e3811722610fde1fc83f720390d1e21b843919060d1c65a4c21806a07fc93a4c1b98420ef467241d799d2306c14381d698430fac6724c1f890e47f20ebd273185e309c6148c3708ee132c5e5902d0e7e075a60dcce9077e30bc61383a318361bec1db82811852307c6104c1b8d06306c643c47b03b1307e1fa8c8683af075c60f4ce9a50a33a239bc7650e6d27b6294898320a127861fa89e1066a27b2945c5cb11d94a268538598a50f14ac2ac5285886610dc1f752838b962e4a940c4cb07ea0d4a1ccc39b0732005c2318330a4ff0edc939527d890e0eec8fe526b886e10e49334b99877249aa1e3c3b121590f16219843513d62e4c2088b9886bf0f1c1e2835f06ba407293dc7650b31242e21984351215261e21b843520e9260e861855892f70a142eb4979854e0aa413981ef83de11ca486c90d12f2260c20e898692f3104420b898c921725e44bd84111215455604e9154a1d3192486950d9a1d20c62324d0d90a3918b6324862ca4f305cc22250e9a1d21b4a93bc0b106f949d6025806ca4d710dc21a926aa4e714e41cc526b81ba0e6a933c04d068149762b981130c220ad418c86d10cd21c243b2813724ab0f2c1a48598a49327ac922c40f13c514be29785a504d9483e0e58208922b10ac20c854f0882429c2ca490d921a245448751cf876e42b28b3c04503c5440e22c838aa12303ec841c65f0c9540a682490cea0471a348674d058b5a101267cc2e104591136226826c99ef08c416e822e99cf01ec0464ce1892201040f1435780f6132c1ab4cdb86923f3231cc6390cfd18a6376862899a3420c8674cc98b0a473a65bc07b099640a41ab4c178c220c5463785948d231204295901504d6113631e868283c3305c341901508a21134135869103c1305e810863d182d32c631a86cc995f440c80a4ca58346459a645c7650d89321e0698531071531e6923873898df1b5c3b64c5b8e921d0a35bc26d0d6e19fa62ac6110631312606e8108988b1184236856a986713342714c1783c2115c1354c07a042078a5f8c069040d2fa6103876697c7163c2ab4bd7899a1dd25e5c07b07ea0d625e4c68d03a519060e980099f2a137a003c641000e002423d8be9190e2f2480a8bcb0d0e322c347921b099632c25e5c00917921904003847b202a1a0c3458687205a19343478bd72436144c26584e117e20d242de8be906120c2c5e58cbd1986012c2e581fd19a2117c23483bb0ad52f5e5e48641000e002423d8beb191a2f5c64b4bcb8d0e1a3c345864d0d0640b43208007001211ec5e98bcb17af40cc26592449793302c5f48641000e002423d8c99202a))) (q (q (ReplayFast.packedGroup 6 0xc9b8d21120294b3e504861509ce03140ce81bb14261114394874f259e14629b7c46108be089496a536d8282461c8d2536988be076c962836526d212149b5cf2d06923cf29b4cd4d258a3512226c52b089905ae829835882d305a40b8816aa6cf0dc45095079a0f200429b0c2d705d62aac57390ef89e63992866c33307c105ce1f290cc8273166c3b5866b026b04e40b98134a10b05dc0b25079a5f2179c9b0906120da06d4891823325f20b5c1758a15132a220c5098a0714321074732813f0b4a1c8c87790850d8241e489e5361a6c24be415b82d705d62854891850709ce4d964ca8883141628645038917142e28140d084310136181c17f9363827e16949a7536185d24be29afc3e525254d7635d8298a6b741841be5123a246285297cd2f914294d661a180a904994b5e98e805725ad4d5e0a69018a6ab0b2c14453538c2244720fdc05303f544760d4911ca68701241f153338c1e4a2298fc15505a94c7602b81f8a3c30ddc539503d8aea40f408147318c2206a43984c4b835216fe18a8c6f0b3109160c593330499004600893430489162616b82eb15562b9c293c41d09e6434a122ca1526a601642f385f5048a2aec830931515be250457280e5153e4a8c9574245942a4d4c02c85f515ca091410189410c2206a415a83150da219a498f4245a6a6285457280590412012c4a081db0c220bf4403880b08ea117c27385f503520ad418a8ec518963b0c36886cd095e19a435d9073026e47840bd8a8d03fa091498e84cd05023b1c2c487350b7e149c31984dca6a728549a2c48504214d0e008934526860af455d8ae500b2250430882ad03520c543688669026e04449a8c2b9153d4d3e2ba811120394d369978940a68b00449a2934b857a28529a4c60f268f06ac222534580222aec9a182ad05722b9454f89410c2215d40d483150da21aec3b291df03b6082c2558598a687004450a52b58222449a33ec5fd0bf6006c81a867d25e9448e441825b14050d961b28057068519f616791228023179c008867d05ae0bac1749061262a4ad4242933ca683215c12d892ea67f29fc12d889ea67b084499dc2092673012c95752b5943201bc24292b50a2634fc50389951426220c09f841d017243ba95aca07132a284c44185a52569450e02c82b1126e24c4154810b024a24ec2b9930498db450c379467d802219f46365337926a0964497467d890a19f2982c33521ba0f2c38286dca267139c2fa9311157a40c489982af0a0e4bd41a78aa1158a084c36e82a50d821bc4133826f06c62ab40bc82c4a3eb09fc82c51338bea2af481882af0a0e2a8456282a9066a049456a50319d322af2748c5cb26091cc68ef91f5062919f62438e910e6219f44a19133206119f633e91338a263baa767cabd04b20abc54781e7154119f674882091d9e079c33e47319d2208241088731128644cc0f3893526630ac44985031a062163c77d4731842200dc104804b00d244cc398932b877a487e1bb83f0a26700dc025806908c2117c28481fd0dce0dc41f7908987e20ec4664467da0623bec33e858f1d330964547473181623a44104823303ce092476785131c823a646dd802f0e613b3e8188efb0cfa163c90f4e919d8a144c7614c6d8022245c50b932b1d8a144c2618ec28e634afc84492528d2f44cc222426b855e2822008c28500220af417584c304d6144c77c8a190a2f172c778426ba59e40c2008c485002101de1bb8a9c80230a14141851704f60ab42738c6d1dee31c47208eb30a2a07240669331057209ac4a19323126a1ea449880b104b224bc28389370e6207fc3738e911d9e36ec0228293092a00bc0f186970cc2193400880f519ce01dc03a81a30aa11cc62ba820b03b61664376c7630eda1ae436b829b02e60c52135cef71df214ac28a8c7118da0ab423a84e704d601640ff86e71d223b3c0228323092a1bb439881a9062a1b4498bc6df06a11cc654a857506a2166437087688ddb072428a8abd154209640d48315052a078c36687350dda1324398426b9dee033477c852b0a2a34fc105812b03b64c5c3b8826aa62f4c4455e9317266b0ddc570533184f63acc1418e41050a4cc477c5333859e02148915331819a14ac15f828b04d709ac31e87590eee3bc2969c2cf0459145e25a85130a2e0ab450b8abd057209645508943151e04440d483150da219a49698059026d4b4e28384ab041635040f492a725a54cbe0d49316a65b0acc502532b856a2822994c1b125114c9e8658444a64b0cd41e55323926a097442b532194120964501531f826e042c08882a9153d47860ed81e723c14c76153810b026d4c6e0d89316a633281450b82b3122d49ee93d90bd8322031236cd0bd20d21b6298bc61722a21b6298ac1b920d94c4e2c79004a6232af4987c25d11614c36458930b84b62a3a984ca9104b622ca983d30704b6096445153079506097444e5305957e0974459530381c20e82944d28908894c060f382a8a5ff1934673527b88c2117c2fe92e5018a02940518508811f023c22240938aea1662047c7270aea49ea001c0930006023a97ec0cf0c494bee0269092a5f3220c12e8a08a5ef429c22247378e6e166297ac0a304994bce39492f18e9e1462977ca5314f20ad449452ed856a2502975c257151919f6762867d1df54ba61248508a5cf26a412c89aea5cb) (ReplayFast.packedGroup 6 0x4c52122c24503350d962ba82b30b310cee30992f3088909ae8c18132822b185c8934011867609ac1b280591282004415e8abb15ca18441568115153e3516088911c822b09ac15c801186762b9419d81150162004423a8d4b022a0cec4a085e7262a2aec22d8d4515bd116e15a932e86770d94135833b022a116c1bb8615055a372c4a1893f096a06c49448575057224c26e5c615055a01640d48dcb15c212d415c8a9d1b9b15d4088903e9b9706a430a82ad0dce111408887270dbe0d4425a82b915411b9e309912688b70d9419d845b057a09aa22dc26b055a045402c80b1002211d449a8abd096a116c55c8f2d0466097c3558685202a00cc1a88dcd0269116e0728dca867709ac008833b0bce045498a83650162116c1bb86e7041201642fa8f3d04b218547cf84b5151e250c57081e7224e04445504f9f88ea37ec0ec80310d1619346738f9e9e7b24d455e8ab9237a07540858f3187e20fbc1d883e288b709ac19d82090bce045498a836500b2118422f8e91126a2af479882b3152a079c22d4e919d224cdc4a181e726613cc649a8ab9157a06ac30984b5226d0cee1358365022a179c98a801100ce0cec1bb81149e5b04546a2c46108be116e1b885088677080c25580590bea0cec22d8ae1127e0ad49a9810b02220aa454e445ba636080c255805908b644cc4a1445b840612ac2fa82b5266e141c8a1433b8386119423a87f9126a2ae455e81ab0c2603942228a950e4e0aa433486df0216049408e8131069e2ad4039803325860cec31892fd0d050d9679e836504d62b947968adf08b6082c0ed860f057a2aec0d884450e4e0ae435d8d4488b712ac15e8abb0362116a796c365022a02c4008846108ea117c1b885091a9708cc13186ab0d0a074a6a2ca9f23be250222dc60f055a4a242ba935086cb0454058826b002211d41b28f2d090a082c6a282490a26352c9298d1e86cb3cf41358011022a3cb493d819d08ea00b480a86870d5a02c4119825f0c2a0ab422f845b06660d9410584ab06961b9436b831488b7116c242820a8e970fc41c683ee88b708cc23a802d202a1a2c32686830d36076c10082491a8a144c22d874b19ce3cc222dce110d5e116a79ed34504d53cb6230845f25aa0452795cab91e4309645454ecf95060ad44974e91856a3b3a6e8c3c307dd373633686e49b970ae454a4c079b2641dc69844c986923f0208cc1372076165208ac01104d6045428381190bce17d44578a8d04ae2aec4a0806109920af4830906d15be0604603820315ca0aa40728a9e980f04642648507115e2a3499d82570d970af455d44c9823222bc2838a8d04ae2aec4a081a700c21214105821103b60ab415d8a9f15ca477c08891a2822b121408a4361824a0aa208ac01104d604644578ac30136118422f8509046611d4273811506fa4da43658059099208241568941034e301c0ec86870d5a1a3c13084e109be132c1b086f91a8f1b5c3b04c07834e026c27380bd0ca21bc41b084cb0c81132611993690862139c12481e703fe2a7c83083011576301c0ec86870d1e138426f860b099613241b086f50bc215d45724c0783fe372c6e882b124151b2e23a845f041609241b2845b03b202e43438d4b0d1e486c2658d4688b734446e683491ba1045608c88af1586118422f8509046611d41be845b25c204543658031202a1a0c8108487006e0ca4948806915962b9c01d92dd1e411b2e24383291c5e4a4496f4115846611d4273824903ce07fc54f906115761b2c01890150d061a1408a862b1e563cf479682b1091e12da365cdfd05622b9222dc23308ea117c105824906ca4ddc05c93791a990466242845b023200dc034804b057a082222dc119057a084210bc60d0ee10466242821708be4b3c983850725c211d424393390412116c0ec86830d0e408434784870a264c1c283936b046604647eb8fbf1fa2132c3ba445b8a2638b49488e911c49046608c9320842f4b3c02c82168673301c3414219803a01a210bc4e72622183425a851906a21b2c3a9411986720cdc0f141158d3600c480a868b0c9a0c0421881c30d5e01e410b921524a6086409f81a10136116c2a88115023218929bdc54f0b354b3e24292cf04214dae558825d1149351628382330416076c12481e9254e4ddc9bc936b1a894de601890150d061a6c92980b90d5e35da9bbce2b1a424dd61a48e069a8b35341248d44a6df0af4830522da45a1a1a9b4c4cd09be1cf639f87470d361a3439e9014a2cf12548b352cfa59e082a83cd0790aea16643b5876d0cd61b5c08188a303520c52967d31103b64b3a990d311259f12d430682b926461dc483cca9504ba227a135d07926de09aa962c2d70451456e0d187608cfb1c4c367426ba0f2374c051867d142a144c13583771426016450481b10c2644da2b1ca09265e245a135c377142628242f785e70bea03140c081b3122e265499782ad04d62814153826f05f2281c2b190bb1419374e9908a148cfb4b3c83c8011142a2824962899503464da4051847501860ddc509867d0a0e282c50486150162139c6e98031202a1a2c3268445011a1c8c03a807b22b54b169b480a3016211d40ac81b326e6374c33ed2c50cfa47129b4ca09014603140dd891714264cbc9b482ad04d61d4450252cfa0f2028c10992f5142a4744967525380624dc492953738062)) (q (ReplayFast.packedGroup 6 0x2ac488c8333199244241cf5309a6364e8491b8abea5bf09644d45297896a165a8c5c25f0bce1404349878519c206ac309841b01e64294392867122e24164137918b04b242dc552518b950242ec541517184be179c28082b90d253386543825915651e1615d93148d27142c6e9857b856e4c52280c50104be142c891936f260d140612f930d0c1a179c2859123260e4d042fa93210356111439186c10d264cfc15d906d030206d4153857b04ce4c1c17582d72612479428046938356183422287270eca142c8919307056615d407280590f06076c15e91710b31140e28192968af726a412d88728a0b04fc33c45019502096c450425f802208cc9b2825f0d2602c413186a9204213f496e84fd128213f4572860f1012422c0d5850115a615ec54f82b325bd14060d584fd15ca183c28385010a0a08cc2fa918b153e04441598575224e33843c2518b897a462a988c1b1262133866709288a623185c15892df888a0ff43935221834e4b7a349c4fd04be1a4c45751d38c0a153c2ca469389fa097c4a084fd04be1a4c57251cb855a0ad48308aba8d27141c27e825f1586026c00893650466139c030857b153e0acc2ba81110206199435c86f105360d8c8b386930d5a4d4c130457b89fa202484585f50af541e68648130a0772ac43b18ab49d2340ec94e425f84be0ddc74893231d224c4430684b500221414280922126ca17d42bd8f9f20f11d8e3b190769d23097c9b793648af70ae474843fd8eca15ec2a391ca84bf4d9400883fd04be2ae449f8ae1096a13f428284bd0c2a141c28085f503520ad48e9918b27a62b44820c0592081474e15a81a90c2a2a748e9811122ea43760ed876b0cd64d4409b43978bde04ec0a0893d072e1022748c1e7279d097e309936509fa14042828507002217d412f81b11fae1c9c36f87651d2243748ba8942a1bb12f449893d3231624dc4a18059127612d486e4e9187fa097c7488f9f26354b8e2f785f5071e15842a25175896a49ea748c0110a0e1414280825f07fa13f425e93650bea4f4c8c5805908b63a44971425f87fa24d4008917507fa2af42838ab109fa141425e80b104664d9428085f503564e2439387090eca41dc55a918b1f3e097a8c5c1e727a6049497082ab231633229eac64501214f4e0f382b9041d4f462a38544a79f09cc15253cd88122ada910d3bf04ba1fdc239452f8a5e15627cfd2652441097e309825f152a3e7c35480e525b2024a8c5c1cf0a8611ca1fec5e726ca13f428382bd07934c541be411b885617bc27389371262215c49d8301023615d40d7809b088a467c39387230e121cd431a83c907fa04ec1bf840912791d4615d918b03ce1d428b9c78501ca45cc04953cb901e11ca9e4c80508e54f1e13982a6a6cb13f49b292f906ee4d942cdc9171426285c22d8a088af715ec08d85ef0bea1c2435d859aa19706ac07990cb21494f16089863123960ea49935365844a4d923b1c5730e0a1d8c2cc53c388fe40529b2c4fd0a0e139c8ba9061142a0bac16b82e9056e4d928bac4fd22e94f0625a8a14a32707340e592f48bb3048c1f0459b8792464c1bf82670a89165e2cd85d90b2d4efe3c98472a7674ecc58353bd9162095c5475391a72222b29ddc08304554ee60c483e2a76f0274897c11b225d4ed62e786778cee05929d9cb050a9e2bf29d8c11322394ebe361867aa75b076c10453638606297453a84310c0a0ba415b82d7134228cc9b18a42a2df45bc8f9512f866a15ec89753a587de4e941f853ab82224d4a9d4c5a103ba1ada9d3c0cf20914cf615b8a0480234cf41bc8010a74b0e3466453a38d561a129b1c09d033e4d8a99ec01106ea4cf29cec6690da20c529bcc11302614cf69ce88ad273a215c00884fd09f64de499e939d1146185c0d884e7114a227404e8329116211141f882b50e4e1c8c0ea87650de20ae41b1938d113d4e860d589150a9e176c8ce539f88b62a0a9ced33d273e004427e85ef0bce4e749ca85650bad4e7e00884fd151e095c55e539d80224de425d84fd267a4e440d793930bea4e2439786d7273a095c03080e5152a0ae495192af04214e7654182b50ec14e6e15c9380a7332ac412b8a84a72f2ad496fc06125bd4e565488257157d4e4e497825712694e4655c825715154e3e3168090a4b349642ca42cb859608a29c6c0e50692024a99ec01126f212ec15e933ca7174e245748e6513794e263078444a70f2b34556841b027e42c421f5385a19610fa9bcc01109fa4de4930d26111054e0e1378888a70309bc82c537f86ea289a9bec12505554de600882eb14320dd417489950f8e1f0c2858a131cca0b5c9b5c4f3140d4da698a82bd122d4d4602c820aa16742cc86953458356069c44a533b8c1e29e2971cae115aa184c971533984f20a22990c8ad04b62a2a97ec6090832434a979c17f081144be8978362a5d70ad41578b46822b044c08a52df822641dc7c28136a5bb0ddc56f52cf883a1b6219dc1ab067549ee1588092a417079c15c82089d230ab47488208a0ef044c83b51a382220a628c1c2670531450e25a81a5067544ce3078784a0ef0cd481fc57307953f5e30984449fa304440994fc1896a0cea7cfcab9126a06ac7cf4fbf82f60d8a7cfc93515722a5455e86130f05085e25a82169e7b4c1c4578f2da5d62aea6e5c935125e09644a04d4b857a) (ReplayFast.packedGroup 6 0x4d7432d450189f62a2c2f3931509ce2b8c15e936289ff046c2f393150a02139c17582bd05ae281450c81ab27121c8c307842b09fd14062f3857b0235058e1c684048237097c08d93910a4e15740b184bf88b6228a1fdc1ab2712429c280416384be046c293855d02c64e440d5926127121c9c3b283fb1f3e12fc280825715290fee12f855d272206ac0ee8f2d09f64e649c487230c1e139c8cf809b085600442f785f5267e162415a8a83060642a49e3810b0312049431a8ab50c620dfc1fd93cc8b13097c2ae939103ba3cb4008931b0bea4cfc0d593890e4e1d942f790a9278e09cc0928ab50c6233941bf93d08abb4e4c42b4527a77a2af20b1c2ad04be046c9c8926103ba00440b188af0f26228c85482b9113e04442ba8527114e04440d5938926221c9c45486bb23064b8a293c60f0356432c48a887305ea22ca0b1c25f02364e4430781ab055a07742738f2d09f64e6404d93890e4e1c8c3b286f106c6058c25f8257271a2a5225fc1ab27121c9c334810314fd0e5e35d87f7152a42a408883fd05322ad40dac26725c5058e12f82b924c104c64d782571351046e0ee85e70236285c408880d11622b840d782bd20da06d44de82d705d62ab457484f32715046e0ee825f0022179c27385f502362b7c4568a8b100a24fc50984fb034e0c0c8548ac108620af48368181036a26e416b82eb15522b8c09f86050b4a4f1c54e81110aea31e208dc1dd0bce183c08d906d033a06d409887a50f52241416b82eb1266149c4a241318236179c83681b5033a183c21581dd04be17d409888af113a21cc27d830305ae0bac45288a11166027409f85a5083a434c3c08723022245fc44f41318236179c83681b5030206740ee801102c60acc09889ab0fde1fcc16b82eb152612fc55141318c1e0e5c09844bf89e64e220b1c1dd0c1e179c836819d036a04c40c080110bea058c25f87b321524e2439387650a024f1c4d544bf83ba183c2f3906d033a06d409881810856097c00884bf072e0b5c1758aaf15222a8c17f813f013204448219388897f077430785e720da06740da81310302004420e90d30e4e1d941cb82d70a021fcc25f45018c1e45ca25fca930fde13ca1cbc5f5267e0a9c13990a882c7179c83681b502c504c6403880b0b1226ea08dc2e90262046c15e8163932a0b5c0ee8163071f0bac50c41638c1e06ac20e90d30f86281c3e384f28237183c21581dd04be00442f785e71282215c49787a7120a245c27d81af013242a415d893702360e3c1cb87231cca058c4a243978606139c2fa86f122320e5c199863502160f8a0b1c55d0bad04c617485e702c641b40ce813112862b3457089bd01e60b5c9c341318bce058c836819d026224fc56489b901e60b5c1758aa915c604fc2d28605251e05a620f93b48263058c0ee860f02621e943d48939120a429416b82eb126613cc4a24131861a04c44d9923705ae26fc4d6854f097d04c630785e720da06040ce81dd0bea140420d80f3214a42d438387270e4a05dc09f82b30cd219c409881690172227c450826f054d14063fe87ff05ae0bac55390ef159d058e15e82ad142e2654509860f034a245c506841b214a03cc8af90cb0e4a05dc088867102c602e415b889e83bb097c0ee8501266d1c2e2b991f68a0314040ee85e726d10776280825f03ba11a4285846d25a909c612c8ab683bb097c385903104e23e7c542930d04be0774990878305ea4b9a3c1c25f0c1a04448658ce1278a07760d5842b0aea0444180860d04be139c9c493270f061c9c39181c50d761d948fb873505324e7c2ca859f0b42033412c81dd0a9a1fe435b4a8594fe096454a470ba2e20ba42f38501262a1c2c3b1c2bd142d1c2e2f38501262a09c4273860d05d60af416b8a13132a286421581ab083a434c3918a0509ff15d48fb8a06897f16948ce42718a02097c2f3827109fe40c49588f2b02e612fc1b88763056a2a0c558809d20ee1c2c8724763896a12fc3068763207609645424f2ba562097c27f903104e23cac17a93209e57097c16f93091e5606ac30684450e4610ac273939f23ee4acc2b984bea567096412f850b1ba60ae479581ab0c1a111439186c10bde4acc82c8ab704ce09bc8329308a56314041bb825f09fe4b9c0cf903104e23cac9e285f504be142c6e982b9267e10ac30680110bfa17bc2fd85e709ce107486987230d824ac482c82a5054e12fc25281890ae611cc8fb84d105aa4c229e2d32126cb159c948533f8396073c15252b184ce09bc8f29308a10b429c2cb4707833e434c39387250cd219c41c0d085026509c613884ff267e097c280936504be12fc67090310c1a17bc0d584450c621c9c1bf83810eca4f1415a92b1156d0eb681783ad0e061c1a99fc25f09fe140499f936586ee3caa3b9c7730b9d1c4e21790db0b461c4c39d5341896a166299fc25f09fe338497380f3206209c425f81130c1a432c85282b50e4e1c24817837f07022adc2f790b50276102225fca8904b22ad224bc497097d4c8655f8259152109c612f84ff04e24c368b88f2aa317107c8c55309954a0964540518ba3ca04fc8c2517186ee1402349c497097913fe28085e70af509c6280825f002217f42f785fb0bce139c2fa861303561a4c3c2903119c2462c97384450e461bc48b8836120b2072c252827126120ad4541847309fe)))) (q (q (q (ReplayFast.packedGroup 6 0x23725abd00f11c12abe70183491c3d2aa616e8aaf0462006c78449479c7a00c46d0480d8c0a2dea047c379011d1ea620e916e811f179c6a5801105e2023a110c221010d14260a89356898b08c42688508811f0ddc04743ad8c2a0c52187c0851e11023e00883ad04620bcc16e8f09013e0214262808f0f523e142fe85fb09ce030c0cd8125061e3efc5bb8b0316ae2d3c5bf8b6b0856111418185a50ae6413a3d4c08f098a004411882dd1e12021404f83ad0f522a943ffd31b12e11ea67df80590bfa17ec061819b0216449c9a98b76811f004411884d10f521314008823105ba3c24042809f05e613441d6860d00b217f42fd84e701860db40cd850902160ae404791bd26a627645808b7b169a2cb45ac819f060604fc2d28575086231e2047caa5128e0c4425a808e898b0eb4008823109a2016410982f305ba13143d4c2ad0d2f0db4284c7ff0a121284104434f8d2e0d3a262c7a9062220345548f390c263cdc3738b8116a205dc2628444a05f184418a4fc984b22c7279ccf3916f93efe307861116ed16fe30885be9f0b3e14554895f056225c27c2d2eb2449312e3088c4a9e731ea440692cf17713cde12c92cf16450c460d8831092c72ddc3988b40862306940d58908861f0c3c18848a1a546164a1d6c01106f22282188c311056a2a944c0899112c610ac222857307593cb678d82351e713cae24a800e9e5305849b94f179e6e08d478b4f0989a208ba3fec7fd13b13396241869298df12143494b5796ee06ac4b8449f893e0cfa59ec18121792aa6554898e955f082c10882b90ec5251e4ac8259128d203640689dc955325cc12c8954914308c4268836d11412a964c48aa512dd2a9e4ef841116e92a9612c895095273f247fd83491b0109de9518276951312447844a8592de067c4ec49c5803608ba48ac1cd0461228628487ff0942082a416c573167920364e4825913f91ff63fe89f68fff17f42f785fb0bce4aec34984610a111ff612c89c48fe7050409f8b568ec717f42f785fb0bce1d8a3d4cbb316f2096458d46f38ae60cd41b186f30de21c243919279264909162fe85fb0492092c12243978bfa17ec1cb93bb1e511e560098015015d01460288342879715cc19a8fbf07951e46268822a8f0702140cd4763894a07f2389c02102110b1615982c48e1f04445964707839a073c416931f103d1b2625593508a0b0ad4282465b856a1fba27fc41b27090ff6332810287f710440a08780875b47dc391439789a208a2162c605033e03cc2a787a88533069409f8fd70d920b1212fc2b3056a2cba0eec27b042106d615983fa828f07340e581cf2355046e19a8445028e4462008c01103ba25041ba811a827b068c3b08c6f23a5004608d801103ba0dd45724011823600441ba81dd04be0ba43fe413188d211b428440118236077412f80110bea13fc1d68131055a0ad48e59265267e2a0c4d784fb060642a40cf8ab10e264f1c218809d0216049432d8ab50e1241da098c3770ffe097c098936504be4984008880d0c0a0e5c0cf8605062a1b443b287090d9a1d8c29284fb04be139c38381b504ae1e443ca88a5113e10c404e857524f647dc2ca8479027906d635d8a7f02220ff414c81b515111c1e3b1856108e200442fa82b904e641649e392ad02160dfc88e902f0e0d0e5e0cf84fb15061fdc55888a3060642a404e871309f62ac421887f721521c3c1cb8a950222196a389c13b028241ac55b470f857209cc82c93968e0f01844544505822615cc0d486110ec2447436887090eca49521d6c4ff0236097c00885ef0bea1ffc27d83ad0e0e0ab415a9265267e2a0c4d78ab121520c0c04e819f0862157c13993c720b215140858ab506fe0b848178aa50a0a1c3a383c3ad023613fc1bb87ff09f6097c450813101e61c1c38987630abe4a421c0c19f07020c523b1c4f909ee097c00893bf0ec6095c3f54713833e2a0c5588a950606027421881110266199431a813f05c22a92098c13110e51c1e12f9261057217d438388a10022067c07987130c221d8c9e3810b0fe51d8e00890a88e2717bc2fa90a90abe4f1c139810b024a15140998ab506fe1e0a1d6c11b09fe1ffc12f80110bde139c2fa8763055a0ad49328a830fee26bc5598abf060642a4079841f0a9e18149e38189024a2ad42b98713075a2adc1bf84088ec7097c27f811b0ffe2a4c542825f09fe046c3ff876306f6203445080f312291d8e08d837b0bea097c383819f00222034450860501e6153c3f7925b156a1d8c8544a8584be13fc08d87ff150a2a4e098837b10e52a1612f84ff02361ffc1bd8a84922b18140cf8914950b067c93082b9101a181445080f3122b153c3f787a9152922865598a8704ae229a406d39511651ffe0ee825f0ffb3cb43fcc377115d1fce9ce929c8fdf03cc0d4841f0ec20e0636886d50cd219d41c0413d8aea04441818605033e1ae431a873523be0a6409e93a889ff046c1ba84fe8f5304442ba925889ff046c830825f057a0ddc891411b83ba046c27f8379128113fe08d81dd09fe1e961bc8ae489ff046c0ee84ff06f22b7a3c1cf85205d1d8e09293c689ff13fc08d81dd06f218c2383d33f05721f12318c45b1575162615382a5024207e2280d2cf136513fe27f85e726d2046a27fc4ff0bce046c3b1931489ff046c0ee825f09fe2b7c17585008af7) (ReplayFast.packedGroup 6 0x13bc12186a324a7183492953538bea0aa207ac033202a411c07a53518e1a1bdc1e5427588e209d40125343840e127425e525588d212f2453c8a7156646d612e8aca8d8711a402846a58bde178c29143478c1a4952120c1b122a105c630a84ef02e209040ba8179236905c635290730d861b34164817121f103f625c84bb20dd03de1a38ce8800b03f400280f6a56f070c02092b6a6730804261531da582060c81b52e98996486a874c613034a43a2801c997134609644cd4fcfa0060d247e750f1a1e237925d4c6130c122dfa5b8c9d916f6105c5b849f797522ed420b89f6a34729dc20b89a0a33f28ac12c8a5493db12044f6511989a24ba2406c60f101943860d3919e9f7f18347df497b8566468a35bc4f522310d862c2836087ef129c98e4383885a0fda193c32707050d7e218835e8aa310c42a8469783921ada086c1110219150e026934283ab25ec2a182eb21c21a5c2fa803700da012c3bf876726ca07548565259a4b23f5a83cc1ab20f14cde00b801d00d94cc600c801f00d94ca602691c4a64347fc2ad5311826e437c189530d8312102296bc16101f6003404550e18d2e17d4870851f0a860bac59e897b25ae0aa43b38f4d05e6004296bc4f925ae0bcc0088d52a61309ec1555305828204fc52044a1814603120fbc4a103ed438617990e0a423484452852f19252247c12c8918946b28c450d825914694ba625092e8a1c30ddc175869709ce00445048a15142e284c30a84b5036243821c0c0f307014bae5048a1705622812973ca09122e0ad450b52d5940a284c48b80e5142d4ace08884ff834a03cc27f4cd1819a3342958ca5114660ac453a52ad94124c6c509525d8352497294ecdad1c660584753528f9dc238fc1d48ef4a513288c525825914c949e62408f82a4c311ec805525b894207e291bc3b518913576294852b1ab948ae29485589aa73d646a983491ee548465398259144d15962b2855f2151243e15f827b26f91a5e05882f30a860044487921103fe080c91b824909a20de434b52118bde179c1bc85d712f63394104490f86f2243a3c8c2490f213c8e2658f228a870ddc9b283f081cf150c073515380f248aa7a0d21103a13c9e0198c7e9cb33dd47938f771ee637847ac8ea51cb23d0423b81c7099a00bc191848f22a64052487c5ef0bce175c4bd8ce504210c46487831092f717bc2f3897aa4b3184c3244a859f3e4cc44a1431186222a1292bc5730b7d2a6e2b98a9aa4ab3f5c25a8648a4a712d428e52438492081a91bcde11ee63a94793847b24a5489630a8318a39737942c78de880bf017c09b5151a2a2419a8cecf4d1ee6163c7bb516583960832879c1b10c2e111483490f2a1c7438c87c51258bb60b224bcc2b9267e25e20f7c2b9267e04941b093c703dd432e10e8230921f0c440d481a3121d42d61f8839107dd17462d2813f0ba119de2d18141082e0ffa2e8c6770ba12aa62e592f0861f17f42fd84d1045e0c3c041819a89ef467412e90b487fb153c20c907c811f00441fe808f05ba13dc28f8aa9208708c482a822e8ec701140f244c580c204d21fec3fd05e200421fec01105ce0044179808f177e1d8c1fe81a7011e2d5c00882b905ba410c8ce8605224a432c5818b4f23961b1c0d3808f16ae1cac51b84c511f1440620f9100946f181451b512585ba069c15a8257138e2bdc3b091250d99410e12e90b5219600440478b570c1a069c16e825d04b62bcc8219164a3a7018425a857302264c12821c2b909891d8e00882f3011e2efc1fe8f39011e467c5ab904300220ae416e876311be21f446188d5056a1d848d891ca8ec7023c3b1916f10ed472e09f85a505fe139c2fa91e5227a099c11b9059054e2364085842f0ae640723b1c011011e2d5c15c82dd2086467c3b19165098b00441b484c4a2cb23e420e90d30e46449611886c122c91d8e80988d287fb0044173808f00222d5c5df88cd23960b7417981a7056640ec86590b50ec644945a783fd0d721b048ef823522791d8e0478b57239600441798bbf119a069c81d90b50c0a432c16e825b0ec62bca8e5c08f00220bcc79c82dd177e467c5ab9043119a40ec43b88d30ec708c408882b304261344117913d00361b143b186690eca04dc3648092a24b2c0c81dc575056616fc255811105664d4c8928730919b40ec466500f92de403c434480d8c2220328d5c211053a082a86ec1110ee243740495183a4ae460c5b1519f8352067c43b519da16a095c590518384ae2c428b9c8d711d2096445d49d7881e275a84cc1b108893ce679c88e2a077426412e903aa2e3183c2b99288a2df096443a40e781ce0e7a379c60f0de5426684c8b2ea2bf0b7499c50cb93b642f612d89c0a16b2dfc12d8b069f0b15d415885be919b23247c288cca14b429492182b505662322852c8e110da0abc467509984b62baa835c6112651410e308860d11bd1e863d082590f3540ee12b8aee9f0b096445a4f39918e096447f4f3785ba2bca46ccf3711b222f247ccf3911f13cde79b825b04ae2daa79ccf3904ba3e1279bcaff04ba2c5a47ccf3711f1236646c825911dd403e12b895092ab21b44b9825712a93ce65bb825716312d5e5ab8f3916fa095c58f4f39a01e42625abcb5711f92efe79c8bbf10be096442c4f8584b62c02465c57311953ce64b8886b04ae254a79bc8c104b2)) (q (ReplayFast.packedGroup 6 0x1d8e24a87629a8b38a46c680b91ef91a6605686988d570f9435547738b46436c302854f0e221dca650c4b503520ad42cb8d470ed91afe0d58a370d7e25ea636c5a521fd290e1b593be946b290c5288a77134228ae89e91b122b5243e8cb92a704a5088611093bf06da01ba110c221009a465c9538253014601ba110c22100dd0dee29d839e86e7289c12b8a5084430dec173822106f60164199890f06e64bc48cf860f03560d3c22d9168921f01340368231237e506c21d926b06864a9c23384a319420c1c172860106f2188a1bdc3f706f60884008941d00b20ccc9f98a15142e245c0d5941e86f70de4a0b422184424d9c1108a1300b20ccc1bd8a15142e280c5158a0a84430fdc02c8333121e0b9c636926704420d843b38d4506f64bc48cf8a35275629245158a529a8b1d9c53a8a51124e4eac5194c6d86e20dcc9084a2b896a286e63686b6921f0b9c1fb8059144e28ac48c8a1f06e2184415a926704420d846a28a1a84430afc2c2890e82a30544110541f8c2612d41a7519fa33e29e2a0ec4c306e64beaa0dc4d305a208baa0bd4171ba5506608882b323991f2e96788708f1f1f4c3c782570f95505e97c8011246550564f38b63172a4b3c5ce47038e0638f2904d209190d504e43e8257138d503e42a891f04ba24a2989d31320014c3e55e930f15c9501612e8a4aa21f11b4887426d8a5609b29c4c4fd011d4df644582b1110d25a6a078968a6db411c8f852639b76058472052338146094a221c141088545168a28fd6a43b06bc9c45169896a294a8b0c88300c2245a8acc58526f9443e10f877c8d57186c225469d8d3a1aac1314cf388d2118c25e4ced8cc200121c5c6fb0715338e0f3825299ab105c9b64443834a1044221916907fd328600a910e99270abc8b04c619136097452b4c2b9ff6144c7fe4bfb846a4afa5e4cbc90ebd07860c681e1194248cc2f9840919c606142f5844b19aa064c0cb8309060a0a0413f827b18c233cc61583c11956120401983a5019e306c90390490b7a105c20e8c93175507860c98197030a06340f0828319562fec6308007030a06340c9819703c20a0c655828d050e33cc240803905e2074c341863d13c2034c66a8cbd877231225fdc309060a488a0f0cbfb18c230ac0198ced219e11fc34180cd000e078465e8cf3064a132c03d81de99270ad4a0241e197f632f40038193032e06140c6828518c232ac649828d24c607820efc63d038a14ac06686810c4a077c4f04993886e4562489c94305e6244a4b2c46908c61302489c993243a262c4a1941312262594118541385e2250a29ec53d04f148761bb886d243a0dd44c7521d84ba25cc173894292cb084c10d863b12c90e5629480cf2439053e0a78395080d037601a80dca307183436886d30eca1d3c8c18598a1a70c0408886788e073ba41d58eee8b9b153426c85cc875f434c1d787030e4950463058141082e32928d9d0fb027e46caa07c2e712711e0e11380830f05503615b83608c93096c27786130c924e32a05c47b03a55026276912ea80f11ac23284bca80b0acc593854f1665488e5429222a80712049b9540188ce118425e4255839a09529ffd19b07ee0d82748c61102263a449cc53fda152148a314c62903c54fee05c808ca7f3433c01893b7a5fe1a2a931c4cb219e00c4320868b04b64bfa542c30d1509420e0d481ad10d131ae27a93b6980b30146354cfda10603e2663c43708724fba602ccc7180a11fc67e4c05980a00c480a868b0d0e1934347807b086610e404680b106fa498c67e51d18406474260dc481183648aa2fdc5fb0bd2148a9fbc0cf07524fd6294838a86730ce480a53f38c3e148a83ec41d034a41f29f8c28120b14fbe24d833ea7cf14e41db856a82a7054c9f35187a30e173a89cc5cf227240ba9f6c3bb07e14fae89c8316827b0ac409e53e9a4062f6a9f3c14f004940f6159903c8b6316c42da84728e27005438953e5893215f423953e380720ee419853e1806a45329efd3d302c21bac38d8422a7bb1bbc3468c868e2f0d4c38b93d6a7b71a3492753d9803a04229e9c431085a4f4a9ebc42d08564f5a94cc42d085e14a41c24421885a10bc29483a508424a641c24421885a10ac2e583a508414f5e2e5842086a710c421684cb06a54f4e03d8354a7a305849e6929908454f3e0b08422a79b10b421780cf070d4f1e1aa8717a05a1c5a06ec0dd0049427626583588af7107484e40cb81960324066857aa77f015c9df5011a02207f29e2ce251c0a0d249578d1ca77f129c1a153bd8b020f828d3c2d1234d4e7e9cf824ea76b119c23084c0a40312049005185827e461489e453f866a2e2229dc53f0a7618029d4c57d0c0214fc1f1539f814e08b2028d0930936014402b9036a73b14dc29a8600a1ab08048554cad813a4352655ccad1956066a9a0c57326810c6618c817b0da219a48d450f7835a43da9ccc5730b314e5e673904506ad43de87b80bea72b0974912503f822640fa8d4c1a723514e4e86f9224a71b184c8e051838bbe1472833c2b520cd28a69c28a29112e095c5295173a30645ca9c5d2bb09794e1e9a184c2a70b4e1412e825911094e1650f825b1115127e8bc82530a0e127a9b4ce9f069234ca9b2c541004a42fc0258252a6c7295444c825d14f109560e58254a6bb06b418b5357835a185488a83168d47) (ReplayFast.packedGroup 6 0x70400c87f68383051c14a8257052e096c0e082e705ba1e843c387b9103e0dd48a0882e852f0bc43f8429582aa1e4c173836b0f41006600f81cb00320af45f8424382aa0dac1b482430f3e0a5c857841d0555090e12181af035a068416d878c8487090c425880905e20b9c3df941d1061090e0a380990c0e1e5c121872b0cae02fc22280610f59090e36a90f9101e1b5487c8147013213bc353824320fe1b1c303842b028e026418182f105ce0b743dc8707103e1f6441a91e5052a206a3cbc14709de11c4232846f08d64f241a393ca8f1f1f1417887af05e61f9c173878f0fa6451c36a872b02aa39941b487da8f1b069c3d542e3882e423a14bd3410f25055614b8155122a1eca0aac2f102a90b6e3de82ed100905560aa801f003201a428587c508ca072c23584bd04150aae952878c852f051c0aa850b09de0b6c171879d0f321e4c17b87a30c0e1fac3d0813f028e027421881cf039650843cd83170daa1b34923907323ee042c121856d052e0aac3cb42f785e61e4a171c155122a06840a3809904b60b8c05f80610f4d0b8e0a384ef08e21194237846b0cae1d4c92993ca85b7055417182f705b60b64172883925ea20f216dc15505c60bdc3fd881305b64bd43fb42f78f460b943c942e3903a16f40aa82dd028e096c0ac850b05ae1f3a0aad43110a20b8c17b88290fea055416e882482ab1edc0aa82e705ba207a0aac14704ae42bc20e8411083605544138823104218642d68397076e10120aac15505ca21223dbc1470f6e4d3c0aa82d90f821ee43dd882a8feb20a417b82e32862200c40287b30fea051c20887f71057095c857480385ee20aa3fac7f502aa200a415c2d70fe920a617b8799103b0b743c942f7922a0bda407c2e7105d1fae186934085ef0b8ca188793028e0c0c0e781cb01321ecc3fd8805034204fc218880f0f4e183c9a491ad0fd50b8e174943328620b8c3cf90f30f350b8e171881d21e6213c17b8804903b20e417b87f685c7051c0e781cb05c620740d7860921e620a440d9159023620aa40ec147039e072c417883b103a182c8ac935d1086213636a86f7254d0b8e0a3904f105e20ec305843109ea4d74366884d104a0b8c402484da3ee15d4426504fa1e6413aa19c14705d24a9412b904f85e21fda41ac1470606073c0e59159105620d42b9904f24394a96178879290a350c442887bf254a1e841768808a54b4a941748830a54b43cc4254851a862212c952943310a250d48798830a86b0bbc4045433883a42bca19543186ea50c2952d2a50f4150ce9528830a863245440452a585ce20223c7c14704661e3a02ac055254943f630990fca85f06cca16d16302dd29661b48a58a857076c252849d01ed4ede158902ea11f0504847867d22b52f2605c802d276e433a4eac48117922f8a000c001001603e234ec69d257d274e4e089cb13a631ac4ea46ed8c22211415885750dd94eae04d811300c20d8c9d5542987ca112c0c091ae8cb3069c030865924a5509e29c83b7073947b625a91eca847172c2705395849208c4008537b8ef6172c325864f0e921d1c9abc55908b21dd29a7c2e505ee1eda900c52b24014d06173879aa64b0bac4094697819a14ac34b531183524c4287fc18d21fd1ea60d287a8a5eb09749ab52d78c164d728d8c4ef236142663069340872f16b42eb4245848a0e5a13bc47104ed185e30b9098a56f11ec96150838362420a93dc1ad27292ea630b8ba8a17f08cc0a390bea1bb0acc86e496386024d3a12fc25f12c545d601792d6a167069485947a98c121ea2086c1c90219454e0189152a203067c880439789a20e5a625c2b5189509de2bf8276a25f18448ba50d38c0a4dea39ec47f0e7928de0cf8a3692370acc0814731855e1cc2422c61124f52006082816e8fe30ba43fb47a1828e1e8412b825b10611e863d081468fd72004397915921a61fc23ecc81f027e1ee23ddc7bb083a1f623ddc7bb081e1ef23ecc41710891c1e2ce85a30b4a1c1a249c415233d0956163825505910b0601692b6828b15d40888303085a05140be934f0d7a08f414d4255842a124a0a3c7eb0396073497a87eb04aa051c3ec837c852b0b04149829520391f660e581cd12351f5e04d90f68f9f1e4c3fd88090fee1ecc4098615035a44548a34255815a141c12a41478fd6464c2a081cb232e073448d824d012a060c2fa81470f9e119400c83308f9f179c22584e7003e11940e5801907ca1a4c034820b0fb21f5c89787ce8fd724543f551d9882e45a20aac155284544fe30890f6a0730adc81c4705833e479420e86c70e5644fa1b1c3350de21c141b185df26491c5638a91d89acb183c0494d5d879a45e2298cd5d1aca14c46bf5425882a107c20d8baca847073c0e685b905a950860d181a10f3550165329405111d0c4e94d8312a1b3185486c42418c2e090280fc4ef28411c5680f8714a843076c12145958aea0ac42ca541f886231e29b3c60d26cd0e0630882b507014c9e0d59326a19343242204ce38146338aa0ec41d215d046e27a811aa757194405e5367896a40f263cc4f518f14bc630590f6a54f0cd435b526784620b6411751b18c2a096428e519f834605040b251698b46182c2e750ff831e1802813c1c3006201ec8134a97838611fc2658a972029436e01884cb244e09746734d47805a002623f80092029))) (q (q (ReplayFast.packedGroup 6 0x1e7e0e185cb0e66132c8828dde8f3b3ab47508eab1d123a9c751879b838a1cce23e84cb064a0fd4294873308ba1ba437f879c8f3300bc67e8ce68743479c01283a10f27054c04344b7a59e2b8224bcdaf1d82058471a406b890a125c01b836d06ce02ac035449789f6125a22bc4570a9212da3c7cd7306923ef23c1c02927f51d7e277825b24a51d769a4906920cd1c1ea0c834906c9122e180811109151b26029804f03291806017816120a117fe04281948bef169483e45e98572228229bc68d258514d62b585e90a6a14dc28f8521033117a692a856a848711fc0e940f781ee090a02ac0f700a90dee07b837a8a7f03dc3c1453d81ee14f229dc0f72751129607b938a88df03dc29d443981ee4e7221bc0f7202110d607b92a0886703dc95d416d81ee05b2070c0f701c10f1607b9034838f03dc252419b81ee418a06bc0f701ad066607b8600832b03dc0cd418f81ee14ec9814187a452321a08bd0cf006248a207bc0f71809010603c81c700821a7c5fd40f7886610dc1f780f717321e7c63240f781ee1e3c4c3853f051103de94284390a7e17dc0ca80f703b60aa493f8439175e045c0cc8187031e10d40b78bff0d9205844f982b313990666219843707de066208bc439022e11bc5d74117887217fc674811708f60f141d192c3240e1a2c0638661251a17a22ffc43908de2ebc1e28ce9022e0e8c95b868b0cc200140b0879288df0f1408b83bd17321e7a0ccc53f033206540c3818f1955045e237843919d214fc1e283a3178a31342ff8c7d0e0e2f9c08b816117c633b43ae45ffa4063192237c433086e0fbc21c875f19d22ebc2ff846f0a7e0f141d18433086a44c44c2898b18ca33d42079321249d1d7e075875f0f32261c0c381950a7e00ac21c8ce9078a0e8c0cc8433086e063c1f78ca31956033407c86610eba49fc67a852b17c51e661e2878f0776335a3afc05901d60dfc3c7875f078a0eec364475f8a7e10e407b81db086a083c49245f1a05a1bec88145e997c20a0464f4439a50a10e22b4c37900dd10e621c856918ca17fc8e785f08873331c65a8cf518ca10e467880330b9631fc66045698ad206642f481870a7e41b42fb81950552063c5f48caa8bff0efc1e245f1878a0e8c5ff8cd7185a00c4067816126da03ea2b4c485093a15a410184bd0a1633c45e88c651a8e132c6604569890a42aa29fd2850a7e0f143af856919ea172c678456983b617fc2f885e9285603dc2b491b68ebf0f141419285050a0ca413d87990a7e0e8c616803321aa33a467a8ca30f3649443af453f886610dc1f78c650a7e0f141dd927f0f3f335c6788bff1982132c3cbd0cf20a62f2a2fdc40f133d14fe29f87970bf60f146638c23077a32d23ced09d001a4fd23cdc481250d14fe3cb8439878a10e461b83bd19e110e61e285e90be2175c21b843508721e6c1de83b11876172c3ce853f17411e7661483f5184d1e6e2f485f10bae33d421a84390b9630b45cc879b0d9214fa3cdc437086a1b245d04799886610dc1f78c648f2f1e5c61f8c5918fa1c1c0e28c770f361e62383c5290a561c1c62f479b886e10e42448495067e314a3ccc3250f3231f423e868124951e662658c588f2f1e5c23f84811a111e5e3cb8799130e32a40668033078a0e8c80a868b0cc203ec0b08c148f3303ac3c7479781d60f1421984370f2e0dfc3c64797878a00cc80a86890d0e1d2434787970b96337c1d88cf08f2f0f141d1855908b214ac2718437086a329c83a8cde8f270f14075878f07622ffa3c7c3c5086610dc3c6c3ef078117ee2fd878c8e0f261c62345fb99d211bc1e283a3086e10d42fd8c4317da045c0b09049019a033c3838c888bf717ec674846f030e063c3c9811702c203ac0b7878f0be217a42eb8c770a26172c4ff47938be206642f48433086e061c21c837d0bae303c06285130b9649ac5d38b8d066a2fba3c7cce9078a0e8c08b803102c2321c34590490c9a4b2a3c6cce908de10cc21c8c7d0bf6305408b816124ee4dca3c3c88110f2103c43d473b896a26921f5c01327b10f160ca83eb030e1e343c7873b078a06640c78bd1185a04bc1428caa8e771e1c39d890a8f1f47ec1e2478d983e0f123c3c3c5086610dc3c383a707ce121c8fe8c2c8f0f0f1493984870f0e47f46144787878a49cc641918e878b17a42f885d70e761e343c383c48f1b10cc21a94250f1a103420989fa8f1b10d4219942513ea10644f747878e7610cc21a8787248a27923c3c433086a107420b8b908e7710cc3c3873b0f1a104c17882f515c51e3639d8433086a0bc456b473b8f0e10d417882f50e751e1e21a878705e22b1a3c3c78705ea0bc456747878866103c1788ac88e7710642068adc8e0f41d464845338a661cea364ccc107ea335a237c47908f631f21cac1a727550bde0d4903a85b7182489442ab850a4fc214bd08b23310a560d486111b99090e182861f0a7507061fb919a82ab04bc1ca40198032055417b87a282ab090c14b82f50f661e3c00c8243052e070414a847108ca11bc23581550daa4d7430893ca82ab0bac17a82ab02aa195c1b588090c2a43ec369874f028e13bc04c81cb0a3a1b2405f42ab835a06843dc429784860064409424380320a540aa82f304860da4879884e852b051c12b81c104870b9c179883883834c943fb40198f1e051c121829504ae) (ReplayFast.packedGroup 6 0x138c0b08423084e182489b44e39dd2489c7fe4275805e198c327868d259a07443cd418b8092007400d840502ae0f142fc83e307de0782057c18b0322011c0418275015e443c239408d8b8202c416e891501aa0ab48e880bb01d647e424280370ac2473c1d8879705120d84271811d20ea01cc1f983bf005e0234322864d205a1a2c0e88ed5213a3bb21dfce231c1a387471083bf1b6d15862e082e705ba0bcc48a823101aa0ab48e880bb01d647e497d8485006e1edc060837700ca158414483c10f7e0d841f74561890a49bc2b084bd0c4647bc0f084a50e82101c84047eb9b661fac70a926f1c191f9e34581d08f7f12f41f7846909320f8c08f82788f37058477445c1806e12148e880d5055a171c05d80eb00d2007416e85c10512495413c45c1806e12140378069008e00648fc856123de17023cbd1cf0e6748c414445c789c6012403445c1890a12f4233905519ed155e91d81d089c70aa424c84bc81ab0354102c2050f6d0efe2e58f26864f119c67b428f9f4e05846fa40d581aa474405d80eb25f60a3c75d8ec11b5e125c762802f00f6132c90c428fa3f20e8c1938033051e3d3c9368f52851f1cb4343868f0d161934019828f1f6a37f41ccc07b20ad0a3e24084cb09c60a3c2e58df8864f1cb4343868f0d161934330868320423e4c7818f9d1e92459c6f98fa122ea096ca1140d5a3a203520afc0cf2051035605d91f907464bec01b80d524de0edc7cd8ebf1bee01ec019815f1f523ed406781610be24f520afc07b0066070c23f84cb219e1a0c345902d0c9a427404881611f2e3c1c7d38045092a0c9a06acec71f463edc0198dff1f7601ec8678161247502ee01b91f925f61edc10282030f3602ec0af83991cc638d406a8d9887330ef41df8fb082bf02ec3cd87b7040608148fc92fb02be0e8c1cc8e8b1d7238d47608ec5038a12541dc87331d790e661cc8d99051e39a21ccc3a3077a0ee47d781c3051e37046f88df50b8e37e2147c4cb0062433c91386830d161a1c810864d0d1e339c3ba825b1f2e459c783415f9cc60ef47cd40bb8fce0a3c8fc80bb077e0ef43cd87b704064bec0af900507720efc26583991f8e3f543cb8e0887330efc1de8e23006211fc26582430d0e1a3c271868b0c9a1a0c81690210c8201ec9fc909d0122096c20b91671e3d057e3f3828f23f202ec1dc83bd0f361edc101820507464bec24087bf073200c403d90150d061a2c343869b0c9a1a3c048808d034202c40af84cb244e436c88287750a16096c1be92bf20c21f148c28f37260d057e03d803109024054345864d011a02440d08ffd02be3fcc24090150d121d2434186fb205a14a460d83f50aae18142e0838506aa33ac1af43998902074c71086870d1e1a0c24083250386132c27185cb1b8a385c24a83988f7f1fc42408e070f7e38123f8c481006201ec80a8683205a3f0c84e8fcc8fcf0a3c3f391f901760ee41de91f907463f747f08fd90b96306c01887eb8902383c7098e0b0b96090c8ff922a8fcf47e405d83bf077a3f8a147d1f901760ef41478ed48b8f1254399428fa3f202ec1dc87b704060e8c97d828f0b8e36e46d58db51b62071424a87331b79171e05d828f23f20ee41de87b704060e8c97d8ee91d963b7c2948eed1d1a132c23e8f2a851f47e41df83bd1ddd02ee3cd87b7040647e497d8037017638fc71b8e311c72390c24a828f1c8a49bc71e428f838a0e8c3998e3b076238f205dc3a3017639cc73a8d9d08fe433c34486870e921a3c1478e770b964d5a147d26f1ce102ee1d180bb01aa36a49378da081ab0a3c23f80d50d610a3e03d8031202a1a0c3458687204240b4326868f0f56024414784cb0c4e4274271825b082e1faa147ce8701ab49bc73f40bb864a12040e986830d161a243439021205a1bec32687490d1e1f9c018807b27a61eac04880b301761fc47408e6f1c9630c40af80450ec6409c147828d0cf603541fa852924560e141aa85c70b820d7a3f8c4cb0c4e1dd412d87eb9cd6459c72447e79b4649a46d347db9f2a508a358c47f09023a1a227c3f5089e11445e586b107091f6681686fb213a00341c347d380624dc43d547bf8b9630f40e947ad82460f723d5c03119cd1e6e3db879b0162080c97d91f90f560efc3d647ab8f561eb67198d971cbe4fe472a47ab87460ef41dc87be8f371eac1ba879a8f5747e41be850b0f560ef41df87ae8f5738cc6cb8e5f1caa1e7e26592268f371edc10191f907464bec3cd83bb245e0ec47238e531c66396c73084951cbe1e7c72a479b806e01a402490550f8a47e41018205090a1e6c22581850f560aa42f684a48f5741841d18485097a119c24487cf1ca23bf47a983bf077207143d5479b806e01a482a87c5040a41848fc8203090a179495184bd08ce12241d187d30f5a0ee43cd47ab9eaa1eac7a747ad9c66396c6cb8e5f1caa1eb473047d3877e39443e7ccf7244505ae265816a8f8b00dc0349055003a31bc9b247c1a06e011c03447bf9eb23bfc24a879a8f7b095c51247bb805e424400147b990020be2201c40321fd1ede3d3806e8f6716c420542d385a608ba319c4cb064a11f429486330c4d1ebe7ba8de11ebe3dc47528f770f5b00c493647ab9e921ccc7a547a786f2130a3d1c0cf02c2197601785f10cba03ea3cdcf751ed23d7c77f8f710f363dda3d0d3f91bc5)) (q (ReplayFast.packedGroup 6 0x32e18080ca8ee710543b945cd8c1a17322c9d33f0b25276629586a087bb0de400c83dc909f2dec5bc8605109d0a9e153933f0239213e188896f16d22c045bc8b4d16b227645bd857302260c0c42744dd98b613724fac2b5133527c65288a75056a249a4f4c6052271275629489d487bf11bc1ef40e381c606524f2cce722ba189a4ebc09f045d27368df933700da0fbc1e285430e96055a4ceca3b145e0ac4523469d846a1a724c9d2e32151213e2d2884e93172d1417b8bb68b0f11b4269858703310f7685483dc9313019c80c812301c20f8a4c3c085045d2616070837a9307429c6b2495d81fa066248ac93f15c20ad455c490f818603040ca45818b020662485c263274607420fbc4fd03ed228614482e104f11b2636481f891030fbc1f883b5199120d641886d9106921ee1208ae090f3090449f4851833e445a427c13f18f1212e089813706c61992424c3ef108f161479841878062061a0e3c007038d20f6955883c90872a745688c6b158120f61fb91e3067d20ee1928a9690734724988483595c624fc5708ac90cb626e20e0c1c122b120c655c8abd126a2afc9d08ab2905f054c203482b874e1e8a414ca6913391f160c480870239049e09381948b072d7c5998b6f18d62c1a21ac4350f8904262c18f7881af035c084412d878a04b2413c41b0832269a2b5c4390ad5160e6aa83491eb50e462c18b64823f047c1c8463f805a18fa412c9a513320ac44cd48239c9e3cfc1d58f3a881b10344fa46b38d6609b2410c11d057d03de93a80f68b73117c234856a82ab00ac0aa42f985f209ec2dc40f7a37e04742e3405580aa03dc0ca481f9b0a336c800481d9472295c1588a7c8b0f12642c3481b851a38ca409d3bd03f9203e23f927890070acc4434801822248f48ef47fb830646823fac283040d13960c884e504a51fc604292d287bb1354239439187220f723f5c60d0b311776307860517690cee2ee833a8f9f09bc17c47c5813e03fa3e0c847083a103c4f845b389364ef20cdc3070332066c2d9453f82020092074d0b501d10b3e167853e8f7f1864291479b883a275a114c4d3045116e62dc931e85ab0af479e414d829a065406f82d4824f006c093422985a208a23cbc46f07391e360c2819701891d060d9816e827b15d409e40f588f603d2399c32b07e10b362f682cd054d060e00d81828cbf01541a0464b80c2225a2e3d309055116ce2d984728307004c0c145819326160423945c3a3e646945a545c1955e346a2dbc1ab10bd16c68998b3287af0fb422483d70329160e4f48b97259e2e7a2bfd0f50bce4c522b0c46f0a7b03841ce453396c625f41578b3689c72e5c5cf841d13d1137e500841913f111ae2c1857f08e5109e0a9840a87ab15d44ae43c9a0f24d1a1dfc98904be2eca093c021024d037606e8732859f0b3c0ca43a188de11ca1c3c34125c20f543a0819486bf40648f38086859737c41a48dfa8523260c07d4277895241ba0c1c01d26c9057602693bf121d04b6093819481ef0f541a040db806e453206ad055042102fe06d8024817b05042d19186817702ec6de84771b7502ee23d847f1c5502be83785d6811b04b404680d5055a47441bc82cb258241540c180af05ae4af2057c037090a47e405d80eb23a20354156808d0f6e04b425c837900320b2c98e861f01ee42a4034905504ee11cc263801d258206040ce83050a160e8c97d84ab00b213542db853d05121e5c9378291015e0c7c05f80bd262e194a05fca7f05662a3a05ec099017e02f47968f1702ba190476a431f926224bc49b8c6b127503de09680d5055a0b2c9608181017603ac30f91f906ea0c1497d851f01ee10e429d878c859747440968379006e1f048e880d5011a1edc0968379003212e41568485006e147c82a806904ee488a148d26f076e0f7213bc04925460a8c13b85ed08e613541378226825b121425e846b006e0a4463791d1246604b424c8467011a035415680c124460a94154911b0312021c1378228852304b424284bd08ce035415691d1006e171c82a87c50f9d0a367508ea71d461e8c6d642759ef63d946f387a31ed904b624284bd01aa0ab4830849908d6119c63787b7011a474405d80eb25f647e401b8275051a019491980c1025a0eec1d883ef07c60624091808705960a22096c485097a47e401b830508660c7c23392c50162121425e80af08d611a407080250742021c0c493bc815f03ac1d183c10a8e02bc76a8db71dbe1e8c77440afa3e202bc345812d0cc219348a991750f563cba146c0d5055a4d6a13ac0d5055a41842f183c8831f16c4202418b805e198432692cc82bb01ec01781610122192c326865f0d1603ec8f880cd1d6104b601981d10d1619840678be1025a03ec34186fb205a1fac70e8e211c062fe463f83f5250205742e485c306be0e1a057c03303a21a1c34786832042070c05787eb1c32385c7008dc317ea2fdc1928c7f08fe132c24a91670ec617242e184df0d0213bc14682910a6502be01981d10d0e1a3c345864d0cc21a0c81092cd02c23f6c7898f6b1f8a3fdc673916708fe132c5e7408d811a142c17382dd05e2245411880d5055a474405d80eb23f20e8c97d8485095600dc02c83790f6e14841ba851f097202bc81b92af003633dca0d8311037e131c0c591cf07621e5c1848361031e0fcc1df82750e3e) (ReplayFast.packedGroup 6 0xea470b45578062155a3bfc77f15bd329e541824115152e365c6841d08222ec2651c9a904b626ea519ca7514660acc4934c9f8022093c79e4c9d915a2b7c12e8ab8974306ac5d0424b84964eea648c1e706c1322612d88d28b0317942c04c838a9e4d8a235c46b12f1313610e8c4c8293381471283491a39021e0a4808698fb097485e42e386fe0b8a63ccd271cba0d247294c6198c229ea63bcf6b1cb60ea47be4c659cfa3ffc1d48ff098bf3f3c6c34bb783d22eda62dc1e9230131668c081fc98a7111c311430f861e0d9a10cc017043115a61e883cf0ad118a603d8628823315d408881188cbf48e40e940a5814a197a18ec31d0c4520f624f8c848e970fbc3a589fa8d87456441e44f789ee3ce224fd0d70d8502a624f80a9015a0d02361c6c3277e117c9ac43fb82220fea413c82710512ede1249180971b2e345db4c4d83d20092623cc471cb5138e53e8a75083a269226fc4e309be106c20f8bb6988f34b405c8da298874a6c8174c3f92fa218c12e8968987b2ee45c0825d120130ee4c68d3c985b30b41fb498d9d9a0d24778498b9316263261bcfc9176930c605c8dbe8d87435c9df877d0d860932616c2b9190930a60ed8006984f42fc1284c2389de1ce2492c92d124a103c49345dd8bba18243098bb8983f13bc2768a20982b021c0914c11890248e480a49fba772101a4f7d1d514f520a64148a62882727ec20989ee8b0317b42fa85f90b01268620f89a0981f327460880b917b9301605c93968b23183c97b860f0b212ffe54c8acd05622aca2ffc0830bfd2fee2708f9504852fe6265910482ab163c23c815497eb06b47c24b3996720abc5b24bf185660ad45934bef81fa3e925f6ca57048229da3a1c061123d154e2a9874297d313340044be780c224325f1cd0f046a34424c9c3790032264a3e5c88b112a1f2c44d4be190ae22c445681b5113d2f165d7806107891a7605c869c975f228c12088ac975701843eb47c583221f124ccc9a5056626625d4c8a311620ad442b4ba7834221a25d0c1af034a214a5c6c417175517ee20e85fa96df0b9c3b347bd8f7a29321efc5b308e64f941ef4b6984ce462a567c88b112a4cbc42a4a3da23e32b20fdd19b03f5283e24291fc8fb711fc3ed901493ff132c6a3470ba45a40521a7c34f20c21c2a251d3bf0945273624d83668fff4df444c434f869e1c2e97387fe869f27341a78a13122e285450b842b0c2612d49a38fad1b061c8c996916105ae0bac1128a071432280c9ff84ef0e16283a4e6c379139a4b9c8b08d68939b142c17482eb05ae1f0e3e18a130f8e265450c90ef140d0d3e261837922c2142c2558a13122e4d144e68a170666183c1a749cd8f86284c3e3891711064d1450b921d0c1e1c9c3b28365140a466c507917125ce0ba417582d7132a4dac50c498587ea133a2b4c569032923ce23582a889470d8419f92ab09460aa22adcd3b06923b2a2aac85511320ad4445427981be09e20fdc1fb07c111462ad84510aa921e60d492248a7f041c29f4821882e23ca3ffcd6922c2285c1bc93c109863eb2206d425083210323e7c19f13fd1dfe1208aba8afb477453a4277a52209da28bc4812015038e28b8ef881bf037c071456988062612151c3ab26f50a66233926681ef09d472f406d971a294a035c4b5148d007e07b801f00d64184994803700da01bc02493150bca3cc2110ca570c7628ea08ec21f16d101ae2b4806b006e49d4a0b80f7003e47140249203266e01bc110837707de0fc47988849077a15f48af406b803e03dc2b4806f01624ca48e2804900d62dbc3b3406b89862e9a00fc03701ee0164037801f20c24c542f282e70efd007e03791c50096012400f801b175e00dc994806b01ee15a4a0b87cf0ece4bbc8cd811d05460db41bb826704de4844309823105e2084c1889003053228f23e7cfad1f5e144c1bb8a53263629ca3bfc77f25a9140e3e782888a032ea489387fe878b21e449a431b9592140456741c18bea17bc2a2850281ef01bc99880f7078a208207bc31b04424cdc8df933100de15a407b827b055a00dc8f3882105ce2d6417882dd05e608c40e08f0904260ddc1b3921106222ea451e9003263618ec52b4821863601bc2b480f700b2374c15b8ba0878b0b9c410431b80de2ebc5e2830505d20b5c18d8377237e4cdc01b806d078a055c4e68bd18e962f3e2f68404978b01bc9988820975f01bc0588f75147f3a946f093f91ebd03de0378225057e00dc99b91bf14d24d942fa80f687270e4c0c74a3d947e28f408d8a1c974f37647a88e9d1e92061e03d818697430ddc96a4b9f973e265239dc73b13452e7e5098a190f52281a5ccc9a314f629cc3d48a44972f422c129411da66e047493a935326c92e3625a8a548ba3067c079841f0ba120868df82bf265200dc4108b6f86ee21225a5c61116951dfe93a877e96d307d42394b5f9e9637647a48f4f10563942357c947005e36da267c6af2056133a5acc2e7057d1f0621d87c088af11e422b4155875205525a5c2b527610a5615a829495bb11fc61945958c221652563c60d23d915062a09198955f0ad474841ef8b0a07ba54bca6923dd1df6534877c8bbb18342ee41638b6a058a035c06b011929a68c980189473118c1cf41c783b6071a0a2c5a7028928be217918c8c5307143144a25864a409a4ffc303283d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4efc1bb837901622124968832684bf0de41bb851701620fec844832680d70bcc16e82f1055a000413d83a1056e0db41bb8231167a084c12f832f10920de4058806b064d097e1d08b3d1b2a10d41b6837704bd10d691985f50b8d097e1198b3d01620a7c9df8f311aa60c9c12f881e8743000415f82eb05ae08941748b5906da0de41d0891687f70de405883ef0a2e0c9a1efcea71ef61e847b043a1942e281c5028a19132a280c50a8a0b0c1a15d42d2813f02221f3a197c3f70d8507a630781e8863b2cf497281b3086a4b22000c28300010c6e3bf84b5033908ae269822a85f32b2c25a8acc84932bd412c8b4c83d3184c5724001857a0f7c00092e5167a0be41b68377040212ac1568379090a31bc25e87412146439c919849b1e620f8415c8379049207a418f42f980022cf497283df05f10926188837900220cbc318923326360fec12442f986f20ddc18e836d040212ac156848518de12f42528741196a48cc24c849b0b3a08a415c8f3107c20be43d7831f06360cbc3188bc707420f041bf84428a772ae47908ade87432adc1d08ada89431fdc12c870687bf00041bc823107be3c1482d82d92802275a1efc2f300020ddc17882dd05720de418e8b3d04020ab4118821306f25004a03836d0956121463784bd2466126424d8f3107be1ebc25089d313064c6c2c1863b16a1128653b8311101a25bc416884e828b08ec0a243fb97164cca1edc5df26650e8662582f715350c6e41a883115c60c6a197cb45153a2b847c28ab8864f40046748e1e84932d745828b79166225cc5b989dd013a0c0c30983fa83d3329c32181ab21e62aec5588ab50c26046a0e5c3e501cd067643d8abc80030af400041499a8235dc6038d4c81d32a4455f825915cd000610581db055a0ae400084a103760524000820b03d607a41ed8001094206ec1bc82f30c4608c4051827b05722cf4972820b055a03a46a9820b0492087c86582f3094206ec0ce80a3259207ac11983790c46365410581cb064e0ca41d083c0864f02c440f92e506f22a4c26f8fbf064e24342068c5f04be50942e590dd16750c9e1bc80b11526137c7df820b0396102c3d985ed065a176462f825f0b9625bc4c58b7a84bf156c289890a81d309240e583f107de03a429d8c4d065e2a5a000c3770002082c15c81db055a05261bc86310dda4c6c55e8a95042e24d2000c20b04f60ae497282f105e600040dd80c5086e027c1934001841630b4058800102920c4415c8d95167a4b9410581db03960ab41f883ef07460ca41d88f31080e15b42c084c718f2042413a828d121a27cc0048217096a4ccc4e74149947e207a000c20b185a0ae415680010416076c40f8a9318be172c4d085b116f500061058c2d05722cf497281cb055a02c41f883ef07460ca41d88f31080e15b42c084c7000227cc0a44001a5ca101c1888d950416076c1bc80b11f7e097c0e8868b0d0e1984326868f16d6486c2df9333000243745964b6ba6ee2dac3d591751ce9097e1bc80b11876243467a8ced0a261f0412f4cf5a6ee390c76d882b1dc933c67fe8ee91c3a4fe47ee4ced9b763be41518e408293052461d8b6b241216d25e3cbc7135d30de61b8b7a8a7b0f4429e4ceb86f2372a24ac48f092a3c6213bc5d7214609da4e9c7fd2636274a318c37912822b7c3188ae499d33bac9fc8fde99c311fc59442d3810a43fc26982d299a301ec84e45178a2e01b25eed0a105112f1e96f89ba97832ffc5644ae395c6106c20c89be974733845654b8b8aea2a52571cae3083e26e25b5cd8b16b73f4c1a490068ddb2a7455c8ae10dda2d1656f84b515c12d0e2c083e2965f2f1c5ee92011781273e5a289cf082e2cfa2bec57d096a2d745988b6d18d62c12594c9ef1dee11f477c49ef88f611e423b8efa9087203c75584771d5116d64218e24845b47a411685b50809210e778900727f23f9239dc4b52305190e4218ca68afb2d6c5818b2f18d62daa151c47d0545145e120857c8003145c34580011b1e34bc6b08cd11a3d0006330864300c6010c0008e6c8a2f40549e1851680d701b439d89ef03461d8436686c1238e44f40354a01a3ae28024c1cba316862c6c6358b8a905b3e1441685be8b6f420c2db496fa2e24c6c222898316512376841896f034e2372465c5751195337e50c841d14252e9e0cf8ba699b7176c4f4496fa10616dc4b74aa791b6237420788e28f371e6c55343d58ae60f5266bc4f3146d331e0f39196998322c49858ae4996b06740b783108b6f06bc2db4b979ece3df41fa8f6e971b2a444d48a810f522a2a564cab326362b22484d29b12112e1e8b984f70a9e2d5a53bc42b085e10c45c349a1a636262a413c827134229da56bc4fd24b5261e0e381fc8b632e042d88974845f28bc7b84127845e261c0418126945f360405c8e1c901329a45cb47df890241ea2eec43b0bb9092e268824a839f0ae400f40bf839e02fa383c01906f220221c3c01906f21f7a026c04d070d09562ed825487af0f5c1f84145856605121afc06706bd161e26885868d03183c38340bd882e02f229ac4830a690106014804088270c04517440da492103420944e989d213ac34043838aea0e0a500cae315ae105c4dc49f980f6155a4f9cb8d13f2280420789f297432e842204cab95c21ea455649999332240a60ac18903223052654cda31c52) (ReplayFast.packedGroup 6 0xd6917803500d2012c1418652906b0bcc17882e713bd20c60258652905b339424185392151092e041824a9053189c413c07b242d200e106834e8f5b0004108439f80361eb20a9c153073d1ffe3cd8b708fe314a484d4385a0c20bac17482d707091f3e0ff801e8f6b120c25e43b5876a425a3d8c0311822116488247a1839e2eea3c2c7ab0c9a1a2c8f8477f806a48da3b8ceb71bde3e447c48f8d0e9b433c23f84cb00f6162c3419105205a46e20daca9f036a2502002d04700091cf60b0858a88ab433c913868508aa497a266c4cd09963cca38ac2e900bd1c2e294852b1f15155e18f88390aad1bb623f870a8cff159c1f646598fe205ba329c209003d176e2518cc88b1700c492081d88b071cf456e456b806200b4689424ba34e092c0cc4519a42a45746194385870a017a283c4ed09de2c2a22ec28302dd0ff6087801e874300d400f928304110e166558ae886e308441a742cd8906066407e856a837b097418c414383b6465a07dc25d0e7649ea02fc905132a0e840de89b90ee226fc30482cd13764d1c394874f0e4a1d5c39181ab08561ed43d8805f055a141c11289bd13520b5c25a81b509de26b428c89ab23ee169426b84d90ae615c42b7858b07fa26d433f845d210e26cc155868d0dfe475c2078243070a0e34773405f837a26e43b889bf0c120b349a3872f0dae0dc41d081bd13721dc44df8609059a26ec9a387290e9e1c8c36087270eca19a40d587b50f620af411289bd135212d40da9099252e0b5c27785830b3214644d589b50a9215344d685db0ae2135c82c867f04ce09fc331868d058e090c0bb81431c6a017c07d4507837a26e43b889bf0c120b3432c43a1932a21cc16689bb0742097437689ae874326540de89b9035621cc1668771137e18249a387290caa01843a683f91362331c1d042cd859a26f216dc60905b605ec89042cd837a0de443989b90ee226fc30481ab08560b344da8573088a1c8c4ca8507056a0acc4d789ab0ea20b5c4d489ad23ee13d41b589b08a0f18240d584450ca61c9a166c37910e61dc44df81bd13720b342c289ab02220acc16d42cd837a26e41bc8873059a26bc03083a10e2a265409289a905724c02166c507060a187c0cc859d037a26e43b889bf0c1206ac22287230d82265415e81b5258226ac0c092a320b20ff41668267136626b483293f306d626dc84993a5235d0a4629580cd05211dc64de81bd13720bac22d89ae8e9b26a4651904a8ddb06f44de83a10ca21d444d44659a68e1cbc36b8371937a26bc4dd81bd137212d41b890668ca719a408991a88ca30264277825b0cb106f60de89bc86e326ec30685070ca106f61b8850706ea26ec30684b5037a19464d78bc704ba21cc4ca923303b6079c3b889aa837b06f4310906d0ca2352c4ca4651937621cc4ca9367057626aa1b8c65306e221cc18c89af0ca221cc9b384ef0efe26aa1b8c379137613b41b846538ca621cc1bc89bb24a612d43a687650f0a0de44dd860d096a0d944d586210dd9194e32989ab26ce1942329c319135e194c04c877f93521d444ca46538cb219461ba89ba8633069c0308611056a0c6487b450789ce00444de850713760de427d84fd10e626c44d4809b120a01840d3900d0ca61944334870920e6246c83b876f135626d40ed8361055a44fca0689ae8a0f24143bf8873002226f427392530ea6195c03081a70cb2403404c85068eff26f425a801109ce24143bf8785935e06a415a90d88eff00444de84e724a61d343b284b50c1a24141b289ab0bce1bb63c2899486e30dc44d846c3813640341b186508d030d2494a45079352141c4d8465f8cbe184c99d465f94e6183453a413383564324099464384b2438c8d846318902197a2c4c36d0119155e5588a83152a31ac55a44f982c2155a1c1c827105106c6037834e822b0de444c837506f204549f98555159d04561bc8375112a21549a487230de21c9c3b28669268a13e44478115112247ac27384fb09fa223444286b7060602748ab833303621a04844888683630ccc307889107c2466c8e1810b110e06c41c1889289f3007c27c858906f20dd4567801f09f216241bc8375112a183c42a93470e461bc43938669022a22448f593f305d213ec27e8871111a221442886b7021643322c4c379055a1554173834e89f30e8c21ec37507e106c6307843d0e4e1d94443880301ca0d246b2411586ea0de444c88950c1e045444d861905d6148c862888b09f622140d8811b111904561bc85bd09f24fcc291811510a913e61bc84fd110a0c0c273889b085e226430285730c621ce42c485a510e2222416b84f88c630de432188988b1322642b98605085e1ce42d282df111113e61bc88990ae6222c30584fd110a0c0c27d888d09f2139c21791eb0d8618c439c82ad0ffe16949c185888d870de4321c4fb111a139c9a84631909a456a08ac379111606a430e88951132155430b9171022a1c9c3848349207d16c61c69429089617b497945838a9e421497e45278a4e4e442c180e50ab9160e53f8a950e2a227a24ac49515123f2a2c0c8a3113e22c417b8856886b2d945938b6311ae4d9c4b443fba5f20cba1d0c905137226ac4de806101c90cbe8b092d11aad097e9b38aa2844308844cd406b80d60ab4000827b07420adc1b6837907f6374c197825e87f72cf41b68001086a)) (q (ReplayFast.packedGroup 6 0x12141ba861b090e175c2d7859d072e0ca417a82eb06ee16f41798f3d0c32017c5088a07140628245068a15260a105427781710c2a146c6528ea7042a441230cc20b185a08422ffc28304220cba2fec61b090e175c22f849f0bf30bcc8d3801b06d20d0a035c16b13660e9405c8d2a800f001c0354279800e09e206bc00701ad17ce00387ac8bd7001c2ff42cd800e0b32000c00700010c76003831c8a7b001c29e45bf800e1b22093c007024d029600380a48ad3001c2b445a1800e1e5a06fc00701bd161e00385868b33001c4c4412d800e04b202ac00700a90136003804c86f7001c1bd44a5800e1292237c00708dd10e60038438886f001c21b4433800e10ca0b6c00702d9038600380e08333001c0cc4195800e06522b0c0070ac1165e12e90f28a6b46bc1c6930c881b001c29a4321881a0c84a128b93083a2e422c1c41d034a399483891488263001c098846e8afb250c25a89408af30eec89d454d9cbe160c7264541834e44b2298d39f101113768dd86bd0e1a19ac2bc8349221512c60d48c928803067c7e843db868e12d41ed43ff802a008418243d5856a40ba1b3c6d10d9a1aec360912505350c1662d854082673994393876509de1cac391841d0856183415986bf0aea0444899836523ee40941828133092212c42d08696837706ec35542cfa3d6001c30c895d0a450916003824504a60b3a1a6c25d228d0c2e20b85a30282068c36a86750dc6467c0b3840107fe033c3cc4309834e4e4c8d443079c8638cc2898e40860b0c0c61142fb86923d7211dc23b17e2256c158896884772ce44bf41e188fe11ec7bf4197a56e1a243a4858f0756172c22841938b1e05aa0c6d1fd08c648120c2c0890c49051603d938e800f001c18281970be60c1c2f58185031a07841dd85d70f71001e54b800703b60d3410382ad0416121425581930032063411882f305e2084c1b384b90f660c140c9800703b62a5c1a6820b05e20d2c2558207055a0bcc118821306ce12e428582831b2a0a1413d848500322a240cb83a30be60c242fc81e10762151423984c7028a0f5411d82fb00c2303c5ec853109b90bee4688f85120108ee003830705f60c24185830516662d4c41a8b75160e044409f842d222208ec9d743d595120c2c182863e869726d48708908828b001c0ed8a97040e0ab410584ab03262a2418382fb06120c2c1828145069618141ea894b12b225844b6823d0aea1694216873687ab078400381db152e081c156820b0956064c0cb8a8906120c2c182931b0b7e403c1f283d486972a24185830512a905160cb800703b62a5c10382ad041612ac0c9830506162a241d1830705f60c240a28b2f00c221fc47088c5119e23d43f9915b047604442168cb0828b001c0e28605028a15f418a8c4b0da215bc2b886df0eca0d2c2cb83230ec6153431c457d86120c1459588c91396105c0308bd2828b001c183830b060a3e1481e88d311b6051445c436783260c141858a89060e0c244668bbf16ae13dc87085751f0a18142cc884d23b619421a6c19301b62a5c182830b1512065c2fe85eb030a0c241b3808d0a463cf44668bbf06fa0bcc1788b5709ee112c30283e505ee43842be90dc83270c145448197032617cc2f5818d061217e405883790f1a01642c4884903c20ab41dd83bd2426175c3a08377196a3cc4199834d0dca1b8436b876914fe2a6c3e089f3121a4a5c1d685130a2a0d942e58b3294ff29fc6804a9b9986319c9fc8c00952f07841858a89060a2ac45148a9706ea2a6a0cbca8906160c14551819714522ac600f878c832f078490f800703b6065c10590ad08c20c141858a8915460c1c8218f3c95472a5c0cbc1e1087a47e42428a89032e061418583050662031400a8f3d280233da54dc1930bf242547984a978bfa17ac291451982c21462544cc41191a32645f5874d192d29fe6058c73030e333253bc285040d28fe1e6927093ef162403449f5a7124fca4efd2e50e81275e0b08d8a8b1b0c042ba87368aa70de44944115822a225a095c12b02524072035c379098601aa288c4790a2216342a984e093a7144c05c89e4939f172c14849cd83161d12487cc6507560e9c7fa45598346315226ec47d09ba15623bec49d0ef92376719920302d60f1c72b90ad1cb60e8c6cb80311836172c72f4793a80a320c630463f921e25d2005d207001618fa011c0230f25092e0cb824a829b0c1c0a6439388d20e4a2d8c3e50b6116de46e843b0b6d26fe0d28ba6909f29dc42743d78bf20f5a3c9c01b0f250e4e231839290030acc400411d839a047211bc13f0c0e0c0c3c082370c7526f615c89bb8946466a4dcd10d0c7526de242896f10f602320e5c1cb20e926d60cf81a10346217a4d9cca9136326c40b583a71c3526c61d283ab1b3d26be1d28d2a935b4a3c4d68e45074e3b9a4d6c3a5075638ea4d5c76716bd26a625a89f293434d0c1084995857a007a358c2bd041d05ae7228e771d063a1c6d486b100f6433c0b584cb0b16105c882498ba4a21bba4c1d0230ddd25be1b5808c86cf065c2fe8366921f255c12b886e9217498c7784905857a0ae42c04651969e234c3288af291af048c5a147c18f8227da410c41d104107060e0836690f71a4c4e684bc90273214409487393ea2692426c9db18fa21da424c589121e30a43294035a65600d241cc5130b69) (ReplayFast.packedGroup 6 0xe5e2e5847d086232dc65f423b86aa09442e5847d086208ec1cb843123fa118c9028cb7196508ee2e5847d086208ec1cbccb7184908ee2188039141e47f42318465076a0f4411d8cb718ad08ee2188031196e332c11d8c81072e0d245e643978efe012c6108c3922c621221aac251086210b41cb83a318ea33ec1d58c35141e333c681807b27ba0d521c8c07b086210b49e38390872f333c1d084851a0631d464383970d050e8603d8251086210b41aa86eb0dfe1c6c94c8cdd27c630d41c88cfa872f40b49e94391885a10ac9e7433d885a10ac5e693df17a90c7e03d93d3208a1e0a187c68d0e3d0946683825118f509de4c1835684a3304c67f874d19a508ee2478431085e011480a86db067908b6230846d0b0e4ff20f8c699061d02f60d080bc83d74a24a028233014d037658980a71176253c06e81eb162206f451181f115f907ae1ba80dd9626253c05388bb00c2069c06e8b09161e0fc4307844501ca288c3938aed0e1241dc4de8b0c81bb2c4c06e8b0f06d607ac05388bb0c1e470439786d722e62bf4833894e81bb03741b78b1081bb037457e8a23162607c683080a711760aec5769367129d037605388bb162606f44a740a781ba029c0f8837714c507c6491845b14cd037611681f1014e0ddc1868ac901ba2a64157893881bf037c144422d85e6029c0f8837705e20c3418880dd06f208eca0a83ad0da21b543b2872b0722185c8978b3483e307c41bb8b0e83e307c458a822d014e4b3c4e182f1150d08b6053822d129d07c64a780a703e208b615a8b1283e3029c1bc8b110c2a253c0d4830d05e62e8c8a841c786f2162400084c2814f029c0e3822503d70b9c54341c792d20de457e8b630c1a12d452580dd164e0d943b5872b26920ddc5b040dd8146079c15c920b246609342c49242814f2d941128b1280d738847f98e7f1ffa20ac7f0404f85e6013a034c47f195d013e1ba804e80ab3a947ba8de11ee21d347af404f809e0a1402a404f80aa01ac2bc801300d2029c2e9804f06ee0064175861b0abe19fc25282ab07f608340e3898708e6422c26a406b80d6029e02a804f0ace42b2034c377014e00dc1b4806900de02340258208814f01542e9804f06ee0bac30d806b0776029c06e8199050e0fb425283cf06c2083497c89aa81bb01ac02a84d10af2005467c40a780aa029c3c880150af1029e30d80550ba60bd40cc82e1202e0eec2bc83ed002a005c1e783d7045a055a035c055009e186c2e9834f094a084202ac1f105e603741d1804f06ee0064175861b06ea0da48fe83310bae02bc00a85a9234e09443ca877d06ee0bac06e82f303e20dd41d1804f23fa186c00c80af0bae0cc400a91a704a201541b482770f2a07ac053405585e60bd40f880dd0746013c8fe861b0bae0cc400a91a71a0a005c170815700d611241bb836900aa127c3ca425184a20a3663b851b1cae0e940b542518022094479e41f181ba0e8c027861b072e4a44214837a829334946948d311a161d3469640dd81ba0bcc027837702920a0c8fe83bd07420dc20a4c61b01ba0dd4179804f06ee0bd41758149065617e400c80af0b7a0c7c25381f103d601a402f8f3d1b2a354c63c810907620a3413a816118fe377218fc0190416036c13b41498c36013c1bb8019015e4a441cb80dd06ea0bcc17a82eb114e0cc485680a7002e082c1bd84a7029107d66df81611de903761ba8369009e07d4179837705d6023425e849d0986081c25e849d0c3612942d7869319e6130ca0082f506960ab42988f3d0f5e160406e83e50aae018418f41f585e6013c1ba83690c36175c851929106ee006405781f5093a023426182b9040d16ae8828c1b099605ac254c1611fd107d62d5804f06ee0064175861b0bfa060409292ab08960fb4254832b03ea08a43e245fd92f217e697c85e980de0cba127c47f049d153605c877a8a87343469281611a79138669889d71a410b1e09f82c685f3353c7a883491e8d093e23e8ec6849735ec0b589af1a5905c655e893515764d9c54a40dd95320be45668f851565035602f81a30342228a035c90f18ca05ac1d28e78809f0ca424282f506ee0dd4179806b009e0fac8d085fe809f0bcc1ba82eb06ee013c053c8831412285497a83691415013e243848521460cb41bb8019009e0ae406a85e8809f117c2318485090e0ca41ba806b04960bcc948861b06ee006417a82eb00be05c411985fd04a2093c02780a701ba042463c90f102c20be41d58de881bb0bcc2eb85af0b7a1e8406e8b5f17fe146c2a689ac82e30ddc22f8463090a121c196929106520dd4035824b2146186c2eb839702e208641bd90c100d2036c2a183ed1cb105c622f8485090e0ca41ba806b05ea4a44179861b072e05c410581fd003a0dec0a4424b85e6186c2eb929121460e5c17a82290bf2469c125920b0042094c1bd88a103fe052602f810918f243c428d82f880d7121c179848506ea186c2eb9291072e0cb4194847505ea0bac1bb85bd1e7a4be445385fd241618e40a491a7004241541bd89b30b0202e46bd806b188d05261a58f3d25f2482c119805f049e309c0ed82191b2a1604987814909c21d1c3469015121615f428980f310022a7a0a4c14901724dda270cc3309c212d4411463985061fec1084619830601a228dcc77074e0eac7b7421582d6163c72e41718bfa))) (q (q (ReplayFast.packedGroup 6 0x36f46d38e2f1b2a070470c4425904223dc20888fa800700a4212800288570e941d3816a884b48bc2128e4303a21a2c32687ab1ce910960678161074e1eea001d22f1dca39ec0b08f4100050f2605c8161101e4e9c7b7439f98623ab2143cea3017236d2101c72d0d0e1a3c0e082030172508c7b642038e5a1a243a48e1903db172c3bb84590dd90706396868b0cc21a0c37d8c1b27ee105c828411f8e5a1a243a486830df61204067852918360e2428287f0820f36e405c8ea6820309dc2638d468107283c04184bb0406435425c8379003245ac9f1837517de063c116836b277e041c0828100820f22ac5f088a51f86413419a88a881070b9c041410197ce08ba041c4bb0406435425c811f22f210ac08081e703da08c41bc8019020a0bcc13f828705ba14fc0418085044611ac08593e3073e0704083439f86f200643d983750f5e08b41cf8fdd1c3a3ba45e48ffc873f24344f982b5154d08b668d8d731a7636143a68d80820f03ac1bc80190f660dd4117890d13e6018440682b50792213a080c23109720de400c8101020e0b74290851f18b22edc11689c4823f0de400c91f5084a047c083827f13264f8c1cf8c5888573ebc7a68df71ad23afc5e48f9a884b0de400c9179277e13ec8fa8057190a0ffc29f442385ea0bcc02f442198fa45ba0dfc449037d0fee75f8fab1f5e37dc3a68f9a82bf057c2c6412b82be04aa1ebc15f09150f4e0af901c84d7057c13540cb82be032a1dac15f12c50ece0af91f6875f057c8bf439782be19ea0bec15f02f90e460af863486b3057c33c435382be178219ec15f0e710c7e0af8734854f17542e9819885372ae42c88abc84570c6455c40bf817e0a9a0cfc5451011066e4139032828f051c40282410fed051e2508146826b0fbc0d8405190ae12fc0288727026a0bac45941359cca1c52028c4bf0aea0acc088860f0cd21aec3b291cd05360d9402c81db09561ac4441404180a203cc0cf8041055a0ae450984ff083610fc0bb90b080a3010442b82b7002233ac671891680830ab4020819b00a2106c15684ff0222227c1bc8a9f0c26067c079843f0e4e19a409a80590002151c1d7405181e6067c00888ad153a0de415e853b00a22b820cdc93f1262106c42b8379128243f4393876500220af449a8ceb128648cc2ca87cf0a8e0002028d23303b62002020c91714264acc502401b8456126c28f852106f200642858485245e25bc1b5909327de4efc028801300360f0c1e683d30af20cc40cc819b015e0e8c8a58041067a0d4c18f807b09960e44322864f0d3640b43a38359072e2f5c95f8b97046a3c521cbc7751e690e461c887831e490e4601492150f06058472b435386f2142c1a98e1b1b86377c6e785cb046a231c030895686a70fd43ec873f284637a46e48dd5046a133a19ec33d1a2634445f189851a310cf618f8d7f1a56352423e85cb005e146218fc4cb07ea113c3ec905e80830f342658325063e34f474b8ee11d4e3a3c71f8db9019e010218fd2271a8e347213bc483087211ca115c51f0a420dac9f783d30332424c00d801300a2126c1bc8019090a48bc2bc833103360e8c115914b046108ae1bc801909364fbc1e9819920de0f34849801b00a24efc970822b06f2142c13b831f067a172c459806112890cf67078f611e221a74797431f899a38549138edc84ef365468b8d791a6e35c46948d750b9616ac4f64251876628fa11dc12f019e0e9c903416f8b6217940b7415f84a2057c11d916b063e09dc8fd91cf07460d4c19e83b518690d4e216842b198a30949e88cba867b4f4c26586eb205a1bfc39f921b183a0e449e68cd884ef08ec8b5833d184a30d413b8c18867b0d4c19e83b5072e31a41c88c56876b33ec1c88cce872f10b42158277249e331434581610e3a108a1a9c23b090e0e8c198801706a63314634827719f50d4e1d1823b074e0d4c1da8539073a0f5c1e6839706924fa413b8bcc87af32fc13b8cee876b32ec13b8cdc872f32e413b8cb286a708ec5e18c6318ba0d2429c839d079a314218fcccb1a0609dc638415f84a20c7c6478ccf047645ac6128cc502c2057c5e680b90006193434590cf18ad057e11d916b184a33140b091fb239e0e8c65d815f18ad0c7e11d916b063e0d4c61a431f847610c418f83a3076e0e4466c93cd0dfa1ba41ab8cfa863f08ec8b591fb06a62f6c18f8c9a86ab00bc1cc4353847610c4216842b06ae09dc3758c1918d21c6c0b08391084a0e8c2de840c82df178c29a414b829606dc0b7425184a22f7c143823a84a309441d1823b076e2fdc9e686fd0dd22fcc1a98c0c84a308ec5fe825118120c3e206804f07e109461288bbd00562fcc5f28c0d13160d4a128d1fb047708ec601823b061e2f7c606825107561c5c5f9430f84760c3c5fb8c0d04a21084601430f84763034128842d08562f941878bbd18062fcc2e5835317fa1bac3bf871b02b21092187c23b0772283c6048c0d17e60d4c9ed86ee84770e5c1aa8251076a08ec075830e84770ed466283d7184a0ee411d8cbe861f315c6628c2527ae0c3c39643d7876a0e5c1aa825119764a6437e871927ae33121dac39704a20d5421883570dd61c6c9eb8c6904ef10c413b43a18b1e1ec21cbc39706aa10c463490cf0d0640b41ab8cc4872f0e8c128835508fa10c42e583a507560e5c11d8cb71975) (ReplayFast.packedGroup 6 0x3ed40b0923f01231934345872d1d8900360f1847d019600346ec8f4f1e9200bc0b0819a801b11f40068df91f3a00bc2658ec1202a00243418513205a3ecc1ab835b011900361278df3001a1934345872d1d7500360b0802f0756024400690291d75093e2e5847d20661d143a3864d0d1a1cb41aa8dae8337172c0cd423782c20e9a113c0cb019e3b046d784970cba3aea0f1cfbb01963edc1278ec71f461cf46ff41338052274a065ce691c6a3664733874d1cc502d63da800321d5016e0998883054e284c0d7829b0a16285c3069123044e00449c687230d82016c15b82eb05ae0ba450c8a07173e017c17f85a52256143409f83af0ada0c7a02dc29b0266220c1538a13271a1c9c3b286bb0e5e1c8c0d7850b142e18348918233140a0c042ba9319122e359481280e523be25ec088850f095a016c05a81e3264e0c7c06583590d2a0b0c3594133853609dc48b82cd044e06e483685e505d60a9c3e38a171426280c50c81ab05d20b5c02f8a07026604fc66f8a370b4a281411b872302f60eba166c29b044e245c15682a70a16285c50981ab25a24ccc2ba933c854f0ddc48b829b142e089c8308883056e4d9c502429b942a0dd45098a15122e0a6c502811106f2220c50b93190c1e44a214dc2270e2a089c1c78159044e16f416b82b720c21f0a143c2eb15cd09de11282278b360ddc97c92e70ac60dd45094203a62a4d6a0ecc1ad034e24d20d8cf830b1e3dfa0c7cc390411058e1048c390421047e49682b514ad040608981a700c21b0a07ed16d072d03e61b9889481ab23fc46f886b0a0a23ba057c0030415020e000820680d74e54047405187a20fa2005c3790361000e005800301060a0c4b782068017148406a805106ea4e2425d84b900060de400c850b12de01ac1e080af08de11cc263800b0572365411680fd0172241411882f10b0e058c21280f91dd1002e25d84b906f2006402893890a42000c06a806b078211bc23984c712de0e8c2858d95045a03f400580b901f23bb471e82a31ddd03f67108d471b6d01ae06a83b70a4225bc25c805127120de400c8277098e03541d180030a160a14005806b0c8238f46db8ed510563b7a06ac05106ea4e2425d84b9000612ac1bc80190a16148408080fd033215b44b78331045a2fbc00a8547087209dc142842305e60b8417583dd098e081c06a89bf0536089c0f38a8482031034080850b12de365438180f904590406285837912de365411680f91b6e3bb47748eef01724a2a07cc0f91c4239fc7f080b90f0903e66a384cb1fc61f6c7ee40d59d7e351c7d7405180063dd42858ea51bc2489c2658f5e804f20ec787401b9162227c02888ac801739f47d58d811ffa3ba4517812f08fe002a007c68908b24172001c003245e25bc25d84b906f20064285800f0a42147c00d818f1b2a009c69e8d1d0f3e35d2013c0271cb6368c7398bc91c7d009e25c850b01aa03e419284cb004e351c22981071b723b847668ce700f6033c021862c81f30de400c850b1fd2040476b40d588fa009c7078ed71fb63d8405c81d90eb60ea4343811f0d5a0992013c4cb0c4e351c3a2810725fe36e2007c003245e009c740800f076210f2013c003087a0eec804400f80060dd41f883ef07460f0c7fb8529019e0e24380868d0e5a3bca001c0d5001e0eac013802b06f2006400184bb0972142c290851f031e080c14383751ba2003c06780d50a52000c013802b07560e24380866300c203e20c7c3b108520dea007c4bb09720de400c83cf087a0e8c1bc801901aa151c5f78027000648bc25d84b906ea0dac0c782a71cae397c6cb8e550a52006c2e5847d09960fd40078e53066e2e22153c4b909760de400c818f0a8e2fbc917850b017202d46d38d9f1b3a006c2e5942307ea366c39f8bb117122eb43ec835d0de5035691784bb09720de400c84ab071605ac1dd82a70a3e14841ba840d059a063c1f382f505d60bcc2b6858501aa108c14d8bc10836427c20a8f85167d0e2e21e802700060eec1cf83b107760e8c0138003245e25bc28583c9087e10b20e0c0330381009e013922f12de0e2c2708d311b2634840178d77247e1934345872d1a810e2e285896f004e0e2c917842f2846100c3a390231a4910be6a1874d1af1100e285896f004e0e2c0b083ab139a508a1d3c5f10c8a48fa1c5d22f1a16348c23e94230e8e1a349618d0c804f48bc4b7850b24de0a9c0138403085e342c68c8d0d074e033c23f901517f60024824868308b2105c1c5442f829205842178d390e9a35c2217c3a7019e20ac8148d36880713846be8d311a4235041d3818b0fcd000e218896f245e000c2178449080625bc91780030496113c6be8d31019e1eec690444f885e25bc2018003245e092c2e5816b1afe033c3dd8d22889313842e58d2302c205aa217c37900322fbc00183750956240447d860f06a21b84394934710dd109621287868007100c91784bb09720de400c850b000610f41d183bb17de0dd40c784250f0e10bc2e582f1116510be0b5842f1b7e10fe4ff8e14885f1dec322864d0d16433c7738edd019e17c2201c4bb09720de400c83ce800712ec25c83790032000c1e7c3b10662005c290851f06f716841bd87b3079e100a153c4bb07620cc400b83790032509c4169235079e0a9a001d22f12de000c2178431877610f2217c9b1085b)) (q (ReplayFast.packedGroup 6 0x16c2378abb0ea206d2237cae508374bb49a642b195ca16b4156830d00b60ad4158844f153e3cf42b391890bad106620d841900be0bd457342cf80064e24167446d88da293c537889306d24bd452d446d82de29344488a6b25ea2962235c67d220d0f3e1b58a0a871314a423e86330c4e13c439f831f0df615dc1c443138ece0afc1fd42d5885a0d3a102c48f09223c2a0ecd31307f5071e1f98cd082f70ab407b84c326720a140e382bd05720764482817b05aa327c0b883130da219a43b2846b0632040c55041d985ea05ee156890504be07640b88205062a1b44334876508d6040c1e7817b153d11ae4a08943225e24c216ac0f7050a071c99c82c3090a013c1be9197277621ea131c26305a901de227807688ab113c2ae41c1874a0702011c0291809005600a8022840b1854102418d87620632187c3bb061d0f560d483d488a700dc4fb444f808233aa1c9c471072505be1f2816e852f29a414b44498ad2158219dc98104ba25aa18bd1cb1bb10b9650b82e705ca0c5c16cd36305b20ddc53a431794aa0b9453c8615125606a418b8a5505ca29e430a82d914ea0ddc1b48899222a2982172c44905b3285c173845314fa0b64523844f134a1f943f1833b0a160de48a0889885b3114c227843b09c60b6452a82e5215d114e1798a16889f0bc450b444986ea29d221fc2f100b50b9602d82e506760dd419d83791132016c2858a7d134a1f943f18a752282112219dc33b06ee29e452a843f11310cee52a8a7509c642bc53c89a514aa29f453a892b09c6028c19d84d91cca4b3c39187250d8219c416e8a472176479485c85f7087303c435a433b94f2269452a8a7d14ea24ac27181a308720cec846443994f229f452a89a5087229d427190af0146144c3d4844985ba291a21cca5508720ddc44c443994f210e421fd2f506d229820bdc06125e205ec18444398cbe12d453a91c10e5e1b5c21c81a7016210fc036936321f110fe25a82e7142d10f61979060887310e4494432f89860e9c03782e700b60cba21cc4b5125510ce325892888630e9c98a442f911228ec12e8a44885b000c1084107820e34f212fc8b3128a2b9c12f8ae8885732dc69b4429885200cc0188da2885336e40178e3e884720c4957440d928e00cc357415381c214f40a9819488070fbc1fd40a395ca4c3c55e80a31d3103960728ae100b60ab415e931b1579039602d82630006142c15680410466004415e82b90a4616dc301835d01ca24fc98d893486bb2a7498d8a9481cb016c17b90dd15720984072913325b21aa2072c0e508b62a52131c05b057a010498783e70082327402d82b90b6e01dc0f482f715763f5c89980e50e4e076c02c8765041612ac1b241e9879e227a03bd323128101061bb80a305ea017c02d80b1046601dc0f480010ace010405341e983d201dc1bc8225890a4e1a0f4c40300ef028c17a8077002248cc0ed805b19c60de402c82eb0622488c0f48111026e199435c91df15ca1b9c57041e9928615f449f89350aea41aa051c22503d21034008805b19c63e7c03b923303b6028c1bb83792592017c1ae821715d212dc55e41e9802248cc3e7805b081a338c7cf807703b608cc131837700b23e7c1bc8b4503d24ad2131c58900b204440588fb91d8611fc0e986870d5a098c10b86e72669103603b801100b6338c1bc89430aea15f41129223126a41ac1bb893e8807084402d407780b600446718aa1044a004402d8ce312622a540d49265205e1b54395861700ed0f9e308860d15750f761bb8f3c879f2a5412e8a9e8793182c9f59168874f0b9c1bb82ad057a016c1bc8a13122e285c50a81ab07b50e7e0308924873b26a43e0439788fe11521c7c1590b150e2e119916686f708440018483270d02ae24d80aa86e7437c258435d95be2aec9678ae686ab0d6437c43378ade167c2a48605063e4b1a12cc33712fa09644b44337814e30fa170c49d05a7121405542cd8d320df2161c46708c202aa153c25726b90a6e8408432832342841b0923081ef03dc242851f0a420a3c11882d1015617b40c8941b05a6005419883b1080e0bcc8404191890a147c290828f000642ac84a85ed06ea064412940f7800625949da84852156147c290828f01ee08a4168853081ef48bc001805b12de365424280ab091242ac285829b24de0cc41d183b10f3a03dc5f48f2300110a6e1ba8732851f10cc055427d9d9e2a3a102c6110c162ee20c2c98f00c223f2077c02f01de06120f6c2051bca36b46f38de1240637a46f181ed1bae14ac13b80351b2d09de926872c83db379c2e58dad04fa365c39686890e920eac0f684b508a107b66d6872d0d121d2401981ed1bcd06460c88f3080fb10ac7fc83ab1cf5007600e839c807b00f403e92b8841b0004106424f9afa34c46c981c11b1508de2ee84448157130400184bc811b00dc04689f7015626da113c48108fa3bca0f1c13f02fa1b1c164419b86020bf417f8b24819f11fc2c5400d801a078c8fd83a3239e032c0cd8033019e11fc96186830d0e40b434782271bf237cc6ec8df525024ba41ad808d1bf5089e065800d03c6473c8fd83a3033600cc11380cf9bfa3e847d48fb5019e08da113c0cb005e11fc01b8b5f202a1a2c343818b0d1e0a3c0b080cf1f3a2894974803b13ee3eca0cdc2271d7900362a381e3019600346fe8fa1005e) (ReplayFast.packedGroup 6 0x2e548778b9c847f05d40bc88e90132037404d8b8322ee2d548cb81db21ae084c145830d0a660d9c8178b9a83cf079c17a82e9173a2d8c3058367062906b636a88e9035a0bf4186826304ca2cdc135817d02262e3c64893810b0a45cc11f8b5484d7026404d80dd198e2e0a132c6d10d764eb48ef4263827e0b745aa423f835a169496b83af0d99079e1768b6303b325f415a8b9a836706ac92c416d80c2045a00ec3b1079a00720b3c285000103fe032806707fa0304a17816d06bd02ae24280aa81fb223c030892281a3098c02d40bd822209aa054c0bd125202a453280d905ce0bc452989a30cb60b9205ec1d514f502a60548a7303ce29ec05e80d10fc21f7487782d71489034605e81e714f602a45398a5325de4b3a05ec0d905e2268a054c0ff112e02a41758a5312520b9418c82f300b502a6054843d14a502a607f80a914f60c3430580bd1346105c23689290a0a0b9205ec30d06d2297c07f889708664bbc21f87d6815302f407e89a30152034207ec43f017902a602d82f30151034607f81b3145202f607f801f08663552054c1b314a629ec30583a305fa03fc44b81a10fba076453781410b4602a405e8cd502ce19bc38891070cee0da452f809b0712034407e40a981fe225c1b48a5f015229ac1f28235803e08ba054c3c30151076607f889702de0da45358a5f03b202a605483351eb602e400f8d6e83b30da452f816f14d603fc44b8395125103fe07f8a5303670b9c06c40ff83ce06cc02d80ff134607642a981a914f60ddc539841d1cca4b3c392867105ba29145cc85f7216e1c1423e843883cf0bcc50a40ff83b229941c380fe83670ddc0f340ff8366007c96492e5013e028407f41e7a1e629ca0ecd1e103b2268c2a990bb142a0b7452241d985e228520eac2f301b106ee2359146836b21342109412834b404c57b825711a905ce9388bdc82b3036c79841538922123c78640d78a2601c203ed2330c31012e77d804b08a6041480290091c5e012c7f7815923420ef40608fef006e40240a98ff907ea38bc02581a5215a1194417838f01ae05ac03e816113c5054e802804b034a00dc1e383b108c611940b98152834b030c95741739c5e402402580c12342056639e816a8097012c0b58e2f201205844fc8fee80970a0c802804b245e194a0a1c1d905c9041623f9260803b0cfc1a08469003903660ac8abb269604140a180d9080504160ac8abb020a2b9c0a18adf15ca183c06c8ad30ae6250408982b3153e285416b875115562a3417f82e900be28dc20e813f0e461e0436083b3047e44f2082c10502b32b944a080d915a601c492e414392820364569807106ee0da445781011585036606c8940823346548de40d981b204641748aba8233046456f8ae500e21d7208cc0d9028618840b982f5023210c4457411995962b9c572854f0c0a069c030811920722a7a08cc2b30231050e0388abb15ca0c643fc40d980be036457381431576069454f82af02b21fbc5654159a59e2b7c0ac8071228e1b3c3ab86d50dc619d420b91d90cee1b648cf854706fe2b7c07583e50781069657280d915ce017c03881431576451c36a872b146e0ad432d8adf15960f940b7904d05c62b620acc16f15b1050e0a1906102860364573805f056e2a7c57282c526be2b2a0a1d34b01b22b9c56f805f15ca28dc39186c10e4e1d9435d86690c12050c54f91df06ca50640ed84ab00b2083c50a4143836a416206cc07115ca050c56f80d915964d7c0dd8abb063222ba06ccae500be01c407980d9153e0acc0ac86690da2156408240d995ca017c1758abb0702105456c812515ca017c0a18adf0c36036403885ad0332139c0ea88af142a0ae464882a9151a076c3b790730d9a0bac55d82b50ab1050e0a18ae482b30acc200414380e24d2439786d720ce04161758aba81b3017c0388585153e2b9408882b305d62aec2ac86d10cd2214456580d90eba2b7a06cc1bb123622ba038c15915be01c402d82b920c20f74572815915be01c402d82b920c22aec4a082b503520f9c9058c9103ce12ac5699041040d01c6038805b0d96250454f805b05ee2b92038c941020a017c0ac8adf20c22aec54f8707055e050c56580f3019610043f7871307d600e4624866715ce009433880d900e2124c56c414382b22b7c8308abb055e017c0a18ad307ca0fea0a1c15915be418455d81a315ca0ddc55d8611055e22bc79e903d244213740a18ac2820b069408241b78b3a0a3a0d2c15925b904160ac8adf20c23cf44578abb153e250415781a905ea2b9c30581b700222b940d28acb020a0b7c55583150e621b340ed86c1193e31b410986592222134c2058ad8834b056456f90611576250415781a905ea2b9c305854f00c204620accae502b2017c174841b157505660ac88af00822a344a081a504de0c343d282eb04ca2b9c3548e65083a18f439387230e4a1aec360867105ae2aac89e90b70bee479411a80ed23be2782137c159115e010455d846f15c906d6133826f23ca2aaa0acc941036a056420e841115ce2b641438abb05624d32143c159083a0a1a0acc0b102b2202c4038ae517421cbc36b83d526c22aea0dacacb0832016c0da82ad0db21b2a0dacacb15ca10644a081ab088206d42378abb1016201c17482d705d6017c55584f315cd11be186934d1e7a0ad422741b595ca)))) (q (q (q (ReplayFast.packedGroup 6 0x130c1bb800d1f7240049f68079000d022e172800d005300a4142837a80530db400680b1000235b47d08dfd00520fec045922f1f720d24051820c811701ec7da8fbb01960584048808a81474efc7cc408f9f663d3c2898fb4810f18541f38abc810b12d417240838ab63baa03cc3bd07e101c610882e480cf144c0544065818e0942028c48d07a5013603c869f257d01063a1888a804b162453b8082802b11dc099400d802a0034118401586f201340388041002a009425a9030804b0de4026804106ee005429d80710c26113c0d584450e4e1b7c02c8350802b0de4026807100b2007c1bb80250862180c02884b50bca01042c4920f06da0034033801515162b0450d833506662b4460a8f3107c1005600f8589004a483c21885e3010a0de4026807100b2030c1bb860300a212d42f282eb00820db40068067018201944a2892f126e24cc2d28a1b066a0ccc49d8c150b320f8c00a808706fe24f4221805e810b003400f80c1018614240a6835e80cb0de4026807100b20ddc01284310c06014425a9135268d01461bc894315c24d1c39383850dbe035c1a8404d86f20364006802506ee0db402682eb0afe10c430180510a0e2ba4547881112862b8456281b3268e12cc39182e905ae41cc36086f100be2ab465686b7027e0ecc022825480a30ddc0f385890162467418b83f100a212d47c08f5103620ef47bc82a3042901461bc80d8809b0de406c83790b1200341bb8025009a0db40f3801f00ca019c061920f244624548bd84a30c2609f4277805112862b149a381ab013a046c3918ad520e6407c1b04051a33a0d1c440942d0621013618d8f50804b003400f8231074e0ddc156814706f2036406087cf049a016407f8311004a113c29d8613256a0ae41ae4025833a0f6c55c92250e760672006c1cd003e0304061858900b20de41bb800d004a038480c80850bd6042c028804d008201c404782f505d6439c5e3853b089e029c373408f801a0de4026807100820ddc01280c3003e073406080e1203217ac028806500ce16241148c2b084e023c50083b9285901360e6802505e2007c06180c101c2406410e800d05ce054411183770bd602141b682f30099023e51c8330809b007c04780510216030c06080e103ce019c2c4805906f202c43118131009a073c156812d07b206642dd838d064e028c280815c814730ac25a84de809b194c65e82890542457a012c04d05ce013400f82eb004a162403381cd00ca20bc006837706f201c461582e9140101360128589009a007c03381cd00ca20bc006837706f2028c17a82f3008201c429d8bc707f6029e615841104e209f2051c025003e019c0e68065105e00341bb80a3014e0102051c025003e019c0e68065105e00341bb83790146029c03b40a381be0034012801f00ce0734032882f06ee0de4053853b08b6028a06fc00d003e00942c48067039a0194417837706f2037c038853b01d22adc2078c2a81bf00941bb801f00ce0734032882f014f0bc40ec404d803e0734061804d021e1172026c04d05e6029a026c01f004a019c0e68065105e0ddc0ec4025839a0ddc06180c1003e019c1b6804d243e0ca401283a700ca20bc1de942f014e0bcc15683ef19920b7406f821f043a235a06fc00d06ee084c00f837901be057498d8b7f13b618ec5a7415d86f22d045d98b7705ee07ba06fc37704260c44006858900b20de405880df0ffa30dc0f78249227a1b1436086690d9a04dc0ea870e81bf184c7eb931b0e4a1e6c3ab85b50a2612d42e18b80814f1f3c1d382ad001a0ddc06080c300b20de402080710a76113c309912702160912012d21f077a073400f806500ce030c060836d009a00341bb81e70b120de4329911907de3324012802105124d5413c8469014d00960f3801f00ca019c06080c301be0092053c1fd18b20102006c37700aa0fc4006805503da029c2c481e7108602c41d18329077a23741ef8f291035029e00f8377039a030406180a6801b0ddc0e6801f0182030c00680a781c240642f5805500a30ec4028400d8b12194c1b6837703ce007c032806701620154006833107d2117c2ed81fd0466029c01a828c801b210c1d18329077a003446e881b04ea4b0c34586610c9a05749fc917502fa3d9a0aecde31bd2065c6f2404d82ba01320f3c1e7003e019c2b3913a83df0de455241e7803e019403380c30b1245ac90191cf06ee0a14907942d105e07662c4837901620c9c1ce8cf083ab4c6c3b083ad176906960d28af3191206945a741ad864a18a20becfdb1f3a27547f241799ada35ac68a8d670e9a34d20bac0a901b205d41738b6282eb07645cd897d02f22e3c17e826513ce075430882670da21b543b2817527320bcc25581ad173905e617e81d511d209944f3897d1736184413386d10daa1b3433487650d82079c2de8175035a05f40bc80eb098905f62558b9b0a8e3114241834503de2cda0bcc26513ce0a2416e817882eb0754474826513ce068413182b9166e04440ba817c84cf18440ea88e904ca279c0d0831484cb25f40ea82e916c623a45cd831905e246d211fd10d03c5079e1798b9c83ab03640f389e703aa2e7416e8b5506ee26e45ca41e785e203620bcc26723ca2d520bac8e90132037404d8b8321ae084c8cb81db22ee2d540bc8175107e21040f389e7047e2d8c15e906105de) (ReplayFast.packedGroup 6 0x76612e830883af171428841b1867605420d1c06105b5003e23f90cf001e4412057ca43015d065670f8eeb20023fec3a68fde83272f3c4fd4187837e065209bc9b9104903e602d80f905ce0c049bf805b01f20b9c17981d706221f343e4819321de061a07cc05b05ce061c0c980f9026e095c02d82f314ad064e02d82e705e2088a0c3c05b05ce016c16e819281f3016c173813705ca096c05482570faa1f4448f8cd701f104de02d82e705e20bcc09b8331068104de02d82e706020dbc0ec809d09ea0c4408a84ab05e2088c16e8193027e0bcc0eb85a504a2068c1728611030e0cc41ae865b076a1b4436a86cd0362098c3b2924704724e64085856d026e171c1f283f7093a07ea07cc37501f108e62d283030d820c7c11c913c8447265c4cd825704a9075e52b8a2d04ae050a0c9ca3b143a095c11141378f7a099a099ca4d04ba099a098c1310151005e00b85788263095412e899a8197064c06540c9860602641ac40bf8a06488a010c0392302008405f40c78266031c12682b3026203241ba80fe81931db42ba84b50fd5031e126872f026206e49a480c8804b06e409881330566093406386f90eda0f543688669022206a4308912f06ca03fc09b834902864c6c064861d06de00940eb86b703f90de62769252849b04c436b824d018e0f540dc424d85ce0932159c131056606e2000c2b901ca000422a806106f1006e4e889db12221cc44fe40018002006a058c00101610e2600084228083000402041a580020692068c00101a10b3e0008b86803300641674159800205621c3c001198107a600081e8870b0004217425f8002097a166c0010599061600081848703000421240d5800203520dfc001037d03e600080f8826b000409a40fd800203f21a5c00106950456000811486ff00043c941b5800206d21bec00118c10dee00092ae81b7000406d43798002149a1bbc00108690dc600085e886db00044df43678002232a10cc00104310d7e00084f686bb00046214345800230f21a0c0010f950cfe0008ba8866b0004567433180021552193c0011e790c86000940e863b00048b0431b80024f1218cc001261d0c4600093848603000451442fd8032159217ac00111990bb6000917285c7000485242df80022362161c001177d0ac600088f8854700642ec42a180022d5a14cc00126890a3600093068517000482a41238032048a143c00106f909f6000886284f300044354275800222da138c0010f1509be000878884d70004441426780022242132c0011109098e000888684ab000443842518002222a126c001116509260008856848b0004451422b80022352114c00111a5088e0008888843f000442e4215800222fa107c00110e90836000889c8407000445a41fd8002231a0f7c0011171079e00088c083b3000444641d78002239a0eac00111c9073600088608373000443741b3800223c20d8c001111d06ae00088ec833b000447541998002237a0c7c0011129061e000885482fb000445e4167800221620b1c00111890576000886882a30004432414d8002216a0a3c00110d9050e000889a82670004468413180022402096c00110ed046e000887c82330004429410f8002233a082c00111f903fe00088fe81d3000446140e18002217a06fc00111c1032600088fa818f000447140c58002219a00cc0010031030e73f8e2102c23ff2033c06714e217ec53640c18002468205ec513284502c62db819d175e0f145e2822b26921ca432a8118814f0c0405e40a59efe3e042e58f788147313c67340a18002058a04fc01f0002063a048c00127c101be1bc806f0006108a01fc03f0192189203cc873120500a627586a0804b000c862400582c20eac002872c801b1204082400783ae00061bb802900f200040148377001a4b943a0805f000e0e9c0bd93ed0be6166a003c00d06f2001c1128090800f0ddc058805b0b360f7c1758cde800308c400689df25ca084c014800706ee0de4058800105e60094054809f05ba028420383b1070620e41ef40a194da2904538863b133d027e01287a680030bcc0038379016200041ef80250152144c26185b4804b02441708024812300a41bb800d27da17ca000c3f3001a277c014837706f20c8419483bb00ce00044d0406787e6468c2fd8411134d00a601483a7055a001c1bb837901620244261832700ce145a048c00d02ce00a601483fa81173f8c7ff8e230e9a3bba014c029001a0844006802906f212144d04029805200345b7834e80530db40068379005206e4101905b25ca2cf406285e5013e0aa4170821106e20a642df4029801a0de40148485280e0b0c1708b3d11e500a61bc80b100524bbc042832680530034108400786da003400382ad0052022c05080910946207a048c00d012102860458029000e0ab41b6800d06f206e4101905b167a03142f280a101460f8425182ad10260b9c40140a3801a4b9459e81b9011600a4052881e8117022c0148007055a0db41bb800d06f20fbc1f883b10bb62cf4048820320b6179479893bf041e02a460f82e51332450c5194091855a08443b3408b86ee0034045807913bd022e0458029000e0ab400680910286459418e4091801a45ac4ef408b80520ddc05883f11dda40047f081871c4100a600687a7090a001c15683791341001e006802901160de405484b506f2)) (q (ReplayFast.packedGroup 6 0x10e7be8d551cb605547b540358002034200ccead003237a2015c74d1ecd008e0008286804300040984015804634f40108ef5061e0052011c08d24063bcc5948ef11dea144c6dc80970f9e0a0c06d837b1d1e081471f84291d9a00ec0e2832300460ec477086331dad008e0008ef302ea03bc76b4021800234f400a922f1c7e00ac24281071b723bcc1138ed719ce01ec01180a30c8a191c1ad85bd205a18bc0558287213a3b3422383f30086018c0978ec102f608c4169828f05a20a6a00acef11dae36e400a8ef280270004261400b80160024009916b00333d9c3a68f7c802749f46f4400b801215ac91780eb0016172c63f8ddd1ec60e841418f48801711f42b590150d0640b46aa8f791ec2378c06787d30f3e33441ab81a10282059433786f10d0100260048d59000a00d47ba40099bce00148b58f831d563dd49178f7f06923d740c68f7b1eca3db4004827f1e8900261d2924f01a617c434140059d56001472f80031ab200ac1428f830e5a1a2c3268de71ef60e647b240059eea397c0018d591ea604bc75580091efe07841a48f5d1bce3dec11d800502c23db47c1806501e90026000822500073dd40468eab03c2397c90183891f063dec6f383ab02c24a7c13d8f4480030dd4029800300160d841f7801300020024172801905e608c416e82f1042600844f8833100f2047c20e822e8033014c001800b06c20dd400081348027014c1ba800105ce04d2005c00100de004c352800b1f4a00041ba82e704620b7417882130032008651a931b0441004e029800906ea000400982e705e60b7417880732562207409b899c8027014c00080f7069d000e05a800906ea000417091eb06d64efc00181f3024203e4057400385c20dac9df800900a647ac3528013016a0bc411882f300160dd40008003004203e40fc846719ee04248c8806680430874010859305120cb4139811c816b004c17380010ece000480d80530012142c0bc82e10596045405c82f880270dd40008013016a4bac95640b58002004c0fb805327e60c7498c80c8802700040298009069e0dd4009861f20da0dac09a8181277e211a005c001003e002c05a8499093a0c3c029800105aa0b9c14082a50625006641292b1103a18ec4ce401386ea00042cd400b80320dac35280010a160454005801280330bf43df4013a276004c8fd8375049616e4202834307e20062005c05306ea00042b383bb076e002c20282f100ce08d200cc37500022a4c1cf801880a7000402982bf00020b9c037c31d00dd014e15b82ad06ea000405d836b01864ab417882f300a6019c1c180f90726053c1958329052d030e05d8375056e073c156800104f645641f7822f066902ee17081cf053a0a7c1b593bf050a0a0c6ca83750a163cc45498083103e1f6c62f40af9e62354a005c001001501ce07b83fa80df000402d837505ca09ac509860f07f20f3a029cbed00a609043058a5d124e2eac0c7405394a2247c0d182508033142c6c28d1b1ae61e7c69d40098002007a001cad7000304340018053001200041ba80530032039427e83ff06ea000c8f5806f1e620fbc1f8832b024501be00180c30b81014e00084fd03060dea00cc0bb0a16006423b8053069201cc68940539bb63a7c86786870d1e189c7ab401981760bec6ac4001817601bc00080191ab202bc17d401980a602ec000806f0a16006403983491eae1e7c74f40739aa21e7c6994053800201bc05d8d13069202bc6ed400180de10b4000801980de02ba004ca43041500061ba82ad00de000c8f586a5041627d49c480190a46180c00085c11e620fc41f783d10216062402983bd25520c6c20483810ffe2434030911c80030dd4000806f04620064001820b0d4a02ec285824f031206048d5843708ce0bc4142828305ba33dc4f7812700e6464406183d10012045c12b80b90446350212bc7d3070230ea08bc4c91aed00266ca82570566321c08b80090d1202e422c87491a5235d43bb8d78856734dc1a48ec884af36543cf80150a8620a2061c0bb0006142c061424f800647ac05d850b1e62030e2ad881f08f6321c343868f0c4e1e3a037c375018601bc0008375000647ac1bd804902b20152061c375000647ac05d806f050609ec1bd8049049e05642638461050a103485689ef0746030c7748eed1d623bbc6db8e3d031705844e740c38176142c39080090d16388473f80c30315093e1458cf681770434001850b049e02ec12b879f200e01ec159800d22d613e474242b38006142c12780bb04ae1e7c803858b02c20a0c7424257849e02ec01880030a163f947f587db050a3fb205dc24f000602ec715850b1c22189c14187470a6e3692127c0031b76000c77b824f04ae000c28584cb1de234fc141890b1c8200bc91f88290c8a11d4670902d215a0edc5e58ee284af000c76c424f8006142c77b8ef11db201ec265828516523be42e584db0e8a19343c18ea88003000c00893f30001093622687de821b01bc21640ef8c4e279441480ef0e7d03263db8178801f172c0074097811a0e22007c3ab001d02261568c90809b107486887250eae19c439186c10e5e182417f91f323ca04fc8a485a50c7602242e7852b021a03241c880970099021e28580868497121c9f342458096364a111c24b049d00f6016803c82e305c412241fb89860dc20f1c2ff03c5) (ReplayFast.packedGroup 6 0xfb40098d8b079a2d6a078c04f01e240541f68683079a40847e981191b160d2480382010202002208cc7cf0006040678e838b036103c60278141001102b61d583a91fed01b606c8197021a085c03b402180460474010811b026a196c08a404185e20362011c0a900da008c52b804f14a209440d78101066601048a240238046094405482e5015a293448f91d306d22922056c02304a202a4172806d0026247c020801f26ce360c51883e51496153c1558d908047294405482e500da09443248a1f141206bc2de80f11f82139c01180ad21ae1de410982f1044103c650480f105e2266a078ca5101520b9403682510c9228240d785bd03021c943ab86710e461f5401482dd147500a620e84d9005218ec0788582809b04fc303841d00990406128843b003619240b88a1e81eb0ae4575408b81164012070cd8d02c2348a062c06112e64bd44bb409d92fe01840ce408986d22c2a040c125010202240dc4081828e03d40708615024e0d2c04080c50232092404e830b228e4edc8ad8105022a05341568cc7192245ec0e68151043613b4080821e813b049c08c80e1010203142d18147069602742a78773079227a40a88105023e045204ec081018a049c08c8411082e057402781b881130bcc1244081849203d409d81b90c0e02240b384ef07e6049c08c826f04e204f40ae82e701c20d2c08291472226190c36a86cd09b2135c37b90730d820da40e6809d22aa455c04082dd229e087c2cf83b30a5a0b1a09ec089027606e4173812702320384082941c8277049c08c804f06da057407a808902ce13bc1778147020a0d1a044c08905e606e2044c089027605741b481cd024e046407a814706f21d5436b914705ce0382044c0f5027605741b481cd09da181c0a3808902a205a4080c57305fe16941a9833d0dea1c341e54089828e04ec0ae8127023205bc13e841f0a9e0b9c070834b022a04f40808089029905a616e821e8277049c08c82dd1372087a093c2f1049104961738248823f0ab464882e28203336c60b40ed896a181c62583d50bbe1b4c5548ca0809b013407690b2814b096c27786a70ea61dbc052851c81e315c42b786a0809b43443928671035e013407890b680531b0430991490b4a47948f983b30c761734843852b0051037e25684eb21d1005e8508173002e0a22067c05b024d01a6080813b03d2037c4b981a700d22d4408f8b810b4a033c303836916ba13b404d82ff02d243b42a886f502260d4c5b6856d024905a608080df12e6069c08f8b8106d22d7404d806916a20bfc1f988371066033c88489dd02d22d940b78b6d02260d548724169813613b40d385a50c0e107c07985d102d244048c284d709b2152c33786730102133c378874f04b6453c28e41e98202037c4b981a700d22d4408f8b810b4a033c303836916ba026c17f8b31022207a45b6816f16ca07ac1c8866f221244044ee41eb80d22d4409f89dd05e22af20f4c4ed0136104c09dc13b0815040606f836916ba026c0678101166207a40b7940916d907a606f836916ba026c4b9806916a204045988abd00c2069c5b281e905e227720f4c13f01e60f5a080c5ed12e60da45ae810116da04964b982e50572049406f809b055232440ed80fd160a28f42a041018bde17b406f81a70136018408082e5109603f4156917c823f0bcc55e406985ba2af2029c5cb006609dc22c80688057010c08f805305ee00aa0c5c47d0315071e10382b9018d06ae0d5817516ce4bd45c240a589564eb2005c0a5001502166938d551a66003c689401b810a02a2000c001003506d600083be834b00040d24175800205d2054c0010151035e00080d68363000416741a3800206c206cc00101b10666000838680ef000403b4197800207a20c6c00107090626000832e830b000412f4181800208da0bcc00104b105c600082cc82cb00040c2415580024e1a06ac00101a9053e0008170828300041bf4137800206d209ac00106f904c60008376824f00040fd406d800201b2091c00106bd04860008c52823f00041a2411d800207aa08dc00105b1045e0008326822b0004190410d80020c62085c00105e9042600082ec820f000416f410580020b0a07fc001056103f600082a081ef000434940f5800209e2077c001045503a60008b0281cf00044a940e580022c5a069c00103310346000811a819f00045be40cb80022d3a064c00112bd030e0008b1e8177000408240b5800203fa057c00101d1028e0008af6811f00045d2407980022c62039c001138d01c60008aee80df00045a3406780022062032c001102d018e000897080a700044c8404380022dfa015c001169100760008b2080173aa46f2800917f23d8a003c38900a6018c00380091f0237940058f79001e3972003c00100a6018c10880a90056002400580070b1e0c5c065800f011d001e02980630056002c0038dd91bc6065c6cb400780a611ec031856b00164054343868f0d0640b401580651e9e0424021801d1ec20da400340658b961dd422c863080c74674038402b80a637a47be802b0011014e7528ea91d3a3ab42c784791b5a3a9c0298ea3076200242e58ea100c638cc94e802f07560a442288e9b0eb2039c81681c680c7063404f936880a73aa47538dad1d3a3ab42c78479074a014c05083bd013e03f469940539d5a38cc3f890c30c01))) (q (q (ReplayFast.packedGroup 6 0x252c089804500b9010e1d18041003a00a402780e903de2c149d9804315fe2b1c3b5866b129601760d3806126f1010e00e8a8305e200740f789c1034203a458284b50052013c1d193b300822c1c3038043129601849b3813915d60ab49cd905916d20192022c665008a026c1b14041803a252c02080dd003a2a0c07982f11381013600e81ef01d2010c9b380f48083007458281ef129603a4014804107ca2bfc8e9804586d22bea020c011003a2c1454180e905e2270425a8ffb02c2387a014c0410052010400e804500be2c1a022c04d008300740318b00803b0074020805d12a10076020808100e20072020c01d008201d402781fd037a2c8a020c05d003a01cc00e8041008a010400e834d04ba06a430a81bd222a0222022c1bd151e0bc44e44041841a058c02080dd0cb60112020c163056a007403c88790daa1b3c36986750eae1d3c03e8505008101f603e820f02c6007430a8417037650448cf91a5005e0de49cb407d85e2083203cc16300f2058c15a804305ee0fec15c820280f30c341f28505020d01d600e805d00e701cc0de81e680e72c6c02ec05f00b901c697a807e808305f40b78214803b010400e804f00be01e2020c071008201ca038c0e700ea01c4157915b0da219a4057891b018501d603e802900f2039c03a80dd0cb6030a03ac0e7015e018406182b5169601d41fd407d8572010a031c07d0119017602e8062811b0134033895080ff0da44a6407d80fa01341758b23163a07f400e804320c20aec9b38af080fb019c01482e7151501d61f280e480cf4dbc0214065929209d4051806515e606f457c406585ce2a02031c0291645017e02f82eb05e62a0a02fc05f05e62a3a02fc30d00be0414879405f861a1d74179811680bb01340148b0702461d744ab404d85ce0bac548802980520834014816305ce07bc04082b5259e0116178820e805300a41748045160a165c061404580ba011454182f10051011602680290eba011202ec2e90051013601482e905e2045a014c02913920134173805e809b01cc4e08c7d0eba241a014c029009a0174a0e80e880bb01340318029083a43442bd87230e4a205458286c10eae037c02e8f3680c703642bd8a8280bb107430485a50b0618ec3d491e50b9e17344ec404d85ae0b9c547805d125e1fb43f4804d15010176032806701ce335c05140298052045c4dc82dd034900a60d785bd08760b9c0cc80d9125e1fb451b82d70e461c945408b8d0ce21d5c014404585e224ba021c04300460114513826501520da497a8a20808b03e4021802305ca1d7448c404385ce280a01cc01b0026355a01ac0d101de02d451580d2802300440218039006a004c022929300ab01dc15c807d021900d60218039002200d402a4043890a02340aa82dd055a121407b82d300260b9c00884ab05e20bcc11882b90426011402e85b309ca03f409181a5026e0414021810a80bb0b84173848501ee0ab4255805d00ea041408781a30192465c129806312ce0254a044075895601d401280d506ce312c3f5822923b604b202ec2e105ce121407b82ad01fa01bc489919704a6044404a805d00ea02eca0481d480eb00440468061045901760d98b6d03b2023a022c01100a900666d38e190382389a008c08d002212140aa40118142004c15682e109560af417982b905ba00640088105232e244c06480eb12c216944ba401181420bcc00982bd090a04840db801901420b7400982bd0572066c178834b05e609ec16984890462084c05582ad061e0b84008808d0956011403083510dba1b9436086d70cda46a4081817700de0b241ea8b24808b36540e3807502d61dc40e480cd018a01147148dbf1b92348c7048e150b9211fc02e832310760ce401e82c10a5a08f403f812a808b03ec74a8ed303ea3b741918045028903ee23f93f909524dca062cfef1c5e1e1477d40758462084c6ca8075018a017407d8e271bda381c6d38dc71b7a384c06686910526093419183ab0902412401e81e281f7031c00a8e931da2390c75a8edb038a0c8c0b080cd0289031e24093730fa63f9c0b08e74818b350427094031a4101d66ca847d0b96005403a8d1d0fa635d203ac1d10d0618f4810805d00ea383c6e28da31bd620ec0f2826925b501d623e87d302da4dcc7398f8700ea04a411f92da8033028416e801305720bcc15e82d3093202ac156830f0022121404684ab000a048400c8085051e0a6c2ce874b06d2031403080c7218e172c72d8f610f0a378a062c08101d603140b240eb8192018c4b389590c1a13b40af40c981022fd407d80c8808744f46458042814305ec01c407d832e0bdc0a74039890a02340aa401185c202343fa8012800f48bc00380eb0142045c008805b0072482c03681db00fa082a050c00701d6016c15e922f014103ae1738119050603ac08dc21105c2081a08cc283012d043e040895904ba0322037cb3100de097408740438aea0d943f588450c0a010a075c00701d6040601181010236045422d818e81d7008c003811b003603ac08a8aaf009e040413383e505e20082080c25d0151027e141809e800f48bc141927d000d02fe8798022815b0184054829907b6063a00bc3ab1c4e00bc05680eb009e151c1138ef30202005c1448fb5079a072c7e9814b20c202fc16e819105c2401c1a480971b15040607882bd132a) (ReplayFast.packedGroup 6 0xda403c80010046144c00c4001805600040da931b0c76032a005c00b050a0e22005c389003a09ec031840d0116007c002804d001600fa00ec2e700b2009c17982f105ba0a2c1c482ad057207fc13d821906f6036c010803b008e012403a85f50bde056400e806500c200dc0178018803b0b7417882f305ce0ae401382ad004201c41a5827b030e00540128157003a00b41d58771009601b40a98033019a00bc0d6402d835605d425a8038804b0ae4173802700f605ac03380250b9600aa013c027050a0144013800900be011413d802f00b6002c02e402787120842006c00d005a0d2401383ab006d00b601e83ab0059003604e8175096a0032014c043008205244158030804308cc010401d8052007201cc0390039000e00190c680fb000c04140158006005203dc003060d01e600189ac80ef08cc09b407583060072039d20b003901c68cb801c80df08cc146406d80063a52034c2470039019e0018e4280cb000c77b4063800638f2030c0031b75017e0018e3280bb000c753405b80063a6a029c0031d3901460018eac809b000c758404b800636fa022c0031b59010e0018d0c8083000c69b403f80063ba201ec0031c6d00de0018e408067000c76e4031800634e2016c0031da5009e0018ef8804b000c71f400f80063434007842a8047000c7218ef31dca36f43d18eda803f000c776400d80063bdc485800d13d5006e0018019069226346d88ed31d5e002c71b4019800636ec7208ef91d66002c778400f8006350c2e58d3c801b000c071400b8756062a002cdb70007004c0028003023500161418011000600140058d8f28161a2c3308d31006600346b180cd1a420a1412280311b15002e00280110006002c69780030022347c1428d91001e3622005c243000a0044001820b03b60ae415e82ad050a002c06b851305e20bcc11882dd069600040158213006a144c343868f08fe0034001801901c2172c68e8d5f072e056c05980cd0a9e008c90340199a5a02f40b5400b800602146ad4005805a07443458661002200340058285000a00dc7c74005850a11ec0058005003202e406387d31fdd006600580110006082c7178e21003235749ba400b850a004400d800b003e389405c85b4803f000c142801b001600b40e8868b0c9a004410581db003e00442a680531c59002e008800a803f0a1415c82bd1b4a05ac72e806d0172172c179802480370a1401681d10d0a18ac15c82bd0006007c02080270a26035c179823105ba00ac109801b1a8a02e422b8e0f107612bc0b2402788fe00b40e88683205a18f400681c31bc63df47a18c951ec214ac96d80cd064a1f4c3cf858b00f6334401e883b03ae13a405b815b007e009a020ce5b1b462f24739401f850a00b40e886870d1e1a2c326801f0082153406b8513050a0ae415e82f30056172c9748e148083014c7b3874d1bd1007e0b5801f0e9a02f4021403780223a14715900b019a401c018c3ab2419009e2d3805080471a243a486830c7a14ac13689e10222029c0f180f30a5d007e0018d9502d6368c9368d9c801b004c00881dd0007004404f80970026004402c81cf057a003400b81e103a61a0c142827b0005005e06c8077021a065c0a784b50529003606d8037012e004c15e81ff039e0ab4008805905e20864145837b05e60a1413d803b05ba00340e986830d0e1a3c0018017003e008411983050bea179c2f782a3089605fc20580270736022c011819508b2486c3854027846600341bd803b0432036c01b8329052e1494011c495081a0ce40138f1a80430d2c00e8105021603f409b8123034a04442ba8605047218da00fc1710041005e04b801301b60a1413d8011001a074c34180030d0e1ab431e81cf057a0b740cd837b008e0124179823105160864178834b006e07fc1568059030e06fc0ab81f1003e00c41f68041032608cc18284e7002e05d401582610072153c19b8c1702d61dc42ba8c2e802f007c06d82ad00b2005c289851506a21b9437086d70ed20c5403481310126434c59940178466004c0e98683204207fc15680590096008c00b803302f206ac09880f101da00e2018c32907620e4c20282972835000e0ff800303da00c4021832509961d3403d8f011cb63d0c0ef8f7c808739547b0800f1ecd0106082810b01fa04dc09182c5021100e6489806900de0dcc3b0402986520ec40cf40239c96459c737402181fe048c09b89b90349007e1bd804917a2056200dc2ad05e60bc401a4013804200a4010801305ce016a009c041003e0b94009801b00723dcc056812f000e3972010c041004606a405482e5056a0134021802100b9010e178826a80430b94021804d02860104011801b00be09ac15a8045035202a412a80210ec2495c7c286cd05ba04cc13186c1031a0f948cd913d0426127a02fc04100460b9415a81a9015203e402ec73b244901361728041004606f405440458082008c0548101008a063c0de82e4808b008c3ae82e480870bcc0674041922e0b9c0208927022a02fa020c91705ca02a4027892d0c0e0204020801d0052008c15386d30e9e1d7a020c02900460104027892d010202a416e82f1123a240c2d291b30426435c97a892080830454014c18920c100760148067003a010c06e802900822bfc58283e5129603a40f79367009a2bac1b489ba808300740f780290082)) (q (ReplayFast.packedGroup 3 0x1cc91140058002036403780530412076c00080d900de021c19f80a50132195c3518541128500060098005000200441418001000e0e2403e4005800a015c00082830182046a002c0010506024410340018022002c013800100fa082c10882b9107a084c9df835b05ba007c15e82ad032a0a1417882f313de144c01a80050172003a000c00b04220af415c82ad0416009c178828505e609ec118806b002a06fc01282dd0242000400c8069003611240068028803736541d183b10046006c01440199b2a008403b801b02c24dda000c00b042208c4109820b05ba09ec1798d95050a0bc40ed82bd05720ab40138d5d277e) (q (ReplayFast.packedGroup 1 0xe0098097023500060098001000a015400282b90002002415680b1009e06141428002800b00440028073000e08440008059002e014a003c001000a) (ReplayFast.packedGroup 0 0x400182bd0025)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29023 : (runProg 6 (evenMask 217) (s29023,get4 s29023 0) p29023).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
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
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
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
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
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
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 40] [30] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6385 := (m.poolC false [23, 45] [30] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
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
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h36 h44 h76 h82 h88 h90 h94 h98 h100 h102 h104 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u34 := (R u98 Z1712 98)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u104 (R u102 (R u98 Z1951 98) 102) 104)
  have u110 := (R u104 (R u102 (R u98 Z1961 98) 102) 104)
  have u118 := (R u104 (R u102 (R u98 Z1962 98) 102) 104)
  have u70 := (R u104 (R u102 (R u98 Z1963 98) 102) 104)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s29023 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4290 u22 22),(R (R Z7846 u44 44) u118 118),(R u1 Z3 1)⟩,⟨Z1005,(R Z5192 u124 124),Z1005,Z1005⟩,⟨Z2319,(R (R Z6086 u70 70) u110 110),Z2319,Z2319⟩,⟨(R u127 Z3263 127),(R Z7003 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4767,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z5315 u22 22),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u49 Z2550 49),(R Z6263 u101 101),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3467,(R (R Z7168 u110 110) u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u90 Z495 90),(R Z4903 u124 124),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5460,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2847 127),(R Z6702 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3706,(R (R Z7316 u88 88) u110 110),Z3706,Z3706⟩⟩,⟨⟨(R u79 Z743 79),(R Z5044 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2084,(R Z5752 u124 124),Z2084,Z2084⟩,⟨(R u127 Z3061 127),(R (R Z6874 u44 44) u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3883,(R Z7565 u88 88),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4486,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1057,(R Z5214 u20 20),Z1057,Z1057⟩,⟨(R Z2369 u38 38),Z6120,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3300 127),(R (R (R Z7029 u44 44) u70 70) u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4787 u22 22),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1381,(R (R Z5350 u22 22) u124 124),Z1381,Z1381⟩,⟨(R u113 Z2633 113),(R Z6430 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3525,(R (R (R Z7207 u82 82) u88 88) u101 101),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4929 u20 20) u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1657 u88 88),Z5507,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u104 Z2902 104),(R (R Z6729 u70 70) u118 118),(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3756,(R Z7397 u118 118),Z3756,Z3756⟩⟩,⟨⟨(R u15 Z760 15),(R Z5069 u20 20),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2135 u97 97),Z5856,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u63 Z3126 63),(R (R Z6896 u44 44) u70 70),(R u63 Z3126 63),(R u63 Z3126 63)⟩,⟨Z4038,(R (R Z7665 u101 101) u118 118),Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4663,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1153,(R Z5253 u20 20),Z1153,Z1153⟩,⟨(R Z2477 u44 44),(R (R Z6178 u82 82) u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3355,(R Z7050 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R u104 Z386 104),Z4809,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1465,(R Z5393 u22 22),Z1465,Z1465⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R Z6612 u44 44) u101 101),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3589,(R (R Z7234 u82 82) u110 110),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4949 u22 22) u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1813 u97 97) u100 100),Z5647,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u113 Z2956 113),(R (R Z6762 u82 82) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3813,(R (R Z7496 u44 44) u88 88),Z3813,Z3813⟩⟩,⟨⟨Z811,Z5091,Z811,Z811⟩,⟨(R Z2185 u110 110),(R Z5962 u82 82),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3183,(R Z6920 u70 70),Z3183,Z3183⟩,⟨Z4186,(R (R Z7774 u101 101) u118 118),Z4186,Z4186⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4743 u76 76),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R (R Z1204 u20 20) u22 22),(R (R Z5290 u20 20) u124 124),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R u113 Z2526 113),(R (R Z6214 u44 44) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3418,(R Z7094 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z447 65),(R Z4857 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 (R u90 Z1533 90) 94),(R (R Z5413 u22 22) u124 124),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6670,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3656,(R (R Z7279 u82 82) u110 110),Z3656,Z3656⟩⟩,⟨⟨Z689,(R Z4991 u76 76),Z689,Z689⟩,⟨(R Z2001 u40 40),Z5734,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u90 Z3001 90),Z6815,(R u90 Z3001 90),(R u90 Z3001 90)⟩,⟨Z3854,(R (R (R Z7542 u88 88) u101 101) u110 110),Z3854,Z3854⟩⟩,⟨⟨(R Z939 u20 20),Z5167,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2240,(R Z6032 u70 70),Z2240,Z2240⟩,⟨(R u63 Z3247 63),(R (R (R Z6954 u44 44) u70 70) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩,⟨(R Z4243 u20 20),(R (R (R Z7810 u44 44) u101 101) u118 118),(R Z4243 u20 20),(R Z4243 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4302 u22 22),(R (R Z7851 u110 110) u118 118),(R u1 Z7 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5197 u20 20) u22 22),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2344 u110 110),(R Z6091 u70 70),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3267 63),(R Z7008 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z249,(R Z4772 u20 20),Z249,Z249⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5321 u22 22),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2594,(R Z6352 u88 88),Z2594,Z2594⟩,⟨Z3493,(R (R Z7174 u82 82) u88 88),Z3493,Z3493⟩⟩,⟨⟨(R Z507 u76 76),(R Z4910 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5481,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2855,(R Z6712 u118 118),Z2855,Z2855⟩,⟨Z3719,(R Z7365 u44 44),Z3719,Z3719⟩⟩,⟨⟨(R u79 Z747 79),(R Z5051 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2107,Z5831,Z2107,Z2107⟩,⟨Z3073,(R Z6878 u110 110),Z3073,Z3073⟩,⟨(R Z3973 u76 76),(R Z7611 u101 101),(R Z3973 u76 76),(R Z3973 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4522,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1071,(R Z5219 u20 20),Z1071,Z1071⟩,⟨Z2401,Z6148,Z2401,Z2401⟩,⟨Z3319,(R (R Z7033 u70 70) u110 110),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z343 79),(R Z4793 u22 22),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1392,(R Z5359 u22 22),Z1392,Z1392⟩,⟨Z2645,Z6448,Z2645,Z2645⟩,⟨Z3545,(R (R Z7212 u82 82) u88 88),Z3545,Z3545⟩⟩,⟨⟨Z567,(R (R Z4934 u20 20) u76 76),Z567,Z567⟩,⟨(R u102 (R u98 Z1755 98) 102),Z5602,(R u102 (R u98 Z1755 98) 102),(R u102 (R u98 Z1755 98) 102)⟩,⟨(R u49 Z2920 49),(R Z6740 u101 101),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3761,(R Z7429 u44 44),Z3761,Z3761⟩⟩,⟨⟨(R u15 Z764 15),(R Z5073 u22 22),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2146,Z5863,Z2146,Z2146⟩,⟨(R u127 Z3151 127),(R Z6900 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨(R (R Z4059 u22 22) u76 76),(R Z7676 u118 118),(R (R Z4059 u22 22) u76 76),(R (R Z4059 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4706,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1168,(R Z5260 u20 20),Z1168,Z1168⟩,⟨(R u104 Z2498 104),(R Z6186 u82 82),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3375,(R Z7064 u110 110),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z408 1),Z4827,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1471 u30 30),(R Z5399 u22 22),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2705 49),(R Z6618 u101 101),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3596,(R (R Z7257 u82 82) u101 101),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z646 79),(R Z4954 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u36 Z1828 36),Z5651,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2966,Z6787,Z2966,Z2966⟩,⟨Z3823,(R (R Z7504 u88 88) u101 101),Z3823,Z3823⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5100 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2212 u44 44),Z5994,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3191,(R Z6931 u70 70),Z3191,Z3191⟩,⟨(R Z4193 u20 20),(R (R Z7787 u44 44) u110 110),(R Z4193 u20 20),(R Z4193 u20 20)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4747 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1248,(R Z5297 u20 20),Z1248,Z1248⟩,⟨(R u113 Z2531 113),(R (R Z6219 u82 82) u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3434,(R Z7116 u118 118),Z3434,Z3434⟩⟩,⟨⟨Z455,Z4886,Z455,Z455⟩,⟨(R u94 (R u90 Z1538 90) 94),(R (R Z5417 u22 22) u124 124),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u63 Z2808 63),(R Z6680 u44 44),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3665,(R (R (R Z7283 u44 44) u82 82) u110 110),Z3665,Z3665⟩⟩,⟨⟨(R Z696 u30 30),(R Z5005 u76 76),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5739,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u90 Z3011 90),(R Z6824 u44 44),(R u90 Z3011 90),(R u90 Z3011 90)⟩,⟨Z3862,(R (R Z7552 u44 44) u88 88),Z3862,Z3862⟩⟩,⟨⟨Z949,(R Z5176 u124 124),Z949,Z949⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6038 u70 70),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u127 Z3251 127),(R (R Z6958 u70 70) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩,⟨(R Z4253 u22 22),(R (R Z7814 u101 101) u110 110),(R Z4253 u22 22),(R Z4253 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4307 u22 22) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5203 u20 20) u22 22),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2352,(R Z6098 u70 70),Z2352,Z2352⟩,⟨(R u63 Z3271 63),(R (R Z7013 u70 70) u101 101),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4778 u20 20),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1350,(R Z5326 u22 22),Z1350,Z1350⟩,⟨(R u49 Z2598 49),(R Z6380 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3500,(R Z7185 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z518 15),(R Z4918 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1624,Z5491,Z1624,Z1624⟩,⟨Z2870,(R Z6716 u70 70),Z2870,Z2870⟩,⟨Z3733,(R (R Z7373 u101 101) u110 110),Z3733,Z3733⟩⟩,⟨⟨(R u79 Z751 79),(R Z5055 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2113,Z5843,Z2113,Z2113⟩,⟨(R Z3092 u44 44),Z6882,(R Z3092 u44 44),(R Z3092 u44 44)⟩,⟨(R Z3985 u22 22),(R Z7632 u118 118),(R Z3985 u22 22),(R Z3985 u22 22)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4542,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R Z5236 u20 20),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6161 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3323,(R Z7037 u82 82),Z3323,Z3323⟩⟩,⟨⟨Z353,(R (R Z4797 u22 22) u124 124),Z353,Z353⟩,⟨Z1401,(R Z5365 u22 22),Z1401,Z1401⟩,⟨Z2658,(R Z6570 u101 101),Z2658,Z2658⟩,⟨Z3555,(R (R Z7222 u44 44) u82 82),Z3555,Z3555⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4939 u22 22) u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),(R Z5606 u124 124),(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨(R u49 Z2932 49),(R Z6746 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3765,(R Z7465 u101 101),Z3765,Z3765⟩⟩,⟨⟨(R u15 Z768 15),(R Z5080 u22 22),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u98 Z2164 98),(R Z5868 u124 124),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u127 Z3162 127),(R (R Z6908 u70 70) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨(R Z4125 u22 22),(R Z7681 u44 44),(R Z4125 u22 22),(R Z4125 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4726,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1179 u88 88),(R Z5264 u20 20),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u49 Z2511 49),(R Z6199 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3392,(R Z7083 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u1 Z421 1),Z4837,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u94 Z1482 94),(R Z5404 u22 22),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2739 113),(R Z6626 u101 101),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3616,(R (R Z7263 u82 82) u118 118),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z658 79),(R Z4962 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R (R u36 (R Z1844 u34 34) 36) u40 40) u44 44),(R Z5661 u124 124),(R (R (R u36 (R Z1844 u34 34) 36) u40 40) u44 44),(R (R (R u36 (R Z1844 u34 34) 36) u40 40) u44 44)⟩,⟨Z2986,(R (R Z6798 u88 88) u101 101),Z2986,Z2986⟩,⟨Z3830,(R Z7509 u88 88),Z3830,Z3830⟩⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z5124,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2219,(R Z6012 u44 44),Z2219,Z2219⟩,⟨(R Z3201 u30 30),(R Z6943 u70 70),(R Z3201 u30 30),(R Z3201 u30 30)⟩,⟨(R Z4209 u20 20),(R Z7791 u110 110),(R Z4209 u20 20),(R Z4209 u20 20)⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4751 u20 20),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u90 Z1264 90),(R Z5306 u20 20),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u113 Z2538 113),(R Z6223 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,(R (R Z7147 u44 44) u101 101),Z3452,Z3452⟩⟩,⟨⟨Z470,(R Z4892 u124 124),Z470,Z470⟩,⟨(R u94 (R u90 Z1543 90) 94),Z5442,(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R u63 Z2823 63),(R (R Z6684 u44 44) u118 118),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3680,(R (R Z7287 u82 82) u110 110),Z3680,Z3680⟩⟩,⟨⟨(R u15 Z726 15),(R Z5009 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z2065 104),Z5743,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z3023 63),(R Z6857 u101 101),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3868,(R (R (R Z7557 u44 44) u88 88) u110 110),Z3868,Z3868⟩⟩,⟨⟨Z953,Z5184,Z953,Z953⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R Z6070 u70 70) u101 101),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨(R u127 Z3255 127),(R Z6973 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩,⟨(R Z4262 u22 22),(R (R Z7833 u44 44) u110 110),(R Z4262 u22 22),(R Z4262 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4359,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1046 u22 22),(R (R Z5207 u20 20) u22 22),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2360,(R Z6103 u82 82),Z2360,Z2360⟩,⟨(R u127 Z3292 127),(R (R Z7025 u70 70) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4782 u20 20) u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1364,(R Z5345 u22 22),Z1364,Z1364⟩,⟨(R u113 Z2622 113),(R (R Z6394 u88 88) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3506,(R Z7199 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4922 u20 20) u76 76),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1631,Z5503,Z1631,Z1631⟩,⟨(R Z2880 u40 40),(R Z6725 u70 70),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3745,(R Z7389 u44 44),Z3745,Z3745⟩⟩,⟨⟨(R u79 Z755 79),(R Z5060 u20 20),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2130 u97 97),Z5849,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z3096 u44 44),(R Z6889 u70 70),(R Z3096 u44 44),(R Z3096 u44 44)⟩,⟨Z4002,(R Z7658 u118 118),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4550,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1133,(R Z5246 u20 20),Z1133,Z1133⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6166,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3328,(R (R Z7045 u82 82) u101 101),Z3328,Z3328⟩⟩,⟨⟨Z365,Z4802,Z365,Z365⟩,⟨(R u90 Z1422 90),(R Z5369 u22 22),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2680,(R Z6595 u118 118),Z2680,Z2680⟩,⟨Z3572,(R Z7229 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4945 u22 22) u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u36 Z1772 36),(R Z5636 u124 124),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2946 113),(R Z6758 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3773,(R (R Z7481 u44 44) u118 118),Z3773,Z3773⟩⟩,⟨⟨(R u79 Z792 79),(R Z5084 u22 22),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u98 Z2171 98),(R Z5872 u124 124),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u127 Z3166 127),(R (R (R Z6913 u70 70) u82 82) u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨Z4146,(R Z7685 u118 118),Z4146,Z4146⟩⟩⟩,⟨⟨⟨Z141,(R Z4736 u76 76),Z141,Z141⟩,⟨Z1191,(R Z5286 u20 20),Z1191,Z1191⟩,⟨(R u49 Z2518 49),(R (R Z6204 u82 82) u101 101),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3399,(R (R Z7090 u44 44) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u65 Z437 65),Z4853,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1528 94),(R Z5409 u22 22),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2764,(R Z6659 u110 110),Z2764,Z2764⟩,⟨Z3620,(R (R Z7269 u82 82) u101 101),Z3620,Z3620⟩⟩,⟨⟨Z671,(R Z4980 u76 76),Z671,Z671⟩,⟨(R Z1896 u38 38),Z5728,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2990 u26 26),(R (R Z6804 u88 88) u118 118),(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3842,(R (R Z7534 u44 44) u88 88),Z3842,Z3842⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5144,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2231,(R Z6022 u118 118),Z2231,Z2231⟩,⟨(R u63 Z3233 63),(R (R Z6947 u70 70) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩,⟨(R Z4230 u20 20),(R (R Z7803 u44 44) u101 101),(R Z4230 u20 20),(R Z4230 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4763,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1287,(R (R Z5310 u20 20) u124 124),Z1287,Z1287⟩,⟨(R u49 Z2543 49),(R Z6230 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3460,(R Z7158 u44 44),Z3460,Z3460⟩⟩,⟨⟨(R Z483 u26 26),Z4898,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u94 Z1550 94),(R Z5452 u124 124),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u127 Z2837 127),(R (R Z6694 u110 110) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3688,(R Z7291 u82 82),Z3688,Z3688⟩⟩,⟨⟨(R u15 Z732 15),(R Z5037 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5748 u124 124),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u63 Z3036 63),(R Z6862 u101 101),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3879,(R (R Z7561 u88 88) u110 110),Z3879,Z3879⟩⟩,⟨⟨Z966,(R Z5188 u124 124),Z966,Z966⟩,⟨Z2304,(R (R Z6081 u44 44) u70 70),Z2304,Z2304⟩,⟨(R u127 Z3259 127),(R (R Z6978 u70 70) u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩,⟨(R Z4271 u22 22),(R Z7842 u118 118),(R Z4271 u22 22),(R Z4271 u22 22)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4294 u22 22),(R Z7847 u44 44),(R u1 Z4 1)⟩,⟨Z1006,(R (R Z5193 u20 20) u22 22),Z1006,Z1006⟩,⟨Z2340,(R (R Z6087 u70 70) u110 110),Z2340,Z2340⟩,⟨Z3264,(R (R Z7004 u44 44) u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4768 u20 20) u22 22),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5316 u22 22),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u113 Z2569 113),(R Z6276 u44 44),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3488,(R Z7169 u110 110),Z3488,Z3488⟩⟩,⟨⟨Z503,(R (R Z4904 u20 20) u76 76),Z503,Z503⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5461,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2849 127),(R Z6703 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3708,(R Z7335 u101 101),Z3708,Z3708⟩⟩,⟨⟨(R u79 Z744 79),(R Z5047 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2102,Z5820,Z2102,Z2102⟩,⟨(R u127 Z3062 127),(R Z6875 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3884,(R (R Z7566 u88 88) u118 118),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4494,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1059,(R Z5215 u20 20),Z1059,Z1059⟩,⟨(R Z2370 u38 38),Z6136,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R Z3316 u124 124),(R (R Z7030 u44 44) u70 70),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4788 u22 22),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1388,(R Z5351 u22 22),Z1388,Z1388⟩,⟨(R u113 Z2634 113),(R Z6432 u44 44),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3536,(R (R Z7209 u82 82) u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4930 u20 20) u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5508 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6730 u70 70),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,⟨Z3758,(R (R Z7403 u88 88) u101 101),Z3758,Z3758⟩⟩,⟨⟨(R u15 Z761 15),(R Z5070 u20 20),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2136,(R Z5858 u124 124),Z2136,Z2136⟩,⟨(R u63 Z3127 63),(R (R Z6897 u70 70) u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨Z4046,(R Z7666 u101 101),Z4046,Z4046⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4678,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1154,(R Z5254 u20 20),Z1154,Z1154⟩,⟨(R Z2478 u40 40),(R (R Z6180 u82 82) u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3357,(R (R Z7051 u82 82) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u104 Z397 104),Z4810,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1466,(R Z5394 u22 22),Z1466,Z1466⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z6614 u101 101) u110 110),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3591,(R Z7235 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4950 u22 22) u76 76) u124 124),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z5648 u124 124),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u113 Z2958 113),(R Z6763 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3814,(R (R Z7497 u88 88) u110 110),Z3814,Z3814⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5095,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2189,(R Z5963 u82 82),Z2189,Z2189⟩,⟨Z3185,(R Z6926 u70 70),Z3185,Z3185⟩,⟨(R (R Z4189 u20 20) u22 22),(R Z7782 u44 44),(R (R Z4189 u20 20) u22 22),(R (R Z4189 u20 20) u22 22)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4744 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z5294 u20 20),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R u113 Z2527 113),(R (R Z6215 u44 44) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3420,(R Z7110 u101 101),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z449 65),Z4858,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1534 94),(R Z5414 u22 22),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6674 u44 44) u110 110),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3658,(R Z7280 u82 82),Z3658,Z3658⟩⟩,⟨⟨Z693,(R Z4999 u76 76),Z693,Z693⟩,⟨(R Z2002 u40 40),Z5735,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3008,(R Z6816 u118 118),Z3008,Z3008⟩,⟨Z3858,(R (R Z7543 u88 88) u101 101),Z3858,Z3858⟩⟩,⟨⟨(R Z940 u20 20),Z5173,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2241,(R (R Z6034 u70 70) u82 82),Z2241,Z2241⟩,⟨(R u127 Z3248 127),(R (R (R Z6955 u70 70) u88 88) u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩,⟨(R (R Z4245 u20 20) u124 124),(R (R Z7811 u44 44) u101 101),(R (R Z4245 u20 20) u124 124),(R (R Z4245 u20 20) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4303 u22 22),(R Z7852 u118 118),(R u1 Z9 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5200 u20 20) u22 22),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R Z2345 u101 101) u110 110),(R (R Z6094 u70 70) u118 118),(R (R Z2345 u101 101) u110 110),(R (R Z2345 u101 101) u110 110)⟩,⟨(R u63 Z3268 63),(R (R Z7010 u70 70) u101 101),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4773 u20 20),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1341,(R Z5323 u22 22),Z1341,Z1341⟩,⟨(R u49 Z2595 49),(R Z6366 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3495,(R Z7176 u82 82),Z3495,Z3495⟩⟩,⟨⟨Z512,(R Z4914 u76 76),Z512,Z512⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5486 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2859,(R Z6713 u70 70),Z2859,Z2859⟩,⟨Z3721,(R Z7366 u110 110),Z3721,Z3721⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5052 u76 76) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2108,(R Z5833 u124 124),Z2108,Z2108⟩,⟨Z3075,(R (R Z6879 u110 110) u118 118),Z3075,Z3075⟩,⟨(R Z3975 u76 76),(R Z7621 u118 118),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4530,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1072,(R (R Z5220 u20 20) u124 124),Z1072,Z1072⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6150 u44 44),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3320,(R (R Z7034 u70 70) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z344 79),(R Z4794 u22 22),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1393,(R Z5360 u22 22),Z1393,Z1393⟩,⟨Z2647,(R Z6474 u44 44),Z2647,Z2647⟩,⟨Z3546,(R (R (R Z7213 u82 82) u88 88) u118 118),Z3546,Z3546⟩⟩,⟨⟨Z576,(R (R (R Z4935 u20 20) u76 76) u124 124),Z576,Z576⟩,⟨(R u102 (R u98 Z1756 98) 102),Z5603,(R u102 (R u98 Z1756 98) 102),(R u102 (R u98 Z1756 98) 102)⟩,⟨(R u49 Z2921 49),Z6742,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3762,(R Z7432 u118 118),Z3762,Z3762⟩⟩,⟨⟨(R u15 Z765 15),(R Z5075 u22 22),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2155,(R Z5864 u124 124),Z2155,Z2155⟩,⟨(R u127 Z3152 127),(R (R Z6901 u70 70) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨(R Z4078 u76 76),(R (R Z7678 u44 44) u110 110),(R Z4078 u76 76),(R Z4078 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4710,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1171,(R Z5261 u20 20),Z1171,Z1171⟩,⟨(R Z2503 u110 110),(R Z6187 u82 82),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3376,(R Z7066 u118 118),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z411 1),Z4832,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 Z1478 94),(R Z5400 u22 22),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2706 49),(R Z6619 u101 101),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3613,(R (R Z7260 u44 44) u82 82),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z648 79),(R Z4955 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R u36 (R Z1839 u34 34) 36) u40 40) u44 44),Z5658,(R (R (R u36 (R Z1839 u34 34) 36) u40 40) u44 44),(R (R (R u36 (R Z1839 u34 34) 36) u40 40) u44 44)⟩,⟨Z2971,Z6790,Z2971,Z2971⟩,⟨Z3826,(R Z7506 u88 88),Z3826,Z3826⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5116,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2214 u44 44),(R Z5998 u101 101),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3194,(R Z6934 u70 70),Z3194,Z3194⟩,⟨(R Z4194 u20 20),(R Z7788 u44 44),(R Z4194 u20 20),(R Z4194 u20 20)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4748 u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1259 u26 26),(R Z5300 u20 20),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2533 113),(R (R Z6220 u82 82) u110 110),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3437,(R Z7141 u110 110),Z3437,Z3437⟩⟩,⟨⟨Z459,(R Z4887 u124 124),Z459,Z459⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5432,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u63 Z2811 63),(R (R Z6681 u44 44) u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3666,(R (R Z7284 u44 44) u82 82),Z3666,Z3666⟩⟩,⟨⟨(R Z697 u30 30),(R Z5006 u76 76),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5740,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R Z3012 u124 124),(R Z6825 u110 110),(R Z3012 u124 124),(R Z3012 u124 124)⟩,⟨Z3863,(R (R Z7553 u88 88) u110 110),Z3863,Z3863⟩⟩,⟨⟨Z950,Z5177,Z950,Z950⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z6046 u70 70) u88 88),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u127 Z3252 127),(R (R Z6967 u70 70) u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩,⟨(R Z4254 u22 22),(R (R Z7815 u101 101) u118 118),(R Z4254 u22 22),(R Z4254 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4310 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R (R Z5204 u20 20) u22 22),Z1023,Z1023⟩,⟨Z2354,(R Z6099 u70 70),Z2354,Z2354⟩,⟨(R u63 Z3272 63),(R (R (R Z7014 u70 70) u101 101) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4779 u20 20),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1355,(R Z5340 u22 22),Z1355,Z1355⟩,⟨(R u49 Z2609 49),(R (R Z6382 u44 44) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3501,(R (R Z7186 u82 82) u118 118),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4919 u76 76) u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1627 u30 30),(R Z5492 u124 124),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2872,(R (R Z6717 u70 70) u88 88),Z2872,Z2872⟩,⟨Z3735,(R Z7384 u110 110),Z3735,Z3735⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5056 u76 76) u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2115,Z5846,Z2115,Z2115⟩,⟨Z3093,(R Z6883 u118 118),Z3093,Z3093⟩,⟨(R Z3986 u22 22),(R Z7652 u101 101),(R Z3986 u22 22),(R Z3986 u22 22)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4545 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1129,(R Z5243 u20 20),Z1129,Z1129⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6162 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3324,(R (R Z7039 u82 82) u88 88),Z3324,Z3324⟩⟩,⟨⟨Z356,(R Z4798 u22 22),Z356,Z356⟩,⟨Z1404,(R Z5366 u22 22),Z1404,Z1404⟩,⟨(R u36 Z2659 36),(R Z6571 u101 101),(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3559,(R Z7224 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4940 u22 22) u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1765,Z5607,Z1765,Z1765⟩,⟨Z2935,(R (R Z6750 u82 82) u88 88),Z2935,Z2935⟩,⟨Z3767,(R Z7467 u101 101),Z3767,Z3767⟩⟩,⟨⟨(R u79 Z786 79),(R Z5081 u22 22),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2165,(R Z5869 u124 124),Z2165,Z2165⟩,⟨(R u127 Z3163 127),(R (R (R Z6909 u70 70) u82 82) u101 101),(R u127 Z3163 127),(R u127 Z3163 127)⟩,⟨(R Z4126 u22 22),(R Z7682 u110 110),(R Z4126 u22 22),(R Z4126 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4733 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1180 u88 88),(R Z5265 u20 20),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u49 Z2513 49),(R Z6200 u82 82),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3394,(R Z7086 u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u1 Z426 1),Z4838,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1493,(R Z5405 u22 22),Z1493,Z1493⟩,⟨(R u113 Z2744 113),(R Z6627 u101 101),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3617,(R Z7264 u82 82),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z659 79),(R Z4963 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1892 u38 38),Z5662,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2987 u26 26),(R (R Z6801 u44 44) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3831,(R (R Z7510 u88 88) u118 118),Z3831,Z3831⟩⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z5140,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2223,(R Z6014 u110 110),Z2223,Z2223⟩,⟨(R u94 Z3210 94),(R (R Z6944 u70 70) u118 118),(R u94 Z3210 94),(R u94 Z3210 94)⟩,⟨(R Z4210 u20 20),(R (R Z7792 u110 110) u118 118),(R Z4210 u20 20),(R Z4210 u20 20)⟩⟩⟩,⟨⟨⟨Z194,(R Z4752 u22 22),Z194,Z194⟩,⟨(R u90 Z1265 90),(R Z5307 u20 20),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 (R Z2540 u97 97) 113),(R (R Z6226 u82 82) u118 118),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨Z3455,(R (R Z7148 u101 101) u110 110),Z3455,Z3455⟩⟩,⟨⟨Z472,Z4894,Z472,Z472⟩,⟨(R u94 (R u90 Z1544 90) 94),Z5443,(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R u63 Z2824 63),(R Z6686 u44 44),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3683,(R (R (R Z7288 u82 82) u110 110) u118 118),Z3683,Z3683⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5010 u76 76) u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z2066 104),(R Z5745 u124 124),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z3024 63),(R (R Z6858 u44 44) u101 101),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3873,(R (R Z7558 u44 44) u88 88),Z3873,Z3873⟩⟩,⟨⟨Z960,(R Z5185 u124 124),Z960,Z960⟩,⟨Z2295,(R (R Z6071 u70 70) u101 101),Z2295,Z2295⟩,⟨(R u127 Z3256 127),(R (R Z6974 u70 70) u101 101),(R u127 Z3256 127),(R u127 Z3256 127)⟩,⟨(R Z4263 u22 22),(R (R Z7835 u44 44) u118 118),(R Z4263 u22 22),(R Z4263 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4426,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1051,(R Z5209 u20 20),Z1051,Z1051⟩,⟨Z2361,(R Z6104 u82 82),Z2361,Z2361⟩,⟨(R u127 Z3293 127),(R Z7026 u70 70),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4783 u20 20),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1366,(R Z5346 u22 22),Z1366,Z1366⟩,⟨(R u113 Z2623 113),(R (R Z6395 u88 88) u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3517,(R (R Z7202 u82 82) u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4924 u20 20) u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1644 94),(R Z5504 u124 124),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R Z2883 u40 40),(R (R Z6726 u44 44) u70 70),(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3746,(R (R Z7390 u44 44) u118 118),Z3746,Z3746⟩⟩,⟨⟨(R u79 Z757 79),(R Z5062 u20 20),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2131 u97 97),(R Z5850 u124 124),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R Z3097 u44 44),(R Z6892 u70 70),(R Z3097 u44 44),(R Z3097 u44 44)⟩,⟨Z4006,(R (R Z7662 u44 44) u101 101),Z4006,Z4006⟩⟩⟩,⟨⟨⟨Z88,Z4634,Z88,Z88⟩,⟨Z1135,(R Z5247 u20 20),Z1135,Z1135⟩,⟨Z2454,Z6168,Z2454,Z2454⟩,⟨Z3333,(R Z7047 u82 82),Z3333,Z3333⟩⟩,⟨⟨Z367,Z4806,Z367,Z367⟩,⟨Z1425,(R Z5370 u22 22),Z1425,Z1425⟩,⟨Z2686,(R Z6607 u101 101),Z2686,Z2686⟩,⟨Z3575,(R (R Z7230 u82 82) u101 101),Z3575,Z3575⟩⟩,⟨⟨Z618,(R (R Z4946 u22 22) u76 76),Z618,Z618⟩,⟨(R u36 Z1774 36),Z5637,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2952 113),(R (R Z6759 u44 44) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3774,(R Z7483 u110 110),Z3774,Z3774⟩⟩,⟨⟨(R u79 Z793 79),(R Z5085 u22 22),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u98 Z2176 98),(R Z5934 u44 44),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3175,(R (R Z6914 u70 70) u82 82),Z3175,Z3175⟩,⟨Z4170,(R Z7687 u118 118),Z4170,Z4170⟩⟩⟩,⟨⟨⟨Z146,(R Z4738 u76 76),Z146,Z146⟩,⟨Z1192,(R Z5287 u20 20),Z1192,Z1192⟩,⟨(R u49 Z2519 49),(R Z6210 u82 82),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3403,(R (R Z7091 u88 88) u110 110),Z3403,Z3403⟩⟩,⟨⟨(R u65 Z440 65),Z4854,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1530 94),(R (R Z5410 u22 22) u124 124),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R Z2774 u38 38),Z6662,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3649,(R (R (R Z7270 u82 82) u101 101) u118 118),Z3649,Z3649⟩⟩,⟨⟨Z676,(R Z4984 u76 76),Z676,Z676⟩,⟨Z1977,Z5729,Z1977,Z1977⟩,⟨(R Z2991 u26 26),(R Z6805 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3847,(R (R Z7535 u88 88) u110 110),Z3847,Z3847⟩⟩,⟨⟨Z917,Z5145,Z917,Z917⟩,⟨Z2236,(R Z6023 u118 118),Z2236,Z2236⟩,⟨(R u63 Z3237 63),(R (R Z6950 u70 70) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩,⟨(R Z4238 u20 20),(R (R Z7804 u101 101) u110 110),(R Z4238 u20 20),(R Z4238 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4764,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z5311 u20 20),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u49 Z2545 49),(R Z6231 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3462,(R Z7161 u118 118),Z3462,Z3462⟩⟩,⟨⟨(R Z484 u26 26),Z4900,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1553,Z5456,Z1553,Z1553⟩,⟨(R u127 Z2840 127),(R (R Z6695 u110 110) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3697,(R (R Z7292 u82 82) u118 118),Z3697,Z3697⟩⟩,⟨⟨(R u15 Z735 15),(R Z5038 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z2076 104),Z5749,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u63 Z3037 63),(R Z6870 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3880,(R (R (R Z7562 u88 88) u110 110) u118 118),Z3880,Z3880⟩⟩,⟨⟨Z967,Z5189,Z967,Z967⟩,⟨Z2313,(R (R Z6082 u44 44) u70 70),Z2313,Z2313⟩,⟨(R u127 Z3260 127),(R Z6979 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩,⟨(R Z4282 u22 22),(R (R Z7843 u44 44) u110 110),(R Z4282 u22 22),(R Z4282 u22 22)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4298 u22 22),(R (R Z7848 u44 44) u118 118),(R u1 Z5 1)⟩,⟨Z1016,(R (R Z5195 u20 20) u22 22),Z1016,Z1016⟩,⟨(R (R Z2342 u101 101) u110 110),(R (R Z6088 u70 70) u110 110),(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,⟨(R u63 Z3265 63),(R (R Z7005 u70 70) u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4769 u20 20),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R Z5319 u22 22),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u113 (R u98 Z2570 98) 113),(R Z6278 u110 110),(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩,⟨Z3489,(R Z7170 u118 118),Z3489,Z3489⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4905 u22 22) u76 76),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5462 u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z2850 127),Z6706,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3716,(R Z7338 u44 44),Z3716,Z3716⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5049 u76 76) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2104,Z5822,Z2104,Z2104⟩,⟨(R u127 Z3063 127),(R (R Z6876 u44 44) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3885,(R Z7573 u44 44),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4498,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1065,(R Z5216 u20 20),Z1065,Z1065⟩,⟨(R Z2372 u38 38),(R Z6139 u101 101),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3317,(R (R Z7031 u70 70) u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z335 79),(R Z4791 u22 22),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1389,(R Z5352 u22 22),Z1389,Z1389⟩,⟨(R u113 Z2635 113),Z6438,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3538,(R (R (R Z7210 u44 44) u82 82) u88 88),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4932 u20 20) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5587,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2912,(R Z6731 u82 82),Z2912,Z2912⟩,⟨Z3759,(R Z7405 u88 88),Z3759,Z3759⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5071 u20 20) u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2142,(R Z5860 u124 124),Z2142,Z2142⟩,⟨(R u63 Z3128 63),(R Z6898 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨(R (R Z4057 u22 22) u76 76),(R Z7673 u44 44),(R (R Z4057 u22 22) u76 76),(R (R Z4057 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4694,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1155,(R Z5255 u20 20),Z1155,Z1155⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6182 u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3372,(R Z7052 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4811 u124 124),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R Z1468 u30 30),(R (R Z5395 u22 22) u124 124),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R Z6615 u101 101) u110 110),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3593,(R (R Z7236 u82 82) u118 118),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4951 u22 22) u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1815 u97 97) u100 100),Z5649,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2961,(R Z6777 u118 118),Z2961,Z2961⟩,⟨Z3816,(R (R Z7499 u88 88) u118 118),Z3816,Z3816⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5098,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2203,(R Z5964 u82 82),Z2203,Z2203⟩,⟨Z3188,(R (R Z6928 u70 70) u110 110),Z3188,Z3188⟩,⟨(R (R Z4190 u20 20) u22 22),(R Z7783 u110 110),(R (R Z4190 u20 20) u22 22),(R (R Z4190 u20 20) u22 22)⟩⟩⟩,⟨⟨⟨Z173,(R Z4745 u76 76),Z173,Z173⟩,⟨(R (R Z1208 u20 20) u22 22),(R Z5295 u20 20),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨(R u113 Z2529 113),(R (R Z6216 u44 44) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3432,(R Z7113 u44 44),Z3432,Z3432⟩⟩,⟨⟨(R u65 Z450 65),(R Z4881 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1535 94),(R (R Z5415 u22 22) u124 124),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6676 u44 44) u110 110),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3660,(R (R Z7281 u82 82) u118 118),Z3660,Z3660⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z5000 u76 76) u124 124),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u104 Z2009 104),(R Z5736 u124 124),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u90 Z3009 90),Z6817,(R u90 Z3009 90),(R u90 Z3009 90)⟩,⟨Z3860,(R (R (R Z7544 u88 88) u101 101) u118 118),Z3860,Z3860⟩⟩,⟨⟨(R Z941 u20 20),Z5174,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2269,(R (R Z6035 u70 70) u82 82),Z2269,Z2269⟩,⟨(R u127 Z3249 127),(R (R Z6956 u70 70) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩,⟨(R (R Z4247 u20 20) u124 124),(R (R Z7812 u101 101) u110 110),(R (R Z4247 u20 20) u124 124),(R (R Z4247 u20 20) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4305 u22 22) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1020 u82 82),(R (R Z5201 u20 20) u22 22),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2349,(R (R Z6095 u70 70) u118 118),Z2349,Z2349⟩,⟨(R u63 Z3269 63),(R (R (R Z7011 u44 44) u70 70) u101 101),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4776 u20 20),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1343,(R Z5324 u22 22),Z1343,Z1343⟩,⟨(R u49 Z2596 49),(R (R Z6370 u88 88) u101 101),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3496,(R (R Z7183 u44 44) u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z513 15),(R Z4916 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1606,Z5488,Z1606,Z1606⟩,⟨Z2863,(R (R Z6714 u70 70) u82 82),Z2863,Z2863⟩,⟨Z3722,Z7369,Z3722,Z3722⟩⟩,⟨⟨(R u79 Z749 79),(R Z5053 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2110,Z5836,Z2110,Z2110⟩,⟨Z3082,(R Z6880 u110 110),Z3082,Z3082⟩,⟨Z3978,(R Z7629 u110 110),Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4534,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1074,(R Z5221 u20 20),Z1074,Z1074⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6152 u44 44),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3321,(R Z7035 u70 70),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z346 79),(R Z4795 u22 22),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1394,(R (R Z5361 u22 22) u124 124),Z1394,Z1394⟩,⟨Z2652,(R Z6476 u44 44),Z2652,Z2652⟩,⟨Z3547,(R (R Z7214 u82 82) u88 88),Z3547,Z3547⟩⟩,⟨⟨Z577,(R (R Z4936 u20 20) u76 76),Z577,Z577⟩,⟨(R u102 (R u98 Z1757 98) 102),Z5604,(R u102 (R u98 Z1757 98) 102),(R u102 (R u98 Z1757 98) 102)⟩,⟨(R u49 Z2927 49),(R Z6744 u110 110),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3763,(R Z7459 u118 118),Z3763,Z3763⟩⟩,⟨⟨(R u15 Z766 15),(R Z5076 u22 22),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2159 u44 44),Z5865,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3153 127),(R (R (R Z6903 u70 70) u82 82) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨(R Z4106 u76 76),(R Z7679 u44 44),(R Z4106 u76 76),(R Z4106 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4714 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1176 u88 88),(R Z5262 u20 20),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u49 Z2509 49),(R Z6188 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3378,(R Z7068 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z414 1),Z4835,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1480 94),(R (R Z5401 u22 22) u124 124),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2707 49),(R (R Z6622 u101 101) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3614,(R (R Z7261 u82 82) u110 110),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z656 79),(R Z4958 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R u36 (R Z1840 u34 34) 36) u40 40) u44 44),Z5659,(R (R (R u36 (R Z1840 u34 34) 36) u40 40) u44 44),(R (R (R u36 (R Z1840 u34 34) 36) u40 40) u44 44)⟩,⟨Z2976,(R Z6791 u118 118),Z2976,Z2976⟩,⟨Z3828,(R (R Z7507 u44 44) u88 88),Z3828,Z3828⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5122,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2217,(R Z5999 u101 101),Z2217,Z2217⟩,⟨Z3198,(R Z6937 u70 70),Z3198,Z3198⟩,⟨(R Z4195 u20 20),(R (R Z7789 u44 44) u118 118),(R Z4195 u20 20),(R Z4195 u20 20)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4749 u76 76) u124 124),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1260 u26 26),(R Z5303 u20 20),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2534 113),(R Z6221 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3439,Z7142,Z3439,Z3439⟩⟩,⟨⟨Z460,Z4888,Z460,Z460⟩,⟨(R u94 Z1540 94),Z5436,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u63 Z2814 63),(R (R Z6682 u44 44) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3668,(R (R (R Z7285 u44 44) u82 82) u118 118),Z3668,Z3668⟩⟩,⟨⟨(R u94 Z709 94),(R Z5007 u76 76),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5741 u124 124),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z3018,(R Z6827 u118 118),Z3018,Z3018⟩,⟨Z3864,(R (R Z7555 u88 88) u118 118),Z3864,Z3864⟩⟩,⟨⟨Z951,Z5178,Z951,Z951⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R Z6048 u70 70) u88 88),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R u127 Z3253 127),(R (R Z6969 u70 70) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩,⟨(R Z4255 u22 22),(R Z7816 u101 101),(R Z4255 u22 22),(R Z4255 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4327,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1038,(R (R Z5205 u20 20) u22 22),Z1038,Z1038⟩,⟨Z2355,(R Z6100 u70 70),Z2355,Z2355⟩,⟨(R u63 Z3273 63),(R (R Z7015 u70 70) u101 101),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z300,(R Z4780 u20 20),Z300,Z300⟩,⟨Z1356,(R Z5341 u22 22),Z1356,Z1356⟩,⟨(R u49 Z2610 49),(R (R Z6385 u88 88) u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3503,(R Z7187 u82 82),Z3503,Z3503⟩⟩,⟨⟨(R u15 Z524 15),(R Z4920 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1629 u30 30),Z5493,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2874,(R Z6719 u70 70),Z2874,Z2874⟩,⟨Z3739,Z7387,Z3739,Z3739⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5057 u20 20) u22 22),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2116,Z5847,Z2116,Z2116⟩,⟨(R Z3094 u44 44),(R (R Z6884 u70 70) u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩,⟨(R Z3987 u22 22),(R Z7655 u44 44),(R Z3987 u22 22),(R Z3987 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4546 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1130,(R Z5244 u20 20),Z1130,Z1130⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6163 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3325,(R Z7041 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z359,Z4800,Z359,Z359⟩,⟨Z1413,(R Z5367 u22 22),Z1413,Z1413⟩,⟨(R u36 Z2664 36),(R Z6584 u44 44),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3560,(R (R Z7225 u82 82) u118 118),Z3560,Z3560⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4941 u22 22) u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u36 Z1770 36),Z5634,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2940 113),(R Z6752 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3769,Z7478,Z3769,Z3769⟩⟩,⟨⟨(R u79 Z787 79),(R Z5082 u22 22),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2166,Z5870,Z2166,Z2166⟩,⟨(R u127 Z3164 127),(R (R Z6911 u70 70) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨(R Z4127 u22 22),(R (R Z7683 u110 110) u118 118),(R Z4127 u22 22),(R Z4127 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4734 u20 20) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1181,(R (R Z5266 u20 20) u124 124),Z1181,Z1181⟩,⟨(R u49 Z2514 49),(R (R Z6202 u82 82) u101 101),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3395,(R (R Z7087 u88 88) u101 101),Z3395,Z3395⟩⟩,⟨⟨Z429,Z4846,Z429,Z429⟩,⟨Z1499,(R (R Z5406 u22 22) u124 124),Z1499,Z1499⟩,⟨(R (R Z2750 u101 101) u118 118),(R Z6654 u44 44),(R (R Z2750 u101 101) u118 118),(R (R Z2750 u101 101) u118 118)⟩,⟨Z3618,(R (R (R Z7267 u44 44) u82 82) u101 101),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4964 u76 76) u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1893 u38 38),Z5690,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2988 u26 26),(R (R Z6802 u88 88) u110 110),(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3832,(R Z7511 u88 88),Z3832,Z3832⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z5142,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2224,(R Z6015 u110 110),Z2224,Z2224⟩,⟨(R u94 Z3216 94),(R Z6945 u70 70),(R u94 Z3216 94),(R u94 Z3216 94)⟩,⟨(R Z4211 u20 20),(R Z7793 u110 110),(R Z4211 u20 20),(R Z4211 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4753,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1271 90),(R (R Z5308 u20 20) u124 124),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2541,(R (R Z6227 u82 82) u118 118),Z2541,Z2541⟩,⟨Z3456,(R (R Z7150 u101 101) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R Z480 u26 26),(R Z4896 u124 124),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5450,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u63 Z2826 63),(R Z6688 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3684,(R (R Z7289 u82 82) u110 110),Z3684,Z3684⟩⟩,⟨⟨(R u15 Z728 15),(R Z5011 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5746,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u63 Z3025 63),(R (R Z6859 u101 101) u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3874,(R (R (R Z7559 u44 44) u88 88) u118 118),Z3874,Z3874⟩⟩,⟨⟨Z961,Z5186,Z961,Z961⟩,⟨Z2300,(R Z6077 u70 70),Z2300,Z2300⟩,⟨(R u127 Z3257 127),(R Z6976 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩,⟨(R Z4266 u22 22),(R Z7836 u44 44),(R Z4266 u22 22),(R Z4266 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4454,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1052,(R Z5210 u20 20),Z1052,Z1052⟩,⟨Z2364,(R Z6115 u88 88),Z2364,Z2364⟩,⟨(R u127 Z3298 127),(R (R (R Z7027 u44 44) u70 70) u110 110),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4784 u22 22),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1375,(R Z5348 u22 22),Z1375,Z1375⟩,⟨(R u113 Z2624 113),(R Z6398 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3519,(R (R Z7203 u82 82) u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4925 u20 20) u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1645 94),Z5505,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R Z2884 u40 40),(R (R Z6727 u70 70) u110 110),(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3747,(R (R Z7393 u110 110) u118 118),Z3747,Z3747⟩⟩,⟨⟨Z758,(R Z5066 u20 20),Z758,Z758⟩,⟨(R Z2133 u97 97),Z5851,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3124,(R (R Z6893 u70 70) u101 101),Z3124,Z3124⟩,⟨Z4018,(R (R Z7663 u101 101) u110 110),Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4646,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1136,(R Z5250 u20 20),Z1136,Z1136⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6170 u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3341,(R (R Z7048 u44 44) u82 82),Z3341,Z3341⟩⟩,⟨⟨(R Z375 u40 40),Z4807,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u90 Z1431 90),(R (R Z5371 u22 22) u124 124),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R Z6610 u44 44) u101 101),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3578,(R Z7232 u82 82),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4947 u22 22) u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1791,Z5639,Z1791,Z1791⟩,⟨(R u113 Z2953 113),(R (R Z6760 u82 82) u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3794,(R Z7486 u118 118),Z3794,Z3794⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5086 u22 22) u124 124),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u98 Z2177 98),(R Z5955 u70 70),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3177,(R (R (R Z6915 u70 70) u82 82) u118 118),Z3177,Z3177⟩,⟨Z4174,(R (R Z7771 u44 44) u101 101),Z4174,Z4174⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4739 u76 76),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z1202,(R Z5288 u20 20),Z1202,Z1202⟩,⟨(R u49 Z2524 49),(R Z6211 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3412,(R Z7092 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z441 65),Z4855,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 (R u90 Z1531 90) 94),(R Z5411 u22 22),(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R Z2775 u22 22),(R Z6667 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3652,(R (R Z7271 u82 82) u101 101),Z3652,Z3652⟩⟩,⟨⟨Z678,(R Z4985 u76 76),Z678,Z678⟩,⟨Z1989,(R Z5730 u124 124),Z1989,Z1989⟩,⟨Z2997,Z6812,Z2997,Z2997⟩,⟨Z3848,(R (R Z7537 u88 88) u118 118),Z3848,Z3848⟩⟩,⟨⟨Z935,(R Z5146 u124 124),Z935,Z935⟩,⟨Z2237,Z6026,Z2237,Z2237⟩,⟨(R u63 Z3238 63),(R (R (R Z6951 u70 70) u88 88) u101 101),(R u63 Z3238 63),(R u63 Z3238 63)⟩,⟨(R Z4241 u20 20),(R (R (R Z7808 u44 44) u101 101) u110 110),(R Z4241 u20 20),(R Z4241 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4765,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u90 Z1317 90),(R (R Z5312 u20 20) u124 124),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u49 Z2546 49),(R Z6232 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3463,(R (R Z7163 u44 44) u110 110),Z3463,Z3463⟩⟩,⟨⟨(R Z485 u26 26),(R Z4901 u124 124),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5457,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2841 127),(R (R Z6696 u110 110) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3701,(R Z7308 u88 88),Z3701,Z3701⟩⟩,⟨⟨(R u15 Z741 15),(R Z5039 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5750 u124 124),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u127 Z3056 127),(R Z6872 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3881,(R (R Z7563 u88 88) u110 110),Z3881,Z3881⟩⟩,⟨⟨Z969,(R Z5190 u124 124),Z969,Z969⟩,⟨Z2315,(R (R Z6083 u44 44) u70 70),Z2315,Z2315⟩,⟨(R u127 Z3261 127),(R (R Z6980 u70 70) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩,⟨(R Z4285 u22 22),(R (R (R Z7844 u44 44) u110 110) u118 118),(R Z4285 u22 22),(R Z4285 u22 22)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4301 u22 22),(R (R Z7849 u110 110) u118 118),(R u1 Z6 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5196 u20 20) u22 22),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R (R Z2343 u101 101) u110 110),(R Z6090 u70 70),(R (R Z2343 u101 101) u110 110),(R (R Z2343 u101 101) u110 110)⟩,⟨(R u63 Z3266 63),(R (R Z7007 u70 70) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z244 u70 70) u101 101),(R Z4771 u20 20),(R (R Z244 u70 70) u101 101),(R (R Z244 u70 70) u101 101)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z5320 u22 22),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u113 (R u98 Z2575 98) 113),(R Z6286 u118 118),(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨Z3491,(R Z7172 u118 118),Z3491,Z3491⟩⟩,⟨⟨(R u90 Z505 90),(R Z4906 u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5463,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2852 127),(R Z6711 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3718,(R Z7339 u110 110),Z3718,Z3718⟩⟩,⟨⟨(R u79 Z746 79),(R Z5050 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2105,Z5824,Z2105,Z2105⟩,⟨(R Z3068 u124 124),(R Z6877 u44 44),(R Z3068 u124 124),(R Z3068 u124 124)⟩,⟨Z3931,(R (R Z7608 u101 101) u110 110),Z3931,Z3931⟩⟩⟩,⟨⟨⟨Z35,Z4510,Z35,Z35⟩,⟨Z1070,(R Z5218 u20 20),Z1070,Z1070⟩,⟨(R Z2373 u38 38),(R Z6140 u101 101),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3318,(R (R (R Z7032 u70 70) u110 110) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z340 79),(R Z4792 u22 22),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1390,(R Z5356 u22 22),Z1390,Z1390⟩,⟨(R u113 Z2636 113),(R Z6444 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3542,(R (R (R Z7211 u82 82) u88 88) u110 110),Z3542,Z3542⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4933 u20 20) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5601,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2917 49),(R Z6734 u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3760,(R (R Z7406 u44 44) u88 88),Z3760,Z3760⟩⟩,⟨⟨(R u15 Z763 15),(R Z5072 u20 20),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2143,Z5861,Z2143,Z2143⟩,⟨(R u63 Z3140 63),(R (R Z6899 u70 70) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨(R (R Z4058 u22 22) u76 76),(R Z7674 u110 110),(R (R Z4058 u22 22) u76 76),(R (R Z4058 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4701 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1167,(R (R Z5256 u20 20) u124 124),Z1167,Z1167⟩,⟨(R u104 Z2497 104),(R Z6184 u82 82),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3373,(R Z7054 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z406,Z4812,Z406,Z406⟩,⟨(R Z1470 u30 30),(R Z5398 u22 22),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2700,(R (R Z6616 u101 101) u110 110),Z2700,Z2700⟩,⟨Z3595,(R Z7237 u82 82),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z645 79),(R Z4953 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1817 u97 97),(R Z5650 u124 124),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2965,(R Z6785 u101 101),Z2965,Z2965⟩,⟨Z3817,(R Z7503 u88 88),Z3817,Z3817⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5099,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2204,Z5978,Z2204,Z2204⟩,⟨Z3189,(R (R Z6930 u70 70) u118 118),Z3189,Z3189⟩,⟨(R (R Z4191 u20 20) u22 22),Z7786,(R (R Z4191 u20 20) u22 22),(R (R Z4191 u20 20) u22 22)⟩⟩⟩,⟨⟨⟨Z179,(R Z4746 u76 76),Z179,Z179⟩,⟨Z1235,(R (R Z5296 u20 20) u124 124),Z1235,Z1235⟩,⟨(R u113 Z2530 113),(R (R Z6218 u82 82) u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3433,(R Z7114 u110 110),Z3433,Z3433⟩⟩,⟨⟨(R u65 Z452 65),Z4882,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 (R u90 Z1537 90) 94),(R Z5416 u22 22),(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨Z2806,(R Z6678 u44 44),Z2806,Z2806⟩,⟨Z3661,(R Z7282 u82 82),Z3661,Z3661⟩⟩,⟨⟨(R Z695 u30 30),(R Z5004 u76 76),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z2029 u101 101),Z5737,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R u90 Z3010 90),(R Z6821 u101 101),(R u90 Z3010 90),(R u90 Z3010 90)⟩,⟨Z3861,(R (R Z7545 u88 88) u101 101),Z3861,Z3861⟩⟩,⟨⟨Z948,Z5175,Z948,Z948⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z6036 u70 70) u82 82),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u127 Z3250 127),(R (R (R Z6957 u70 70) u88 88) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩,⟨(R Z4250 u20 20),(R (R (R Z7813 u101 101) u110 110) u118 118),(R Z4250 u20 20),(R Z4250 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4306 u22 22) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1021 u88 88),(R (R Z5202 u20 20) u22 22),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2351,(R (R Z6096 u70 70) u118 118),Z2351,Z2351⟩,⟨(R u63 Z3270 63),(R (R (R Z7012 u70 70) u101 101) u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4777 u20 20),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1349,(R (R Z5325 u22 22) u124 124),Z1349,Z1349⟩,⟨(R u49 Z2597 49),(R (R Z6371 u88 88) u101 101),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,(R (R Z7184 u82 82) u110 110),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z517 15),(R Z4917 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1623,Z5490,Z1623,Z1623⟩,⟨Z2866,(R Z6715 u70 70),Z2866,Z2866⟩,⟨Z3724,(R (R Z7372 u44 44) u101 101),Z3724,Z3724⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5054 u76 76) u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2112,Z5840,Z2112,Z2112⟩,⟨Z3086,(R Z6881 u118 118),Z3086,Z3086⟩,⟨(R Z3982 u20 20),(R Z7630 u118 118),(R Z3982 u20 20),(R Z3982 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4538,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1075,(R Z5235 u20 20),Z1075,Z1075⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6156 u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3322,(R (R Z7036 u70 70) u118 118),Z3322,Z3322⟩⟩,⟨⟨Z349,(R Z4796 u22 22),Z349,Z349⟩,⟨Z1400,(R Z5362 u22 22),Z1400,Z1400⟩,⟨(R u36 Z2655 36),Z6490,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3553,(R Z7218 u82 82),Z3553,Z3553⟩⟩,⟨⟨Z579,(R (R Z4937 u22 22) u76 76),Z579,Z579⟩,⟨(R u98 Z1758 98),Z5605,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u49 Z2930 49),Z6745,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3764,(R (R Z7464 u101 101) u110 110),Z3764,Z3764⟩⟩,⟨⟨(R u15 Z767 15),(R Z5077 u22 22),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2162 u34 34) u44 44),Z5867,(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨(R u127 Z3154 127),(R (R Z6905 u70 70) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨(R Z4122 u20 20),(R (R Z7680 u44 44) u118 118),(R Z4122 u20 20),(R Z4122 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4718,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1177 u88 88),(R Z5263 u20 20),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u49 Z2510 49),(R Z6198 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3380,Z7079,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z415 1),(R Z4836 u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1481 94),(R Z5402 u22 22),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2719 49),(R (R Z6623 u101 101) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3615,(R Z7262 u82 82),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z657 79),(R Z4959 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z5660,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨Z2977,(R Z6794 u88 88),Z2977,Z2977⟩,⟨Z3829,(R (R Z7508 u88 88) u110 110),Z3829,Z3829⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5123,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2218,(R Z6010 u44 44),Z2218,Z2218⟩,⟨(R Z3200 u30 30),(R Z6940 u70 70),(R Z3200 u30 30),(R Z3200 u30 30)⟩,⟨(R Z4202 u20 20),(R Z7790 u44 44),(R Z4202 u20 20),(R Z4202 u20 20)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4750 u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u90 Z1262 90),(R Z5304 u20 20),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2536 113),(R Z6222 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3451,(R Z7143 u118 118),Z3451,Z3451⟩⟩,⟨⟨Z466,Z4891,Z466,Z466⟩,⟨(R u94 Z1541 94),Z5440,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u63 Z2815 63),(R (R Z6683 u44 44) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3670,(R (R Z7286 u44 44) u82 82),Z3670,Z3670⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z5008 u76 76),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R u104 Z2064 104),Z5742,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z3019 63),(R Z6852 u110 110),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3866,(R Z7556 u88 88),Z3866,Z3866⟩⟩,⟨⟨Z952,Z5183,Z952,Z952⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R Z6068 u70 70),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨(R u127 Z3254 127),(R Z6970 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩,⟨(R Z4261 u22 22),(R (R Z7817 u101 101) u118 118),(R Z4261 u22 22),(R Z4261 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4357,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1044 u22 22),(R (R (R Z5206 u20 20) u22 22) u124 124),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2358,(R Z6102 u82 82),Z2358,Z2358⟩,⟨(R u63 Z3274 63),(R (R Z7023 u70 70) u110 110),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4781 u20 20),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1361,(R Z5344 u22 22),Z1361,Z1361⟩,⟨(R u113 Z2621 113),(R (R Z6386 u88 88) u110 110),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3505,(R (R Z7198 u82 82) u110 110),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z4921 u20 20) u22 22) u76 76),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1630 u30 30),Z5496,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2877,(R (R Z6723 u70 70) u101 101),Z2877,Z2877⟩,⟨Z3742,(R (R Z7388 u44 44) u110 110),Z3742,Z3742⟩⟩,⟨⟨(R u79 Z754 79),(R Z5058 u20 20),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2121,(R Z5848 u124 124),Z2121,Z2121⟩,⟨(R Z3095 u44 44),(R (R Z6887 u70 70) u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩,⟨Z3998,(R Z7656 u110 110),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4547 u124 124),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1132,(R (R Z5245 u20 20) u124 124),Z1132,Z1132⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6164 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3326,(R Z7044 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z364,Z4801,Z364,Z364⟩,⟨(R u90 Z1421 90),(R Z5368 u22 22),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2669 u20 20),Z6590,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3561,(R Z7226 u82 82),Z3561,Z3561⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4944 u22 22) u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u36 Z1771 36),Z5635,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2943 113),(R (R Z6756 u82 82) u101 101),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3771,(R (R Z7479 u44 44) u110 110),Z3771,Z3771⟩⟩,⟨⟨(R u79 Z788 79),(R Z5083 u22 22),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u98 Z2170 98),(R Z5871 u124 124),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u127 Z3165 127),(R (R (R Z6912 u44 44) u70 70) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩,⟨Z4142,(R Z7684 u110 110),Z4142,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4735 u22 22) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1190,(R Z5267 u20 20),Z1190,Z1190⟩,⟨(R u49 Z2515 49),(R (R Z6203 u82 82) u101 101),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3397,(R Z7089 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u65 Z434 65),Z4852,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R u90 Z1527 90) 94),(R Z5408 u22 22),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨Z2755,(R Z6656 u44 44),Z2755,Z2755⟩,⟨Z3619,(R (R (R Z7268 u82 82) u101 101) u110 110),Z3619,Z3619⟩⟩,⟨⟨Z669,(R Z4965 u76 76),Z669,Z669⟩,⟨(R Z1894 u38 38),(R Z5700 u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2989 u26 26),(R Z6803 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3835,(R (R Z7531 u88 88) u101 101),Z3835,Z3835⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z5143,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2225,Z6018,Z2225,Z2225⟩,⟨(R (R Z3224 u110 110) u118 118),(R (R Z6946 u70 70) u88 88),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩,⟨(R Z4222 u20 20),Z7795,(R Z4222 u20 20),(R Z4222 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4757,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1277,(R Z5309 u20 20),Z1277,Z1277⟩,⟨(R u49 Z2542 49),(R (R Z6228 u82 82) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3458,(R Z7151 u101 101),Z3458,Z3458⟩⟩,⟨⟨(R Z482 u26 26),Z4897,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u94 Z1546 94),Z5451,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u127 Z2834 127),(R Z6690 u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3686,(R (R Z7290 u82 82) u118 118),Z3686,Z3686⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5034 u76 76) u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5747,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u63 Z3035 63),(R (R Z6861 u101 101) u118 118),(R u63 Z3035 63),(R u63 Z3035 63)⟩,⟨Z3875,(R (R Z7560 u44 44) u88 88),Z3875,Z3875⟩⟩,⟨⟨Z965,Z5187,Z965,Z965⟩,⟨Z2303,(R Z6079 u70 70),Z2303,Z2303⟩,⟨(R u127 Z3258 127),(R (R Z6977 u44 44) u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩,⟨(R Z4270 u22 22),(R (R Z7838 u110 110) u118 118),(R Z4270 u22 22),(R Z4270 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4470,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1053,(R Z5211 u20 20),Z1053,Z1053⟩,⟨Z2367,(R Z6116 u88 88),Z2367,Z2367⟩,⟨(R u127 Z3299 127),(R (R Z7028 u44 44) u70 70),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4786 u22 22),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1376,(R Z5349 u22 22),Z1376,Z1376⟩,⟨(R u113 Z2632 113),Z6428,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3524,(R (R Z7206 u82 82) u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4926 u20 20) u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 Z1648 94),(R Z5506 u124 124),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u104 Z2891 104),(R Z6728 u70 70),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3749,(R Z7394 u110 110),Z3749,Z3749⟩⟩,⟨⟨(R u15 Z759 15),(R Z5068 u20 20),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2134 u97 97),(R Z5852 u124 124),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u63 Z3125 63),(R Z6895 u70 70),(R u63 Z3125 63),(R u63 Z3125 63)⟩,⟨Z4034,(R Z7664 u101 101),Z4034,Z4034⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4661,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1145,(R Z5252 u20 20),Z1145,Z1145⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6172 u82 82),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3352,(R (R Z7049 u82 82) u110 110),Z3352,Z3352⟩⟩,⟨⟨(R Z378 u40 40),Z4808,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z5372 u22 22),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R Z2695 u124 124),(R (R Z6611 u44 44) u101 101),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3579,(R (R Z7233 u44 44) u82 82),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4948 u22 22) u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1812 u97 97) u100 100),Z5643,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u113 Z2955 113),(R Z6761 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3810,Z7487,Z3810,Z3810⟩⟩,⟨⟨(R Z810 u76 76),(R Z5087 u22 22),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u98 Z2182 98),Z5958,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3182,(R (R Z6916 u70 70) u82 82),Z3182,Z3182⟩,⟨Z4178,(R Z7773 u101 101),Z4178,Z4178⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4740 u76 76),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5289 u20 20),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u113 Z2525 113),(R Z6212 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3417,(R (R Z7093 u88 88) u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z446 65),Z4856,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R Z5412 u22 22),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6668 u118 118),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3654,(R (R Z7278 u44 44) u82 82),Z3654,Z3654⟩⟩,⟨⟨Z680,(R Z4988 u76 76),Z680,Z680⟩,⟨Z1990,Z5731,Z1990,Z1990⟩,⟨(R u90 Z2998 90),(R Z6814 u110 110),(R u90 Z2998 90),(R u90 Z2998 90)⟩,⟨Z3849,(R (R (R Z7541 u44 44) u88 88) u101 101),Z3849,Z3849⟩⟩,⟨⟨Z937,Z5147,Z937,Z937⟩,⟨Z2238,(R Z6031 u70 70),Z2238,Z2238⟩,⟨(R u63 Z3241 63),(R (R Z6953 u70 70) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩,⟨(R Z4242 u20 20),(R (R Z7809 u44 44) u101 101),(R Z4242 u20 20),(R Z4242 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4766 u124 124),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5314 u22 22),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u49 Z2548 49),(R Z6262 u101 101),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3465,(R (R Z7165 u44 44) u118 118),Z3465,Z3465⟩⟩,⟨⟨Z492,Z4902,Z492,Z492⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5458,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2846 127),(R Z6699 u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3703,(R (R Z7315 u44 44) u88 88),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5040 u76 76) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2083,Z5751,Z2083,Z2083⟩,⟨(R u127 Z3057 127),Z6873,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3882,(R (R Z7564 u88 88) u118 118),Z3882,Z3882⟩⟩,⟨⟨Z1004,Z5191,Z1004,Z1004⟩,⟨Z2318,(R (R Z6084 u44 44) u70 70),Z2318,Z2318⟩,⟨(R u127 Z3262 127),(R Z6981 u70 70),(R u127 Z3262 127),(R u127 Z3262 127)⟩,⟨(R Z4287 u22 22),(R (R Z7845 u44 44) u110 110),(R Z4287 u22 22),(R Z4287 u22 22)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29023 ok29023)
