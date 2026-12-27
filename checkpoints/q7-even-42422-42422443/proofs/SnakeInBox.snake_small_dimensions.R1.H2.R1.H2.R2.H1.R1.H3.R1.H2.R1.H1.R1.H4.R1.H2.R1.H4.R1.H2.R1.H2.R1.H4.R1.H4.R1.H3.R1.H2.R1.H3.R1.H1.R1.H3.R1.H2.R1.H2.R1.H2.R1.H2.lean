import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s30728 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080953531236483100) (lf 90117) (lf 90117)) (node (lf 11437512784544503578646) (lf 8855301942174068244526) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426865737) (lf 122605478952980) (lf 66526426865737) (lf 66526426865737)) (node (lf 2072701) (lf 107764488110092) (lf 2072701) (lf 2072701))) (node (node (lf 1206980094371930116) (lf 8264952072126085890064) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 17248559289) (lf 8043681241621995257920) (lf 17248559289) (lf 17248559289)) (node (lf 1008927827197264028) (lf 97863783407666) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3318163) (lf 9003001981259928535060) (lf 3318163) (lf 3318163))) (node (node (lf 6107389979) (lf 109963242962996) (lf 6107389979) (lf 6107389979)) (node (lf 118760746303624) (lf 1008919579919646798) (lf 118760746303624) (lf 118760746303624)) (node (lf 925769) (lf 134148203995216) (lf 925769) (lf 925769)) (node (lf 3227975) (lf 972885284000301124) (lf 3227975) (lf 3227975))) (node (node (lf 1466531) (lf 123159932829786) (lf 1466531) (lf 1466531)) (node (lf 102158438002440724053245970) (lf 9298167939321234718810) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936101522781667380) (lf 120955406614570) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 3342701))) (node (node (node (lf 1335443) (lf 1080973872671359048) (lf 1335443) (lf 1335443)) (node (lf 136902151184567) (lf 7084387492795500675124) (lf 136902151184567) (lf 136902151184567)) (node (lf 51133398278219) (lf 81371108990996) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056879) (lf 118754504278028) (lf 1056879) (lf 1056879))) (node (node (lf 11745222791) (lf 8043681215233716191248) (lf 11745222791) (lf 11745222791)) (node (lf 112713432342661) (lf 1008911876090396736) (lf 112713432342661) (lf 112713432342661)) (node (lf 53332555735073) (lf 1004411581708681284) (lf 53332555735073) (lf 53332555735073)) (node (lf 3375389) (lf 12349390956) (lf 3375389) (lf 3375389))) (node (node (lf 10478164982626875817996) (lf 13691732026) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8043708269824413548682) (lf 1117012568046501978) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 200119438671981) (lf 120953527591004) (lf 200119438671981) (lf 200119438671981)) (node (lf 3244369) (lf 1098993770148298834) (lf 3244369) (lf 3244369))) (node (node (lf 1360147564766552078) (lf 8264952078723155656732) (lf 1360147564766552078) (lf 1360147564766552078)) (node (lf 51132995625029) (lf 14966636680) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147447) (lf 891820487486259268) (lf 8121147447) (lf 8121147447)) (lf 3187075))) (node (node (node (lf 1179981586754551815) (lf 1135026961187029059) (lf 1179981586754551815) (lf 1179981586754551815)) (node (lf 1126004372998078618) (lf 8855337974269622157364) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 138003407855771) (lf 12819152976) (lf 138003407855771) (lf 138003407855771)) (node (lf 2023647) (lf 1098959680723828756) (lf 2023647) (lf 2023647))) (node (node (lf 10403094675) (lf 1080943082922999824) (lf 10403094675) (lf 10403094675)) (node (lf 98531217821732469624815622) (lf 112163608494152) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 942187) (lf 1004413780866187334) (lf 942187) (lf 942187)) (node (lf 3440943) (lf 1098976173398310954) (lf 3440943) (lf 3440943))) (node (node (lf 778267) (lf 13422461000) (lf 778267) (lf 778267)) (node (lf 100949364644899552838074382) (lf 8855401038958056620110) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1974385) (lf 9127690252) (lf 1974385) (lf 1974385)) (node (lf 3293529) (lf 8117540277710028996676) (lf 3293529) (lf 3293529))) (node (node (lf 63225878454323) (lf 9150485866255372320796) (lf 63225878454323) (lf 63225878454323)) (node (lf 102762974726248130400632900) (lf 122610043125848) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8658034777) (lf 1098989368880562250) (lf 8658034777) (lf 8658034777)) (lf 864780748316999696))) (node (node (node (lf 109960357789828) (lf 131951059927056) (lf 109960357789828) (lf 109960357789828)) (node (lf 532543) (lf 8265123228703135580212) (lf 532543) (lf 532543)) (node (lf 68725987057693) (lf 6375997482) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050873) (lf 7969876226739257507860) (lf 17249050873) (lf 17249050873))) (node (node (lf 85771907383428) (lf 13691486236) (lf 85771907383428) (lf 85771907383428)) (node (lf 4899528773) (lf 1080973869248577608) (lf 4899528773) (lf 4899528773)) (node (lf 16443547845) (lf 1004418179181199434) (lf 16443547845) (lf 16443547845)) (node (lf 3522875) (lf 101167015788594) (lf 3522875) (lf 3522875))) (node (node (lf 1826959) (lf 117661569302606) (lf 1826959) (lf 1826959)) (node (lf 62128917192777) (lf 1117012562409111636) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577880275) (lf 12349390984) (lf 16577880275) (lf 16577880275)) (node (lf 3514795) (lf 1098999263142838352) (lf 3514795) (lf 3514795))) (node (node (lf 64324987412501) (lf 1116978477548601372) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116164807) (lf 108858027065356) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615731) (lf 81366679191564) (lf 8389615731) (lf 8389615731)) (lf 1671363)))) (node (node (node (node (lf 1106053) (lf 981886984287633466) (lf 1106053) (lf 1106053)) (node (lf 135802102669491) (lf 1008918478394753070) (lf 135802102669491) (lf 135802102669491)) (node (lf 12691900403601495457864) (lf 1004410478975811604) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 114852675792889672658419804) (lf 118759604551692) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3154255887) (lf 7379562399781945344016) (lf 3154255887) (lf 3154255887)) (node (lf 680003) (lf 9298059838636526469184) (lf 680003) (lf 680003)) (node (lf 1135030266232406172) (lf 122608835559494) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3195149) (lf 134151559610410) (lf 3195149) (lf 3195149))) (node (node (lf 14698127515) (lf 117659824472116) (lf 14698127515) (lf 14698127515)) (node (lf 12175328519692063694914) (lf 117661435084884) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449976939) (lf 990907373118521426) (lf 7449976939) (lf 7449976939)) (node (lf 3162443) (lf 909835988728627270) (lf 3162443) (lf 3162443))) (node (node (lf 127005875298439) (lf 131956428636256) (lf 127005875298439) (lf 127005875298439)) (node (lf 120410953375891) (lf 9298240000213807661152) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028069) (lf 97865662332978) (lf 139104933028069) (lf 139104933028069)) (lf 3506545))) (node (node (node (lf 1409392645) (lf 131955086458947) (lf 1409392645) (lf 1409392645)) (node (lf 1116998273120780468) (lf 864790090139303988) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 104576584825608357357961290) (lf 12819152938) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 974943) (lf 101166211039252) (lf 974943) (lf 974943))) (node (node (lf 1187857) (lf 112159850397712) (lf 1187857) (lf 1187857)) (node (lf 918844288368394372) (lf 8855401031261475225664) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 106390194929471084095471648) (lf 122608700489796) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3359007) (lf 972885282792341572) (lf 3359007) (lf 3359007))) (node (node (lf 121506572230805) (lf 109964048269376) (lf 121506572230805) (lf 121506572230805)) (node (lf 121509793849541) (lf 1135030265090900064) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449960527) (lf 134148204101727) (lf 7449960527) (lf 7449960527)) (node (lf 3162451) (lf 120958627971164) (lf 3162451) (lf 3162451))) (node (node (lf 131403384938639) (lf 7600923335263932383260) (lf 131403384938639) (lf 131403384938639)) (node (lf 46734814781461) (lf 14966784136) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 990899679288590404) (lf 16712130775) (lf 16712130775)) (lf 3416479))) (node (node (node (lf 13355786375) (lf 85771570872336) (lf 13355786375) (lf 13355786375)) (node (lf 1532061) (lf 1008918478797406260) (lf 1532061) (lf 1532061)) (node (lf 9224371956933029675162) (lf 122610043371608) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445859000902036996286) (lf 801722102901522452) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14161207443) (lf 8855419019271705673744) (lf 14161207443) (lf 14161207443)) (node (lf 127008023060679) (lf 1080976074177642568) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990885) (lf 1004418178912763974) (lf 1990885) (lf 1990885)) (node (lf 3309875) (lf 118759604551722) (lf 3309875) (lf 3309875))) (node (node (lf 1319063) (lf 131954818023496) (lf 1319063) (lf 1319063)) (node (lf 131405532684431) (lf 8855446074954330406990) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577380161132323242064) (lf 801722106659618836) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3490139) (lf 1098986069003436100) (lf 3490139) (lf 3490139))) (node (node (lf 133602945179827) (lf 1008918477186793500) (lf 133602945179827) (lf 133602945179827)) (node (lf 65426915254355) (lf 14966390892) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905775325369) (lf 9127690320) (lf 136905775325369) (lf 136905775325369)) (lf 89619862028304))) (node (node (node (lf 1812045835) (lf 7084252365015470014480) (lf 1812045835) (lf 1812045835)) (node (lf 1581247) (lf 9298239976024551850036) (lf 1581247) (lf 1581247)) (node (lf 12839492374438441861148) (lf 14966161450) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17249018081) (lf 9002902902068126203924) (lf 17249018081) (lf 17249018081))) (node (node (lf 98966516703364) (lf 119857237147676) (lf 98966516703364) (lf 98966516703364)) (node (lf 48933703852101) (lf 8855401035659521736776) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911047) (lf 111057922941002) (lf 16040911047) (lf 16040911047)) (node (lf 3440961) (lf 9002893911361545863218) (lf 3440961) (lf 3440961))) (node (node (lf 4362346525) (lf 136353267253326) (lf 4362346525) (lf 4362346525)) (node (lf 12396716473473078771784) (lf 1135030259721961556) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16309182643) (lf 118758396985432) (lf 16309182643) (lf 16309182643)) (node (lf 3309923) (lf 9003002015344788996178) (lf 3309923) (lf 3309923))) (node (node (lf 101716973740181) (lf 8265123215508996046876) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571222) (lf 14965932044) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255266907) (lf 97867675353100) (lf 8255266907) (lf 8255266907)) (lf 14362894422)))) (node (node (node (node (lf 1597573) (lf 105564055699520) (lf 1597573) (lf 1597573)) (node (lf 135801968418983) (lf 981880382318870574) (lf 135801968418983) (lf 135801968418983)) (node (lf 136903762043081) (lf 1004413777510744084) (lf 136903762043081) (lf 136903762043081)) (node (lf 139105067245789) (lf 945863679390810124) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5301723143) (lf 7896071233846752313360) (lf 5301723143) (lf 5301723143)) (node (lf 1728707) (lf 1008918479602712640) (lf 1728707) (lf 1728707)) (node (lf 778327) (lf 122609640865874) (lf 778327) (lf 778327)) (node (lf 3326221) (lf 97867675828274) (lf 3326221) (lf 3326221))) (node (node (lf 14698111115) (lf 136351522422836) (lf 14698111115) (lf 14698111115)) (node (lf 120410416455883) (lf 136353133035604) (lf 120410416455883) (lf 120410416455883)) (node (lf 7181262891) (lf 1098993765584724050) (lf 7181262891) (lf 7181262891)) (node (lf 3293515) (lf 972888582535184458) (lf 3293515) (lf 3293515))) (node (node (lf 1035927981061849222) (lf 138554572243056) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981902380672499858) (lf 14966784063) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9298276040563618513076) (lf 108864000294982) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3277173))) (node (node (node (lf 4630683653) (lf 1117005968225271886) (lf 4630683653) (lf 4630683653)) (node (lf 1531963) (lf 8855301945472603127860) (lf 1531963) (lf 1531963)) (node (lf 121510733439179) (lf 12819300518) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105583) (lf 972868788909965332) (lf 2105583) (lf 2105583))) (node (node (lf 9731956873) (lf 1117004867438575632) (lf 9731956873) (lf 9731956873)) (node (lf 1630279) (lf 9298140903429819285568) (lf 1630279) (lf 1630279)) (node (lf 141302345474209) (lf 1004421477313478724) (lf 141302345474209) (lf 141302345474209)) (node (lf 3227941) (lf 118758396592208) (lf 3227941) (lf 3227941))) (node (node (lf 14832378013) (lf 117660629778496) (lf 14832378013) (lf 14832378013)) (node (lf 14765629642) (lf 963883575726997582) (lf 14765629642) (lf 14765629642)) (node (lf 16175194319) (lf 97865662087180) (lf 16175194319) (lf 16175194319)) (node (lf 3342675) (lf 7969885260326791331908) (lf 3342675) (lf 3342675))) (node (node (lf 1974447) (lf 8855301932278463594524) (lf 1974447) (lf 1974447)) (node (lf 51133264076821) (lf 122608835166278) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577781975) (lf 108860778610758) (lf 16577781975) (lf 16577781975)) (lf 3359103))) (node (node (node (lf 13355901063) (lf 105562780467216) (lf 13355901063) (lf 13355901063)) (node (lf 16980123829) (lf 8043708256622689763380) (lf 16980123829) (lf 16980123829)) (node (lf 53332555817045) (lf 11140956255) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658067553) (lf 101165002522644) (lf 8658067553) (lf 8658067553))) (node (node (lf 7748434236364146507923) (lf 9298167898639304491024) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8486466157489772093634) (lf 8043708267617806041160) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990887) (lf 1004423676470984774) (lf 1990887) (lf 1990887)) (node (lf 3359031) (lf 107757508788266) (lf 3359031) (lf 3359031))) (node (node (lf 1269911) (lf 1671252) (lf 1269911) (lf 1269911)) (node (lf 1071978770998018190) (lf 9298239990318203011150) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679219) (lf 909808497716707348) (lf 7852679219) (lf 7852679219)) (node (lf 3293533) (lf 990900775847329862) (lf 3293533) (lf 3293533))) (node (node (lf 6863008549520194945170) (lf 7896134290838605381660) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511432038939215151174) (lf 81370235961356) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956054201) (lf 1098993766927073362) (lf 141303956054201) (lf 141303956054201)) (lf 1134996725959720976))) (node (node (node (lf 13624270987) (lf 8855139796094808195088) (lf 13624270987) (lf 13624270987)) (node (lf 175926223028256) (lf 8043645209526441345082) (lf 175926223028256) (lf 175926223028256)) (node (lf 139103053766861) (lf 1004411580500721714) (lf 139103053766861) (lf 139103053766861)) (node (lf 17248821441) (lf 1098959680724140052) (lf 17248821441) (lf 17248821441))) (node (node (lf 14429642899) (lf 138548935098396) (lf 14429642899) (lf 14429642899)) (node (lf 12101460473106039095364) (lf 8855446071655795523656) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15503777959) (lf 115455096930384) (lf 15503777959) (lf 15503777959)) (node (lf 3178821) (lf 97863783284786) (lf 3178821) (lf 3178821))) (node (node (lf 6510092321) (lf 15033172052) (lf 6510092321) (lf 6510092321)) (node (lf 12396716473473078722576) (lf 8265123247394833252438) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 66528306159701) (lf 97865662087210) (lf 66528306159701) (lf 66528306159701)) (lf 3228009)) (node (node (lf 134702322573461) (lf 9298167905236374257692) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332287348821) (lf 122610042732556) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980599003) (lf 11140956172) (lf 16980599003) (lf 16980599003)) (lf 16644333688)))) (node (node (node (node (lf 1597575) (lf 1135012670153392192) (lf 1597575) (lf 1597575)) (node (lf 9076653869361651826838) (lf 8855446057362144362542) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136354006221000) (lf 1004418175557320724) (lf 136354006221000) (lf 136354006221000)) (node (lf 17249050869) (lf 118753162035212) (lf 17249050869) (lf 17249050869))) (node (node (lf 11745239183) (lf 9150449830861283524624) (lf 11745239183) (lf 11745239183)) (node (lf 1459205866317692932) (lf 8855365002464456196160) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1827031) (lf 12348915807) (lf 1827031) (lf 1827031)) (node (lf 3227925) (lf 111063023796298) (lf 3227925) (lf 3227925))) (node (node (lf 15944730714125) (lf 12214501430) (lf 15944730714125) (lf 15944730714125)) (node (lf 120410282221707) (lf 1080981572004216918) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727060930667) (lf 118754504335448) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440975) (lf 12348915792) (lf 3440975) (lf 3440975))) (node (node (lf 1342130966965346314) (lf 8264925057125391384604) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 51133264076883) (lf 14966390796) (lf 51133264076883) (lf 51133264076883)) (node (lf 1135043461982748852) (lf 118759604944984) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 3375481))) (node (node (node (lf 13221666949) (lf 131952334995540) (lf 13221666949) (lf 13221666949)) (node (lf 12550824091) (lf 900818887158333492) (lf 12550824091) (lf 12550824091)) (node (lf 121510733373595) (lf 108864470302790) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056431) (lf 801722100888190996) (lf 2056431) (lf 2056431))) (node (node (lf 3422724115) (lf 9150512881256066826256) (lf 3422724115) (lf 3422724115)) (node (lf 56630687883271) (lf 9150666030031676768320) (lf 56630687883271) (lf 56630687883271)) (node (lf 1153045214564941984) (lf 122608700719172) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162411) (lf 118758396756056) (lf 3162411) (lf 3162411))) (node (node (lf 270359) (lf 136352327729216) (lf 270359) (lf 270359)) (node (lf 44535523139655) (lf 1117005965339295822) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 111059801817100) (lf 16040911055) (lf 16040911055)) (node (lf 3490135) (lf 7969939303522319876164) (lf 3490135) (lf 3490135))) (node (node (lf 1974417) (lf 7600959364060951412764) (lf 1974417) (lf 1974417)) (node (lf 64327672045637) (lf 14966390864) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147509) (lf 108860778840134) (lf 8121147509) (lf 8121147509)) (lf 3506559))) (node (node (node (lf 110510650499205) (lf 9664364560) (lf 110510650499205) (lf 110510650499205)) (node (lf 2072757) (lf 963869282075836468) (lf 2072757) (lf 2072757)) (node (lf 51133398294557) (lf 14966784042) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034753) (lf 101165002752020) (lf 8658034753) (lf 8658034753))) (node (node (lf 10182981059645083369476) (lf 95667980976156) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8486466157489704943750) (lf 9298086864632337252424) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925283) (lf 1099000917913403462) (lf 1925283) (lf 1925283)) (node (lf 3359035) (lf 972892974139195434) (lf 3359035) (lf 3359035))) (node (node (lf 1237135) (lf 16107798640) (lf 1237135) (lf 1237135)) (node (lf 44535523123217) (lf 1080981565829988436) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577896691) (lf 990873291009523732) (lf 16577896691) (lf 16577896691)) (node (lf 3408225) (lf 990907372917112912) (lf 3408225) (lf 3408225))) (node (node (lf 8929061901273685835922) (lf 963856087936303132) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441748167) (lf 122607492284428) (lf 119311441748167) (lf 119311441748167)) (node (lf 1121531563521802424) (lf 120955406745692) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 12215148598))) (node (node (node (lf 9887580933094851559428) (lf 7084360451406527102992) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1581241) (lf 1008908577555513402) (lf 1581241) (lf 1581241)) (node (lf 123709890863261) (lf 1004418177570586674) (lf 123709890863261) (lf 123709890863261)) (node (lf 3219847) (lf 9002956945263654748180) (lf 3219847) (lf 3219847))) (node (node (lf 963870385950048390) (lf 11677630510) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 119310502109321) (lf 9298276015816687157320) (lf 119310502109321) (lf 119310502109321)) (node (lf 991335) (lf 120952655151184) (lf 991335) (lf 991335)) (node (lf 3293509) (lf 1098976173398786098) (lf 3293509) (lf 3293509))) (node (node (lf 15100813457) (lf 119861129461846) (lf 15100813457) (lf 15100813457)) (node (lf 63228026216531) (lf 8855446079352376918102) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727329169461) (lf 111059801817130) (lf 68727329169461) (lf 68727329169461)) (lf 3195245)) (node (node (lf 16443154581) (lf 819750795330633774) (lf 16443154581) (lf 16443154581)) (node (lf 66526963769431) (lf 134148203995148) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846250203) (lf 118753161723916) (lf 16846250203) (lf 16846250203)) (lf 927831143905607708))))) (node (node (node (node (node (lf 155655) (lf 1116982328255512604) (lf 155655) (lf 155655)) (node (lf 1396180759832092694) (lf 7600959373956556062766) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 66526963769417) (lf 1004400583371014164) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727732084845) (lf 108863999754252) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1171471) (lf 8855247882485865283600) (lf 1171471) (lf 1171471)) (node (lf 565315) (lf 8265042170506912530496) (lf 565315) (lf 565315)) (node (lf 1135030266232520860) (lf 122607492759602) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3326211) (lf 1098959680724369428) (lf 3326211) (lf 3326211))) (node (node (lf 10537361555) (lf 13691682868) (lf 10537361555) (lf 10537361555)) (node (lf 118760746287240) (lf 1080977173957705806) (lf 118760746287240) (lf 118760746287240)) (node (lf 991305) (lf 134155384815696) (lf 991305) (lf 991305)) (node (lf 3260743) (lf 990899682509815876) (lf 3260743) (lf 3260743))) (node (node (lf 434181) (lf 131956025983066) (lf 434181) (lf 434181)) (node (lf 102158438020455122562727954) (lf 9150666044325327929434) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936103172250435636) (lf 9127690282) (lf 13724936103172250435636) (lf 13724936103172250435636)) (lf 3285391))) (node (node (node (lf 1597587) (lf 113263389204558) (lf 1597587) (lf 1597587)) (node (lf 136902151184565) (lf 7379535397975390371892) (lf 136902151184565) (lf 136902151184565)) (node (lf 51133398278171) (lf 122605479493652) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056863) (lf 134148204101644) (lf 1056863) (lf 1056863))) (node (node (lf 13892706439) (lf 9150485859658302554128) (lf 13892706439) (lf 13892706439)) (node (lf 125907571875973) (lf 1080969471202066496) (lf 125907571875973) (lf 125907571875973)) (node (lf 106390194929471084095537232) (lf 909834883244310596) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3391773) (lf 134152767979636) (lf 3391773) (lf 3391773))) (node (node (lf 10478164980977407000588) (lf 12482936890) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8634004080183119200394) (lf 1135026966556016730) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1957999) (lf 122610311331932) (lf 1957999) (lf 1957999)) (node (lf 3260753) (lf 990910677626093656) (lf 3260753) (lf 3260753))) (node (node (lf 11745419407) (lf 9297969746852769595420) (lf 11745419407) (lf 11745419407)) (node (lf 64327672045651) (lf 14966390826) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986667575) (lf 107761266982980) (lf 7986667575) (lf 7986667575)) (lf 3219847))) (node (node (node (lf 9597689991) (lf 1080987066810892384) (lf 9597689991) (lf 9597689991)) (node (lf 1581243) (lf 9298059832039456702516) (lf 1581243) (lf 1581243)) (node (lf 138003407790235) (lf 14966636624) (lf 138003407790235) (lf 138003407790235)) (node (lf 2023615) (lf 828760197903564820) (lf 2023615) (lf 2023615))) (node (node (lf 12013707411) (lf 1116971880478834704) (lf 12013707411) (lf 12013707411)) (node (lf 118211393167559) (lf 963882483865796680) (lf 118211393167559) (lf 118211393167559)) (node (lf 1594336947366314050) (lf 108858027147334) (lf 1594336947366314050) (lf 1594336947366314050)) (node (lf 3506479) (lf 107764488110122) (lf 3506479) (lf 3506479))) (node (node (lf 188431) (lf 117661166649416) (lf 188431) (lf 188431)) (node (lf 131405532717255) (lf 8265123242996786741326) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211053) (lf 134149546344460) (lf 7584211053) (lf 7584211053)) (node (lf 3359067) (lf 972885278900027460) (lf 3359067) (lf 3359067))) (node (node (lf 11289920813158069854226) (lf 112160655704092) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 102762974708232082422267924) (lf 120955406639196) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13872528070710259515480) (lf 115457848393808) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 900809545336029200))) (node (node (node (lf 109960827576454) (lf 136349106503696) (lf 109960827576454) (lf 109960827576454)) (node (lf 516155) (lf 8855419039062914973748) (lf 516155) (lf 516155)) (node (lf 68725718556701) (lf 14965932074) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050865) (lf 8117450179329202356244) (lf 17249050865) (lf 17249050865))) (node (node (lf 98966516703378) (lf 113260167282716) (lf 98966516703378) (lf 98966516703378)) (node (lf 48933703852103) (lf 1117002666804412488) (lf 48933703852103) (lf 48933703852103)) (node (lf 16376438980) (lf 972888576562495562) (lf 16376438980) (lf 16376438980)) (node (lf 3350935) (lf 972878686527881266) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627507527822) (lf 119860592590926) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 53331750363153) (lf 1135026961187029076) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880243) (lf 107763280707652) (lf 16577880243) (lf 16577880243)) (node (lf 3539297) (lf 8117540285406610391122) (lf 3539297) (lf 3539297))) (node (node (lf 7852171285) (lf 1134992876326518812) (lf 7852171285) (lf 7852171285)) (node (lf 118211661586583) (lf 122608834625548) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 101165002031116) (lf 8389615707) (lf 8389615707)) (lf 13825761358)))) (node (node (node (node (lf 1138821) (lf 1080966176089964602) (lf 1138821) (lf 1138821)) (node (lf 101717107859607) (lf 1117004869451841582) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900407449987481672) (lf 891794096455729172) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 14020102025499227619436) (lf 120958627840012) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 5301739535) (lf 918839886764048400) (lf 5301739535) (lf 5301739535)) (node (lf 1614019) (lf 927853686309896256) (lf 1614019) (lf 1614019)) (node (lf 1826911) (lf 122609103994954) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 101167016493106) (lf 3244301) (lf 3244301))) (node (node (lf 12550627475) (lf 119858847760436) (lf 12550627475) (lf 12550627475)) (node (lf 12175256455500754599946) (lf 119860458373204) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7315742795) (lf 1004423677276291154) (lf 7315742795) (lf 7315742795)) (node (lf 3195211) (lf 108863999836230) (lf 3195211) (lf 3195211))) (node (node (lf 819750800901554310) (lf 136354475212896) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 133605092909203) (lf 9298276037806919712880) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028021) (lf 97865662562354) (lf 139104933028021) (lf 139104933028021)) (lf 3539313))) (node (node (node (lf 106501) (lf 113260637093966) (lf 106501) (lf 106501)) (node (lf 136351858475188) (lf 7896071253637961613364) (lf 136351858475188) (lf 136351858475188)) (node (lf 104575551798932480008470554) (lf 14966636586) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 115457138689183988937637950) (lf 882796796362391572) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 44531361898509) (lf 981896878617214992) (lf 44531361898509) (lf 44531361898509)) (node (lf 8412634141899923931268) (lf 8265123235300205346880) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106390194929471083827036192) (lf 945863680263340100) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3473695) (lf 990899681301856324) (lf 3473695) (lf 3473695))) (node (node (lf 14832345243) (lf 13691781184) (lf 14832345243) (lf 14832345243)) (node (lf 120960038027460) (lf 1117024662674407536) (lf 120960038027460) (lf 120960038027460)) (node (lf 7449731119) (lf 134155384815724) (lf 7449731119) (lf 7449731119)) (node (lf 3227987) (lf 1098999267706437724) (lf 3227987) (lf 3227987))) (node (node (lf 1071961176664227982) (lf 864776895999770652) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158293) (lf 107761267105860) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130743) (lf 107761267212356) (lf 16712130743) (lf 16712130743)) (lf 3441021))) (node (node (node (lf 11208351879) (lf 98965710602256) (lf 11208351879) (lf 11208351879)) (node (lf 2072763) (lf 1080976072835465268) (lf 2072763) (lf 2072763)) (node (lf 9224371956933029609626) (lf 120959098208348) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105473) (lf 7969795161945964691476) (lf 2105473) (lf 2105473))) (node (node (lf 12013756563) (lf 9150566924451595370512) (lf 12013756563) (lf 12013756563)) (node (lf 118210990497927) (lf 1117004871196672072) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876163) (lf 972886377539240006) (lf 1876163) (lf 1876163)) (node (lf 3375413) (lf 120958627840042) (lf 3375413) (lf 3375413))) (node (node (lf 1319055) (lf 136352864600136) (lf 1319055) (lf 1319055)) (node (lf 1071978770998051014) (lf 9150593980134220103758) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17181843694) (lf 101165002981396) (lf 17181843694) (lf 17181843694)) (node (lf 3539291) (lf 909835981749305414) (lf 3539291) (lf 3539291))) (node (node (lf 133603213615283) (lf 1080976071224852508) (lf 133603213615283) (lf 133603213615283)) (node (lf 48934106587159) (lf 134149546344511) (lf 48934106587159) (lf 48934106587159)) (node (lf 141303956283609) (lf 134149546344528) (lf 141303956283609) (lf 141303956283609)) (lf 1008895936393117712))) (node (node (node (lf 2885787659) (lf 7379400270195359711248) (lf 2885787659) (lf 2885787659)) (node (lf 1564859) (lf 7379535399074901999670) (lf 1564859) (lf 1564859)) (node (lf 123709890977997) (lf 134148203995178) (lf 123709890977997) (lf 123709890977997)) (node (lf 17249018049) (lf 945837291111841812) (lf 17249018049) (lf 17249018049))) (node (node (lf 5838659591) (lf 123155772080156) (lf 5838659591) (lf 5838659591)) (node (lf 5436416069) (lf 8265123239698251857992) (lf 5436416069) (lf 5436416069)) (node (lf 16040911015) (lf 122609103372362) (lf 16040911015) (lf 16040911015)) (node (lf 3506497) (lf 9002902918560800620594) (lf 3506497) (lf 3506497))) (node (node (lf 6509830173) (lf 138552290541646) (lf 6509830173) (lf 6509830173)) (node (lf 12396644407632502259728) (lf 1117024657037197396) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9224480056519836713138) (lf 120957420240988) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3342691) (lf 1098993765584830546) (lf 3342691) (lf 3342691))) (node (node (lf 134702591025331) (lf 8855419025868775440412) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798002144061472918) (lf 115455096930316) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8255135803) (lf 12349390860) (lf 8255135803) (lf 8255135803)) (lf 14631067738)))) (node (node (node (node (lf 1138823) (lf 1008911880586788928) (lf 1138823) (lf 1138823)) (node (lf 7010591510958326464662) (lf 1008901980485746734) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136904298930377) (lf 81370236452884) (lf 136904298930377) (lf 136904298930377)) (node (lf 16980599029) (lf 1098987168514752524) (lf 16980599029) (lf 16980599029))) (node (node (lf 5301985295) (lf 8043645186436697161744) (lf 5301985295) (lf 5301985295)) (node (lf 1613893) (lf 1080976073640771648) (lf 1613893) (lf 1613893)) (node (lf 778319) (lf 118760075100248) (lf 778319) (lf 778319)) (node (lf 3375377) (lf 1098976176754294834) (lf 3375377) (lf 3375377))) (node (node (lf 14698373275) (lf 138550545711156) (lf 14698373275) (lf 14698373275)) (node (lf 129206509478091) (lf 138552156323924) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943819) (lf 1099000918718709842) (lf 16040943819) (lf 16040943819)) (node (lf 3342667) (lf 111063023321162) (lf 3342667) (lf 3342667))) (node (node (lf 8486322024707295297670) (lf 138555109113976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1089988771729391762) (lf 122609103093823) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135043461982863540) (lf 111063023550538) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3309941))) (node (node (node (lf 565253) (lf 1135020366734786638) (lf 565253) (lf 565253)) (node (lf 11585104751532957909034) (lf 9298023803242437673012) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 138003542139091) (lf 14966784166) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105567) (lf 990883187419480084) (lf 2105567) (lf 2105567))) (node (node (lf 10805715081) (lf 1135019265948090384) (lf 10805715081) (lf 10805715081)) (node (lf 47834058006599) (lf 8855446067257749012544) (lf 47834058006599) (lf 47834058006599)) (node (lf 1153045214564942040) (lf 990899676537126980) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260709) (lf 120957419880528) (lf 3260709) (lf 3260709))) (node (node (lf 14832345237) (lf 119859653066816) (lf 14832345237) (lf 14832345237)) (node (lf 120960038027460) (lf 981897974504915022) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194287) (lf 12349145100) (lf 16175194287) (lf 16175194287)) (node (lf 3424597) (lf 909834882237677636) (lf 3424597) (lf 3424597))) (node (node (lf 12953444497) (lf 9150449837458353291292) (lf 12953444497) (lf 12953444497)) (node (lf 64327403610181) (lf 111059801989194) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781943) (lf 945864782526431302) (lf 16577781943) (lf 16577781943)) (lf 3383707))) (node (node (node (lf 13356032135) (lf 109960827043856) (lf 13356032135) (lf 13356032135)) (node (lf 1581213) (lf 8265069185507607035956) (lf 1581213) (lf 1581213)) (node (lf 68725987057755) (lf 14966636652) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067521) (lf 945857086750343188) (lf 8658067521) (lf 8658067521))) (node (node (lf 1220629) (lf 9150666003643397701648) (lf 1220629) (lf 1220629)) (node (lf 7896134315035445444742) (lf 8265069196502723313736) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892547) (lf 108858899685446) (lf 1892547) (lf 1892547)) (node (lf 3424567) (lf 972888576092618794) (lf 3424567) (lf 3424567))) (node (node (lf 1269903) (lf 14362968150) (lf 1269903) (lf 1269903)) (node (lf 8781650092016033906830) (lf 9298276019115222040654) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896979) (lf 81372987916308) (lf 7986896979) (lf 7986896979)) (node (lf 3342685) (lf 945866977925791818) (lf 3342685) (lf 3342685))) (node (node (lf 8929061901273753084066) (lf 8043708243428550230044) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 103366625961301253300994070) (lf 122605478772748) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153058410315284696) (lf 990910674404868184) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 10940022812))) (node (node (node (lf 13624369291) (lf 7084333429808762830864) (lf 13624369291) (lf 13624369291)) (node (lf 175930450911294) (lf 918844287629197370) (lf 175930450911294) (lf 175930450911294)) (node (lf 121510733389981) (lf 1004413779524010034) (lf 121510733389981) (lf 121510733389981)) (node (lf 9482761497348356702400) (lf 7969939277134040809492) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 12282159239) (lf 98967723868206) (lf 12282159239) (lf 12282159239)) (node (lf 119310502125765) (lf 9298167929425630068808) (lf 119310502125765) (lf 119310502125765)) (node (lf 1108016365720617126) (lf 122609640030288) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3195205) (lf 1098976173398556722) (lf 3195205) (lf 3195205))) (node (node (lf 10805813393) (lf 16107044948) (lf 10805813393) (lf 10805813393)) (node (lf 1728595) (lf 8855419057754612645974) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 12349145130) (lf 68727597867093) (lf 68727597867093)) (lf 3309929)) (node (node (lf 12416622741) (lf 9150666010240467468316) (lf 12416622741) (lf 12416622741)) (node (lf 48934106603593) (lf 120952655151116) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980598971) (lf 134151559610380) (lf 16980598971) (lf 16980598971)) (lf 16912769148)))) (node (node (node (node (lf 1204363) (lf 112163609141320) (lf 1204363) (lf 1204363)) (node (lf 9076653868811560468630) (lf 9298167915131978907694) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454570696) (lf 972858889748545556) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17249050845) (lf 134148203872268) (lf 17249050845) (lf 17249050845))) (node (node (lf 13892722831) (lf 9298023783451228373008) (lf 13892722831) (lf 13892722831)) (node (lf 11953868501719538221060) (lf 9150512907644345892928) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1827023) (lf 14966784108) (lf 1827023) (lf 1827023)) (node (lf 3277077) (lf 12349390928) (lf 3277077) (lf 3277077))) (node (node (lf 18143888187405) (lf 119858981978166) (lf 18143888187405) (lf 18143888187405)) (node (lf 129207314800843) (lf 1135024767532761174) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639378441600868458) (lf 122610042896472) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3490127) (lf 134152767570000) (lf 3490127) (lf 3490127))) (node (node (lf 1433647) (lf 7084360458003596869660) (lf 1433647) (lf 1433647)) (node (lf 48933972369477) (lf 81372988039188) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023543) (lf 120958628200540) (lf 2023543) (lf 2023543)) (lf 3424633))) (node (node (node (lf 107762072748165) (lf 136350381572180) (lf 107762072748165) (lf 107762072748165)) (node (lf 16845856947) (lf 7896107282434980642868) (lf 16845856947) (lf 16845856947)) (node (lf 138003542139035) (lf 122608835412038) (lf 138003542139035) (lf 138003542139035)) (node (lf 2056415) (lf 101165002211348) (lf 2056415) (lf 2056415))) (node (node (lf 5570207763) (lf 9298086833846011674640) (lf 5570207763) (lf 5570207763)) (node (lf 98531217821735768226848834) (lf 9298239982621621616704) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1153045214564909216) (lf 1098986069003329604) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3309867) (lf 1098999266498478172) (lf 3309867) (lf 3309867))) (node (node (lf 778273) (lf 138551351017536) (lf 778273) (lf 778273)) (node (lf 61028331806791) (lf 1135020364117213262) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040911023) (lf 9127460876) (lf 16040911023) (lf 16040911023)) (node (lf 3178841) (lf 8117513256112264724548) (lf 3178841) (lf 3178841))) (node (node (lf 131954281660560) (lf 8043681221830785957916) (lf 131954281660560) (lf 131954281660560)) (node (lf 51132995510293) (lf 115457848500306) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147481) (lf 1098987169857306694) (lf 8121147481) (lf 8121147481)) (lf 3539327))) (node (node (node (lf 79174032212100) (lf 117657408552976) (lf 79174032212100) (lf 79174032212100)) (node (lf 16980025501) (lf 981883680853753908) (lf 16980025501) (lf 16980025501)) (node (lf 68725718605853) (lf 107758515421226) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657969249) (lf 1098979474081218580) (lf 8657969249) (lf 8657969249))) (node (node (lf 83418980840616371454885892) (lf 98966515908636) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1646665) (lf 963880277192114248) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 111057050402890) (lf 1990851) (lf 1990851)) (node (lf 3391803) (lf 990910671452045354) (lf 3391803) (lf 3391803))) (node (node (lf 1564823) (lf 16644669560) (lf 1564823) (lf 1564823)) (node (lf 62128917192783) (lf 1117010363385823316) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846332147) (lf 81372988145684) (lf 16846332147) (lf 16846332147)) (node (lf 3440993) (lf 1098993765584617552) (lf 3440993) (lf 3440993))) (node (node (lf 1482805) (lf 981870486714220572) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 14966784012) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153058410315055288) (lf 1098999264485212252) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 12483584058))) (node (node (node (lf 1206973497100812292) (lf 7379508356586416799760) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 17248559289) (lf 918844288031850560) (lf 17248559289) (lf 17248559289)) (node (lf 139103322218653) (lf 972875382422962226) (lf 139103322218653) (lf 139103322218653)) (node (lf 3252619) (lf 8117540251321749930004) (lf 3252619) (lf 3252619))) (node (node (lf 3959660571) (lf 123156980039726) (lf 3959660571) (lf 3959660571)) (node (lf 118760746303684) (lf 113263388557390) (lf 118760746303684) (lf 118760746303684)) (node (lf 843849) (lf 122610311200848) (lf 843849) (lf 843849)) (node (lf 3342661) (lf 891820490707484740) (lf 3342661) (lf 3342661))) (node (node (lf 15101075617) (lf 123159664394326) (lf 15101075617) (lf 15101075617)) (node (lf 50033618214931) (lf 9298167937122211463254) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936103172250681428) (lf 9127460906) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3244397)) (node (node (lf 1098979476296319124) (lf 7379535394676855488558) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526426882121) (lf 134155384815628) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846250171) (lf 134148203560972) (lf 16846250171) (lf 16846250171)) (lf 89620667334684))))) (node (node (node (node (node (lf 155659) (lf 864790095440904244) (lf 155659) (lf 155659)) (node (lf 101717107957927) (lf 9150485876150976970798) (lf 101717107957927) (lf 101717107957927)) (node (lf 103972048137830297584173128) (lf 122607895740436) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 70926889558125) (lf 111063023042572) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1140973579) (lf 9297969740255699828752) (lf 1140973579) (lf 1140973579)) (node (lf 581699) (lf 8855337980866691924032) (lf 581699) (lf 581699)) (node (lf 9298167940976811278492) (lf 1099000916571226162) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3457287) (lf 97867675353130) (lf 3457287) (lf 3457287))) (node (node (lf 10537361547) (lf 113261777895476) (lf 10537361547) (lf 10537361547)) (node (lf 1663051) (lf 1117005970976735310) (lf 1663051) (lf 1663051)) (node (lf 1621361844068073544) (lf 972892974609006674) (lf 1621361844068073544) (lf 1621361844068073544)) (node (lf 3342663) (lf 107764488437828) (lf 3342663) (lf 3342663))) (node (node (lf 19596214276) (lf 136354072559706) (lf 19596214276) (lf 19596214276)) (node (lf 102158438020456222074355730) (lf 9298239996915272777818) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104933028083) (lf 134149546344490) (lf 139104933028083) (lf 139104933028083)) (lf 3375473))) (node (node (node (lf 7158066364012550996100) (lf 123158993854560) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105565532897460) (lf 918839889179967540) (lf 105565532897460) (lf 105565532897460)) (node (lf 67626206978123) (lf 1098959680724262932) (lf 67626206978123) (lf 67626206978123)) (node (lf 1007735) (lf 91269397561364) (lf 1007735) (lf 1007735))) (node (node (lf 13892968591) (lf 9298059812248247402512) (lf 13892968591) (lf 13892968591)) (node (lf 125907840311429) (lf 1116998268757901376) (lf 125907840311429) (lf 125907840311429)) (node (lf 106389051217826615441096736) (lf 1004413780731969604) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3490077) (lf 107763280248900) (lf 3490077) (lf 3490077))) (node (node (lf 10478164982626875768844) (lf 131953878499386) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 8634058123378647646346) (lf 1080987069562355808) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584211023) (lf 1098999263142862940) (lf 7584211023) (lf 7584211023)) (node (lf 3293521) (lf 118759604715608) (lf 3293521) (lf 3293521))) (node (node (lf 16040452263) (lf 7084387479601361141788) (lf 16040452263) (lf 16040452263)) (node (lf 51132995624981) (lf 97865662455858) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130803) (lf 945863683014803524) (lf 16712130803) (lf 16712130803)) (lf 3375485))) (node (node (node (lf 10134560903) (lf 1135039058432458864) (lf 10134560903) (lf 10134560903)) (node (lf 16980123835) (lf 927853685504589876) (lf 16980123835) (lf 16980123835)) (node (lf 9224371956933029675210) (lf 115461540069458) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958111) (lf 7231925398996240449556) (lf 1958111) (lf 1958111))) (node (node (lf 14161191059) (lf 1134986279256752144) (lf 14161191059) (lf 14161191059)) (node (lf 127007486189767) (lf 981896882375311432) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892581) (lf 122608834707526) (lf 1892581) (lf 1892581)) (node (lf 3162419) (lf 111063023042602) (lf 3162419) (lf 3162419))) (node (node (lf 86441664369572614215221262) (lf 119860189937736) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 113813078204559) (lf 8855419053356566134862) (lf 113813078204559) (lf 113813078204559)) (node (lf 8657969261) (lf 91269398331412) (lf 8657969261) (lf 8657969261)) (node (lf 3391835) (lf 9002983993249698086980) (lf 3391835) (lf 3391835))) (node (node (lf 102816619602099) (lf 963882480913006620) (lf 102816619602099) (lf 102816619602099)) (node (lf 1761367) (lf 122610311561308) (lf 1761367) (lf 1761367)) (node (lf 136905775554777) (lf 118756383326288) (lf 136905775554777) (lf 136905775554777)) (lf 112161125957648))) (node (node (node (lf 109960827576452) (lf 138548129792016) (lf 109960827576452) (lf 109960827576452)) (node (lf 516151) (lf 8855446060660679245876) (lf 516151) (lf 516151)) (node (lf 12839492374438441861204) (lf 122610042732586) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17249050849) (lf 882786898073387028) (lf 17249050849) (lf 17249050849))) (node (node (lf 98966046916740) (lf 10469670940) (lf 98966046916740) (lf 98966046916740)) (node (lf 5436416071) (lf 1135017065582329928) (lf 5436416071) (lf 5436416071)) (node (lf 1892455) (lf 1004421477716131914) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 101167016017970) (lf 3375425) (lf 3375425))) (node (node (lf 1318945) (lf 123159127523406) (lf 1318945) (lf 1318945)) (node (lf 62127843385361) (lf 1080987063388209236) (lf 62127843385361) (lf 62127843385361)) (node (lf 16846315731) (lf 11141185616) (lf 16846315731) (lf 16846315731)) (node (lf 3162467) (lf 972892975481421906) (lf 3162467) (lf 3162467))) (node (node (lf 1387172460461703188) (lf 8265105201110486532124) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9076798002144061571270) (lf 111057050353676) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615675) (lf 882786895388639244) (lf 8389615675) (lf 8389615675)) (lf 1335380)))) (node (node (node (node (lf 1204357) (lf 900825483422752832) (lf 1204357) (lf 1204357)) (node (lf 135802102669479) (lf 9298086850338686091310) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509769) (lf 1004411578487455764) (lf 123709622509769) (lf 123709622509769)) (node (lf 14020102025499227619420) (lf 12348915724) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 5301723147) (lf 7600923328666862616592) (lf 5301723147) (lf 5301723147)) (node (lf 1630403) (lf 112163071623232) (lf 1630403) (lf 1630403)) (node (lf 794719) (lf 12348809296) (lf 794719) (lf 794719)) (node (lf 3260685) (lf 882803394640117810) (lf 3260685) (lf 3260685))) (node (node (lf 14698111123) (lf 123157382692916) (lf 14698111123) (lf 14698111123)) (node (lf 12175328513094792527882) (lf 123158993305684) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7315742763) (lf 115455969452114) (lf 7315742763) (lf 7315742763)) (node (lf 3244363) (lf 972886383511928902) (lf 3244363) (lf 3244363))) (node (node (lf 1035927981531652258) (lf 138553498501216) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 133605361344659) (lf 122605479125012) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905641205941) (lf 1098976174741028914) (lf 136905641205941) (lf 136905641205941)) (lf 3178869))) (node (node (node (lf 4630618117) (lf 1008919577168183374) (lf 4630618117) (lf 4630618117)) (node (lf 136352328261814) (lf 8043645206227906461748) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357961242) (lf 105015307190322) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105595) (lf 91269397872660) (lf 2105595) (lf 2105595))) (node (node (lf 10035389081661512728588) (lf 1008918476381487120) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1026930679425286276) (lf 8855419045659984740416) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 141302345474265) (lf 1004418178778546244) (lf 141302345474265) (lf 141302345474265)) (node (lf 3490079) (lf 107763280478276) (lf 3490079) (lf 3490079))) (node (node (lf 10805813397) (lf 113262583201856) (lf 10805813397) (lf 10805813397)) (node (lf 120960038027460) (lf 1135039061183922288) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194347) (lf 81372987424780) (lf 16175194347) (lf 16175194347)) (node (lf 3277139) (lf 134152767570028) (lf 3277139) (lf 3277139))) (node (node (lf 1581231) (lf 8043645193033766928412) (lf 1581231) (lf 1581231)) (node (lf 51133264076869) (lf 122608700948548) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577880279) (lf 1098986070345678916) (lf 16577880279) (lf 16577880279)) (lf 3506557))) (node (node (node (lf 13355835527) (lf 100065222246416) (lf 13355835527) (lf 13355835527)) (node (lf 16980074653) (lf 1135019268364009524) (lf 16980074653) (lf 16980074653)) (node (lf 9224371956382669815962) (lf 122610311807068) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067577) (lf 801722104780570644) (lf 8658067577) (lf 8658067577))) (node (node (lf 14161240211) (lf 9298140877041540218896) (lf 14161240211) (lf 14161240211)) (node (lf 127008023109831) (lf 1135019269706186824) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876131) (lf 1004421477447696454) (lf 1876131) (lf 1876131)) (node (lf 3424565) (lf 12348915754) (lf 3424565) (lf 3424565))) (node (node (lf 1564833) (lf 138551887888456) (lf 1564833) (lf 1564833)) (node (lf 999912930287337614) (lf 9298167932724164952142) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1990771) (lf 882786899952435220) (lf 1990771) (lf 1990771)) (node (lf 3244381) (lf 945864778902536262) (lf 3244381) (lf 3244381))) (node (node (lf 102816619585683) (lf 1135019266753396764) (lf 102816619585683) (lf 102816619585683)) (node (lf 65426781003847) (lf 134149546344543) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956283577) (lf 990907375869984850) (lf 141303956283577) (lf 141303956283577)) (lf 1080953530431176720))) (node (node (node (lf 5033271307) (lf 702640712344371216) (lf 5033271307) (lf 5033271307)) (node (lf 1564855) (lf 927841584434233398) (lf 1564855) (lf 1564855)) (node (lf 139103322218715) (lf 122607895986226) (lf 139103322218715) (lf 139103322218715)) (node (lf 17248952545) (lf 972858889278717972) (lf 17248952545) (lf 17248952545))) (node (node (lf 5838921751) (lf 131951865233436) (lf 5838921751) (lf 5838921751)) (node (lf 5973286981) (lf 8855419050058031251528) (lf 5973286981) (lf 5973286981)) (node (lf 16577781959) (lf 1098989367538212938) (lf 16577781959) (lf 16577781959)) (node (lf 3522881) (lf 972875381953134642) (lf 3522881) (lf 3522881))) (node (node (lf 4362346513) (lf 14362001492) (lf 4362346513) (lf 4362346513)) (node (lf 12396716465226540187664) (lf 1135039055815114836) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2007157) (lf 11141185644) (lf 2007157) (lf 2007157)) (node (lf 3178857) (lf 1098997064119713880) (lf 3178857) (lf 3178857))) (node (node (lf 12148170901) (lf 9298140883638609985564) (lf 12148170901) (lf 12148170901)) (node (lf 9076798001593970114710) (lf 122609640030220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 11140726796) (lf 16980599027) (lf 16980599027)) (lf 15033720928)))) (node (node (node (node (lf 1204359) (lf 1080969474624847936) (lf 1204359) (lf 1204359)) (node (lf 9076653869361651925158) (lf 8855401021365870575662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159866687688) (lf 122605479264276) (lf 123159866687688) (lf 123159866687688)) (node (lf 16980599005) (lf 1098989367538040844) (lf 16980599005) (lf 16980599005))) (node (node (lf 9731956875) (lf 8265006115321614434320) (lf 9731956875) (lf 9731956875)) (node (lf 1459212463588810818) (lf 927847081992372288) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1843423) (lf 122610043519064) (lf 1843423) (lf 1843423)) (node (lf 3457297) (lf 107764488912964) (lf 3457297) (lf 3457297))) (node (node (lf 8043618171440365453450) (lf 105565330604086) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 113813212455051) (lf 981902380201885782) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846250187) (lf 990910671653404760) (lf 16846250187) (lf 16846250187)) (node (lf 3359055) (lf 118759604551760) (lf 3359055) (lf 3359055))) (node (node (lf 1342104577880973322) (lf 6641611578635998052380) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1089990970752647314) (lf 134153237332063) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1117027414004498612) (lf 12349145168) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3342709))) (node (node (node (lf 10000343173) (lf 119857706909780) (lf 10000343173) (lf 10000343173)) (node (lf 11585104751532957909018) (lf 918844287226544180) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 121510733439131) (lf 107764958675012) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105535) (lf 91269398102036) (lf 2105535) (lf 2105535))) (node (node (lf 87970662170760) (lf 927820693713305616) (lf 87970662170760) (lf 87970662170760)) (node (lf 47833655336967) (lf 9150593972437638709312) (lf 47833655336967) (lf 47833655336967)) (node (lf 1013431976714764448) (lf 1004423676336767044) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309861) (lf 1098993768940339282) (lf 3309861) (lf 3309861))) (node (node (lf 990879889489084564) (lf 123158187999296) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14765629636) (lf 1008919572671791182) (lf 14765629636) (lf 14765629636)) (node (lf 16040943823) (lf 107761266884620) (lf 16040943823) (lf 16040943823)) (node (lf 3408215) (lf 972885277557784644) (lf 3408215) (lf 3408215))) (node (node (lf 1581201) (lf 9298023790048298139676) (lf 1581201) (lf 1581201)) (node (lf 48933972254741) (lf 122609103601738) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577650871) (lf 972886380290703430) (lf 16577650871) (lf 16577650871)) (lf 3408255))) (node (node (node (lf 7305658333200028598407) (lf 13691387920) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 2072769) (lf 8855364995867386429492) (lf 2072769) (lf 2072769)) (node (lf 53332555816989) (lf 134153237741684) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034801) (lf 972878684514615316) (lf 8658034801) (lf 8658034801))) (node (node (lf 46732801187861) (lf 9298239956233342550032) (lf 46732801187861) (lf 46732801187861)) (node (lf 8486430125394151096454) (lf 8855365006862502707272) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892515) (lf 122608834936902) (lf 1892515) (lf 1892515)) (node (lf 3506487) (lf 118753162035242) (lf 3506487) (lf 3506487))) (node (node (lf 1564827) (lf 14631403610) (lf 1564827) (lf 1564827)) (node (lf 53331750412361) (lf 981902372551442516) (lf 53331750412361) (lf 53331750412361)) (node (lf 8255332435) (lf 945837294735736852) (lf 8255332435) (lf 8255332435)) (node (lf 3318163) (lf 990902974870585418) (lf 3318163) (lf 3318163))) (node (node (lf 8929043885775664726162) (lf 8265069172313467502620) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215151126) (lf 12819152908) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410315284664) (lf 118756383490136) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 11678277678))) (node (node (node (lf 111061010333835) (lf 918829991159250960) (lf 111061010333835) (lf 111061010333835)) (node (lf 1441222253865320480) (lf 900822185693216826) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 139103053766813) (lf 97862910869554) (lf 139103053766813) (lf 139103053766813)) (node (lf 3162371) (lf 8117513229723985657876) (lf 3162371) (lf 3162371))) (node (node (lf 14429642887) (lf 105564793733166) (lf 14429642887) (lf 14429642887)) (node (lf 110514274869385) (lf 9150666034429723279432) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584145481) (lf 118753631862864) (lf 7584145481) (lf 7584145481)) (node (lf 3227973) (lf 972875383295377458) (lf 3227973) (lf 3227973))) (node (node (lf 15100813469) (lf 16643981396) (lf 15100813469) (lf 15100813469)) (node (lf 50033618231379) (lf 9150566962934502342742) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867061) (lf 107761266884650) (lf 68727597867061) (lf 68727597867061)) (lf 3342697)) (node (node (lf 16443187381) (lf 9298239962830412316700) (lf 16443187381) (lf 16443187381)) (node (lf 66526426882133) (lf 122610311200780) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846315739) (lf 97859890659340) (lf 16846315739) (lf 16846315739)) (lf 810737553593761820)))) (node (node (node (node (lf 1335435) (lf 927851485340483656) (lf 1335435) (lf 1335435)) (node (lf 106115288719541) (lf 7379517383576880857140) (lf 106115288719541) (lf 106115288719541)) (node (lf 136354476007624) (lf 1004421474092253204) (lf 136354476007624) (lf 136354476007624)) (node (lf 16980549853) (lf 972892974139195404) (lf 16980549853) (lf 16980549853))) (node (node (lf 11745222795) (lf 918844284810625040) (lf 11745222795) (lf 11745222795)) (node (lf 1459212463387459588) (lf 963875879145603136) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1843297) (lf 134155385372788) (lf 1843297) (lf 1843297)) (node (lf 3293461) (lf 118759605190744) (lf 3293461) (lf 3293461))) (node (node (lf 51129237020685) (lf 123157516910646) (lf 51129237020685) (lf 51129237020685)) (node (lf 120410416439435) (lf 1008926176989413466) (lf 120410416439435) (lf 120410416439435)) (node (lf 200118633341034) (lf 1098997064119607384) (lf 200118633341034) (lf 200118633341034)) (node (lf 3178833) (lf 972892980581695570) (lf 3178833) (lf 3178833))) (node (node (lf 1360147564766552106) (lf 7379508363183486566428) (lf 1360147564766552106) (lf 1360147564766552106)) (node (lf 64327403610195) (lf 122605479723028) (lf 64327403610195) (lf 64327403610195)) (node (lf 8121147507) (lf 12349145196) (lf 8121147507) (lf 8121147507)) (lf 3449251))) (node (node (node (lf 1105927) (lf 1008926174237950042) (lf 1105927) (lf 1105927)) (node (lf 16845856923) (lf 8043681235024925491252) (lf 16845856923) (lf 16845856923)) (node (lf 138003407855819) (lf 111063493558346) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056383) (lf 909808493555695636) (lf 2056383) (lf 2056383))) (node (node (lf 5570453523) (lf 981863889644453904) (lf 5570453523) (lf 5570453523)) (node (lf 98530627489893313900199942) (lf 9298276011418640646208) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 876647) (lf 1099000917779185732) (lf 876647) (lf 876647)) (node (lf 3326251) (lf 134151559610476) (lf 3326251) (lf 3326251))) (node (node (lf 221207) (lf 13691846728) (lf 221207) (lf 221207)) (node (lf 100949364644900102929465358) (lf 8043744299713359953998) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040714415) (lf 118756383326220) (lf 16040714415) (lf 16040714415)) (node (lf 3211609) (lf 945863681135755332) (lf 3211609) (lf 3211609))) (node (node (lf 1466419) (lf 8265042150715703230492) (lf 1466419) (lf 1466419)) (node (lf 64327672045589) (lf 122609640472658) (lf 64327672045589) (lf 64327672045589)) (node (lf 8658034805) (lf 945866981549686858) (lf 8658034805) (lf 8658034805)) (lf 734172510832263184))) (node (node (node (lf 900799099506311300) (lf 119856431841296) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 2072733) (lf 1008905279020630068) (lf 2072733) (lf 2072733)) (node (lf 68725987057749) (lf 122608700391466) (lf 68725987057749) (lf 68725987057749)) (node (lf 8657969217) (lf 882786896194338836) (lf 8657969217) (lf 8657969217))) (node (node (lf 99516339626117) (lf 105563585773596) (lf 99516339626117) (lf 99516339626117)) (node (lf 44535120453701) (lf 981894675970031688) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990819) (lf 122609103142986) (lf 1990819) (lf 1990819)) (node (lf 3440955) (lf 120953527566378) (lf 3440955) (lf 3440955))) (node (node (lf 1826967) (lf 16913105020) (lf 1826967) (lf 1826967)) (node (lf 53331750412305) (lf 1008926169741606996) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662547) (lf 1098959682066612244) (lf 16443662547) (lf 16443662547)) (node (lf 3473761) (lf 118754504278096) (lf 3473761) (lf 3473761))) (node (node (lf 3557187605) (lf 1008892084881096732) (lf 3557187605) (lf 3557187605)) (node (lf 135804250415303) (lf 107758515421196) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410180837560) (lf 134149546344556) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 12886237248))) (node (node (node (lf 1206980094371930122) (lf 7600869285471334072336) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1581217) (lf 7600959383852160712768) (lf 1581217) (lf 1581217)) (node (lf 139103053652125) (lf 1004421476105519154) (lf 139103053652125) (lf 139103053652125)) (node (lf 3285391) (lf 972858890620960788) (lf 3285391) (lf 3285391))) (node (node (lf 6107144219) (lf 136351119769646) (lf 6107144219) (lf 6107144219)) (node (lf 110514207752328) (lf 963883583645859918) (lf 110514207752328) (lf 110514207752328)) (node (lf 8121098313) (lf 7248535632) (lf 8121098313) (lf 8121098313)) (node (lf 3162439) (lf 107764488208452) (lf 3162439) (lf 3162439))) (node (node (lf 1008911880453062800) (lf 131955757547606) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 102158438020456222141603906) (lf 8855446081551400173658) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724936103172250681396) (lf 115457848393770) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3260781)) (node (node (lf 1499191) (lf 7379562416274619760686) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 105014501736468) (lf 53332287332425) (lf 53332287332425)) (node (lf 16846119099) (lf 882803388063301644) (lf 16846119099) (lf 16846119099)) (lf 981874339434151964))))) (node (node (node (node (node (lf 9518817189505810874372) (lf 1008905283517022260) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 101717107957911) (lf 927853685101936686) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691792317210438565960) (lf 882786897200971796) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 68727329366109) (lf 12348686348) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1140973575) (lf 7084387473004291375120) (lf 1140973575) (lf 1140973575)) (node (lf 614467) (lf 9150485886046581620800) (lf 614467) (lf 614467)) (node (lf 1135028616763637916) (lf 122608701341764) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3178765) (lf 12349390890) (lf 3178765) (lf 3178765))) (node (node (lf 12550643867) (lf 12080283700) (lf 12550643867) (lf 12550643867)) (node (lf 58829979639883) (lf 1135020369486250062) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 1004421478253002834) (lf 1925227) (lf 1925227)) (node (lf 3424585) (lf 1098986073566904388) (lf 3424585) (lf 3424585))) (node (node (lf 127005875364007) (lf 138553095848026) (lf 127005875364007) (lf 127005875364007)) (node (lf 133605361377491) (lf 9150666047623862812768) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641320629) (lf 101167016247346) (lf 136905641320629) (lf 136905641320629)) (lf 3482023))) (node (node (node (lf 1089541) (lf 131955086876784) (lf 1089541) (lf 1089541)) (node (lf 1116998273120780468) (lf 7600923348458071916596) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 51133398212635) (lf 1099000914557960212) (lf 51133398212635) (lf 51133398212635)) (node (lf 974959) (lf 801732003069575188) (lf 974959) (lf 974959))) (node (node (lf 7600842263877932630150) (lf 927853683088670736) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1026932878649893058) (lf 1135012667535818816) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 106390194929471084095537184) (lf 107758515519556) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3522845) (lf 945863685028069444) (lf 3522845) (lf 3522845))) (node (node (lf 10537361557) (lf 136351925076026) (lf 10537361557) (lf 10537361557)) (node (lf 8634058124478159274122) (lf 1117015866581385312) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 1099000919389798492) (lf 7584210991) (lf 7584210991)) (node (lf 3342673) (lf 1098997068683182168) (lf 3342673) (lf 3342673))) (node (node (lf 16040452239) (lf 7379562406379015110684) (lf 16040452239) (lf 16040452239)) (node (lf 64327135158341) (lf 122607492988978) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130791) (lf 972885280779075652) (lf 16712130791) (lf 16712130791)) (lf 3391869))) (node (node (node (lf 11208302727) (lf 1135043456478969976) (lf 11208302727) (lf 11208302727)) (node (lf 1532085) (lf 112162266316852) (lf 1532085) (lf 1532085)) (node (lf 8191345281055680184474) (lf 122609640718418) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1958079) (lf 7305712375291212873748) (lf 1958079) (lf 1958079))) (node (node (lf 12013723795) (lf 8265123208911926280208) (lf 12013723795) (lf 12013723795)) (node (lf 113812943986823) (lf 1008918480139583560) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925349) (lf 945864779774967878) (lf 1925349) (lf 1925349)) (node (lf 3277107) (lf 12348686378) (lf 3277107) (lf 3277107))) (node (node (lf 1319067) (lf 123158724870216) (lf 1319067) (lf 1319067)) (node (lf 131405532717199) (lf 9298140911126400680014) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584194641) (lf 81372987605012) (lf 7584194641) (lf 7584194641)) (node (lf 3440987) (lf 9003002007648207601732) (lf 3440987) (lf 3440987))) (node (node (lf 100617462112403) (lf 981896879422521372) (lf 100617462112403) (lf 100617462112403)) (node (lf 48934106587207) (lf 9127690335) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554745) (lf 120955406614608) (lf 136905775554745) (lf 136905775554745)) (lf 927831143100301328))) (node (node (node (lf 1138699) (lf 6641530507245635469328) (lf 1138699) (lf 1138699)) (node (lf 516143) (lf 9298167918430513791028) (lf 516143) (lf 516143)) (node (lf 12839366271999406669852) (lf 122610311200810) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17249018097) (lf 9002893894868871446548) (lf 17249018097) (lf 17249018097))) (node (node (lf 810733704834072708) (lf 117658213859356) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 5973286983) (lf 8043744296414825070664) (lf 5973286983) (lf 5973286983)) (node (lf 843847) (lf 1004423676739420234) (lf 843847) (lf 843847)) (node (lf 3408193) (lf 1098979476094484530) (lf 3408193) (lf 3408193))) (node (node (lf 2214830097) (lf 131955220676686) (lf 2214830097) (lf 2214830097)) (node (lf 62128917192721) (lf 1117015860944044116) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846315699) (lf 115459862102098) (lf 16846315699) (lf 16846315699)) (node (lf 3260771) (lf 9002984000946279481426) (lf 3260771) (lf 3260771))) (node (node (lf 12416622771) (lf 9298122869240100470812) (lf 12416622771) (lf 12416622771)) (node (lf 8191327264458147414166) (lf 6375997452) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255332443) (lf 81371108376588) (lf 8255332443) (lf 8255332443)) (lf 14362632278)))) (node (node (node (node (lf 1335429) (lf 927847087293972544) (lf 1335429) (lf 1335429)) (node (lf 100617327796375) (lf 963865983540953134) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930391) (lf 909808494965243924) (lf 136904298930391) (lf 136904298930391)) (node (lf 14020102025499227553884) (lf 134152767569932) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 3154239495) (lf 864770298930003984) (lf 3154239495) (lf 3154239495)) (node (lf 1663171) (lf 963882483328925760) (lf 1663171) (lf 1663171)) (node (lf 778331) (lf 14966784080) (lf 778331) (lf 778331)) (node (lf 3293453) (lf 990889785697206322) (lf 3293453) (lf 3293453))) (node (node (lf 12550627467) (lf 131953475846196) (lf 12550627467) (lf 12550627467)) (node (lf 12175328519691862294538) (lf 131955086458964) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449960523) (lf 122609640243282) (lf 7449960523) (lf 7449960523)) (node (lf 3260747) (lf 1098987173078532166) (lf 3260747) (lf 3260747))) (node (node (lf 1035923583015338118) (lf 136355548954736) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1089990970954113218) (lf 122607492390962) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135043461982863588) (lf 107764488667204) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3228021))) (node (node (node (lf 172037) (lf 1080977171206242382) (lf 172037) (lf 172037)) (node (lf 136352328261812) (lf 8265006135112823734324) (lf 136352328261812) (lf 136352328261812)) (node (lf 104576584825608357357895706) (lf 122607493234738) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105591) (lf 945847191145693204) (lf 2105591) (lf 2105591))) (node (node (lf 1225023081257508878) (lf 1080976070419546128) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 1026932878448541828) (lf 9150566950839874437184) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709890961569) (lf 972885278027612228) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178789) (lf 1098986072358944836) (lf 3178789) (lf 3178789))) (node (node (lf 121506840682645) (lf 12885590080) (lf 121506840682645) (lf 121506840682645)) (node (lf 13758972100) (lf 1135043459230433400) (lf 13758972100) (lf 13758972100)) (node (lf 16175194343) (lf 11141185548) (lf 16175194343) (lf 16175194343)) (node (lf 3293523) (lf 891820483728162884) (lf 3293523) (lf 3293523))) (node (node (lf 1433745) (lf 8265006121918684200988) (lf 1433745) (lf 1433745)) (node (lf 64327672078421) (lf 108860778733638) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880247) (lf 909835985507401798) (lf 16577880247) (lf 16577880247)) (lf 3539325))) (node (node (node (lf 11208417415) (lf 102264245534736) (lf 11208417415) (lf 11208417415)) (node (lf 1581237) (lf 927840484922605620) (lf 1581237) (lf 1581237)) (node (lf 1810525) (lf 12819153004) (lf 1810525) (lf 1810525)) (node (lf 8658067569) (lf 882806691967041556) (lf 8658067569) (lf 8658067569))) (node (node (lf 14161436819) (lf 9150593946049359642640) (lf 14161436819) (lf 14161436819)) (node (lf 118211393151111) (lf 927851480038883400) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925351) (lf 990900776048754758) (lf 1925351) (lf 1925351)) (node (lf 3506485) (lf 134152767569962) (lf 3506485) (lf 3506485))) (node (node (lf 1826977) (lf 13826097230) (lf 1826977) (lf 1826977)) (node (lf 1071978770998050958) (lf 9150666037728258162766) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679251) (lf 891794099207192596) (lf 7852679251) (lf 7852679251)) (node (lf 3277149) (lf 972886377069412422) (lf 3277149) (lf 3277149))) (node (node (lf 133603213631667) (lf 927827290783072284) (lf 133603213631667) (lf 133603213631667)) (node (lf 47834326425623) (lf 134155384979572) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641107641) (lf 115457848606802) (lf 136905641107641) (lf 136905641107641)) (lf 1116982327450206224))) (node (node (node (lf 5033517067) (lf 8264843985735028801552) (lf 5033517067) (lf 5033517067)) (node (lf 1564847) (lf 864793388674187322) (lf 1564847) (lf 1564847)) (node (lf 123709890977949) (lf 1004410480989077554) (lf 123709890977949) (lf 123709890977949)) (node (lf 17248952513) (lf 990873288056635412) (lf 17248952513) (lf 17248952513))) (node (node (lf 12282159251) (lf 136349911810076) (lf 12282159251) (lf 12282159251)) (node (lf 5973352521) (lf 9150566955237920948296) (lf 5973352521) (lf 5973352521)) (node (lf 16577781927) (lf 1099000918181838922) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 990889780731052082) (lf 3547567) (lf 3547567))) (node (node (lf 6509830161) (lf 14630469716) (lf 6509830161) (lf 6509830161)) (node (lf 12396716473473078771728) (lf 1135043453861691476) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 68727597867123) (lf 134151559774324) (lf 68727597867123) (lf 68727597867123)) (lf 3211625)) (node (node (lf 16443154611) (lf 8855446047466539712540) (lf 16443154611) (lf 16443154611)) (node (lf 1777753) (lf 118753631862796) (lf 1777753) (lf 1777753)) (node (lf 16980599019) (lf 118758396592140) (lf 16980599019) (lf 16980599019)) (lf 16107462768)))) (node (node (node (node (lf 1335431) (lf 1116998271643877440) (lf 1335431) (lf 1335431)) (node (lf 9076653869361651925142) (lf 8265123225404600696878) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136354476007638) (lf 945837291984273428) (lf 136354476007638) (lf 136354476007638)) (node (lf 141304224719069) (lf 115454224498700) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 9731956871) (lf 8855301925681393827856) (lf 9731956871) (lf 9731956871)) (node (lf 11953868501719538221060) (lf 8265069192104676802624) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1827035) (lf 122610311954524) (lf 1827035) (lf 1827035)) (node (lf 3490065) (lf 108864000540742) (lf 3490065) (lf 3490065))) (node (node (lf 1286173) (lf 13691699254) (lf 1286173) (lf 1286173)) (node (lf 129207314784459) (lf 1008923977966157910) (lf 129207314784459) (lf 129207314784459)) (node (lf 137454927306954) (lf 1004423677678944344) (lf 137454927306954) (lf 137454927306954)) (node (lf 3408207) (lf 120958627840080) (lf 3408207) (lf 3408207))) (node (node (lf 1342130966160039946) (lf 7084333436405832597532) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 8929206034056095482002) (lf 9127583756) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135041812513980596) (lf 115461070061650) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 3252619))) (node (node (node (lf 13221568645) (lf 123156241842260) (lf 13221568645) (lf 13221568645)) (node (lf 11585104751532957843482) (lf 7600959377255090946100) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 138003542139083) (lf 122608701194308) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056439) (lf 1098969578476568596) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 8043708236831480463376) (lf 1204243) (lf 1204243)) (node (lf 47834057990151) (lf 9298167925027583557696) (lf 47834057990151) (lf 47834057990151)) (node (lf 9445746397716005191840) (lf 107759388057668) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3326245) (lf 990910676418134104) (lf 3326245) (lf 3326245))) (node (node (lf 270363) (lf 131954281152576) (lf 270363) (lf 270363)) (node (lf 1695823) (lf 1080977167783460942) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 108860778528780) (lf 16040943791) (lf 16040943791)) (node (lf 3424599) (lf 1098986069003206724) (lf 3424599) (lf 3424599))) (node (node (lf 1974465) (lf 918844285615931420) (lf 1974465) (lf 1974465)) (node (lf 64327403610133) (lf 9127583824) (lf 64327403610133) (lf 64327403610133)) (node (lf 2039929) (lf 990900778800218182) (lf 2039929) (lf 2039929)) (lf 3441023))) (node (node (node (lf 110510650499207) (lf 113259361976336) (lf 110510650499207) (lf 110510650499207)) (node (lf 1482909) (lf 9298086853637220974644) (lf 1482909) (lf 1482909)) (node (lf 68725718605909) (lf 134155385225332) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658034785) (lf 990893083024130068) (lf 8658034785) (lf 8658034785))) (node (node (lf 10182981046450943836164) (lf 9298275985030361579536) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8486466154191170060422) (lf 9150512912042392404040) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990891) (lf 1098987168514957382) (lf 1990891) (lf 1990891)) (node (lf 3522871) (lf 120952453726250) (lf 3522871) (lf 3522871))) (node (node (lf 1826971) (lf 15034056800) (lf 1826971) (lf 1826971)) (node (lf 62127843434569) (lf 1008923970718318676) (lf 62127843434569) (lf 62127843434569)) (node (lf 7718199347) (lf 972858892500008980) (lf 7718199347) (lf 7718199347)) (node (lf 3375457) (lf 972888577434910794) (lf 3375457) (lf 3375457))) (node (node (lf 8929061900174174208146) (lf 8855364982673246896156) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 103367511432038939215052822) (lf 14966636556) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445854497302812229816) (lf 1098997065461956696) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 12080930868))) (node (node (node (lf 15944059559941) (lf 6862999522521609830416) (lf 15944059559941) (lf 15944059559941)) (node (lf 1441222253865320480) (lf 927843783457488954) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 139103322218701) (lf 122607492530226) (lf 139103322218701) (lf 139103322218701)) (node (lf 3187075) (lf 945837292856688660) (lf 3187075) (lf 3187075))) (node (node (lf 14429905047) (lf 13691633710) (lf 14429905047) (lf 14429905047)) (node (lf 119310502125705) (lf 9298239987019668127816) (lf 119310502125705) (lf 119310502125705)) (node (lf 925799) (lf 122610042732624) (lf 925799) (lf 925799)) (node (lf 3260741) (lf 9002983983354093436978) (lf 3260741) (lf 3260741))) (node (node (lf 12953329809) (lf 16912449620) (lf 12953329809) (lf 12953329809)) (node (lf 63227757764691) (lf 9298140915524447191126) (lf 63227757764691) (lf 63227757764691)) (node (lf 66528305913909) (lf 108860778528810) (lf 66528305913909) (lf 66528305913909)) (lf 3178861)) (node (node (lf 134702591025301) (lf 8264952088618760306734) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348809) (lf 7248535564) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846315707) (lf 12348375052) (lf 16846315707) (lf 16846315707)) (lf 864780749122306076)))) (node (node (node (node (lf 1597579) (lf 1008916278633300040) (lf 1597579) (lf 1597579)) (node (lf 136901614297269) (lf 7896026217641687826484) (lf 136901614297269) (lf 136901614297269)) (node (lf 1794139) (lf 1004423673115541524) (lf 1794139) (lf 1794139)) (node (lf 1153060609606975708) (lf 990910671452045324) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 13892706443) (lf 900799095949033488) (lf 13892706443) (lf 13892706443)) (node (lf 125907840344261) (lf 981890277923520576) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332555800657) (lf 891820484734795844) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326229) (lf 120958628446300) (lf 3326229) (lf 3326229))) (node (node (lf 10478164982626875818004) (lf 109963645616186) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8634058124478226456770) (lf 1080983771027472474) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 200119438647402) (lf 1099000919121363032) (lf 200119438647402) (lf 200119438647402)) (node (lf 3211601) (lf 990907379091210322) (lf 3211601) (lf 3211601))) (node (node (lf 11142328850567594852366) (lf 810733700471226396) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933972369429) (lf 12819153032) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147479) (lf 134152767733876) (lf 8121147479) (lf 8121147479)) (lf 3539321))) (node (node (node (lf 4764917767) (lf 1008926176385433690) (lf 4764917767) (lf 4764917767)) (node (lf 138001260109979) (lf 8265042163909842763828) (lf 138001260109979) (lf 138001260109979)) (node (lf 120410684874907) (lf 122609103847498) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023663) (lf 81369229508628) (lf 2023663) (lf 2023663))) (node (node (lf 10134659219) (lf 1008885487811330064) (lf 10134659219) (lf 10134659219)) (node (lf 98531217785703672605851654) (lf 927853686846767176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942183) (lf 909835982755938374) (lf 942183) (lf 942183)) (node (lf 3359023) (lf 97861903990826) (lf 3359023) (lf 3359023))) (node (node (lf 221199) (lf 113263120072776) (lf 221199) (lf 221199)) (node (lf 100949364644900102929432590) (lf 8265105228598277226574) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8855513644349823500462) (lf 120955406614540) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277145) (lf 9002956971651933814852) (lf 3277145) (lf 3277145))) (node (node (lf 32439284441139) (lf 8855337961075482624028) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135043605) (lf 118756383383640) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131097) (lf 111059802095690) (lf 8121131097) (lf 8121131097)) (lf 837759150552727568))) (node (node (node (lf 900799099506311300) (lf 123154966773776) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1135012671697354908) (lf 1080962874132299828) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 53332555767837) (lf 122608834625578) (lf 53332555767837) (lf 53332555767837)) (node (lf 8657838145) (lf 7748515297854340235284) (lf 8657838145) (lf 8657838145))) (node (node (lf 810733704834072708) (lf 109961632350236) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 48933166964805) (lf 1008916274136907848) (lf 48933166964805) (lf 48933166964805)) (node (lf 8929278100447367282850) (lf 945866978798223434) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506491) (lf 882806693980307506) (lf 3506491) (lf 3506491))) (node (node (lf 1564815) (lf 13825114190) (lf 1564815) (lf 1564815)) (node (lf 62127843434513) (lf 1080983764853276756) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662515) (lf 11141185578) (lf 16443662515) (lf 16443662515)) (node (lf 3490145) (lf 1098997064119550032) (lf 3490145) (lf 3490145))) (node (node (lf 7852171315) (lf 1080949679992766492) (lf 7852171315) (lf 7852171315)) (node (lf 119311441649815) (lf 122608700391436) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056315) (lf 91269397381132) (lf 2056315) (lf 2056315)) (lf 1671331))) (node (node (node (lf 1206980094170578948) (lf 810727103401459728) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12953526433) (lf 900825484228100160) (lf 12953526433) (lf 12953526433)) (node (lf 1135030266232520908) (lf 1004423675128807474) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3293443) (lf 9002983966861419020308) (lf 3293443) (lf 3293443))) (node (node (lf 3959644179) (lf 105565196386356) (lf 3959644179) (lf 3959644179)) (node (lf 972888033719779464) (lf 981897982155374670) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 991345) (lf 14966161488) (lf 991345) (lf 991345)) (node (lf 3211591) (lf 945863686236028996) (lf 3211591) (lf 3211591))) (node (node (lf 1368227) (lf 136353804124246) (lf 1368227) (lf 1368227)) (node (lf 102157552558725185994768402) (lf 9150593986731289870426) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724918087124272185396) (lf 118756383326250) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 3309933)) (node (node (lf 1396180759832092722) (lf 864786791604420654) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 66526963769429) (lf 122606687780884) (lf 66526963769429) (lf 66526963769429)) (node (lf 9298289549712696230074) (lf 97861903990796) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1008895937198424092))))))
set_option maxRecDepth 524288 in
private def p30728 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41741ba87430e8a1ecc3d486a10e6a047c09c83d4a0bf05ac3b1811f0d4f1bbc353504982e2412282ec1010bd60dd421644ab891a12aa156c0370559416e1ff83f512f54166297852d09bd1e6e3ce879aa0af12340b5845f094d2aa65518aa906ea2ab282ac04720a700d402d50519cce3d141cf8f3ea09f3a047a383a91ed1407e31786370c3d0a6e141803101b2407c14d43938ad20e4a826c4990b620b241f54eb59c6e3ad41d48eaea097309c68983a919790e4e0678392a093123432f84a71fae09da823c04700b51dae286806b0986065c3b586bd8dc61af2157c329055d41160628394a08740dc81d5041806a038481fc01500b540f624c8495082d40ee0238190a073125c24c838ea06f13bc2758648a06b0a4406283929c370a441c94e15806a0182709c21901e601823c2ce131c2a0ce470d46bf8f0a1afa819c089034140c632685750c1940be814902aa05b14ec29b84de88130f1c204429785060a5a815c06b033112ee33684baa0533e9c34350278c6e18b42ed50238c9e18327cdc2870a223e6c8115025805a0a72811c06f03313f46286828300d600b40cc8fd105391be63aa86f89f873f0c06c469d8eaa1a72810c61d0b25407e37d869f8dc61a7a6e6cdcd077a0e946e84dcd9b9a0eac6ed501d899e13442ff4f8389e23e0a80dc0d5023d18f631e86390c6e061c10d815903550d3e24a809b069d406633884b8a02f149c1338089033d09d63298274a02b123432d836709510a661418298a02714340358fe7032e40467d386aea01f17bc3308648a01b0a3424d849905b140263389008a01701bc0cb46c58f421b12804c49502f612ea803c09b01694016067839684030994100500387e225427b7c2611edd4006146804d014a0b620c7c17f00a606940c74fff840a3e0a7fec38916653f861b3835b114d3f4e130865b1fa63f847fdc6e51ff31ecc35f414d829a057c05a4ff78eb23fd63d486a28bdf17bc2f684de9fe7144c29f4ff182fe063a7c1c17f1f053fbe28a8323063e00742fa84de9fdb04fc0564feb81fa10ba7f0c52703413ed624d80a51f693f6e24681711ede12a47ebc6eb0ebf1d843af4fd384ca3dba0a1c2650a4e06840a182029f8f17ac08082349e3b125c13585fd0c913c462b480cf03a919f62ac84df0b4e165233bc4c30cfa147a2eec6771b3117662ee862f0bb1395625e851c8ef73f64358472d8c0e147a33dc67b0ef6147235cc6fd0de119de33b8f248d03130c33ec7770f421d9233bcfc709c63c9c704802b1d3a19f435c86770d5e3f5c7f381df1dc519f633e8ec90a1a019c00984cd098a065c0cd818e8cfb3a747e38f271fa613342658fe10d023c0401b80251e3a3f6c72a802f1e4a131c262818f1d92066c28681850d5e1acc33b867d0d721e440cb8fe900de3c8c78883290e593c762a785511e3a033c7714fe98c0e0ef42c0472d8e5a0c927edcfd3099a13146498c951d3a063c0d18fda9fcf00ac0c24fe58a8e3f8e285851c9fc3133426581e303be3954771803501860092340c03305063f1c7938fe1006a39547e786f90d021ad47e54fe180663f4c7e38f27099a132c0128fe10df21a0435a8033030a3f2c0ef8e5501863b8a7f0c2831f9e0a7472a83a7018a3c727efc50d0a393f7637a8fd98f2e1dea7e9c0471d393f1e7ec8fc71fa61384780803305063c9426684cb098a324c64a818503b63a746cc8047031e3b240cd81a30a1a3f6c72a81dd1dc63f7401280cf1e3a0ea414d86f10cee382435c806b032d3f762868283099a132400681d71c1208c4035819905323f467e886b89fb713342658035004a3ee4059805a9fa71384780803305063f6c7e982989fb73c940338013099a131437886770d723a740c7819b1f423b227ecc6b50d021be42708f0100660a0c14c8fc789c23f4c780472d8e5a0ef41d58f2308623c72396c72d0f223f1c2c086071e453f5e26684cb099213146498c951f96061472a81db0072030c6cc8e9d03ae0754023820f031e08e4012809d02c604b406f4fd58b6a03dc10b4fd385d63c52384c7091fa31e843784fcf80620efc14e4fcd875602ec06d4fcb83c606127e4c5b501ee0fa27e3c41f08623c74144854f01760e0a7e2c0db1f871acc34dc7830d3503a638487a10d0d038e2f8844880cb03a400680e280c7019400480629f83125425d4fbf9f72037a7dec50b0a3d3eee26f853f0ab619227dcc0c1017e058a7dbc6c50f421e327dac53d069d3ece24d853d06a50aa614582a89efb06040f88f7c9f6315440e14faf89360d3a7c9cf930d711e163d987849f5b1e843844fab85160aba37ec6770df93ea606180e49f230a2c7c84fa78f421ae27d2c6ff0e153e8e13c822e9f3b14347ce4fa18a1a065a3b7c67d0e5919e633c876e8d8f19f436346ff8cf21bfa7cfc28b05593e763bb851e9f370c347ccc7110d753e5e28f8f958e123e4e3d087769f2313841574f8f8186039a388c6810e213e3606280e69f171d7434ac7870d293e260b981349f0f03c407a80249f0b03cc07780249f07014c0c8427784c209da2ccc1e9018607522c9c5990992164a7c0c3ff07e225fa7bfcf7f07320eb477f4f7f9e020e8478e4f7d8186157c0ea4f7b85c20bb46da4f79840a08a27bbcac706ce22727bac36106ae2c027b9c39b075a39d27b8c02f005634b27b7c17104e9) (ReplayFast.packedGroup 6 0x44160248e14a20700d40725101806a3f6c01250ff9fb6016a87ec037055142662f89098a1f73e0c18050f9806a43de7dc80e4a1eb131c26b8594a1e70b1c1a850f185860bea877c477097143b63a28758a1d705d423c90caa1d30dd421450e784ee0484872c6a50dd502b604580ac88f742ec14b41058cca11ea081c103020a009238bc7450e2d438e2708594a1c3147c86fc6910f0143768679014a1b716b4324433d8a560cf22b1c5630c914366375875f0955435e38886a8a1ab012402e50d38c7e06aa868c4610ca20b02867c7571ff2149c3c350cd81f6179411b50cb8cda12e2864c4e11f3d431e32990c584ee183c861c7910dcd0f5e39b83d6a10705c484150c18cf21de285fc305067942f6332847720fd42ee35b86fa9f173e2c25550b99ff21a4a85bc16908c242ca85ac5fd089942ce1b39082a103149484050b18e861a82857c6a70f5d0406080842ea15b011c7f84fed9fda0482855c5330a9542a6084844aa14f149419e50a585260cd2851c4f105ad42860a980b4a13f03f422d909d8bc610ba84dc6e30f594266188844aa12f3f9c3bd851ea12b0c5403a509386223ed2848c17508f212e2847c1130bfa112a846c2c30699422e16183510c7e0faa844c169210f197413b508588de12e283ec6970dd511ee23d907ca107197c13b8fd705814206045833c8f171bb43c5507f82f212e283ec175097141ee07e85e320f30dd4216478985821d7c3c450638e2a1a4a830c1b500c5417629581a0a0a31dbc37b50438bc610b2819c7910eb1406680a900b9f1602ba7f7c1751f813fae19a832f0622120a7edc043008a058a7e5c1450ecd3e6e29883509c2714c42a547bb85860faa3dcc08b015d1ede067856903ad1ed6004801501cd06a613781a88f67116483047b184da384a3d4c17f20851e9e73990508f4709847ed47a1892e418a3cec48f20b91e5e0378f9a855f0a3c157478784ce40ca3b0c495203109d613082748eab14448054749891e3faa377c02f1f9512a61478fee833f099c0cf42c1891a12a215dc2850575099614282c08407099410141a184ce0682186c287061907fe13281fe8467098c119419d84ce0672139c26104e509c61308270852b0a0c14a429d85060a721c0c28907010af614282bc857f0a1415f437d85120df21c2c28907090dfe144837e8857123c215442f891e10ba19ec493067910a624784288ddb1bbc37646e18dde1b8236bc6ef0dad05163b081448d4b1d84352471b8ec21c6a371c7610e911a5e3b08696800f1b8c00346b78dc61ada348c6e30d2119fe3aa867e8ea31d543a847418eaa1d02392c7550e491a3e3aa868e8e5f1d5439740418f0e0102399c79d0e651b363ce86cc8e6f1e7439b47078f3a1c1a3c8c7a90f4d1d163d487448db71ea436d46ad8f661ab2341c7b30d051d0e3d987428e2b1ecc38a46d98f661b62368c7b30da11e0e3c187908e9f1e0c3a7473f8f061cfa3a6c7970e991c863cb87208e1b1e5c386468b8f2e1a2a39ec7a30e791c7e3d1871e8d571e8435546758f4219d2394c7a10e5118ae3dd862a8ed31ed431547678f7218aa3b2c7b70c551ab63d8862a89871d9c26146ab8eca130a354c7690985051635681448d0b1aac0a246838d520512020c6850081001e34180068cff19fc00346758cea001a351c16b091a12a43ac87a90d4603ec08f87a70bca18343ab87b30db2078411a5077866a0c9283ac0391f5508d61318234846f098c11b442d891e10b21e8c49107a10f5624883d487a712441e943d789220f5a1a0c49306810cfe249833e86170a1c185430f850e0c3a184c28706110e0e1448382894f123425344a3891a128a252c48d09493dce1da8f72855b0a2c15640e3892e038a25dc495097540ee0bf903aa08b0a448224fff89e23ffa80ac16f20293dbe32f8f6ea00b15a48024fcf85063f3a7e3c2631f8d06ae13781aa86a7126c1a942ab85160aaa222c49708890a9e14582a6864f0a3c1934321851e0c8218fc28f063d16660c08598869b126c1a6434b89360d2a1a8c49b06a108561368214843309b410c421b84da086a1c7c291071d09061358240832305fc0c8418d82fe06320c9c17f032507460c081d083ab06040ea439785220e5a1c8c2910721062e0bf818a85af0a3416b43ed89320fb21f5c49907d50fa624c83e8842709b4109421784da085a0ecc18103b1074e0c081d283af06040eb42d9851a0b6216ac28d05a90b4614682d085a70a341694323851e0c8a192c28f06490e56148839487cb12641f243e789320f9a25bc495096d113624b844c8893125c2244447892e111a225c497089512d624a84b48967125425944b9892a12e2050c28d014140e614890389f9312647e44f1183023c427eac26d1fa941ce01c8f90a0e304cc032418f89e2063a837c4f11fe141b622e90489f6f13442c846d58daa1ce63b087388da71e743694eb59f6e070a3c9c57f052e1be43c94e2f9c5e3ad279cc69d0f253aa627785d4835319240d481628143014c27882d8813b028404e80249d4f41642a54e739ce60e741db83b31cbd39ce73983ab074e3982739ce73077e3ce21c9c291072538c67538ea9077e38c2753c3b7076638aa717d06d1c5e0efc753506d87560e9c715506b88be4122834c16920cf03ec08f506587563cea831c111012a058a830c0fb0922)) (q (ReplayFast.packedGroup 6 0x642151c0270546078c1d580bb1f850a8e00382a7006e00340048ddd0546375c1798dbb09ce35bc837828903223fc46cf8205033636146c6876b8aae1daa837cdcb09a246cc7f386b11fb20ad68bc850d1b090a8e6ee8dcb0a8e0fbc1cf8301161e06c48378d6e800f00dc01c800d0016002426284c70992138415282a3000e0ad41d58ddd1a8646cc7f386b11fb246f426091791b9546f67f386b11fb21abc39480bb1b963f946e083250646107c1c283c505ae44848ddcff11add46de19b872e9f9b01b403d42b5898a356c6ae8d2d056a35147f8819b2026351a6e9c47f021212226dfc47f091204242264581883a16a420a4007804e003400580070b0134e60ef8e488e5f01b48dd45818992131c6ad8d5d1a5a153c15a8fe70d5e1ad43598fa70e521a3c3c185810c02181c6ac8d4b0e5e35248cf841f064a121c6a8811722dd1cbe0f381d70462457c6a342b58992076c0ef8d491a9607541028d44800f131c2628027001600248db854f01760a240f180071a821cbc1c08383078a107c16b83251a6e34e4273850b0842130c69f87830d3616047e68601022e121a003c72f1ba6153c05d838107060f1420f82d7064a36e46df83c700da375400382b51581374e0f1854f017646d47f386af0d6a1acc394869d0f060e0c7e6858122d23fa420f81170c02121c6e951bb8a160c328dcc205032146de6a18ddd017613242638027001a002c8d98fe70d5e1ad435887290d3a3f6406d8117023a376c8db8d8d233e107c19284871b8218047de51b7948e079c6cf51b383ba36346b7878d83b607541028d9e800f078c2a780bb051219d4003878d0e6246ca8dac54f0176078c37786af0d661ca43c191b3870215fc1e285b708313f0e7e18fe68e5f1cbc37751238b6a448a8d8c2d105b201241814f9780da142c7cb830ca35f00ac69a51ad8aba10c482251ab80660a728d4c0330309469e0e186c50d5d46962e791a383ea164a8d0c1f50b9e4082873c16921cd45ae8b586eea33f02f42ab8382973f00cc5cf519d8a1a147a8cdc5cf0b254666376879ea32f19648cac5c30f3e464e3768276a323196413b518f898e135c2c7518d87b20b5a8c5c29d1fba14728c4c29720a20e028c3c1e30dde0eac05d8fc2a2d745ac35a472d8a1a1cb28c2c421061d460e3bd851ca30301fc22d8fbc90531dfc3478c38829b20a48a386470c6a09bc134814d0a9606ea8bfc6bb0d1e45828b6c55d1c354576218838ea20b002462ac01501c9312e135826d04de312c0c54c4f8df20a62625c01503b213440c64c4181ce30f612e8596987301ac03d4c358a8e2b22618c50d0d5530a66148952855700241554c2d8a220c32614c95b07f2255a5fec1e10aa245a2397c72f0d6920a64148c4e97ab0bd4156482997aa30a44148c4b22da2ff461881db1fce1ac47ec872d18592e7e14e91490df520a68b68bfd1862076c6208829173e30d2616c1f918a920a6620916d17fa00e46278c3d0a8e30a48398c55185a191c31a854b055220a428e87770d56139c8ae8c38987b310461881db220a30d41948c4f187a2f54614802b1fce01b48bec6af0d6a1ac47d6868f1fb20c3403d835f0a394416620916d17fa30c40ed8b9f8066061435a86f905320b6c16e8c39220a2e7a8bdc4e7057545b66208c4f185245b43588fd922f3151c28e5177805e0a628bac3d922e7012416b517180de1444187516f80da01fa8b6c02f1862076c0c2516b8df20a728b4c5bf076e15fa622c55d0b1d30b62a88c451859459e01780d8988b09ac136854d0a9e07640678c449853143461451658d6a1a3c03d4f3981b23ce42bf51638abe074a8b0c06b00fd457e286902a8dab1b54101515d85ea2e7a8adc11d133d456627082aca06b0f6481a5157806a455606280e4a2a713848a8c2f90559453e3c186b2a29b15442bf514b8afe1e548a4c6b7030930c61368269044a30c28a3c26d04de4516023818aa2870e2c1f645638ace158a307c5e50c1d450672881e31e3544fe0bc84baa27b0544226433d81260cf289dc071065d44e608985fd089144de04a8097004944be334912ea1df1994877507da0fa09da89ac0fb0bca08d23b0c17b0ec144ce2d9821aa263194422982c0a25f05d425b512d82f23f02895c65f225502b60b7835d015944ae0b783630955080e2d180ed040544a67c28025038e085a893c45b08b22da2892c3ef08060fe41f28942a1e7262c4a383fb12f52bd657a897507fa252a811d02321e5448e07b83ec91e3114c47850f392860fe44a5502388060fdc4bf4b878b3e170a064c0cd0192058a5a7c95d08c2238257ac40307fe2502469c5e308ae408a45cc0a30a6243ca451c8a311722bd41af8ad691730d641b28b4e9147234c45c835711452d2e59c835d1185233e4678b8711a60d745a748cf919e0d9c1af8b4a919f233c1ad88b8a24314f40528350a12b027c84a511181da444288fc03901c91b6e36d86e6a23b3fec0cf41018bd6040288dc8b1164e0d9c595511981fa116480d511788ba4372350c5270d423fe43c34fed82ce1a5c3528feca22b1b647e3511381ee0faa819d0330c1944462d18200a21f0c64088844a8e330c4488743d787ae1c62831d063015d443e31686310896054c7d746df8d4a1b7a351c4610d45443607e842ca217054c22551098d221bea883c1752195) (ReplayFast.packedGroup 6 0x2c4a001c377056e13d46ed90a3050600b400182a319c233bc1d0854f053a1bc435584990936139c61f80a119810a8e016806d061a00b41d082a30e120a72186cddb1a262ef41dc8aff053a33243788fad061a0ce467940039bb6000c670850b1a1d000e86b8bb5056e435c6778b9306ee13d4851802d07420a7437b87830de21ca437e84c10506122c1c185e908462bfc66082e118e614a4001837b079a0f3c046832d233e114c2bd85bd0ece05142508cdca33f12545864003898212f40014c7389360cb44a74aff8932126c8db4383805a0e8414e86fb0d221bc439484970936467c1c18c73000a02dc8f7832d15fd47be01a8495092e322c0f4832d19ba037c58e811706ba01e27c5c35d011605bc7c580aea1af0adc1bb90a30742108424b896ea147376c6528cbd195a153c6918bc1050e435c1514d238932126c2738c37014232825e0c50b197113d61bb82b70c6619042e984f5194a32f465885bf075e160c2108ddb1959160e24b8b60884f109c2128fca89eb190415b86330ba60ddc2c184f50b7e126424d8c4901420bec62491ed1781336624c849b1892028466645839a4633bc32086330ba613d4851858309a233641588c5705f62f3c8f6c03523c3011c0304cd98932126c8d88cd8a147347c24a8499092e344c806c42116ba0fe45aa4d2387720eb468f4ce78932126c62b80a119b113d627a8cef1a3e0eb46ed84971a2633462108b608b07126424b90a289eb00b424a849707720a7437b878309ea2d845b3845308aa15ec2c18b6f13c215342a8854f03b6093463c86bd8186075a27ac3b90932125c1489005018a0e5c2a6857b0afe181c0ef8c8286ef0cc46ed8d0b0c8a18cc24c84971a4633ec2a58547163e2c641ba8b0e856f1af48f08ce7201a32d4196802d1f86342c03682870932125c24d837716122c2c57d829d06f20dec18386f10cea1aac01e82b719a10dde0168fc31a1601b432286330932348c1bb837509ea152c58c44f58a8e33ea1bbc50b050e126424b8b15061e0ddc7d687110de21ddc354829909ea1472806cce700da3f0c31d832d23da00b48f7900d19e60bac14c86fb0d2201fc24a849708b2117c58e500d9f86403468751ef874241ba8f6cfc30c76125424b8cad084241bc58e845d08be2c8c12e89c699cf3f0c6708ce7194a0e8424a849706662c2c586845308aa2c4c12e89c2a3c30cc48394fbd8842058424a814f092e126c5998b5d1f7a127c19c835d199a478445e4fbd892e12645aa849b19ee0f1c66280a118851af67e1814f02ae307c60881351832308c28582a30e263eb435e86b70eee3ef43008c0122be3f9c11881db04be301613c8c04a30319e4282500d805a0a7437886fb0dea3eb43488fd923013346272900d19a147ae2af80c303e2075a8c0c06d0a160c3c0369180a3d340e42648faaa3cf02a402d51e5892a126417c8414a3c7012480651e1a3b602d28efc6071675476e24c849b23b547761ad8b5ea3b7012417a82d2a3b3045c03f51d7801a0e428eac4d7072d474e24a849713c62d8c22a8b68a3a3157c0eb51c78652471a8e7c61d0905473630084829a9318046a451c7892e126c190831f0016131c7d5409186b62562046c08d012219d28e1c495092e470a6e0c499092e37028e2c25d00c9261e3469127130211844c3512788aa449a8e1c96f12e2115447251bb829e055c09a51b785ee276a8c3c4950932126c4b0897b06b625f239ec73d0de5461632e8272a2fb430c30650c58736376c5f650a3818a0e5a850c2050449376e24c84971bb53ffe2db903c9f8b0e9c5f64fc38aba40e26edc0c50721370614890049a9304cc2414be384f208a25e5cbe301422f5a4edc04905a523c622989da8f1b194c2f190c48d37014c851468d91d223c447546858cce176a288c14721410ae6334907e854701b48c2411983be078c6a44041806e009c006800906e60a8c7ff9187008237341948dcb1bba37047e1808f80da142c8be4041806e461c7ff80bb0546009c00680410a9a155c6c6808f1b820ca46ee8ddb023a46dc7e2868703b63e9c0eb82310231023e0369187006e009c7ff80410a9a13040068dcb1bba46cc0474119a2be3612075c69b0d19010601b918700823612047d17d1fcd010601b9187237637045e58bcd1ffe009c00680091bba1e34288806d01760a247f38fc520261abc08d81190e5219d4355838101d6023c15c80410d0946ee01b91871ffe0a8c013800905120ca46ee8ddb236e1a1c7d38d850a1a01ac0cb86ab033613948dd51b7823a45846c24fc59f8a3f9a8c3cfff004e461a3bec77d0a413ffe01b80391ab600dc01c8d5d0a9e0a8c1448fff1a9e139c8db8d590c0e470c33b51b7806e00e41948d531aa2142c8e04fff806e00e42a782a100120a247ff83a31ab20ca46a98d510a163f948e0877709ca3eb48db82d49fff00dc01c854f054200241448d53238a153c25e84e522f20b5c6a28777078a1ca41c080bd1a923ffc6a542a3800e00dc01c82a7054635746ad91c71a9e0bcc6a98d570a8e16fc1ce8b11161e472e33385d3239318fc2a551c7806e00e48e38d5280070e040018264a38f139c6ad854f051247168e091c38a1a351a8e0c68122f141be1b9844f20dd46fe2df8404a37b17c4222506f888a10845854fc3830a1e360ee8d8d1b3e35bc102878d09a2))) (q (q (ReplayFast.packedGroup 6 0x190431985d315fa25d25d8cc3b1747011c8dc4b8d89ce2e345cecfc30ed92e365c68afd173a139c39c4b9d8ef6139c25f84e523b630ec81d8047237207f463880bd03861b2434e916716c12e4e32286330a952e3669182ed15fa139c5b080bb05352bf62738afd171a339a57ec4e7073a0edc57e876c971b139c7e1876d073e2d86001867695fb376c1e74ad598e20284617477b89ce1a1a3b6c4990936311c0508cc88e73126424d8bb101422e82350c2050d1309e411246878932126c64480a1186519de24c849b179517a62e7903c8b7b126424d89da8b732ccc22e8b468b0724341fc8908879f000c5e9437b8eda1412196c2e705c232c2186c5bd13e90c1e22d846116b9000e00183cf060e308c196830d1bb6343a196c4990936139c196430d9792125c24d8583061a141c193801b001600ac629905501520dec61c458380561a1c5e48c5320aa02a461c430d85123e9c355902b0aae153c1188c8323d634aa183c307079e1434035802b0c8a18cc60a91790a961ddc3bf8fa70d1e065c61c819b015230140dd4307879e000c18683068a3f1bec27ac69118710c1e24b849b063e131c190801b00161914319854b0a1a00ac24a8497060e1ad4358868f1fb245848bc851f022e18042428582860f14340158fe703b617a427a85b9060d17a63bf868f22c2045c06f44f5a2f241d4654430d879e1434035802b0c661904186811722c21a1c348868f1f4e1bec3c086b5032e45e428e851f1fce066c300850103b60a646548bb9191e310c13c804723da3fc411782f9053e13442cb85d2861b0f3c286802b061a458434386910d1e3e9c3c086b522be45e428f8fe7046218040ed8c8f04f2097a186c003079e0c34286806b005619143198495092e152c2c1854722f21ddc3bf8fa70d1e065c61c819b015206ec12a8279192e13d42decb8508aa2e222c1c50d00d600ac67d85bd0eee1dfc7d3868f032e160c61c45bd8a1a125424b851f08b611842318b5c8b731434035802b0de21bec37a8fa70d223f640cb8c3922f2160e0cd80a9191e128613c81ba861b1434035802b089e376c186832909420c1c37886fb0dea3e9c3488fd922be065c61c851d01f6059c350811e894332b46548cbd1a460a242a791c0879f000c1e78c00884b14843bd8fe6879f31a421284a118ce0f3c32286330a96318c2a384f50a421e0435b8fe70a1f076c03244f5892a125c22d846116f912861e68c58879f00ac24b849b09423f9c0ed83cf18b110962128c5889431ad4358868f1fb201fc03383270a0e45e46314425822e07cc1e7c2790056126424d8ba3185600d4050804723da016c1178c5f05b602a42db84e70102318c344854723010dee34786b51fce076c0724377853a0a8e884807e850f46043794003884a000c1518377079e142c03682870056376c1bd8fe703b61284287857b09ea0f34648457b9a06339c2b8cfe506721ddc294cfad0e5d13d62a784f48a1f142c27b851d0efe1a3c7e680a9084513d624a84971a9219da250cddb092a126424b849b177a2f3c5d0854f01422ec409984e70906180433b442580060c34151437b892a125c35a86b10d1e0dea211c035207e03921e7cc8b079b04cc1c1c1f300c90dee7ec807f0a3e045c8e64379892a12645da8bbd177201b428585471fca1ddc3bf8fad0d1e1cbc1878fcd06ba2d941ba8b7886ef00ac5e48ceb006a0ddc62a803500da016c03080a919fe01ec34886fb06f20c1c65c43799bb6343c24c849b23b60be466a8d1b06720f1c4b0437780da0a1c6ed8d0f03b6326c0f48c8300563f9c05e86af0d6a19d4347803d179200d402d80a900f50cb666a80a118a50c360998495092e473a183c299057f0b8417682eb198a2ee457f8cf6856f442414c42a398220a8c15b8c09005a0b8414c86f11f5a305419c872f18450ade143837b0c8a18cc24c84970936305419c82e5056e308c2a5850b0a8e1cbc56a8b4516821c2c7d68711053e19e43bb86a9166e141428d854d06f215c42db86012072163c73c42b7892a126424d8afd16022afc5ce82f9183a0fc457d42a3981a126c24c8306800712640a7815709360adc0018c1f182204d4151830d057e0dda183c0a117fd0afe6138c1f18120ee4016829d0de23eb4036814f02ae04d41f782bf06160ce460a42bf86f60ee4016829d0dee1e0c37886fd050e2e3424c848b092e10842128c19052240146018551065a16e42de86ab0a1e0c1c3b3873907060f441ea82e1007e0afa1c1c4950932126c59f845513a10dee24c849b09ce0dde5ff80a118190cb62a8857b0c0e308a186cc27183e30241dc8633092a190424b8c1d0ba616fc1868b608547309c31984950c820a8c60e85d30b7e0ebc2c1830d96ce11544f042a3854630642108c15061a0cb460691db17390cb624b849b05ca0ce4568430d85f22e72151d039099245445ce4003856e0ddc0018ddb05460c3419683cd05f22ef415b837700060a8c186832d079a0dec1d18382879b125424c841487070be45e7437b856e0ddc151863b066241ba196cddb0c66190424b85d3065a0dec210839916c10dee24a8d13075e2d9c24f8cf2865b125c68f8d0707463342186c377056e000c1518ddb1ffe125424c8497061a347c689839920190c362df8d0707463ef2151cddb19c233bc1d1863b0c66187c67583310c0e) (ReplayFast.packedGroup 6 0x1cfc26982b1097e0234204850519e6151c687408d9b82125432086c8807f134c158811b0aaa0bec2a98379065a00c414b86f70e7e1bec34f86f1011a0a6c046837909a6077401f8c76811b02dc2f48682807f2e3c39486fd050a12fc24c848b092e3f0c63c83c708120aec132840715ce0e042dd808d007e127c2f381448aab0de42a9811b09a60cb42aa867518f9155619d8555008e154c1bc811b09a60cb401882970de23e9c24b849b1b82157c68380bb0536076c64a82052372062c0ea84cf0336006c1938c650eaa3392364d125128d1a0e05d80b918f119d605c81dd053517a624c84970aba0e5a2bdc79b0b85155608d84d305620bfc1bc832d1281154e2a98fc31959154e2a984d3023632c41e38379065a126456d84d305620bea2a9c00317bd15160018b988237046c19d854506f215ec8a980d3029e055c5cc8ba904f2173c0fa8f7920422e9c09a8bc503ba456a2a2c0030bd22f6a08dc5e917b6000c01484d305c20de414b86f51fb21bec34886f11f4e1a0c05d8b91050a12fc2458c9b18b230c4286806b1fa230e48b085530aaa14740cb867501f6046c2a28543011200fc7e546839f861db22e0c5cf0b2307d47d144f9966e2d941ae88c086770cec27c8c570b22312481e85cf186513e61bc84d30d0630dc1708033052e1bdc3c185c1188e1644624854f03c613e2341c59118921a0c8a98ba08d0717046238c570a9e310c2698285097e30ac629850d238117061bc859109a6057424c8641092e126c1488373200a086c62190390722135c00d8327187e0ce45988a6d0b4603b436a83d48b23134c173859106760de44a0433b80062f5a0a2c2e701ae10242e080fd02d6051434187670eae0cec160459197ae314c00183790d9230fc26984990b223f0c6238b93078e310c2a38b588b23134c1f786330c82126c2e9859116720ce462146c989a60fbc15886c9238e0bea364cbd700060de40698c4d092a053c0ab8bd7026a047462186c7893e2772343c0b90aa23ad45fe45bd8dde40443aa459198ae16fc624422b8c6619040ed81e303ba08ac65e8c57193a32141028b8d0ba62f8a115c1dd03b616448a98c37190e31bc10285cf045516460ee81db0b7a164461b8c8718de08142af81d5001a1b222c8c4d303ba076c319864109c21a1c63685db1b82157c2c88c910c3a0f1c64b8c9b0c8a18cc24a8499191e152c24f854716f11a1e27081dd03b60de426986450c66125424c849b1f861b1c8e386870a960f1c5ac8b3116ae0d6c63b8c430abe1ce42cb46c789c23f0c26981dd03b60de43228633092a1b1c2af85970f2a0f1c6858cf3093e152c687854716c91e5624a849916ae1ce4626849f18851ce60ed82050496074a364c047040a016c0c581b304491b1e06984950932053c0ab8c7f18f20f1c09a8bd9023a279424f8c768b7b07740ed8cb1192a312463e855f040a074c270824b0b2d130e2db902086f3130c7e18379076a0ea43b68d0686f3130c7e18379195a0e7c658857b8bd2321a261c37909a60a1425f8499092e126c2bd8c37197a078c1d58cad052240141c8903918de02dc00d84d10a9a135c1938ca5175a40ec0fe81c30d8e2f04261457b805e0de406984d30932125c1df82e12096315c1489005072240e464280b7002a13442a681dd0af6070c0fe81908af7313c364437989a60de4264903909c21ce48e38687075615ea1bcc4d306f245442de91c70f2a0edc1cf86871f8615ea3cacce517e233dc2b88d1a8d0f2fb46708cf30ae2343a2bdccef17f615ec69543798d0e471c1bc8fc301a63dc45cc8bb5179e2f245dc877b811e1bba1bcc0d31ee2471c32286331732152c1bc8bc88d0f1a1c5e283a517791db62f48c908e731ce469383ab1a151ce61de83a51a251a1e7e18bc5077a2f3a2dec5bd1f861a1c69383b71a2d1a1e1de83b11a3d16f62de867787620e9468345bd9a160e7c68b44d389a61ce227ccfff0afd134e2698cc50cee134c61d80470006335462f806b0a1a45e43bb87811f4e1adc0cb8fe7033607740c5877b040a1a1a269c4d31f86126c24c80a1097e476c61b8aff19b213e41e783b50b7a0b6c01882970de619e462186f51fb21c7c37887290eda02ec3ca80a918a6151c8bc850506e213041fc83808f2b126c24c80a10c8a05840d5868704f22e4c0dd44f981a62d82269c4f909a618cc24c86410936339c5d1879501422bfc8ed8cd90ba630dc2df83b312e92e8e24c84970a9e15443b690050ef51e565b08c3b19ce078c5d88ca1171a33648b487950d6e2e8a5d8c02f077e45aa5d1c6ef16c12bf616d806089f313e43bd8afd0d0d2e761d5857e89f3478c61d804702ba19040de84f9042e064227cd1e3187640ec8568b61005e07740cd8c3b0cee317c03581850d5e3e9c3628197098213e225fc4e509ce1ce48f184bf16c12bf68f18bb0897f139c39c84bf09ca30ec0ee877b17461a1a56ac20503aa00548dc477b8932126c56a44bf89ce139457e8cd9097e348c3bd8c3b0e722e3617c803723c11e4e10f84168ef7126424d82f305a112fe2738793097e0efc1d48b9d19cd12fe3bd84e715fa336425f8ce70b9e40f466c44f983fa081463880b9038512fe3c98031097e13e23c9c4e715fa33643bd84bf079e376c2f480330eda339c1d384f989f613e43c94afd89ce2e3467385bf07de)) (q (ReplayFast.packedGroup 6 0xfd44a543fb87f625d41f9897ea2cf2e4c811515b89d20b428a1c179096d44962629124a1e726d422a8ab0a047408c8794e699e1639a2892c4c70a7d287e2cf8a1ea227167c13a51118a260c8a86cc0cb0472074286bc04d05a943460df9110a18b0fe44b650b389ba0e52857c8eb01aa2432851c1bd1f8d426607b8ef30435421600d80e0a0f7011407c506f86b624fa82fc38708e2112282dc63f01ee416c891828d205a05fc0c0821aa0b714dc29d863f05223bcc816817f0435412e8d882faa07b005c16a40ed81260d54076503982de0d74255427582d209d48cc8fa0a04b134426b853ea03705241f4501188fa134a806c217042a03cc7f850058c7218fc0e78fc59f8a086a67fc46319fd3ffe326816b15f13f4607d901a9f97104c8964fc582a209027dec17f0302085257cc4610aea2be42534fb18f4a18323b4c4911802178c3a287688bcf14e42f34fa18c9a15cc2e14f7b81ee3dec8914e659cee0e6c7324f8188f241fa7bec6470c8a3ee40704f7b8ad2086a7a7c3e907ca03d416a4f0b85220a341f24ef383020a442b484de9dd70a4c1974eb585b2014410d4e699f0e0faa723c55d0b2936ce0e7856a9b5f179464dc5730c192be63ad87590f361e442e1862520612b961f58c9b07c9290e70d844c8aef2be45728577148535265978577149934e679a82e11e9d348e226815107d90cfe04980ed81da0cfa689c5730aea241a687c5e301fa33fe30690af023d33ee2bc8910867f0acc2d1833e99e73c2c1708efc941311d48544a0794120d745034cef86e60fb2675c40d0975339e07b821a99c305ec8774cdd81da0f52660c6310c7e330266cd05f058133560ec81fa99a301241a64251848a09440eb4cc98ca2117425343d7828e112219fc3d7067d33160b9872a9983104c2e94ca588c2412264ec40d1725326e0788394992f112c222810d1c35324632d84aa991f11b42254c8b858614fa644c0cb02c5180e30186ac990f35dc3aa8dae9907044c085839498fb03dc10c4c79881e176a63bc01500b931ce1ac8a5498e305241f54c6d9c4e077c71b4c69819630da092c7450dcd046608c8d5d03ba3632091c123026e0492351c6510d45319e52a888306ba2992631c04f03210fee1fd840112d9317e3db821a98b301141f64c5788e2187a623cc47131d3156089824098a7014c7f84c4f83ea31362e7822e983b013c60e4c49954641245b24c4793120ffc4b94c439ef6369a61fcdbb05c236b261dc05107be0b5a61bc23903ad30ce31c863108ee187a617c64d0aea170a615c00b00260182611c5cf09c5307e0238045043530761058190810305c432f807da1b23dba000c081000201f206dc0c703a901fe02482d4800b036c002807e982b02e47d84c118f32170a606c51320ed136e2d684da8fcf05b43f34c0983f201923d4d1470f511a0e82d86828d0f07843434c0582de42ca600c45920f52ffe01991ae97d316b48a14be382ea42125efc16904e92f6e0b590d097b311c484c4bd7850640925e5c03305312f060358fa0975310c419244db89ba136c7c3802505960faa5d3c315013e0d325d1c03509c20bd47cf4ba180920bdc70a4b938b6a444a100c5a1040122de45b8aeb11420d745684b91821211225c7c175096922de45b836306b22d0a45bc8c706aa22da5bcc2e51b652d662fa8b5896c301441694b5b82a2052409a4b5982120e1c239844895d3144c1934ae789d20b5256dc04d02c5296652c88ad06b22c0252cc36306aa229a460c8c106c60d8445748c1915a0d9459247e9952e0d6454147e784e23fec3c347a382e6025c0b1473f8f461cfc1728da28f471cfc6d04795843e06323b6cd7b1a76404c6e447678ece07740f18ef28ecf34e4738474d8e9a077c0ee8e688e9b391c0f18eea8e7f0bac1708db08e73158c0eb472b8936026c0b146d58fce1fa426f46c982d205b442446c78e9a1caa34fc8dd125e035447f46839f02262a33ac1bf03c917a673781e31ec1179e29a84de8b7711ac18887190972051c0a5844b0c723eba2aac08b06be149419f45538abe163a269c6310c72187a204c6610ba50e060b99006865b05ac08f429b9f8a2f7a115c3391605046e24c849723ae47a201fc4d3029e055c08d803f04562fc400180d306f20a6c09a80031a2e04743228633092a126c4ee89cf19ee152c1ad89de85371914319849b238e339468d854b065a33da115c03f1f86134c322863309360a6c1158bed1a16000c8e3837919c2343c2a58cf3065b0ce42a38b368457134c1e3822b01a6000c5c9918717d108ae269811b007e0b9c14d83c705260ac431984950932190424d83cf06f22b6c5988b5717260c045ac865b06b613fc5ad85db0f462a74115822314b10a6e269832d07320f1c22784950932053c0ab829b13b204d4069800316ae127c5f4429b87320f1c24a8499053611545ab432d889e3f0c24a814f02ae2fb4001811d01a60de409a86c719e50aee229895c8537126424b83c7011b0e645aa403f823600fc0018bf1011a00fc1e78ddb0006154c08d84d3065a2f645f690c50aae02f41e380332311023626982b1023600fc1e7833b1efa08146ed82fb065a325432286330a9612646488c9b191e0f1c2a38ae8807f154c08d84d3065a0ac42aa82fb011a00fa0a2c1eb03a902366e0837900620a5c37986790dee) (ReplayFast.packedGroup 6 0x384060844901c618b431c854b13ae2cdc2318b50878712cc5c784b50c5a46dc1eb408d9a4a4a8c65d8039091e12441e18aab1a3a12cc5c784b50c5e46dc0a48d1107d20232555c3c3254632ec69480390926123c248854715562cf45a2840d21d642149364aab9a52151c1e1848f09220c5455592ab16e52aae69492a31976151c01c828b172a122c2068f9f099a2f345558345059e009402e80b31f712aae2478cd725320b9457643c39a5234949518cbb00720a2c0698b950926123c245813b0c4612442468b71168620f45ae83151f0e4ac41f7854716fa14c42a5862f0cc619bc5c08aab08c609dc4f486e9024e04b4399816307860d1467752b1807234741cc8d11018a411426484db1f3d4abe33684b2a55b2b2455f8ac7255719b470952a985b6124c246871f254f151c1b452a3979a4a8c01a8493091a2f2c37886f30dfa1c7c1b580a900b60af62498491007a012415e8cd6a51b124c246928ca54b155c1c252a385d20b7468e8ba119ad070e2ab81c2861f142c18752a18cb60b02361c0930d854a7e1b3835f14a547c68f88ac706ba2afa94ec5850b12179a94dc26d0b56192294bc053252d4a6633685310972052c1a84e4583c6077c722529789e20b5294ac5b107d54a4e2b181d28aef15dc67d8a390aea2b8a67dc57319f54a462b285610c914a3e5898a470aea2c42946cbcb25120da2159cac115f60acc584462b837e18aa945c16710a94a2639086f4a333156c2ac8648a0bb05b432c919904ed18262f184570c1140ce328845d0af2179481984a2992b024c82e4c93992a324c0b152879fea1b9c138407d8cba05c41b0807ca50b169c2d284dea0fb05b483e52838b524a0616187bb02b20d42074cfcd01d21cba83ed07d015d17b62f885ed0c6e1044204858915ca0b242f7527b8cb649ea93fc6610c3d49f61619120a4f705bc1b384aa9e4f16142044ee39dc6077c79352798b520faa93bc38d089949d63348413096549ce26284c91e9e2b941ca801505a949c6168915b24df13b4324526d86620c9c2638f9f0669280e2928527140549ae0bf81aaa4d30d941af8a36a1a7434c10d526788f22e3a932c4c51f3d013602682d2a4c705b413b46bf89923e7a2a4c5270a921afc0d046c38a560cf436181a0a4c315741c7503d89aa40f292fc05f008601241a8525d80720aa292dc515063d496631c862d0a95317e07b8b931f92314c62f5257845e3f52361c71b0d8549563348fc0a4a30a3492852538cb6194455d49ad88be11444d651c196fa2e2422d89ee8caf195c8e04c8f8be2323a7bdc5b51ef53f2e3348fca941317c45044c7d8b6a31f2629c4f118a52fa60788be8884f123c21351b5875646d2620c1f9188131660248c58a4a313a426f451f8a3e0a62921c00d002a0182341c683218a25d284cd0991f913cbe17682e71e5d3dd69218f7506aa2c0a927c00f002e0182926c04915cd492e1ad895ea4931e9c73983b5073639e291ad23516c9491e55089ab08aa2a7a922c3af075a3cda921cf7516493df601a8f7ca48313a41a1807ea47f011c911523d80e610fc08a523b85520a9c00684c9000e386c5bccb791b85401e0bc9006a4730ffc4b4523789d6063291ac97324670fc44be47898cb61e242a452318a161434762522f9a5e48b68098d5ea457026405a478b8f16421a914d06f129134de1708d36a423140c2808b6aa41b140c280898e985b4844564478b8f164832037c06f18593da61cf83b11ed139d61db83af073a39d2913c22d1ac148965878b0d06b62bea23dd1a9006611ea729ce4f1cb60e9c72950bba35242ec5e5522389d63fc2790c4eb034a3fc277fc3e308993a2674483bf07523c82744cf0707563bfa6e8cc151d1136966d28d4d1aaa0e9c6ae4da59b4a0efc1d48dd09b4b36b41d58da4a4432a841ad8a94a43f20941b08826a43b08b40f38ce69657140c2808b2aa3eb0d0c7f94f49a3ea3d0c7a4839d1e7947d68fa839b07663daa8facf6d074e3d928c0c56923e945a60178d4ca1c3143403590e100f50fee1fd9168a2d746048b5521b95262a441b08a7aa43311545854efb81f6439a679ccf305d60b9477d516ba2d624d290bc0c90721485631f84e91e9e456a909c16911bd2bd673a83a71cc50cb607e84550659100657a894712e210044c5521186b62afa907c3eb2045483632e8548a417030c0704fd79fae3dba904c73707a5481e2c585d4a40b0c441a650c5a18a25c2901c14902b202d21e8c59f07a146068b5816911d5322e2f180fd08b610b2370c16911dd1b7e8c08b2a8daf13a4645462b9f8e1b7c88c426384c616840df862b0dae1b84100c201027a08d2900c87d06aa21ea8ffc477066929f61ae8a7ca3fb1edc89151fba09a137a8e0c659238146668cc8b86a3f3114c4d651f78f2218228fac0cf072947ce236861ea3e3296444e4cd5848e3352638cc711f8147be1b38a92a3d3051c25c51e39e220fb245dc35511751fa63f48894a39b07242b54d238c7218fc69151c18c9a2ada786cf0d05c23c02837d1c120de251a8e0c36106ae25928dcc6470c8a18fc10d8163186e191c32280c7191146de06280e0a363165430f43f9931e26241fc897ca35f0f6417e519f89d20b628c4c55f03a9461e04d834c9c9b077c726518186b62c126dacdc505ca36d28b5c17102d623728b4c9411286)))) (q (q (q (ReplayFast.packedGroup 6 0x1dcc72a85048d5302341958387195e0af45ea8bbe8a17181c290438785d631ac39e871d0e3e1bf437987111f9e0a5414c83a7005a142a195c08d070e1aa465b82eb0e7a346419583b9077e0e9c6908c211a1a1cec1ec8cd315a61bf43788bca8e7703141c88431065d0cae65b82eb0e7a3464248848d052a1bc437e87290e220df46698d0d07b21cec195846b16ad1cee247849116a91c461728ad28e170bdc247849107b2276c1888b548e0b00e48db46ff8e9e119a354c2bd0d5234648a88bc68d530e1c15e808d05de1c141d78d2106522fdc674830b0e161bfc354470585de0af404687510e761bf4354cad319a62f545e344258cd212ca202c0371f550e1e1c38425057a0234248848d20ea30843548d190b7e0edc202873b0dfa2b4c6699051054d1aa65f282a6870f1094046848f092232dc5fb802d0e7a14a45e682991a3233a468686f1070e1bf46908ad30862334c1ec8b14870f1cf4247844f07720a5462d8cbb070e2c2a294c02d06161c2414c451ba5120a62285cbeb17a22f845cb84d117de13ee17b9174899719948964425857a0b6c17582a7196d0af604684e30e0a0af41728cd3178e012401b8afc8787199425942bd85b60b94177842507860af45d98cbf19c646d45d08c0e857b153c144850b057a1c4427d86a88787131426583c31766338c8ba8cbe8a1f142c15e8f950a35132e66f83c387860af2212c2ef05ca0b6c26284cb084a0aa487e8009175e2efc8c68bba884b131426482a50652151c212852906221e042a88aab22e631442878d05230231ea555cbbb23022e92294c2d100fe2efc1ec8bba884b2f845d78ccf198e181c29484248f031e045df8c2517751e062a3804922e631442878d05208a2aac60d878303c63fa2287c6070092151c247848d07b22fac2908aab0f021d3c35b84690dde3f9c08b850f182d314668483d91a29132e2a382e505b6133426584c5091e12442a7800708ca435c1948bc3199e012403f8aab062a1dbc6288024a1af0b6c154470589c61c1404650d58926123415e83691fcb1c7c3854d1d8a8e124c246860706d21c7c3bc852099db199c2a54c998cce32062d485d298a302dc1c2472195a61c043908368966f012459b4bf3802a03825f2c2f9178d1d46248848d237d1c162648be517e6151c382848f091a1d4468e8ac708de2b123a8cbf7022e3484628848f091a1abc35a86fd0ea22b4c2338cd3077a0ebc1d18c211a3240d46864c519fce32640ed81e303be308464080c303aa0814628470597e6151c5fb8be5022e123c2468fe519a62b4c38287030d6e1d3c5e38ced05f2348468c83af08cd3f965f9854720a12fce249848d17e60da438e86fd15a63f94669905185ea2f1a7f2c4bd1fc933b67f381e3026630825f9ce1517ca045c249848f091a0a7c1b48d1d0e4e1c8c35b874f17e62fdc690846919da119a5f9c48f091a12f45f9860708d13856249848d25592f962628e1517ca00dc5cb4be597ee151c249848f091a3f9415483690e3a1bf47d68ad3057a2f845f28b9700fe49041888aeb15da19b42a54fe5972e0bd417c8be117de0dee2738ad30b7e1bf41bd4e15897a124c2468e150d5e1ad437e872515a60dac66980a9178e3e5e01b82f521a9385625e8fe703b6078c0ef8c211a4a3202694c34521ad12f6249848d0a8e0da4393871f0e4a1adc3bc87731fce147429084bd0aea1412692c0391f1d3476247848d08e611e45754d118016016a677cf9719db15e47f34cd787460ef46559035180d32ee37886f30dfa1c7c5698c6b1a42343466983b91a320f641c7832b8926124462d832b06222cc2635c493091a4a9a62dc491161130961ec838e8e7b124424683b30b7e0a5439e8404981710348044bf9820a2c72185c493091e0c2a5e8cbeb17a22f8481a8bee8983123c24684c0979b0e9c14b905106fb123c248854f06f91b1e7ef8c5a88cb123c248854f07461194363837c967f490c0704465891e123430383a308c92cf670a8c06880f123c24883a70a9e101c14e452983b6078c8ab8c0a8983181c2324407a0a20df2184c491091a0e7c203837f0e521cea046c08d17990af6249848f0a160c22046c4c10a521c7437e82bd011a32ec01b8ad319ae2cde17a806095a7124c248917a8a53130424684930a5102362608493091a0234379871f0a530da42a38d28861701b4185408d811a30948bb84c189820bac65d44c1979a13045fc436f86de02a486a44c1811a309416d80371a52124c24784911f3e0aa426282e505de151c66b8d1d009245cc1ec8d1101762aac3b7837f070a0e942608d2522f20ca43bb852919d92aae249848d0e460dbc054805e86ff123c24880bb06fd02360468ced0926123c694850b06120f0e7d687771fc902369518cbb011a0ca4694925d25521de42a38fdf18d502369518cbb00720a2c2478d251a52023492e8fab099213342a38b3d1a3a0f0c5859045073234421e1cd250926123468e83c3161a2c04592839911720c7468880c50049023669292a3197600e41458493092212340468319062e0c44555882d166a2cfc7c38b371a3a0e646888387172a0bbc5694b9585160a7c8fd4b37a54632ec59b8b3d85f22f3259bc493091a34a42a38b49083a2b4c33382e50a962f349268cd6955734a469292a3197600e42a384931556441c4b34aaba36e) (ReplayFast.packedGroup 6 0x1dea455c08d09c22eea354c3110d511dce2bd815b0ee51ebe1618b9a8d53056c4a8457b82b6123c4b785bb12a110162b6861d232212cc37483ef0af509a62ad855d1721056e134848d02b62bf21a4d1930f5d0b3624885bb12a509a613485bb02b612f2134c4c102b7123c0ad814b02b2026c13482cd06923f04206840f15de232c1b28e1317050d26247848d118e2dfc1a28aeb06ca384c5be43458b5210443dd42dd85f6101418042cd84d20e1c2db815b029602347e0840d09720b3416e84e1178e0ca423b8c4516350b76166815b02963f04206826901362c7c1a282dd00c62eba1a2c06317550b360ad814b1f8212e420685b704d2026c0af808d091e122c1a4834507ba466432486110b1e13842a5832f115509a60ad814b04d20b343548fc1081a103c2a5873b8e76256a354c2cd17650f8631b83e1174914d604d815f02b2122c3248535058612342a5855991822b1a29ac3ed087a0d2a1a3c7771fbd0b36134831106960b0c0ad815317b216ec0af848b011a466416684010b1e10742708caf180e3462166c26906220d2c0ad815f091602348cc85a90c9217e4166828d05862f0c188832e84d3056c0ac808d091a18fc29c853506920fac1f682910aba09a4208840f1786206c4a342698c7e056c0ac834907da02342ae834702a609a45ec858f09c20cba134c63f02b605641a483ed011a157414883eb0a6a14e45d9840d1786206c49e415b891a1aa4134815b05860d34188895682b709a4354808d091a056c7d78311158e2f1c175854b196e151c592415b82b609a4298848d128e15644c44aed899a13742c7426982b62fac20686a90b7609a47d785310e7724f427e895884d3056c39d8beb0d5216ec2068be307de18a42458aed06a20f74134895d11c209d4495426984d21d8421b864895db02342dd8bc715d91cee04686a90b76056c2068bc708da1cec25c814701c60f641a88aed95da24f25f5c15b0d5216ec207895a978f13841534bc389c23e7c00784de977f14e4166835095db0d0c40dc2eb05ca327a354c15b091e123440d86a9091e261424785031289206e20689808ab302342a382eb196e454c5e3415b811a123c246855902b618fc40d855d07d205247e08980903718fc29a808d15ca0b0c40d84e11f3e003c928481b8a62123c3e28bbb0a8e2bb20adc559011a122c7d7835102b60b0c166881b163e2eee17582ef195d206e14784e11f3e0a9c0078b3c8f8b32dc68c83b5073630848228d0c8ab32eec7d7835106220b0c5e182a70ab1056e8cc855d02b515661a882cf059a0b0c7d7831b06220a3c046848b091a2fbc3e284df17d6056e2ac815b07d11f16246800f0f8a209440d913f00ba2efa5f7c28f0aba10c426f84b310492f0e04684e10a962f0c5f78caf05de151c4a44bef811a13845e182eb0a8e38525e1ccb71a320e6c1d68d0d086234825ddc08d091a2eec5f784e117ee0c44218834309662f0c17d8ac697df02345dd855d0c7e3c2c29a853917de137a5fbc08d09c22fdc6038ca3195e0bbc2a390d4980f0bac2a3928c97ef02342708ce9196e0bac2948bf6977718fc5dd8b9a97df18e42468bef02a205247e0882506223bfc1a64bef8a6218fc24687bb0f8a12342dd87ec8f8b2094413881b225a0d943e24beb8e2219247d785ad0636137a5f2c46b17c3124c4a74bdd8c6218bc9404bd589a213541668bcc97a304340124bcd8bce0d2c1a8831b02b24a5426f4bc3978632bc16e8cca97870b8c1748c9e977f2efc1748baa977718e41a1913d07d12ece2468956974b054c1a2844c97370f9c1f281590c7e0d425cbd2550b52406a5abd0e504ed2c7e247894491572b144558365163d2d5601a91b6967b0c4c26f4b1b86960d3431f8b1982b20fb258ac48d15fb12444bd4aab86960d3431c910a903f023c7f34781822642d23bec48d092625923bdc48f091a2d723b9c491091a2d5a39dc6650e751d46249873d891e258a39dc46d23d2323a391c34b1f5e0f6416681530e221132390cacb0ae62b3238ecd2306951c462fa85f909bd1c2e12c89028dfb124424989608d8f026c1a846a9881e2602287c0391f3d1306247849112f112f62488952870f123c246898086df18fc1a183ec8657002c84242bda43e207a046c2bd011a0cac1c38bdd011a0cac25e82bd0d5202341b7832a86f706bc629436f870e2eac02482db167a0e1c5d5837b05b6151c249848d0dde1ad4392836e86f70e1c2a38035180e1bbc3588fd90d8d0af626086a906f60cac04682bd05e62f541538f9f0652009c01c8b9717661dec5cd44c18a1e130435482bd17aa2f0a260c6a906f60bcc15e808d09820ef45ea8f9f00722e6a260c08d0656151c30384c10e9e1df2287c6a906f6023419583870a8e12442468cb308ca181c655850f07b2328c37e82db175613ec92084d119ae1c2c58d8b17163219942a546fd811a347419546a986f602341958387057a1aa41728c9f22a22eba354c37b011a0cac1c382bd0dfa327c25e86a88dfb0cac2a38493091a1c82354d151172d0dee046832b070e151c15e8493091a1aa439d90d50dfa0dec3908c9f197e0ca415782a7006e0c0237ec73b0a8e124c24683690e3a1c8c37e874f0e2213041d78cca86f734541bd8cce8e770b941778cca8d53023419585470926123435482ef0b7e0da438f87250ef2)) (q (ReplayFast.packedGroup 6 0x1b467228ee903ba399a365c2eb056d1a661d9928e8cf700ac0548117030a1ad434780008ceb43f47d582f509922b9229ac02d05310ade15b80008a3714d416d8b8f08f213040548117093a19d417a867b0a363d747a18e21005a0a6437d86f30d221c7c03c836b00ce01b419b83211ead146e29a86750cf60bd416d80a9093a1a6478a8f011c12151c1b8c02d0a360dc234cd00902ea4954311467b82ea2e3c23c92550c1519d60ba8b8f08f249543058175171e11e492a853520120b7431185dc8c5300ac40f460b92a2256c1fa89528af702c40b1453582ea49541fd8b8f08f205d47e08635227e130492a8105092a43f4058857b242e14d22bdc2570b2514d62bd8535161e13f456045359e92182c59585348c173d147af82eb186915ee5958aca869f06bc1a745599f923e0a1a7c17524aa016401a8037001a002c7e086310c5e2e3c23c9009098204142bd860b18a618a41a78325098e135c1ca858f04ae0fa47e482250ab118a60ba810524aa13048048b8f08f23f043178059006e00d42bd860b18a60034939807f09a20e542c783e91f9208b42acc5591d45182e5c9822d19e624f22bdc17524aa016400580091f8218c45c78479201213041fd857b0c16188e12b822e8c1700dc02c8f0d127915ee16982d7069e133c19245759726314c63e45598292495429a8cf307c639cc4a845358e422b021bcc26d01de322419fc5ab042d098e135826d03d2074211ac2351cfa3d0c1d48f64846b39941da839f1e7908ce0b6885e840314ac19f41ff93862c4c2308b0c81d7437c8b040d981d603620a0c1410de906fe0098d1082833f647ef40ff97ea00ac5e2803f0676349c07f814106f2078c8a585030b7e11ec68b8b8d196905060018bf481ff15442a78c7f1b82342a06bc1bf0b421794326857504021b2c3cc87a50cea30bc306860b005e0ec40ff86dd226a08d4119814101fe1434131854301ae19ec34c41ff837e168436981fe84031b4436c8200897b115c3ce440588b24432166c459223242c43ce42698b520f920afc7450e69056e137853b0c9104ee69881df1a850236249857b097a057c0ad8493092214d40af872308d61d840ad8493125a057c25e8559081e1c8c235808d02760414134858f09c20cd209dc15f097a1564207815b092604ec4b4815b0926238c25e83ef02b6124c4af8629092609d44b5413b82be12f42ac840f0e46056c0468629092604ec31186650be243bc0a3905f059a0f6412c859509c2206c2028ad68ab3056c37e4535881a258225ec15f011a156438e853507c312f427084b50966051c3348c4507c11c8e0ad8be08ab3156438ec4930af7056c39e455982b6124c2ac8335129d15660af853582b62f92260c46f171d12f6332846d09650f86224862d09650b3623680e2857b04445e8415f8efa056e1f0815f1156056c29a8bdd059a130424682bd06222b1a15ec3e102be22ac166815b0a6a2f74246808d09c20cbc563415f87c2056c31785351e162f7416684c102be18c42468bd50af612f415e84df06363ebc04d8558897b056c0af84bd011915ee0ad84c102be18c404683111f5e12f404d848d059a0f840ad853517ba15ea2e1c9ef06ca21ba2bdc94713120d9442f4535859a2c5225ec6670cc6163a1f0c2cd0982056c318862d011a172c25e831106960f841ec8416897b123416689568523107420b82c305210b36260815b097a16ec3368669059a103439d44bd898216ec25e808d02be056c33286690982163c45585bb17ba24f2260c48f091a260429a849102b619b424784c109fe2dca260c4c102b619b424789828983056c3388535011a15b4314848f0c4613041f785c30f3e1bb4499813b0c4609da260c15b02be02342478bdd098215ec27085470f8a2b722bdc15b0cca14d42db815f0b1e0232260c15b0cca14d42db815f0982023229ac15b0af6056c29a815f0c620234247848d107e20f45bf85cb0cce4a0c5be8aeb11560d9458e88c701362efc59e8fae8af7123c33489848a6b123c248848d16e219a45ba44c19156163a1c3c1790969057e0ad848f02be0e1c334898502b60e1c04684c102be19c41f7848f0af624ca260c15f0a6a1302354c60d218646422bdc56d0c5204ec31191948a6b056c1c3815f011a1574318862f05220b0c1f4814902b212d47d78b1f17760ca45e34387870e057e29a815b0c5a18c4046855d07c20c440af844902a2054c1a8862f0922123458b83e90586172c20e453582b618b4318808d0aba0f84188815f172211240a386690cca19c425a88e1125625744ad83ef0c5209d44a8448b85e62f1a0afc15b011a18b4318855d07c20c440af43e186962e947d7415f897a056c046855d0c6218b4317829105862e947d7831102be02345e38bbb1279057e2e584ad02bd0a4658c835082bf0b0c20e415b811a12340ad857b0ee6057c2ad855d05222c6c161877b174a3ebc2988adf0a022d92148c57b02b6123c24686a916b9057e3b9857b02b61234465829102be20dc1f085e70e460c6c18884df0b6214d45df43e1891a15ec0ad88cb07c20c4458643e1811a1384246832f1619057e3b9857b02b60234246815f09c222ac8788ade82bf1dcc46582910af6056c245848d106e057a148c291051e0a3438e415f8bce2f545e6871109be0c6c7d7815f07c21922465c57b02b6) (ReplayFast.packedGroup 6 0x1eec93147d1899a13742cb8831106a1f4440c8817106520d622e87c70f8220141b385791ec120c640887c91056205e3dd8f6e8f8f3014841835b0f8d202e11b87d51a421f344178843102a21141ae908308ba20e2401c1af0fa91ff623090828ff708dc3ea8d210ff21ffc40087cf86b6420a3e1c7cf107a1f0c3ff47cf8f9e1ff422887fa8f9f115422f88348f87116441b42378faa06bc11b47bfa2a20cba11bc7c302fe1f5431881ab1a3a08dc23c8d18846f06043e1862d02fe1f5431881ab02a6090433486710cca192c0d88aed0f7e1f3c11b883909fe20ea3e7c80109fe200a11bc7d5036208dc42284ff108d08de3ea8d1d1a42118c11b87cf09fe205a3e7c46302ce422437586e70d2e1e443e7883110130d7c3dc47cf82fe36bc2b98ebb196a11ac40447bf8f9a1f043de87d10f921f3c3df908908c6430c6d747c39a3a1f543e184dd099a349c40584131a4611dc877814b24d6096431c91b09a471f5468e87c31a4e202c209818102fe348c3b084b90292052c86992269a471f540d687d51a3a1f0c693880b089e104c848817f1aca3584691822f048e151c11b4da186be1d9a405cd2109ba008400b84d509663f04180846b0292052c16c839524d618fc1f442378faa06c440a8801108a08dc405482188d60c9a40ec00f099a3e7a3e1cd21207a06c4266817f001e3e7c693873f103a1f0c410835f1ac9352633484b89a6305640d54d27802e003c02d4d2382fe35b2690c0a50a7a49aa68ec01d0042005c007851a9a33052c0a98021001e04d412b80e482bf057c3ce42378bca03ec329816917be3bec86386e50db208dc68bc347178114de29b81aa9a2b337c2ec85ab044934460e682408dbf1b7c5934d0d8022199c7534d0b8b8a172c3244d0994ba0d9c43f4cab8c7e18c42e94c438b4e13ca3d3ce730f4e1e24655405f806e017a174c65322fa09ca171cc4305c60ba416f8db09a0b077c8a542e39b420b8c6d14cff88b2118c22f8b8099d705ac0b48167112933a65ee8e1299cf1b241384ce387da1052295c1911ac903b629580ec99bf199c2e94cd385c236422d1c5a319a5337622f8fd08517198490340239fae44aa00fc5ab0431006632884a68023008c00c801f00220a2c28d43d586ea0f5409e904299af18b425c4cd386ea3372667cda905c236da665ce3903be3902663c16f201532fe8fb8758873f0e7c79d4cbb8732397a2ebc5ab0bad32de0b480fd023d32d62f186530c191b6e36d91349967055c32442158b5608521a3cfa7068d32be1758d38870b12442478384995739fc1d48f668f130fbc924428f82de0d9c3c4428b85160a3c1974581882a16041f64749841a064238bd0a70e2e1d22651c0d50af233fa64fc41316553266298834a991f02947d94c89838a0cfa63fc6db1f8d31ee8e887b70196038a635c5e3180219342b987431f61316e2b2838e98a3104464c4c3588c62722617c47104bd3096006800b02560452610c649087a231a60dd28906d9305e2c685d8981f043c03a4c079e6a3d7c1df8e6c97ef05ac22a8cd897eb01cc1934bef86aa29925f5c17924a92f9616485b521312f862ae859697ab39fc0ef8e4a96db23b406a890e93bf277c5518b65194a2db25e8c6610bb52f362188482978b163427145599f6a15625e1cae5019e3f225ddc6691fdd2ece2ae8394975f01c428b4bab8c7e18c42ed4ba58b0a162426f4b9b9cce0ebc7314b87970e39f41d98e82970f0ed41df8f6c96ff04cc0734b7589da16a416c4b7385b2133c1934b718b56086a59ec5a907d10e2e2188484851b0a3416480f107d20e2c26f4b2b8cca11dc259492f8e3a24ba58fc35d12cd2c667e5805a95fb14c48cf40078552001c1534af98cd2103c8964aef8dc61d22572c5b519cd2b7e218918095af45fc8af4acb85861b1a4c1c5fb048115662ac80a09197145421b8324918f4a441ca48ab886e496a437c4e10b2d20fe2ae881f88620e5240dd1fd1fa91f8626384d70b2d1f1626b83948f771bac38d835f0a4a022c85f83308f3f00fc8cc47998932436a3bec54f01763ce23bdc1a31fe11dce04d920321151d164ab80918122253a39ac65301fa116c873472382da022c83185548e3f16bc10c821b039208ba217c2c121da10ba38ec71d0e6a25c438f89750a021c8a39ec41320111cd60da885906ce094c4728255049e090c4bb89070d46248a391d00908262502390c317192d1c7e12a824f048625dc48389231a26179438f897102f61c8428189408e43193439090310f561e6c39183ef20111c8e5c384ff12da33ac4b94721889e1d8238fc0d7123219342db825311ca06d442c8167093a2be4351871f07de43141ae85b501ee1eec4af471f92ea25c42008ffe8e3b06dc4b946fd898a13442cb46f3a17202ba34cc58b0bb110ce219838e8cf73a247294675a51e33ec6a44635a302448a2bdc2f921f9146e3f087df004913062da8418838702f40e14079a21201e21a7c4c1171e11e40ba8fc10c5e0d3c28d86750c6a402492a8105092a19ec2bd80f704ae089c2c98e011c121a64707457b9e160fa41f580490af6033485981028cf72e3c082817524aa19ec0ed8593098211e47e0862f069e146c33a8635092a1bf4379812b1fb602a408b806105b600048848bca8dfb02c487c46f383b61b448c083e91f9203c436ec24903a1))) (q (q (ReplayFast.packedGroup 6 0xc1c8e948f1892a125c67f88f108a2115c4f848f1892e125467f89ed08ba27a2183c5b9092a125c18388f113b90c1e24a8497060d233644788bd86ba2a523f5cc7f04e116e62dc844f237516e612e8ddb01a623343f584570b7222f40018bec8fd716e424b8495130116e6466849708ba11443f585b904ba094c55847eb8932125c12e8b768b73097446684510fd616e40dc89cc919b125c4b788cd04ba25da466c453092a25c245ec4950932125c5bd8b8106ea2da22dcc49b0b7211442298b3b06ba23122dcc497093622f41ae85b8917b22f422e88cc939b125c24d89cd08ba2e141ad8b46939b125c24d91dd16650aee15d89cd16392c8e8018952939b2ca422b8b0c85770aec4aa49c79646273422989c6964711542308b229807321461381df180532160f181dd190931be637845f243131be4e38451138515462a78551195a370463747ad85520a9c00484c505a91eae23c912e88db11b483f43d58f5a1b8c3d5873707a933d61fe895699e3078c7264ceb83c6379a623c3ef19d60d6c4b98c4707e22cf44be4ceb87de257c1f883ff12c22cf44b44b6586ba0d7c5b2458d8b1a161c26f47f598a62e4a078c7f501e20f9a66ecf110f01336e0f18e4299b317c462b4cc38cd24242659ce7b1ee6398a401c64f1005329e22d8b96991b45c47d68f9c991311dc1984c7584aa06ea636c67121212b6e23981091f1101460288ada98831f0c09a4c3d820604d2609c30502012e9605180248f8f17943e34b9781fa410c0928bde900b0d9c0b790188feb0f945c985ad03a91fce11e825e8fdf206c94b8c7c8fdb18fc31885d48fd70fc404047e5807245522d1c4e924dd057e0af85a2802300445d2471180221c4215ec0110579040e00881028bdb00442f647e380224a123eec0112539179e00885e68fb7004489b47d7802244a23e9c01120591f0e00891008e5b004482c46d58022403a33ec0110cf917be00885ee8c0b00447dd458380223e122bec0111f0d0096008802489bf004426f44d98b062442266cde103c637ea10acb97042a07f426684d583ea1a22266c21503fa2e5c13c84cd045912de01784b6899b08540fe8b970f8615f4344827904b2091c3ee87d301a6007426e84cd09b205fc26a800f02d209c437486eb0dca1b4c3718ff90406325436a87e50fb61fcc3f185e508c60ba41db83ab209210143f687eb081e16ec7d58e308afb1f0c2db8b9704f206040bf87d70fde07cc71a8e371c4e377c7128fe70aa21abc35986b11f4e1e0c7ec915f0afa1cb430287dd04e61bac35290690fa51fbe3eb802102fe003c07388050fea38d471b8ddf1c4a05a47f382710d5e1ac43758fa71fb21a948af872d20d11f5e010800f03b6039c60947c3972e08540fe82570d1112de2a88d04842b1fbc5cb82150d12137426687d7188217342e787f1187a13742668597108a05240a8817f03022b9426e80210c26187470d8449096e1f0c74781dd1c653106010800f188203946094c41830205fc0f181dd1d25304e0c0817f18d91fc6010800f01c91f5e3f782150fad1fbe3f88b9704f200740cd87ef0376150460981db03e607d46448c75030205fc6f48ddf188237ca644c18102fe3a4471a8ebd188302e462086ee98eb06040bf8fe70d5e1ac43628fd91fbe3a146e88e24988315448d34c139f462e5a3f7c1b90fdd2e5e5cb80a902fe37ac6208c1298c3093c0dd4c4182fe060474584dd00421334007868f0d6a3f9c0ee81df1c5231047514c1382fe00ac61c8e868fb30c443fb40e9805203a210ac7d9030205fc10f821497cf0bac29a4bb78a6233b23f7c4ff0fdd2e5e0bf800f002e016c6b047f98ff20cba5b8cae5045929660168296908f16a4208868482ab05546594845830205fc5b8484382d63372307c6530c1d1c8e1af8722907b05343cf483b94b247c241cc411250503b61fb80ec906f042c6884835843e32222b2c1f920e110ce2b28432846705c41194833881e2e5a418c10d24ed20be2d28f26905b197c92942638186098a046c08d182520ae0468ca6904f02345db4825811a33e2411c08d191920660468be6902f023467e4815811a336a409c08d19e120460468d00901f0234661480b811a33d204ec0110336007404e480782d63362401c45b1a1d20061db8f688ff705a488c47f9866a11cc19347f781363eba3eac1b704591f460468c608f9b023463a47cb9ede3fec0d047c9805a45823e3c0fb19451f065728416803b1f540d8801c8f770ffc66442378cc6152a00ec01d0f7608dc3ea8d21104a208c1ad88268f771f540d787ba8f7b022c83e47bb802e05fc007805b1ac900763ea81ad100608dc3ea8d21003a1eec3e6882f10862054400835d2106117c41c47bb803a200c11b87d51a421eec3e587c10f7a1f1c22f87c88f77200c00e82370faa34843dd880f0fee204c1ae8ceb0fa240543ae86950f711f4622f88108f7700743ea8d210cba498c3e887f90ff6113c3dd47d1900608dc3ea8d210fa220b43e3845f10551f4632e92630dd61a5c0b68808803b200c11b87d51a421374266801d09b2097412b87d1064e0cc422781330b2e201c3e6882f108620541ae9082900f1f546908181100e1f1c3e0880506ce1d9a403c2370faa34840c0882d100e36843e547d19006095c12e82370faa3484239880b0fa2204c41687cb0cba) (ReplayFast.packedGroup 6 0xc9a693cdc905ca36e260dd21d045d0db660d8298867308b46858cf680df0ce41b68fe500dd348e5249049144934862da84169a3f24a40408946923b2b9494b8b92855706340c584c5055500662298018840324744b288fb040225ea68dcb0d21062a3239ac94d1252237c39a89448b6716cc10b4d198b66086a26dc51709bd0a3626d828d17d1236646c80d511e5344647d833d12c929c607e8a7096fb079c0f980d093d72df46538ab2861b0c34230845313d517de2fb82409a1718dc6854d0f8fc6174a11ec23d0876309248ac46123f103b648a893111ea03b449641939d5217542d581929a17145c2d94c558bfa3152684c32f066a0c5c24140f9802603e2683c6051c350c5618a8fae9a0b2db44b94d0380060b5a30dcb050315185630a861a992f325c1c74d018c6e08ec10b4cfd9a6e34d267cc00305a5334666882fc99ef086410d8ceb83ce08ba672ccab175616341124bf797ee3962668c3030822467a666c6610ac132f61f791668323125c0c84cb9841a0a5a658c17d045a082c0b140f19e2203c2656c3bb118d32a646383bf209d231606880248f331e642d884de917f1b441758766829f053c497486d90da223c45f8ca51189328616484f299370d745454ab188a2117455849e193c22d9c6528b6e992700443f6426f84de168c80048b5916a0d6c45f4c858192386a30dc61b052d32062df8e0898ff04c4257817c98cb12245e6832e98bb383c6f183bd1c15310662083bb077a3c1a620cf03077e3caa1dcc3b91cad309e1da83b707623d1a610c5a305a916ce2d985af09bd306638882bd0895305628a829698071a6c6da4bfb9f2217625fbc1dd1dc916662e385cd052d03e600d80f8897f12fc2cc4bf18b92174414b4bef9b560b846dc4bed9aea0b846bb45ef89e617ba1efc2fd07be0c0a3a4c4ef0e912f867968f29077a3962446c7e906aa22325eac6370c5a1752459cd0914bd22c645888a90ae622ca5e9c0f902c50f4e24b8192827b040c0b140198bc600643ad87570e6e1d0c1e9813d08592f3e0218cd0979313845f04bbd90b2212c06a8848977340bc61c4bb58bde187a5d6c7110881001600286b48d3b01cc0b14029857a1122002c0290d3a1a3c0024a7d93e2382a531d201110129566758e2283ab12fc0ea4a41948229541ab8bee94ab290452a836114a529465318a6106b62942221c44308831454193415588820552468ca7d111122ee45d8b4d06b2234245dc3631175036601480d91f992e6615e831900e92e065ea81e303ba3bda5bfce5103ba3b825bdce6d03ba3bb2520ca41146e0d6c51f4b7788c2114c4dd4b6580e60c925abcf2f1a712d1e3ed80b496771b1c92f425b88c6096a593c09d03552c16027804b02c52bfe1ad885e83c3078460a4af5803603924eec0350a89231e46389dd1cf20ee472f49dd87420e8c73348c795ea3a0241dc3230642145422447c382c6040c2a240518b6a03dc62f8bc3004a1f6c08781628007000c02847a9800643fa2d1c0030b451e8e0018c408e73000c68546df80064a4a36ac0031841192600188c68c8b000c87b415b8006056a1bcc00306f1190600192168c67000c39c460580064a422b1c00324e11586001929a8a8b000c7df450780061e8a25fc0030ac5032600180c88937000c3e1449980063f6a0d4c0030351125e0019036892b000c3d4430780061b5215fc0030c090a6e0018fb8852f000c32441638006058a12dc64d193505860b48b5720d105760b492870ff5053e49a83f1126103fe001805105a900fe334840f190100c62688561215a086a001c031000600c407f829302c22f4c6ed829b007e2fea018c0ff029e00c41d48b9e806303fc018815d05321bec35b825b029e0a5c7f38bfa852f03fc018815d05321bec35b814f1f863f9c5f6425b81fe057401883bf052e1bec35b86ee8457151c7ef416181fe053c5cf415d857e03fa08dcb0511620d7459340ff8456058418380ff02360ca40ae89dc845705848f2854482370584319803f0c8220ec2e9814f023608ac68185bf12220c1c07f8495092e11fc12d84808457046c0b08633007e190441d85d30c8a152c24a849b0456151c69585bf0dbd08ae08d81610c6600fc320883b0ba619142a5849509320fe208dc1611076151425f86450c66152c8ed803f092e126c08d8d1f199a341c68d8cf7050a153c2a3822b19ca0c7c6328507167520ee2bd85448aa306e441d4161995215140ae8cb115fe058401f8cbd0aa2317465c850d097e2cee618877722f127c67f3802b22c921ee0dc887a82bb00fc1f7815c93bb053c68d8ce517e218a467b49cd84ae120a2a2c14f060e03fc5cc8545175a471c5da8bc90c522ee22a2c5451732053c4ee89cd17ad27761df83a9179e3f0c5de49cd8df61adc8d4497781fa2fda350c27904590cee4a3828387e2250a0b0c283050a32820a7c1db060e03fc838803f1806053c0ed86a1067505763198495093219042e9868282af030c5bf414f807e190431985d5093205840ae8495029e055c3418417192523c60ed90708cef090412f45b9a3aa0c9a183c3070b72470a31dc9dd06b6273a1e7cb6516690c1e183863b074a16e460483ce8c770c1c7e185b90c7632b41dd86768c770c1c7e185b90c7619de6048c188c770c1c7e1867722a62ef2183c6330c76113c30f85b911e2)) (q (ReplayFast.packedGroup 6 0x19cc656811489770bdc59b81b9037e12ec46692af0cda40b2466c8cd05ee06c46298daf1d62306c34144bb845a0bdc80184bb029206c46298ed19b5e33da2decf371e663b442de8e5ca05f4914603502d88d6403e6f4832e919b233417b84bb029208bc11681e70362314c6d7821a919b08bc80181f5045e496412c8b3709c601240dc8335089e36bc0d88c5320a6085417b825703ce306c3418c65184e1e9c16288cd201d406e07e842aa0330b1418984de985b3f248c08c2d065d403e65e8aa0a01721441ae892ca00706c417b8fff845e08b412b825903ce1fd43418e849ff73ed4050412b826204ac0b14fef857a113258fcaff06ce2c7a7f4d12d0d053f962d58a6c9f6f07fc65745598ab2314a685c63f1a152e262628fb696a318d420b48d591aa2e241ae8b509fc31d24856923f203a0a5a065c0c701953f6e1f183db05f53f5e7e482f7224516c62d88fcf8c9232b638882968283151c0a04ca98a5e13ca463cca9118e0ef46564fcd8b56174a7e3c2390256097a16fc2df170137966f292349887061c621410f8436043c8e84e538a260c7a586ca8d161e2b045868cf500f92ea65d484d7103d05560aa8e529f87144c1924fbf9722097a3dec8a9161e2a3457d865d0f793ef633085d49f7711ac15c4fb9925a24dc1ad89348c2342b426284d1092e18442cb4fb38b2e3056812879e8a27144c60a4fb1a33e1662563c23f17011f163e28326915b2b1c4564f9d97662cf2254d1110951259e2208ae90ac10d56914906f12ce0d544c44f9986523e427c3d23f0d8d3e1652e904914513dd6289851517e13db62188390977314345dc4b7385f62dcc82584370b453da623b8f2f21592b1e7f088af06ba2c0a525cf75158d29165228a4b06b62922633cc67253e21f41ad88809ecf2b045868a8d00fa2c3a3fbca4f14ba0d6c52f453993b645cc29c87f682b7056c60e81a89ecb184c79e4f5d8c223cf27abc56103210146028818115c92bfe4308aff10ad3d2660f82249e8f330433485d91e7a3d162b082249e8721544ac836712ad2c0631f86311b7117e60198b00895312a414b4321a2220c8c19085f90b31232e46582969e83105c7ea8adf22450a0e4a3828312812bc6542904915e137969198988964b2fac79d4b01805600bc6f248ad915a2c041af8b2492c30fc41ad89609e7f0edc25b4bad97e2310c3638bac9e7b18dc31685d29e77319419a4c2d88620cd2563cc2d158d3ce621b815b184d1e3e410833481db0204076468b8d161e3a79acb0d11520d9c58749ef8a02140c4f949d793ae21c41ae89ee9e63179c1a8451f805a147a3b4c59f0ed12cb60e3821a9397272c5498b25194a2cb2797c46b095a3c9e80e849696232c4427f8b0e9e1b3f248c087f49e17003481f4eff8c7e086a77bd0bb17351d563aa8f9922e10c3624e830c87ab115c1ea40318ad200c2721c0950169159e2b38e42828b157c0a2446d8cca11b2774c35f210107662b381d8906317d44184ee588620ca4263832500363aa626483949d4f13bc14b4e9383c646ca3bec3ab0ef931ae22c8c6a97cb2f945c94c5f8b6a317a3ebcfbd0fad326e7da8c52919b41244664a919116326c5484e61961a2bec1ae88a8984f3194244856b1a12137a5cdce61184e2e6a730cf411e8a0ef4730482190420cba26dc21509b534e669c832e9d1f307c5364abd87fa0a0a328c6570ca22af2744c2171f7a160a2d9cc5504bd084e2d9817f04253a164ab8b4f209224aa656c3a5195a3cfa740c0131fe139e62b48c830f6d1aa632686a8867b020425287570e2a23d419e892c9ce70fbc90740cb8196058a732cfcd21be3f8a67accf512a1398e88e82769cbf199c2ea4e5782d2431a4c0c98d11d626044c38b9689b71cb426d4e5587fa24ba654d04f195241944634e5381921922726c951124240cc4814cbf8ca232fc16040ed893a03b2725c5a917a11e663cc82969c8b14cc91b42df8e9a0b7c3684e438476074a71cc073064138ce5828ff09c6308ec0f386329c4f08540084e2598a60bf209ec1730162015c02c813c9b770b946dd4e2382e602d2414c8291fbd1b2e01686ca80a309b40284e2180d627c270ac0f90f413396296852f19c92cfe01a8b3e9c1714b4297858d0fd937ee0c68497829a125a6fad1cb0b1234326f9cb611be5340e2d18d029be7314c89982d09bd3152c7098ae88feb1fd45724de780e600926f0c0e51f11072e0e581cf0449377e0bc80b498330b241658c18935b26b49234b65a1d6105a52cc15100ea160a03cc02d00f22962598cc5509052b365638a7b159a32944db423f87261e9a0ecc23f01960762536c26d0b0600940b180cb0435283e15e8b6481db24a4076893493f31b947fc86e90da6283c1018a6d192a27e2507ca0f192a2cc26edc5111f1132f68248970995f2c345468b23209131be14d80e097a712645e94b1d951a020458649c998de2c745868459139132861f7830119792d5e5ab82ef195e0b947984287850e0a524f0c9e115492cde01b8b368b6316c4650438d871a038a6e8c533247d2c4e5898a8d138632945864dc189060cd26dcc5d303ea2eaa07fc00319a203fa6d4cda91b2936be31791c89b530bac6c747cb81261f2a6d0c20b045935de2c1822c8d0f37846fa86871bf5163e26284d10b1d34e61938d3788720cd2695c073057a) (q (ReplayFast.packedGroup 6 0x8940ff82c318be03dc7e48ae5033642ac0c781a302560cd419088ad12062dec3248559083e0f8c1d683b11cb90f8e76b87551ea907fe25880510b9a01e40b28257044a3c2c12491d105ee2eec02490530b8e2cdc11f81bb195a16643cf863d20963ed428981ff22da254411a87bd12060f8c5bd45fd8a8e37920b2c079096201440b281f5044a3c2c2b682f705620b0c7e4855d0ed617f47b2858920b616622fec5cd21563f242ae81f50b8e15b412f839518aa3c742fe81bd040a069c466817d084a11ac2ac89030bd2079436786cd0e361ba4673888b15261554545476b844a0bdc59b87f5037a30b44a889030bd2079436686e919ce24aa2f4c0d511c1059602881f5044a012403c90531e1606fc25885cd0b8e15b459b82f7047e06ec0cd8cad0b321e7c2ef8f650fe638c412f863d1e3a260c800904b072e06ac7da820b060a41dc0b1844f02ca201443c82350bd22dec3b5869f1cd60e6c72e476b99ce0ba437586a50dc623243fd84f70ed51fee4f690e913cd1dae06a87fb024638fc7248e6b10821daa2f4c5e9146228b44cd8a330d3e200a402c80510f208d446a8547126d235667382e90dd61a942a388c993ea1fec5c24879925e339c17486eb13c62bbc5b1480591fe17a61748912847f2bf42a541ff866a07fc7ae85fe83ff0cbc5b9833480f312c402882f7009202c4059805900f208940ff80f71f9221140b180c9057a3e720ffc1af0092014405880b303fe01e41128287096201642e382f7166e314c10d815101de08fc6f0451b9a3a296211fc151037209741248c531f9608547f28a59047e11fc18e84371f6108fe2e385cd0a262dcc84a919f182a17fc2cc41ff835e01e411284b11f96016405980b100a2171c17b804918a607fc0c08207021e3f920ffcc5313ba08942e685c7166e086c07781ff066a45b43ef8a590a2608fc7b285a3002108fe12f8c551f6e27243de8cb31d560ea47b141ff8c3a0446598825e80f307d4028c4b105ee2cdc02491cb022208947a385ab00a2414c0dd8079049207fc16180f71f921edc10d81a302560cd445684f083ff0bdc25891cb00a206ec03c82490092414c6558111044a16ac7a38b3703fe082c10281a302560cd411f8b9b170e0f8c278c76712050f8e2a38958847f241c79a876683ff06ec7858d310436075c2689001035501e6024805105ee12c48e581bb20a632ac79e8111044a15843258ccd0b563d1c59b825f00f2081462a84f105863f241b981ff0ece146c40241ff83fe08fc2278335138d08fe63383e3047e420c0458a2689e3097c62a81a309e205f410a84e30c82309c3d383351f6d07fe4d08a61145e329c533407983760bdc59b81ab1f8a020c05284e3056201e47e48be50a2e2f3468481ff120622b481785e8900b275c46a880510f20d744f54879968a329c54c48059192329c44b451b95fe0d7c1b38b4d13aa2a5c6538b4287c7319c11f907d145e2014518423f90f2420c4404079847e0f8a028c059016602c425882f71e7a32ac0888225199a16ac59b8049035e314c028851b119a097c03c82878302081c09e407980b202cc05885ab043603bc5ad80790f4e32147b684dd14b101e62d5821b16b6113c0778151022e016405980b1015207f47a385b705b608546578fe514b242540338f6d209613940e186d100f20a1a466cfc51153081c11c81628a3702cc08880590162191203cc2c900f212ee6f885471bd9044617b84b11956472c59b804905620b6c0ed821f1f06044482981bb04b2095c0d5808302960564052925509762a940dd81ab014a2cdc632833503fd12ee8e587a7167a0f8e4a884bb066a113c42c880515421c8c59a42c99d4a151c756411189623f2c02c80b30162076c17b8f3d166e138c8e5804905b609640f981e704ae23342d482c9058604440b183e30f4e15ac10a84df1a1207fa088c151167a03245928c650a3604444e48ef71151233659b84b1016202cc12b81e703e60bdc12c8fcb00b2087c7c181db2396012416d88cd17a603243d384bb2176400c8a78e8c919b07cc0ed88cd0f4e2a966328ef6919b08547db82bd1b8107fe0ff88a8821f006c08781629153489468d47bd9646255a2bfc65b0c9e2da225dcde513bd12c646682f709620e1c25d846b225a18bc0d78c5300b202cc05880a9166e08bc0ed822d03fa012416d81f303ce306c320821514da019c0e1c5f9200642ec35786b50d8a1a3c03d8e11038637f225dc8cd05ee12c4896862f035e314c1c38059016212ec117822d166e16440f98c1b19ee03bc10a8a591eda1e9c58844b1919a12ec17b82db096115663de8afb11520d7c58744b18092016c8298f0b0376085459b822f03b608b42c8825704b2091c79b84e30e92082c278818f03461564197833508d6113c612816309621b5414b85130f4e177c26f854d12e6400c359878309fe15fc55282e916dd15662718215217615645cd8b108ab313c42438711052e12c40b1843508721562746c4ff1d1a453475750038bf20612466c22f04b212ec46681af0ce608bc11682f7166e012412b81e70fea3ffc197833509062dce18c831116e5233625d88cd045e08b402481bb1e6f079c5728cad0356056489990009e6740742d14cad8a7a467a466c22f166e01240bf874918a613c40c781af034606fc785859104ae096412384e31962) (ReplayFast.packedGroup 6 0x2d72120cf3d02cb090441b8de681f3008402c8057016602c407c822d02ca03dc7eb821502c603246f3416581f206e40b283e392b20b2627f895a82cb091c0d780f903e602cc05881b902ca0be419a82c91ed211ac320838b9c5e0c864ba84ff12e50b260b280f9082d0596010805102ca0e1c19482fa82cb095c12c80f903e6076c010805900ae02cc05881b9015208540b286830592145c064864106320092164c9e109fe277a0b2c32904ae09640b283210c7903e67e585b703e6079c0ed802100b206e4054805104b2095c07c82c9082216a413482151cd20f8c1c583af088e1d1418e8986888f39b47af8eed077a12da1f1c2c900a2104402c80f924f209a412b82591f96076c01080a9179a0ebc4c38319088d0b2612b8259048e087c7e581e7004202cc058805107c60b24363863f0c7215ac58082f91846121468e8f30890b48146e042c9816202cc010821f048e095c1f182c9090a17442e48f751ca638541914485816202cc010821f048e095c1f182c901f206bc8a28fcb03721d1475843e3819248f45e942c981f23f2c10f81af228a076c0dc82db093e0be419a844f21763a941f182c913110f8e8248484867b32f41f1833d1541127e07c825704b23f2c0ed802100b2015c054805105f60ca479e83af093e11244c34517875e145c1d183a51cfd145e76c8e211c39127e10a82bd130d0ebe70f8e211db503e602883ef01f216a41d786c717ba36e21d7c05107de03e4134825704b206bc7e585b703e6079c0108305093e15f41c58517075e2d3c28d457d9f9615660dc8744893f06e401081af07de2c0402880f9016602c413480c906e616a47e5825704b2091c10f85b703e6079c02c8bcd0daa192c24f8517042a39a418c8986875f0ec41d78e708a37284c3618b348a2f3d847378f3f1ddd127e1f79145060a085473483190a2e262424f84851d7625cc1db892502c223b228bd16b1f7209c437586e313020d6c4b588e3213e258a085ca7702022cca07cc3ef00a203e458086c681f33f2c10a825722d6087c0d7825903e60084182805900ae02cc05881b90216145c0b18bd301f2032441d844f0e8a24ac13890830dd61c6c6884517857a38e2085cfcb228a008405980b10372014428b851b17a603241f7830505f63cf419484490215146e7e5821507de0084182805900ae02cc05881b900a201cc15e802501920bec194810b9bca053c716865d04e6200437586e30216261c84145179f9608548a2802100b2015c05980b10372014428d815120f603241f782fb1e7a0ca42248de5029e197413989f912c2145a28dc3ef060a058c03982bd004a032417d83291bca053c623865d04e61bac371810b0a2f39d44758cff1d75042e4728b69213e2d72010c021045e089410a810a896310445c9410b8b563f2c02c8057016602c452c810b0f8604f40b182bd08120be461184110f7e1562085c05900ae02cc0588a59027a058c12f810b0673303c012402184ae008411681f303ce02c4028834d00b2015c05981b9035e091c12c857d09620be4197851b09c634744ac816306720af48568fe109a2192c33984ad0d9d12c602880b10166079c010822d04b215f412381af0962076c1a680a90a2e3b547108e188a2f08b402c8057016602c40dc821514b2058c15e86e11fc2192c33983870a2e24ac3b582728a2f113c0dc85168ed71b947fc894f12b213fc64a8a0a8dc308b410d862f1fd118f66bb81628963008411681f303ce076c0588051069a016402b80b3037206bc12382590afa12c422783311a3a29640b182bd0c7a0be42718959067242b47f084d10c961b3e1c786e1118e2a3219cc339045918f61988057037202a41c3867318523f84367457d80ae06e45c9840d0b6a03dc7eb8ae50ce6058c790815489630964010822d0162016402b80b3037212c417c832f1a3a256428d8163057a18f219cceff067112c60288021035e091c12c857d03b602c41a6805900ae02cc0dc80a90d9e05fc6d08163057a12c43258fe089631dac4b9893704e61ba4372879b1ff212c44c789910b3e3e823b5c6e10eab13fc49c46e184e61b947fc84ff12d2325447e46cf9d7237bc4f8862900d63b4a31ec92b09fe1b845908b2f0a8e1e322bec22d0162016402b80b303720fbc5c98683225a192c10a8a5902c60af41c3822d07de2e4c1a68683090e145e31e82730dca3fe4375846b0a2e25cc25883f50af918f6498893907ea24ba28bc2730dd6145c27f857d8dc625d44c2879d124d145e27f897e89632d0464a8a148043095c0104485925a0d6c49b43e3a4423122010c0b100b20f8c0a880750042111e10a857c80430f8c0a88fcb043e07cc05880b317a6008406484850a2e111c02c8951118e0be47d584b1098a40ea28bcfcb04b21222242c32f06620be414f8cab1e7a145c2268d0f0cc2120a1f1c05107c6104493c43e3843e0f8c0d7914487c702c402b80591f9602cc0b183e303e6121468e82bd004a03244a8848109620be44634485816202cc0b187a10162015c02c8fcb07c607cc059848505f215664a884810c82231a242c05700b23f2c1f18259090a12c64e487bd1d6d0f8e198832184b2120c10a82bc83ff3794486835b1209059619a8b99090501e6267903b0a6d01460248b3705ee12c402885cd00f206fc785905302ca2eec124825723a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18c0d780b3016206e49218c2b249e04f401b82ad004a131426384c9008a12640a0834d06220ca41ca82b919c5050629f8bf108860cc4123843b0bfd04f62e485d10042018c0d7821f228a02cc05892431856493c5e2832f066a3dd45d6813d1efa04a424d413d8c72018c19a832f178a02cc05892431856493c09e83110bce27342078f8117a63db408a82390ad504f60318335089e0cbc18283ef035e45140dc8c2b104201443fc916b1c5e0cf2087c9471c5e412453f410b9ba603e64638f6680f316ac07b912302c639e40aa923f043501463fc8f3a8043008402880790b2206e410a85cf0b8e173417d803709c2016c2a58d0d19ca157c60f40798042164401080510b9e0bec27085c700f2016402b80b3016207d41128215021629b407c8ba71f5503e601085cd0b8e01e407c81f5044a3f2c10a8059016202cc085805714da043c52c8513040e014425885cf05f613842db82bf182a139417d801b09c2016402b80b101520b6c07282dd0b2e0abc12e8b990c0204f46f281411d6638b41d888e5023a12ea0a0cde503fe151c71a81dd1d2104f6758813d093e39f40ee8ef4827b0ebc3fb8a5108b211444d0410b83ea173402b80b301623c847ab820b0c2604f43f9816281f306bc03cc02100a206ec2c885cf0b8e0bec01b84e100b601e42c3855f1e9101e602d80471e16027410a831e804301440108079045e089425880f90cce345417c8413184608542a5872d0a5a374429190ab1c2606fc802810b064637a419a87f9185d042e211832f120625440858767072638ba085c24115221f9c42a40f980f208bc07c84131e8d03e601081bb00f208bc0a080f900a20bea07cc051004206ec8908079045e08942d581bf042a0be42e88c23084605947ba810b12ce0cd43fc847101f210dc63f825f0ac2069c466416587de08941978951120622b43b382051c5a17a412e824912ae39344ae41419e16050207cc047034a061c3888f5680f30084028807901f208b45c98c9d01ee3f5c1f782f902ca3c2c0d8825900620e541c5843104ae0cd4742438b865e095c7424165845a2e4c17c84e31fae327478582150376059412c867282cb03dc2da8165043606940c38fce82cb16d410281c920b616c207cc079004206fc10a8051082216a41348e6924f200dc7ed407981f201e40108051045a059401b805b008e06fc10a85831da10c8e2a58e132221059617d83ef09c6496412c822d1b5e3c2c10a81650cda152c6e8872d039215ac38f83910292095c25c846b12a2256c495895311c2444c4ae431da01624d207cc021037601e41168f0b037e085407c803700b6160c04e8047045a06ec0f390d281f303e403c83e281f3008403c80f900a20bec18e81bb224208b4191832f00423c2c19a8f6d07150c8e0df8047041a0cd4197805b048e12bc41084ad08d61454612815a863b008403c805106460c7401b82f900b6011c0dd91210d0622b475840f9837603e41164323804206ec03c822d1e1606fc10a831d006e0a7c02d8583013a011c38f831f8fa606aa18ec07900a2059620b82fa81f33c2c0df8215006a41540f48583013a434a03cc0790826472c010821f00f206ec2099255029619a46608f3d092a06aa03cc25901f201e40b24241940e21d20b2c25723960fbc74240f980a200840dd912100f203e401b82f900b6011c45687bd1d6103e60288021037e01e40dd91210216066c16d81f303b603e2085c323098e3dd416e40f9915a059203cc21f004206fc10a805101f2104c92a8669084a052c08581bb224201e4410829f1a1d042e08582fa81f309640f380f882cb42ec2de40f9804203e40b2810b0669070e44788bd1541059678581bb066a050601b82f900b602746558047035503e610a805101f2199c08582fb0b92095c92c854b09c614bc613410b85f2472a07cc0510042087c10a81bb04ae44840be80f9006e0cbc17d8c230ba2172479c8dc081f33c2c0df805b013a1ea40238079035634e417c8b008043014407c822f044a12c40dc80b10166015c02c802101f208bc1128fcb042a16ac028810b02820be461186451eea283c0b1820b040e160c0b2824104ba070c93f828789a617ba0e1c1c3090109061208c3d04bd059662a8165063e18e4363424188fe070e18e874509e1050607c822f044a16ac20480b10166015c02c802101f208bc1128fcb042a0904085825f050e05040e18c3d1702113c69141c381f208941178215016202cc02b80590042090412f813d01de03920a0c0f9045e3f2c3de810b837202c4059805700b2008407c822f044a08542d581fd0b6e02a402882db0c8a042c17c85d1066a05043008cd90c2a19047908fe500ce01cc5d38163035e081c7f981c309ca1d9c242849f8a8e14148608520890b33c475e414182160be419a80f9045e02c405982251f9608540a08447840e3f1c0b14141866a044419a80b10166016432281fd01520b6c08b813d08e6160c320806703861b443b386cb14aa13340a08bca821702c4059805700b2008407c822f044a3f2c10a85ab00a2090420480b101660164322805704be042c143813d187a2e04077844f06523e147b687a6848322a4120410b816202cc02c8645060a015c0dc825f027a30f423980ef0b06113c1948de51eda053c3c491850dd61b8c0808ba70f9e042a080ca790202) (ReplayFast.packedGroup 6 0xf6424f48038be2316a400c8a515ee0d7c56c47fb9e4e3fc23f9c413081e0b4a3e0c7c104590766625818d0c36076424b47cf871e409424f47c3a0c200823d0c22300411e6631b863f0c861e623cfd1211f060e7a3c4c4ff14bd087610e80208c130d9c1f8885a8a3b0d9c486415581ee16d40aa91228a2b145428e43d58e22113216fc3d50c1105060a08013002a0b7a3b5cb4f186a2ca20ccc50d1fbe3e4c0cc4767818618ca38fc5a918f11b8620983028dab003468346cf9a7a0bb469a46cb93562a7c22d8aa68c83334c6c7463d9c3619ea308c6130e7117fe10a852d0a5e324a2f7c12b091116f656c88a506ba2bca2d9c2151c1633b22d8c50d097515f66ab83bf1bad0ee66208e4f0772396a29cc02d2315146e286918a8a2f234454145159fba0a62284c15914b113ee0b3885e89e305bc0b58848899b25444ab83ff12b513060d88c528977460c0c244b79b3e078c6a5449f8c0a0e3a24dc00905ad12562848e62890b076c85d448192220ffc486447f86ba2972236c0a705350cf600a833c859b059c1664447892e38ca221c17924550f8e94b83e2887719b485541f783ee3b821f4c66f1c250f9e5d58cec87cb1384622426f814209bc29b415582aa058a190c3211c9e0edc78343e398fa0b445b084ed04310e7e29e839e875f37141758da6873f02940d5438b87d21a0a19ec013022a2c1219dc00917e50c861d983b51cb50c7e4a484ff12950c1e629830085bf045400142bfa36e0384060844c85730a8401d423d87e625c211acc9b014108066408e0e83ef077c78d41659f923e0c1f283e709de318a07ac5750316314c0c680f52529051606581d6827b179c1a54021829a0082087cccb03ba078c760410b9ee6042c1d88cba82173dcc1cf8cb281db44e47df4031866a0cbc21b8440804300c42c88031045e07cc01880ed045a008403181b9016602c4615924f02162cdc01b91e11d1e2b94317863f09820fec8968b3b06aa3ac2085c03101da08b401080630372490c0858ae50832043c1c3813d1eda0cbc39d413d8f4e0c82087c063045e08b4572841907f6096412b81af1ffe0cd4197844f18ca120c188810f1be62d5a085c0310042018c0dc81af016602c46158c531b4248fc85681630d8e133c69c873a81db33ac018c02100c602cc05892431856493c01885c701da042c01a81f723da3a3c112410b806200848ac80212486018c05880b3006203b42e78beb0b9a171c0d781b9249e042c11287f5027a05140b286130b321ef491f87dd14963ac20b2c021044a1fd403181b904be05940848f89089e18443de8eb1243641244ab4165983e3f8423f8b5b04350516031813d248606bc3fa916d183e0cd422786110c3a097c56d814116ae250411a833b00c606e4758854715e1050679982d6827b018c0d787f50372092462a91cf066a240c3de89c9161a17a473d410b83ea00c2076c1eb028a22a48e840318042018c05980b1248630ac92780ed00622774093849a81f32aec2298aac80f32a245418453150100c607682250b5600c420480310042018c0d7866101da08942d58165027a02cc05881b907de03e4207807918a60f647178f6681f3008407682250b5605940188063035e198409e80b30162105483f846d0c2a190491f8140806303b4112802100c606bc05980b1021603e47e480f718be00c4641816281f30084031810b17d603b411285ab02ca04f407c87bd1f6e2b1c48140f98042018c0858beb01da08942d58165027a02cc05881b904023e2408487bd0c8203e2100c2250042018c05980b1088e1ef45c089028217008407682250b56059409e8063035e02cc05881b907de174410080f7081e01e40b183d902150806112802100c602cc058841520fe080424384470b650806010806320fe08940b281af016602c4124846f0c82111c60f8fe1047a22fc717890682cb018c05980b1248630ac9278037055a00948f08e8f099230dc24c413d81da08942d5802100c602cc058832f027a05942048beb066a2c942418fc90f4e10e4188894102c6276c483820705bd05960108063065e0cd407682250b5606bc05980b11856493c2e88c2302ca11c485e8967082a2efc07b8079060e13ec1b741658042018c05880b301da089409e832f066a059407b840f02c610e424141658042018c1978f75184602c405981af01da089409e83350b5606e49218c2b249e10547b6882104be111c0b28c53047a22fc100423d9c5e2502100c501121d05963638f310c7236ca09ec33508f211f456d8447025603dc20a86410f4e250445f890681db0964010813d04ae2cfc0318beb03b606e407690fd0912059467a8f671396301c1b0895682cb3bdc56040ed8042018c09e8beb043e095c59f81af037230ac92780ed02ca2cdc19a832f164a113c241830506221e9c1aa851b210624ba0b2c5a904d239a401b8b2481db018c0d780b30162490c6158bd3048e04540768b371a6e14e2076c063016206e490280ed1bca140414140ed82ca0d54076820082cb0d5468f413d83e6096409e821f04ae17441f7802102ca018c0dc907f139607fe280893c82cb008487e8063035e451405980b124861224243840f17a610d40a0ce2f12a104f610f802100c602cc0589243027a012459b8061065e0cd49208bf1086e095c241840f047a2f4a09ec5c90042)) (q (ReplayFast.packedGroup 6 0x381a100c0b3035e451485684ef00b2015c058914709a206cc74480671faa039410086831dc50806054891113e208020fbc0b3035e451485684ef00b2015c058914709a206cc7448067098a133c10980ef1faa3c84629835101ca02a416d825d0c2a15144ba820f05f207dc7048ee313e107de0dc84d907f22fdc2a381f6841f06e405483350c7a29142fc8aff052906ce0bf80cb02020ce40a2410182fe032c107869d004903960da8059035e42b4262817f00ae02cc058914506f200940338101058a16ac62980e516323c848a381b9015206cc1458a8b05ba095c5cc8a930d1a29f2145d14700ae02cc79081af228a16ac85681b300b213140bf80b106f2009462984b102020b140728b19037202a416d82f915ee0a2c12b86450dfa18f43fb428b95260cd44678aee83670a2c5e88b611f79040626881af215903960d7805902fe015c05980b1228a0de40128c53096242b426284d1058a16ac0ed81b316323c848a38a8b1c36039417c81db098a134454583ef02fe02c40dc8b61032619ec7de91410c9625443e582730f7e0cd45cc86eb060a113c54986e32092092408041b380ae3c848a381b30cd642b40c98b5d107a1314308859696c3184437e4b5f83723ee22ebc66b0442175a2a7c54f17392d768138bab1ead1b5636a8faa96af1424685821896a735e45708ec4969b06b40104b459dce2bcc6c64b43843e0cfa5a0c7b715c919f614b873921ea19f240dcc7d18a6206a59dc22f16752cfe00682a8846708cc13b4b3b8d06105c2ee449b854e0aa4262849a96730f746814b33899e131c87a8bb487b70f6c0b14b3197aa187a1f1c3e322452cbe8b090df2339037606e803a95ab13242628ad4964b151c1758514961b0b74153497f961a25fa590c0fd20f12c460dc806292ff10341618bdd12fe0d42586c2c30c6218fc2068c7095ff1bec3488b9f021e30e46f181e31c1d2bf6110802095ef3b1c703806b14212bd631e895095e709e40104af183f619da577d0bb1e05163610a858c95c708540124ae1836a008236dc6db17bd2b6e4ab817112552b660dc8354959f3dfc7818f1f07363c8a564d12511911b7e14b82090dbd2afe564889d06be2afa44fcacf06be227a563c043014d2ae6582874892a7314c4a943d3852e08341e94ab59a16086a558cff722312a96552908e85b30b5420682d8954b13a48fa49db85ca36da4ebc9d713b52a8e2d484089543105c8d7841c87b70f6c64242878c3e407c14348b5949222d4512d08314492a4e2418b9909112a2e2ec8bd10b2d2a262d182d694ef2b9489982d894db29dc55a4a459dfa3b7c78381df148928464f88e0693df0b4c168800924c90c3e036830e938327bc4e084ff137d260690889808c6b18d47ea47cb94da2a82365ccf11df20774741468d8d1a449c67f8a1116be2ccc5ae86cb0a4e1f2a037c54700dd29de54d835b157129b654a835b1545057e22c815e94cb46747c98bc094c3117c4034a5f9ada29666978bb91abd29560d28cb8946328c48248a648f331e641f646038d3606ac1cf915a81db03b45fa45b9819a01cc21f85b88a87150c3014a1f8466287a276c4ed05b11aa631286a894a308cc50f8934949b224c44a84531135245648a90f2948f130417e40f1972603c2517c2c30279289e2298ab1153d287e0b78850942b3fe40eacc950f0e229a0e8c1d103a911fe527847f10fd037e09380de81e718fc572821b01e62bf2509c009002a0b1a364c6c911b9231629992228c47094c311410382062312507cfc91d690f562c78c4507a923560c69237203a3a9a467cb4f12ad230e14b84f30e2122d65248a4708ba2932151c2a30a69112e31c844a8bb719a420985da8e3f06c44fa42c5858a3cc2323c95f12e60d7c42c446d9672230c1af8b6a81c30cac23680e082170fbc085453b8a76310a1c6c10d071913e6334871e81ff191c07f428d89920a321e7c8cf11aa13e41e788b49417367c1d18d96858f0b1c135419780d645848148196879f0d9c1e74a078a12085a1c7d181071e0e5457281a301911206240890693f313442d7900c8f3318bc3cc42a3805a0a8a4face251ac1012617d83030092414a4f6c1a51ac1010601b80411b7927ae2098bba93cf400405081aa93c7068c10d488ba3de222a4f0cd2d03c6350a4ebc9d7077a0e8c735405f808e017a051cfb518a6028a43ec87d24d231ca4efc5e71f5d220e634813490fb21f41ab888293bb21ac4df835f1371276e4eb8f59075639ba4ebce711eb60e947b049cd8472097a4e5c12d024e12624e3c00d18ed26860a983511a55260e104823b052d09ae04f835083a309ac0e8440392ae100c4ad4315804a027c18a498195c213fc571497f82963f02395c72b19f125d6332907e84f709ec339496380061fca2d0c5a1143d258619e8ff092a72b946f9492797160d7c5a9492583ce23f60e5825e91cb33740e948d587fe22fa468c9b71582116456248cb895a232a466cffb05f904a6094833a919330542ca40a3869a0d2c0519222918f20ec07285830186086a460cc5304350ebe1d782ef05da368a45fcaff12ca0d7c4c4453f8a7e0a5a04fc09f174922f64608f77159122a68118d6890f330a46b44875836a08ba420c1b5044920c641881d0825f103c1174129825e04a40b1483b80162bd229fc4970a7d20862c1821a900b) (ReplayFast.packedGroup 6 0xb3c20c8bd5004204640af8a38859f0b541a88805059e034418a42d58882004c00d82d50c920fb20afca3b133a28f4511815f14392c1608c890095ff041412c80649417282c6cd4af7840a159a0fbcce10b2505560aa8416829b05340fb4af5829a3312578c14d18dd272e0a689ca8dab053436a4aef829a2ce24b1c14d12c52b260a68b5c8dbf053436f4a89829a2a2255cc14d15910f4e0a683d29193053446447cf829a1f3a52ac14d14a9260e0a689829527053471940e1829a0382461c14d118523560a688d48e5705343954961829a2582094c14d025114fe0a6853e919705344654155829a0552402c14d100917be0a685ee8ecf05343b34611829a184224fc14d093d05060a68140888f05342234145829a051219ec14d06792a0e0a68fc281970534065412b829a04aa53ec14d1ee912a60a684a88a2705342894a63829a3d5a529c14d1a0518560a68614949705346584a49829a30820c8c14d032116660a68598948b05345f8461b829a186a4bdc14d1609000e0a680028f5305343d445a3829a168a3d1c14d0f451ce60a687388c9305343244645829a1912319c14d0c65158e0a685628a0f053428340c9829a032224cc14d09310a6e0a6829a852f053414b4163829a058a446c1a5247d08f6141823d12f51fa61b380808bfb17f46ca43db829a0f6a28bc7e9111a145a3f4c51706c61fa251fc1f11f1d28de70d8605829a4094302438d803643d42ca838d064d28ce0a69105014e19122a8c5511495289613f822e943f1cf47e5862c914f0d941ab88a68ceb045c0328a110cea164c1624a11822e25442f48902839b00340e68e8893bf05347d94403880624f2414d01913bd04861d983b50589036601688288177116c2f180fd02d21bac37386a50dc61e4465b8121213a10b481880bb01b127fe130826713fd281e0158b2e93f3015c90146c9a1c60bf2316c62d0d91190e194864286e307cc344436d8a1a1452175c17f0e5a14cc4fc8e4481df3a5474d8deb05d600b405480ef06da0dc419b849d09b126d61ec916c9343314c7c3499b808e47b402b905291cb104418048c78cce42aa455c55f10dd21f65fa833090f704746ec483189060cc23f8c2db0f85016e02b805a8f7f149c0d046439dca3eac005800d175112fe0f791d088eb11d48c0428d89ae0a32131c263097d116622c8b208b5f190c55c42c78b5e473200bc017058d1dce02b87728cfb199433e477b80961dea3c4c49d143d13ee0b584fa8da3015c711438f80ae390a028c78f00a103fe27480fe84db09b41c744dd8fe2231a146c4dd05190b1e00482c68d3b0b6c43e431d96be0c7234dc4771e5d1a362f1845308510046008927e8d03137c18b84da8cfb17c48f94673947e28dc520835d10f518f601c8f8c8c5b059c0b488508c0736ec6e545fd85ca36422a2c3a31aa9136602b8ad880bb00dc17c805c896300bc6a94223844606ea1fcc94710a60d9c4a4437995060d9c54243778cd606ea11fc667047d0d3e336823e858b39c474182c51cce00cc1a78b24858b357401b8e37008e2e340308e7f05ea0b121a7c50d1c810ce67d687770a023f8a186c1b700410b161f783011c6e015c01b9046857b122424183291e2223943c088308517298c1ac836314a5083e0a9814b0269013634d839f009a180a100c30d238107de31786370c7e19f20d9c1b3146609744cd41b384b2095c12789b4820300b41bb40f181e20e4a072ca251491037e06080de80f7367c0ef8d8680af2b8402b406f857a0e5202cc02b1871015e0378ea100b22cdc02b806f1d1637ac74d80a91d2e0a14743806b0a8e139c4f8802b00ea07045dc405980de01646f540758a1a1a047ef405980de0b6c054807b00d63a1a02bc06f016602c402b805901520b6c0c08075166e040203ac06f1d3601bc03a80e501df151c75040e58372256203ac05900ae02c4059806f01ca076c0d982fb01e206040a680cb004a03bc03a8329096a06e474e85fd1d4106ce02c8057016202cc037818101520b6c17c8101829a032c01280671bd601ee015807b0d221bec29a8e9481df060486c807318d213245ab40e5815201bc02c818100ae02c4059814d0196009403389f11bd501be05980b100ae016405482db228e06bc8a290ad18a613bc07781db0fae019c072810115ee27c47018df71c1a01bc70240e581de095c05980b1228e01640728c6f03f503960778259035e42b4072858e81df02cc0d790ad09de13442678c53228a039402b8f21228e05fc05880590366281c4d080ef1712184c30c844681df02cc0d79145215a1314267805900ae02c48a384d10366084c0778c531e4205fc2778a0713423f540fb820105160be410783350c8a2bd2145c1b5016602c4896834f0c5a1514578420f816606bc8a290ad09de016402b80b1228e13440d98e8900ce1314267821301de3f5407281b901520be4838863d041e0a2c3c48910840307dc05981af228a42b4277805900ae02c48a384d103663a24033817f140e3c846298351036a03940dc80a90ce6125c100844f11560ca417d83ef20e2083c145891109fe28c2145c6d117ee043c2fc850d1649083e5bf8a10840302cc0d79145215a13bc02c80570162451c26881b31d12019c26284cf042603bc7ea8f2118a60d440dc82db04020be419a820f148a151408b87450546))) (q (q (ReplayFast.packedGroup 6 0xe1640b8819016e00b414c86f11f4e0a7404681df23d608c48af87d086ff440c413437da35a204a185c825016e0a7404681df06160eb41d0880b1026157481a82e1101d0c2e05b8825053a023440c81df091e12345eb86f70e9e119c08b8c08853b206405b802d091e1234185882507761a7414e430b816e077c18588130aba2064249848f05c2203c1be880b076a0bb42d08815107e45742188ffd05862b721bec2e1101e077c1858813103202dc2ae8293092212344da83d9019a45742198815065e14a458b82db095a12bc52942e1903202dc01682e10a890c2e40c80b707520dfc3b786f717ad02de0ef80b705b60df44154309902a124c19c872e81cf11bc0848175026902de05b881903be20ac04680e70612209408e830b178e2064412811d0616077c249848f09220e141cc89d313a210341f043999032209408e849112fe27121c2c11d091a23aa185c1df09c2124c2478491091a0c2c150838513aa1ffc4f489e5062230645554385904a077c2708493092249d402f8c4510260e944e7897f13b10c2e249848f091a26e44de85bb13750c260ef830906160df68ac882686170ca440a830b0e261adc0468493091a0df41c289d5166a03547f343858652077c2708b1505860d2c58d82150aba179a1bec48f092211ac3a8897f12f10c260ef84e1011a124c7c8837d178e0034007880b0612204c2ae864322da28bc4a740e784ae039c405837d83be454c41340e7811a077c247848d01ce209418488130c862f24504847d17f1039e1f7844f171e02341d8848d12e102de40c81df016e20ac5d18826816f203c0ef848f091a20ac8398ad30e061c043b7874f0e1a0c2c40a8329104a07e405b811708d20df4300880b2336208a05bc03903be123c248863d147e039c40987cd016e4a921bec1df091e12342338469073218045e48812817b155c05e838483bf2064408881703be20941be808d077a001608e86ef03c600121bec37d1026181c1fb882683bf204440b837d1026101c405839d1056110404680c508ca205456f8f6d0f9a0f640ef880f05c242ea232c4930dfe1682220c37d1026123c14983bf0c3e10c44b74407873a20ac1d9802d053a1bec35b83ef0d7220541be88131fce077c220439d86fa204c321881509261cbc38986b70d220df4409802b0dde3f9c8b7870901190df6203882b0e1e205423288250ea6202c1ce837d0e621adc3778fe711e202323a9c3290ea51c3e249872f0e1e1dbc37f837c8ea715ec4134407805a101a384c1db022e18f237fc72f0e261adc67743f7818a123c2468b552206045c0ed846907ee3f9a2a2c54505310f6e21a83da8d732064415880b0766168234ec6f7023a1bfa30fc819102a20ac1df85a186161c245eb45458d722b4a220cadf0f990fde35b875287e72e8441343ed8e5e3e547f1438984a606ea1b4c06b00da2d4a175c3f712d90b4e39f82d123ae0aa2168c73f000e2de2083c2d305a2158c083901c85a7000c16942b9951a29ec1f98a8e855b14c441c4229905e37d20d9c1af11f1057e02b82b8805300941c48028829b2d2c5b3405f84b2057c02f821508ee19940d98c9f1f3e002c006822909f245b4595814d1912144c25c814701c60c9c3ee86108453057c0d985cf165506ce0af805f1c8e085423b8665096612e40a681490b2a20f40d990c908320cc400483ed06de2b9a0d9c47702be199402f84b3097205240a381051c8e038c85e8ce10c5a08a41258215093a1804206814d045e16542af83ef0ada085c15689110b42465c51481b3144228ac34f87b314590ab616d85950abe20f4032915317ee2dfc2a385210efe1c941b4833713da2ae2114c15f00be085423b8ce10cca08dc2598c4f0e5a454c2af82eb1ac1057e12c84770cca08a4259840d02be200c30f415f820a057c032847700be19942599151059d08a623b810502be019402f8f9f001a19f411482ad059d08a63328c330c91057e12c847719c2199430f84410ace15140af8c9f0452241c2f9c5f3058a07745a245f383be336a2a2c10500c913ce3bb8fa7178235ca220c4770cca017c85e8215176a134c80f861f19c249640af84b305e61104279415f9282017c85e821508ee338433282db02be3e7c006861f09a62ed42f9863324b243bc0a491330883061c0dd42d59ab621ec6a0415f920e11dc332861f0ace0b6c02f810500ca0ab408c405f88ee338433284c909c20a7c30f85f315fe496412c805f03a6057c16a80210232241a16acb311301057e23b84e104b21324332861f0be6017c0e98aff053e11dc12c90bd0d1218045f082d502be317216acecb1d9e0ef471d415f8a1a425c031811880bf138412c815f15fe0a7c02f87c308ee199430f925909a6131467090bd0376066c16a8ad50ef611041a884b3025e0132220c1190d3a1db216ad0bd19c211dc332861f24b206ec0cd86011a5e35b45328d5e859f373416285451ab1017e23b84e104b2407c152829f217a0b3c02f87b0859f199423b8b310c3e49642f9901f21de052410b87b7141626020afc25915fe11dc33284e10c3e17cc269901f19b20a9414f84c9098a42f410a810519c212cc25c833124b218b40a381490296057c16a803f059e06f43db81d7138e11041178a0a888329fc56e87eb14e90b5620c8bd515fa06ec0d58ad51609057e1f7821503a6) (ReplayFast.packedGroup 6 0x150e5e48e4b0615077e2a1857b0a862f1c3f6856f24ba00141f782a90012077c330866b0cce15142ca9141116915162a285508b2b2c7412b84890ed6366a0efc7ed03be35822b7c2a9001a0a9c2648bc70cd217542d587ed21fa49742b78cd5120515be0ed81d10231151636388bc8a872f1c2ec42dd966e0b721dac37f076a0b32294ca8506c62aca254c277210e0ce20c8c6130c32064452a839888cb103c897432186420dfa04fc09f004a11947d7449b898a13442d38a8a891f123c017c02f0599124e36384d8892313842af837c891f2bcc7b8448d8a6614bc2988e812221122e7c88bc9178e002c20991111b7d11f6911854a88d305b41a44467a27611960398162888310441174431a046106c1bf44278c0a0e52203cabf114e2c0c1ac88ae85c30b8435543498ca60d2465a43f798a648dc1a843f3806e016a1f1c04700b50f868048020844f06dc113413d862604f2094c12900b50f2e0f783c98abe024c2cb405b80b601821dec3bd13120d8c43043bd86ca0d8442f43a980ca0b341d2c1d712810e8620e840106fd0e6e032869f059901fe16d8cf300fe36a21c6c06505990e162c98cfb05890dfe78a8ec91c1200ac6cc8f250a1a08ac592877f1d3a3c043478047006e479c02c42e18b3a17842b7864d05c230421a1cb1f117d049e093812d02c50ce632c865317150cce06181e9223d0c962db88b11cc215cc583835d16510c566cd8d33023a238216bcb49192a286211dd1230f25032e14b823b0c65001e0658f6b077a39da002c2f305ae001400390fd1b9d001e179800685af0bcc1ec849a800b122c1798315000e1eb419b82a7098a0aa400482d707b23d6c1ee8c3b0016497470b83251ea634a41a1800511960cca002ce1713ae00147ac43338c2a17ba192c72f0dfe0ce456040059cd600147ad431585e60aa400482a7098a0b5c1ec84c924ba15ec7b88007091600342a38d551d2616c46be428b8516256a11fc6670a9614bc6d792591c26472c181830116023e442709073179200240058d0d095208fc2af8833167a36fc0a88149026a19da169c2d30e7e0b4415482a71dca10d400684c914850bb63438df881d703ac7ef42cd9ca2352c1668e4f006e38a402382ed00c10b366f18e5917ce1bd47ec82cc85db352c01b8057208e38a2166c22b1c750ae62e3829d0b0a16243e941d783ae237a159c45d12a10a2e0d888f7037221540b691910dca3fe4336854b048b148c3c341d781aa24020e9c0a100a600a2071c44901c61bf438841298086011409441778baa2f542d58dfa828b0bb46b1410b85da36aa078c27903ce2dc2072c2150629032e1d183a50589031e145867281270e6c2af81ef0496075c06380150196074c04980e50c7e3c8410c8af3060503962af81ef0496075c00d80cb03a61edc7e4861d18f6186430981810ac21b7c2ca8b3320ee0ccc30585dc8127032c2af81ef18d2187430c86130302051412e858907c21584291872d0bce1f4c07280f101c63f2490a824b04aa47ac0eb8385001a3e7c08589ff11f20ccc57d82b91582270c58582b316122c3c049835702d23d347a58f5107920f2c32e842681e3033c3db80f1154a0e52072c61d0c2605140f7825d02ee01940658619228616241f085610abe06042f3824b04aa075c63d838524860cc42a880e482ef05142c486190c260f842b0855f03021f4c3968c74828b07bc1d48325073a051414e820901960fec2ee4145864a05141cd825d0196157c0f78c690c3a1864309839301c6092c2af81d7003600544e3837f15120b8c1998a73113a2b0c4db8a35158a0b345604145864a18642af81ef0c260514125863f03ae00540638399043209e467b41458196186430e914303de157c04c801d167605dc1228144864b032c0f78fc904961eda065c61d0c32032c83f838d083a157c06586190c3a41fc1c6832503020f8430984150b6a0a743e985e701ee06e40f785cf003e0f8c3f78497019e0e841ca438d8196015c30c861d20fe06e41f0855f03de060412581d718f6003400d8015071a1b240d7861d0c32105c59985b50dae0a721c6c61d0c32184c2b087dd071a33441988f9081cb2c744e480e50bd235621d0cff3211d0c962c4841c819707bc06585cf04aa08ba065c55f03de092c0eb8f0b0abe07bc12581d707e6032c12e825502fa0e6c30e83a1003631ec30c818107ee104c2068b331ac227d419288cc87ef18746d488d11b350fce30c814b0abe07bc12581d7018e0f84634861307e618fc0d4821887e7186430e814b09720f8430985611a420a721f0c1ef0753092c8b143a18736187419a438583de187430c855f03ae31ec1c2439d8abe07bc2ca439b83de18742af818109c2092c0eb81d318f6003400d85951f220e341984399892e3fc21c6c6190c2615843ee8966870b006c1938967098e0e321bfc55f0302303457484e10bcd0df610a872c86173e44006916c803b066c00e87d2811b02342a14309811a1d92170c08d0d590a7630c8613052d06a60d4844683e33c5c2a38f2883bf2f5453140bd840a37ea05bc5a309bd02360ef829d011a02dc3e680c303e20dfa05bc37d1032205c18481df053a023418580b7103246b440980bd0ede1bdc5eb839b10160b841f9880e86fb02dc185829d011a206401681df053214a437888150e520e143e680bd06f9)) (q (ReplayFast.packedGroup 6 0xb6c20c83fb1b69076610281d8899b00fc097c0f1025d09fe13f817c870b18041c244bf8492206a259c66d082616cc2a5821f19c90fde0c5804b07ed07ae0f5919a8933091c33b448d82a6052c3d4448b8b4a15aa243c125130911d63f8873e888b0b6c39f806308071cfc5708cf287d7266c74d43d588d612ca1e4c03500b6272c3da406f82c6032403743c195e63cb2185c1af054e0aa42bd84c506150efe150823317290dde341837e867f049c3da433d8186447a19cc5e505d10c964148f30864711ac212431f867a0e6218ac8d911f10a061408020824b2f7c092909e86130bcc14f8ca909bd0b763cd8308856708b41bf418180ae27e40d782b303021fd410d862f225a0bd20c0c2b303020b72159c9f900ae0c0c14f82b3043e16ac10d831507923f3218ac05717d60c544fc884500ae0c0c15087db0da2198415985ab043e13747b881b50152097c1188a5e862b2f0c0dc8d691bca35942a38d6c85bb015c0da89f906060a84159822f05ba44b40bc862f165a2d1a16ec057035e0b743fa82f58d0635a216ec1b519d60aca164c37b06010ace02b8301055b0dec6b0428d9a162082126c7ed19d9090632f865082b716bc0ad423f99860192072c53101c9072e31b81ca846716b414642118cba0ce20ffc03322d1073600d81cc83bf13847234017802a005a0eac2150d01038619d80e083a32bb41ea415b82b6111a0e5c62f15dd04d63308b3081973a8c16683bf1d2902d60e88211019502464e5833a811b0c44051405f80be47fa011d20d063d003e0468957004602d45a78135125625744709049001e256485b8855210602441f78361127a1dcc3de40b5839604d4495808d12ae003c4ac8c05210621540488173013602d20e5c02312ba023415989568353126402d40b5811a255c007895906c202d402b893c826b06d4011895d011a255c007885512b206b447b911712a10236046895080ef01dc3be408d804625740e588e108c6077c0ea892b17be1b9c3c886e504c206a449e8135082619a40078959048e24842f2860f05d215b4327808c83bf008c4ae81cb11c207544958bdf0dd61a9437486cd035224f409a8fcb2516240c12f8951142244642bc81e512aa06f462a41d5826a06a439e893c826b072c47080230cea093c0e588e10046254433a895d12b615cc231892b05d217941238920811b04d404641cb801e25640d4893d13d60b220d4c00f0a02256209ac59b0ba5008e12c802304aa08bc12e807f91c201942b74023801e25640ff8023020a093403f89208237072c2fb40238236008c03f411b8496248203fc25d12ae23840b580fb001e256432d895108be09644818a111fa2201c7fa8f430dce3dbc0da892a8047008c33e895511c23f2c94584130e162544470862b122e175c0ae892a8047187493a400f836e24ac00789570cbe06e442a8f6f0dd61d7c0119039129e14c411b800f12ae24ac011807f2091008e00784cd07de003c4ab892b1ede1bac3af8b23004624ac00789570cbe06e442a816d0fbe046c03f82c106ba0ab44a7411b8b52314433385ed105e1624396829680ff0acc4ae4023837221540078957127a24ac67a8022801f003c0ef40538ae60d22007c11b127a19b4955854b00a614bc007807e80a749640108135075e014c39f41358cda152c92c8bc7195600fc029923a82371f7c20982291b5e1a14010823e81c7177c30640538cce103c9558562809f038c029866d009e152c855923f1d35038e0278d9480a7013c6ca82dd0372003c01b857b00a5027e0d880f4809f0b74007829301c615ec6d7925905ea027c318852f0a6635841cc8e45001240347c88fab099206e429185310a6609040ea86c10e6612347228e61023649641f7841716a2448c1b9804f064a0f0422790a9119d013e299863124b20e6402780151b5e06e4269847504a210d40be81a8813f0bd407183ef0372003c2a582370c9619bc56d809f02362a441928233232e06c43728627142a090204fc0e3001e0b7417a841d1b5e15ec10a88b919323e6c148815302960564321809f059a04d418a409f8072031404f430b80123fc46b042f5801e06dc0ef428b80722bc20efc28b1255038e6d782dd001e038c3368fc102920dfc1f5860a81c706e400780e303be100c6cc42dd837213047cb8d6083bf077c17a82bb898235820efc1b90602038e7cb8037001e3d0c029cdaf042a06fc7348c2906fd003e00781df00a6104c93a85db0cd213e492a89eb0bb2409c5d58c170d322c3424382150fc61b540a38f91089a002418d8b7480a715440ef800f00a62eac60b8699161a33b417a80e304ae0dec24488cf1d3d038e5d588ad1b3220e43de405383be0be40028551001e358410a805309c23e442c38009001a34340719203035e062c41a84bf067d038e456912118c1014e0ef8005042a0be46b085510fda2f546768053115a284c890837714c5014e3f68551000a1b1c2ac400f83be1544029800505f2104420982bb0a2215643639187070218fc31887ed09c23e44185800b001e2a0c3ee848901c50aee2a881df00a6104c7a181df00a6104c20882f91b5e199c5db8ced24b2397c2ff8f910616122c0058323088a0aec6cd405383be176427082dd0bb2077c18085431b3235840298165159219a43de456f94220b322a8c1df1b2a0be42a2c03717f5) (q (ReplayFast.packedGroup 6 0xdec0c9804b0bfa00ec25a861b083212fc1d4417f809606e40d781bf02f2002c288837b032617f44a4803b1bbe1dec26784c52406186c109825703da0b340f88d33023a2702025c03b037e002c6ef877b099e13149018179035e144430d8213012a401c1bd8c9d072611241938331001d00ee0df800b1bbe1dec0bc81af0a22186c1bd803b1c4a0c0400784ef02fe05e400582a10d3607345a3403b837e002c6ef877b098a0dec01d85fd0096002c05482a70752045c15b404b88f20ea201dc1bf0016377c3bd84cf098a480c0bc81af0a22186c10984ef012a012c0c981c50fae07b401d823901ea0fec1bf42398d360c2a0c9c1bf02f2002c33481af1bbe480c288804b0ef6186c0c984c5099e0f2c10940c986420ee433d80c9069d06fe0058d6083531384622918f0ba504560f38af680c7002c03140ef86e6406a059c31108961f62020c0d9001635b469786290081007e1ce801f2311016e1ee84ec80af1464170400b801e016c02b8ae10015016e02b8ae1016603bc06c8b370352054402d84930c7e1fb4739841d06fd016e11e8115065202cc0d48057166e00dc02d83c9070e352425c81bf0c5e1b1c01b8f9f0832131c62c843f064d045611e80b30352015c570803700b6490c1e480ef01b206e45e7833109b211e423585e1022a08e40fd85f30af60b341d28357120908f602b90fc81df003c17584230b9617141e48057035e0aa457080d9047a144c24080ef008e3c844d0878f092512061bd80ee88472b8415481af08460f2415480d909b2003c3c790bd231d0bae57080d900ae06e417584d909962fac1c3912d0c5e490c240873b08d6163c5d98f4e8903036426c8beb06fe015c1fd4423934203ba175c1af13420aa457080ee8553015c8ac423da2b20cba0dfc0b3006e016c02b92430c7e18c425c8fc10552106423585e918b1036e4358367137d02c60588257005e06e412e83e70846164c78581b106fe1a0c24085750dba17ca058cb1104ae00bc0dc821507de0be417b8daf036e09740d88f0b037e02c42988bb706a232641358153029600d43d1844f0b260a447a08f1107ee17cc0658f84816306e458881bf03622b1c785825d1b5e11d417b82f904ae00bc10a800f0ff20cd41978423098e135c29687e1062e343440f84b11e8219ec06d85f308fd01865338a5706ba2212027c23d0bba0bac141402f8cda152c29681b9037e4aac017878f001d00be33681b9009e43ac58882f9255e36bc2a585db0652223482082cd005e3a842a092310976076c0f190211d45002e30b851500c6011c030800b01623c840d7837b06a23fc424984cf0f1d1456077806288eb11d401e42e785ce36d223ac60d005616bc0d88541052636546b28dc918a611d428a850d1af5187e85d85ee8b5f0c342d785410c1a00ac01e82990dea3f647638fdf1e31185e06c8062825300d4094460d9a762bcc70345bd86b6429401e41d78b26075a12dc5e504b50fe641d8a3285cf0b9c6d843bd877a0fe22bfc41706ed15f645d85bc8697326c1a54567998628d22abc999142e049450d454f90d6222445281251141152689083f6896318540958482824304846d68d4d076e369a244c305065d0486090857c835300dc0d440d9807a036414984890f863a6c1bd84450152381c28f8ec681b334ec0548dc91af60364280851e855f0ca432182af0012002c3a4818b2446232c11d448980ae00f414981af1c4a35921f5cc7d03ce2b92097c3eb252e05e42889203075e258c097872a87d7008480343e382c6049c4e6821a87b7019416683a3a15e25c21b8c48906e10ade5ff8d8f056e34ca1cac98d010224ea1b8c8cf1ad50d3e1ed8394867b2cfc51b420b881a0d3a0c8c329001d055e0f6803902ad037e0f6833c807b17bc01e819115e606440f986890322359410581911aca0dc40f987e504f200e406f822f1b860e0c099812704ba371c041877b098a13ac67684a115ea41d437e8331047e372c18283a3036625cc361857f23be15221b8c1911aca07cc0d183710416049c032437186e206461f58d94807b17bc0c8803707c600f40c88b4d1d3506466ca803d0bde354c6b281a5033635ec6e48d650322372c270876d03b607746c48205073a159c2cc419183c6404c69d403d8bde00f43028af31d3500f62f78d651aa63654307854f0962372c01e80b983ba362201ecd7b1a76314c7f386b50d621a3c7ec860d017237247f386af00d607d46d8828509ce30c433f8557007a370c0c88bc88a9f314c25881e30c2e365413c86ef0d5e1ad435986b10d8a1a3c3c18fd90c1a07840fe818b031a002400a84c509a208b42db854f1b863e7c4728e1a8c1b3bc475f8dff1fbe30e42a0860c8c2f3654307c27903ce4282306c0a90941182e67684912395181601b83e28bef00d402d45ef9dfa09e40108da28bd33aa47cf45e7a13632d22f0c0350676016a1e4c0130016016a0fcc1f90791177e5dd80648bbb2af411e45d79a5a35443148d5a8bab185c2c945d38f32105a224c1530296335c22445b5866a003a2d7c2db162116b60f9822e8b4b12bc13f45a188ee003a2cec7dd0539166e20a837e8b2b11cc2ac457b80ca3414166456f881a0e1a2acc2c306222aaa210c1f5053a097a131c98304c507a60f48766858b049464584210f19075e0eb8577058915462e8827a8a87) (ReplayFast.packedGroup 6 0xec13c825f18aa144433b822f1e7a000431c8689240616ac10d837b0d8e016c2208c5b025e049202dc0d9001606e408c8a4080af002c01d83831ee1013e0059203000200ec0d7805b04b21a24027805700ca3dc2027c5ab0126230402740578246015c005805b0076096434485ab24062114330800109a649fc20485f100ca025417985ed18b61b1c092812f0c1e0a1c14f89c91ad504be0058118824b036400581b9059e1fda04ac2590076002c02d86890b56019402b84d32406000406c81b9012a086c08c837b0d8e290204ac03b0016183c3008094824716d402bc00b007618041e68f7100ae183c04acd6d001602a46af90e11a5d015e30e800b00b600ec12c86890b5610241e683ef089e06d400081b900ae04645184057836a0964227861d00b600ec34485ab08120fbc1e681f10002002c6ad869f20920e8a027c03b0016173c3fa8301004a013c6da40018016110c8038001217a132c33281b900ae001402d8fcb15f2009419e82d080af015c020405b8076096443a40578016377c04b9007000225d426582d900b613a430a40418016111417e8024800306d400040258372015a000c179004a35241c380b307de06e4020856f000225cc4be88ed126e2644889898e800300ec43a81db00163dc4000868f0d6a0612000c00b1ee202a40f88d411ab6000461c811d1db9015e02b8948808305e46a481b90045009600780251f96049401d800b03ce08b402084ad048e377c04a80972406110c80381f308d6057c3fd8a7700160bf4194829f042a0a32020c00b2406110c896862f060e086a012c0250016015c8038443008200ec005817924aa08bc11681e712a61fd42a140418016377c04b85110886401c01280d900ae0d5c0bc803b095a0f348d0800f08d6010430d82050ff6046412389048083009402b800b0076401c28891a1001e048c0978d27103a0ca423583cd1ee212b422181b9099a1f3c02081e704be08c4068c00b01522962020c00b02f21444901811901a201045a3412f82f200ec4f7929712c6072c60d41238076002c0978402804b003c0058ddf012e14449018443200e05e401d81b908d60f340918fcb024a08b410a802516fa050c786800b06060c040c083290469050e256840d0f9d048e235800b0886401c0a18179007606e44a48123045e08b40f3824712a6150c07887f50d362582091c03b0372252400583cd1ee225cc2358ddf012e110c803844f015219a45f58af90b9e1fcc3e78d27088a180c5bc832915520eac0b482710dd61a9409190691cca2ee471e4143837223b2092c22f0075015e0928057129902ce1c1803a8137330c23c8e230b5a083a02bc00f0136015c57c8fbb198602cc90990870dd61b8c46f8945128230044a140578016026c00781af1bbe00ec0da822d045e095c1c1824703ce050c1f587f50ef61a6c02b800b03720b544e04057801e00ec04d800b036a08bc116824703ce06bc0a187f507d6377c3bd869b06620c1427283ef04ae0e0c7b881db0106401c501849d01b202a40c286af0d6a1c941b58161101a2a1c4fe826700ad058613091850dd61b9438d8ff90682068414280571409050e00580d908320fec2a38dd4824b026c85e800e813703640dc8355128e06d4494800b0702026c46f40e9860a1a3204dc09b035e050c65280e907de00ec0da82250fea0a0a074c03b036a002c1c0916b013621d40a18ca507de180419b893d01d20c440b088ab065d03a63008f6f0dd61b8c35281b50152251439a8125065a03a4162416199561f620a1c143129a092c48f414392023dbc37586a51086250204dc00b035e0e0401d81db03e6091c12c8f71013616dc10f80b3129a237c7b786e50db23fe437486d30cb602a4652846102c227ec53585271fa6050c0ce813f0c4a439c5dc8e5682c302a477d81610db60ce486683b7229a1a2c61c40b3836a24a204dc03b001609640f381af036a0e0428886a101362b34494894d2092113c0598b7681370fbc3fa9022809700ec00580f1083622a2012c38f02be009201dc00b055a002c0da85fd047a002c025803b01b206e403f83810e89012e00581af047a026c01d81b9009645ac12f8065073615ec84382311ee20b3437283151ff2149c0ce800b015234cc5dc8d9c8097012c11e800b03260a7c0d785112406026c01d81b902e6141c12481bf06f63fc430d84cf09a21bf418082130d7a0fbc441844f047225cc6cf8a310af2264215bc3ef05530e6c82483da854f078c783423d83b6002c6998d730152388211cc00b1b3a07c62a380d8839b151c78941938016064c69941c5842a0c9209ac00b0701026e12e804b038a09641cd81cd0136097400581cd0cc200ec1ed83ef2092113c19881350b8a144c7138d6109d6184204dc065059a06e42bd80d900760f6c1ad82150136241447180d512bd026e04d85d90b0a162419241cd807615fc12e81b90af600ec1ed81f107de1dcc0e641f184ba002c0d78065037215ec01d83db24060dfc824844f066a0cc414f82f30496206c0f88acb06de077c26941f181b20d6c0dc890503e2186446441f1a03e478c2f941cd81b20d6c91c924a838b097412c807e809706e401d894901b2002c025838120dd064e00580a91ae6147c6c7417f809e166a025c00b01520ea40ed8d331c4235ca01dc17f035e06fc0bc800b0a22))))) (q (q (q (ReplayFast.packedGroup 6 0x384c336862f176e14c400b85f70e3e031415d8300818b0bcc13580c5052100d61ce803500721c7a1cece130cde2edc2d64215865e119c69c41a9834a068206dc2150351000600080da80c30004030438f8002153a1c4c2150b390e1e00083bc870300042be437b80020fe21b8c001079d0dbe000848c86d708542594369800216921adc001094109fe000827e869f08541df406f842a01ba184c215061104f610a813c8687000432342b9842a0ae20e9c21503a5031e00080c684530854114434180020e22014c21500510536000814c867b000431643398002145a008c21500210cb610a8d18864b0004203405d80020172111c00104450c8610a8820862f0004563430b842a2ad2183c001113d0bae0008a5085c3000452642d980021e2216bc00109f50b56000847e81c3000407042d3842a3fba168c00108d901260008048859f000444542c98002170a135c21504d50b1600089dc855f000440042ad80020d0a155c0010c110a3600084f0838700040e1428780023c2a141c2151c1509ee10a8508847b0004459423b842a30f211cc001149508d6000886c841f00045de420d842a3432100c00119cd07c610a8710839708543f141bf842a1f720ddc2151cd106e600088b6836b000488d41b38002228a0d7c2150b05029e00080a6834300040dd417d800205f20cec00110b1064e0008860831b000443f4181800221da0bcc001110905ce000888082c30004425415f8002221a0a1c001109d04d610a84de825f000443941258002215a091c00110c9046e0008888820f000442941058002223a081c001112d0366000886681a3000442f40b78002216a059c001109902a600088628137000446b4099800221a204bc00110e1016e000884880af0004428404b80022242020c001112900ee0008898804b000444d400b80022172003c8930003000401d800b0082001c636809a800f0104003804b000204140b9800b0cd23f2c57c8d4917c6009408382d308660b42025c0010c4600ea020c0410016000406c81b907020d52020c03b008221d4007800100160e040b9838f0076012c3fc832f14fa016a025c00f0002002c711809901060e0401d804b07de015c110825d012e02a405991850dca3fe43df81b311f641b42de8a0c8167000400580d907022d7a054c00101b2002c1c081b912e62d7c0dc80a920da2622054c1b91321025e0078001054200ec0258173071e002c71180970822480c02b88450ba2026405481d91e420f4c099800b240600046ed8433020502a600782a100ae0104027848f0002045c06c800b1a5e35b46af80958a8e03aa02bc03b00822102027c5ab09b9012e007803b00821a2400580011c4602641808c530301010612b8000800f04d4000c00b007609e400081f5009e097c0038511023621ba003c001009e016c8d2803a8003001c02d803b0016015c0f3804b009e00040dc85510166138c020821506e20cbc19a8a7d0906319421b848b016d016e005805a800f002c901803b00ae079c0258b4303b602a4003809521f6034204ac00b000e06bc01280951b6a314c6b4409585de0362003c007001606bc901803b00ae079c0258b43009e000404a82ab06e10256012804f000206e401d85510246120c04a4123800210540058511024604948c387d907b218e4226412580022b6406c4123800203640dc831106a9025601d80570016091c0d7920303ce012c5a1804f000206e446a8d6b0a020802003c04f000206e401d800b0aa2015c12381af2406079c0258b4303e6036420882f3012a35b46a08d5b031637ec1fb818d11aa00542fa84c51c36048c1578125000e047431d8972812b012c01d800b00ae06bc0278001025e0254262829f0f2a0dc2097c04b0076002c901805703ce2d0c02780010372154412381af11aa261c2418d6a812b002c01d920300ae079c0258b43035e025491b81db015203466978e211abd0256000803b0096085417985c9009e06e42a888c3009600ec005920300ae079c5a182db035e16dc0c684e50076002c0f98f7103b603642a3850522921dd2025c00b0002012c04a82c90002002c01d8057009602cc04a8279045a013c0dc916b01b20fbc179823b035e03442278643230e048c6a0812f028609c43728ff90a8e0b5a0a1d18701b206e453687cb152e2adc2b98784825f03648248b5e82470da40ed80a913e103460278001037200ec13d804b00ae09e4116820d01660254179823b082e06bc0688123001d04960058dd8824706e42ac8331062e10f429f40d18076015c13c822d009602cc000809505b6091c0d7841705e608ec1b983ef009e06e413d89870ff6005404b8649084e42342918337060a034401d800b03e63dc4000827922d603640548d3f024609c482486e506d63fe439384f50339048e000803b04f245ac0278935037220b425387571ff21d0c0d0813f08562ab427f8aae81a3013c00088f52092155a04ac03b04f208b420e809481670dec0204095812a0dec5c94095804a002c8118c028097015c000804b001600ec02b827903ce000404a87c10601025601d805701e209e41168001012a0bcc0c0800b10f1025601d800b00ae09e40f380010f820c0a02dc303075e009202bc03b009e09e412f823100ae02cc02d860f001603446b6405b807609e4027825f00023154241804f0016) (ReplayFast.packedGroup 6 0x3c80492af00c60cbc0b28adf123a08b404f41659f920594913419181f60fbc0bfc00f0cda3f040a38063201243ac02f854124b236bc2a591cb0d0a14bc296858d0bbe0e9412f84990c16183c6b6848f1abe0db471540fb85de11d2039c0fb14e101c60388073047105c69168d6c82d306dc12b81b102fa2a4a0a5c4ef2159037611786671e8a08ba067c3b5003d021e04380ae812b25a41ac80a8811f2d047e4407b8cce087c6fd406f803a052a022c0cf0ad23bcc571837d175e01ba021c2fd01ba0b2c5714037825a0dea00fc02d002e018c01b85ef1d2a3c142a38e010056010c4708ec3003e3c0c08e899b0599010e700811701d63b0a01bcf051d2a380419a8ec3003f00ac2f7854705b63f7c2d887770ef2076c7d386791782066c856899b09ca0b3428284c3054d005e016807b012a00f400b85b7003e2cdc1bf803700c618141f983c9050e0114021816902e240240d091210a6e023c19383d50c6206aa0b8c68321160dc200fc605003d05a60178daf02d1007e00f8e98802f0dfc03d802d003e2cdc00b81cd1e120bbc27385050ee23f647ef8ec4802f005c6d78685005e0dfc0b4cb37006e0f240dd8682802f00dc00b860507e60f24143808f055a0ca41bf926702d20cec16882cd07623a7a047c74522222c9c80481a0802f2cdc89081a120120dfc03183f30792023c022801706260d3c5d5868282d317647cc8424811f15140da401f8c0a0fcc1438deb008a010c314802b011e076c19f82cd0dde07740b48e8b09c2007a0b4c571166e3c3a04ac2f900c501ee01686051d4100b66ca8d331b3a35cc03d8d9b005600b4166811d012900b6015802d1b1e36746b9850d0a8e08ac25d877709e6076c6b08fa703361f94629902b1b2e3644118828909ce30c42a681c10d7a361a03dc02d1b1e05a40168d8f00f613841e58d8702e20b346998d9d03ba18a20b8c56500f705fc0168d8f007205c40ed8fa900f505c6699802d1b1e05c46ce417f9a6600b46c78d9d096e05c631481698322364a016c02d1b39059e0f68064805b0a4c01685471b2905365e080590f9202243df81670de500b66998d8f1ae600b4075851b0b62045c0ed80d50719027e04f8d6082973d9493f40a5813226bc1b1835d06ce269c4d480351361025e00e866118ad02064b987e912e101fe66c800e8003097400089a700fe14044d8407f80fe097400089a701320d8c8b583ef0362265c04480af0d261a547fc875d095618843c3400180fe09741f7801d0102412422784d3046e025c000407f84ba23aa00ec2550c260de42c28589029a007430e83c2803b052c05283790cc2184c0b885a31c4e0074725826f03410076330861302e2168c71380a502d20de403f861d0b8e144c1988745003a354a0b8c093029602940b4837900fe162c180835505ce05c415c836082e32dfc480414b86f216142c485c502960a72052c1bf0c2206fc1bc807f0b0a162433086130b32392c052830302fd02962cc817f034202940e28f910012298c1cf401d86f200742c5825d16da083c34f90af06ce05c203fc58b04ba18740e591530b9e0cd403f41cb83962bcc5d541cb8396184c2cc41cb846e16242c2801d0c3a392c2c58a8b039616ac24d9027047a2b3c81d803706de14dc12a81a0847b072c64b916d24c20034921839d06363e44825418d8612001a0b4c58b238900762c5871d0c260074330825d031a0a5c2d485990ac205a41cd83db1ede2464374896d0da643441258922831b184c00e87390b420f0a00ec92f033a1c7412e833d0b1216141be801d11f225cc32e82770dca3fe412241698e3a162c514825d133e05a40c686130b0a1624330860104c629741bc8973047a3014844800f089e115437586e514b61c6c7fc839d052e0e24291801d149e1e2c47c8ee9191a405a1cec5a90e42072a1bcc5850b120df411b426380be003a0b8c25d0cbe05c404083fd07e209dc84186eb089e117c228869700b6239c46f88e911c215643dc88e28137249c04d41e984c607a21bbc16d12510d8623a81a0862f172c2ea413d898e04f20f8c3c11bb907560f881d4827b135c09e40a78362029a164c55d04d9025e1648361012d01061b2836100810c261ba804a84fb09f4096817c8577069405a42a98c820ea20c3c187034109ae3cf835484830d9c663927a812f0d8c04b423b86f2046a11acf830a9101f603e892e83870bdc890414d8e72052e00e81a081cb019410783848193156c2fd8134816314a408140ab8156211c01a847505b63a5424285931d460ecc2df814c81570dfc05582f91ac102ae0db81b1108e00d423a854105b635842f080b101563a52058c2410cae262a055c2cd05d617e4055829907761bec15486b703b6400a055c235038623e46f58e951d4202ac29c851b0929014602e8847006a130417e82fb111a17841e483ef0a9619bc0be81b1215a451418b84cf09a2163c891805101922c4a02ec0b10e3d00d65db8035255633a41bb803507d200841808bb7255633a434184c11ad100d629883e9255636bc11b8035176e005c13582f300ba3e6c64c9121082e0a440a58643001e0c4418982a12302039411d8be9130e0c241fb8fd5045e076c7b885411bb216c46c0426b87d24aac6d78531046e2edc20b829105862a8464c802101622f342da40c58982086201ac035073a)) (q (ReplayFast.packedGroup 6 0xc72021c001001a00d410086e51ff223ec64a8964806f005411680210f822b9417a402b801e49646d7844d05a615ac0a8821b03120752014c00d001e0004004801b0222120c19482a124b20afc0fd401b8036009e0f380178526005a00dc00d0002003c00484830652113c14f82a124b20af412f827b0f02073c26d839306fa413406e82b6802b0034000800f053e083400a824d124a00240068015049a00844639259022201ec0c88d6c802b003c0008ced0012003414f820d0b0e12440884009801e000414f92591b5e003401a8331001200543338ced041a161c28984910aba03b433b401580120a4c8d1801e80130a4c00b8009002a00340be8001001e0a846d7800d006a08b419580e124160a2c0d18320802b000400782a1001a00d4463817d01c100260078001053e003400a824d041a24940078001002a09346d780210cce337c179800d02fa0a7c106854d0662314492c8035091616e40ad802b0011005600a84170002006c00a80350602028417a401b8526008400f4015802a000400d82f9166e2e4a00dc01501ee00046d7801b0602031400a800100360c0400082cb01ee41347e4800f06620a7c1509259001a00d40be804515ca1fd403881d3046609b200dc015001e000414f82a11b5e0034179817d004e006c3e08ca91ef607545a8401b8002003c150801505e600340be8027045e448c1989259006a01c400d83270f8a133c0668168804f448c07b800f066249646d782190c6a443c00dc43f12f600a200ac293045a007a006c0150526007c0db8015001a07d4008c00100424964626802706010036007800124b2095c06e8533004200541508117006a150400680370022003c000925904ae037400a822f1a2a0bcc14f837d0a9a40442998523044a006c87582eb08ea00d4102802b00c20b5447f82710dd61d7c66481730fce27da015c5410e9a043c365828509ce01d2013c0dd044a12440c780f28037003c000802107de0c046d78015053e00d400d859109aa07d41e588c704ba1bf45e48c53141d006e1f791cb0c4500560078001066a11cc1978035002a199c6768de900260f246684015801e00040138303066a2d941ef8015227604aa00ac00f00020cd4013830316ca006c92c801508e60cbc875803515d2403c337822d01ba1f040e38042804f0054007833508e60f24140900e8037005400d8dd10502152a00dca470001005602e80018002009a004cf710a82019a000c0010faa005410e80010012006c20e81db0a8234f46ea802b0b6235fa00dc0010012100200ac01b03620004004841d002a000400480f50861005600a8027800200241d0401b80023e8a00ac001044e00240db822f18fa10c2000c1b70001003601380371ee10006676800103b60a0c31c853300f61e840bf8d6c800318e4333800d0002005411882490cee018c2a0801b1a5e35b46af850d068e40aa00dc5330c7202f40164015976e002423a80c70002003431c800f04be018c00a833500362e443f287b71792046200dc001176e002423a83390702097c031800f001a194c139801506620cd408b86e50db218fc33381b91bd2004c00d88c51a5e35846b68d5f044a447c2478b5b15ae428c10d401580c6045c29986390cce15040998131091e111c008cd2f1ada03ac6af4001976e002423a8339018e14b429786390c7e003c2ff825d003a102412580010022025c8b583ef0f86019422781b904e241240ae81190dca29e40de9114801b14cc296852f0c722edc007814702a2054c10a800d04ba17fc1258011012e089461289610d7e46e2006cbb70a5a003c004800d04be044c5fa8830801b054c0a8800f021204ac43e40098cda384c006800908ea140c04a400d801e43ac46f81b70012003c875833d013e017c4a08929129a252c13a857308c61aa2004c00f08ea018c3368165081e0034009854b0a5a1e3c875833b002a00247cf84c91c3610ec0cc8331095e14bc02a8a931ace06ac0ed85d7219246d46b741ab801e059400680130cda152c296878f002a103c0048f9f0992386c0cc90c924b2158c875833b00c611d40d58d5b1a9e34b42b88d508357018c00790eb074a180c8da8b7880ab0594007800d002619b42a5852d0f1e005420780091f3e132470d8199066212bc6d790c91cbe43ac19d852f24b2158c21d806302a2054c02a8e4503b21e54110866d0a96148c21d80630232018c007847521d623fc2eb820f0fce0c520ccc00f24b219b41948de907ae432a006c66d087611f40068199001e43ac03283a500c635120ccc66d087611f4031854103b616cc0f9848f00cf06ac6b6400d8cda10ec23e8daf02ca1fcc0318d27088a00348648e5f00ce06460ed817f8a8207cc24781aa80cf19b400781650fe610ec23e800d036e36bc22290c91cbe018c693925921d6017c2a0822504be08c441b8ae300ce06646af400d801e018c2228d271b5e0594207800d004e0a940bf8e5f036e19b42a5837d0a5a36bc92c85410322076c0d5c5b11abd064600790eb00be089447e800f065a15ac0a4839108d6432a0bfc5cf0bf90596031809f0cda05fc0c8800902c906460bf8063075e43248e54165a4b229246da40fb92d60d64091409f87de018c804819107f605941f780fb0322003c1fd809f20124abc23590eb00be46041f2891d045a0ea438281fa813f) (ReplayFast.packedGroup 6 0x3a6017850112010366904874680df241c06c88ff00de00bc05e90831219036607a80e904a606b44ca406f81d2243422e806f04aa040a037c06f121a1174074802f11fe03fc3f480d881ff243401788ff04ba1fa40bc40f581ea095407a890d01fe1174074810384a6268a037c90d07fe24441f7845d089e01bc48940ff8336003407480ff04a6036207fc02f21ba2432074c0ff121a00bc07480bd08be05ac86792a081d3040c486845f02d600bc05e92a10eb23fd408b80e90301040e486845f0486243401780bd210623fa07fc8f301fe06b447f890d02d600bc05e845f25421d8c3768c0511fe2f7c0bc40ff84aa24340b5802f017a117c95087630dda3dbc47f40ef860a03ba010c0650041032e1888bd919b211c48de810d0ab245b2023c02d008e018a05ec0bd0a3a058205ec1610196244404f80bd11fd03de1a28159211903a61079066819f10441a287af058605641b980e90699032e0b080f7001e040c06780ff0b76032c13189071216236c4848c6b1225040e47f8c6d125e028e13180a3122503fe1af890481970d7c2db890504c60d944bf8a35129a16ec51e80cb11fe31b403283a5070a28e2065c36504c62534067899d08b615dc23440bd801e241c05e80cb019e05b41af82631226236c482890b210e25fc2f186eb12121b8c22c40cf86ca033c4f58566819f0d7c065800f0a8e244432e826324ce0fbc2068913120a344c48389090b76167c16f890a81970d9448040bd8b7611ac93a9268814701942db83850c0219540d6831504ce149c27e81d7001e1d84605846b11b624243b4890a804302f41c28020813f1cf4031827902f619c427c8761013e098c0d680a7049e090c007846b02820aa204fc76100c609e43388263049e06b400783290196138404f80a31ac1032e0bb8d60816b0e7c001409181aa2982023c0b505b6011c0488e0d059a007c14a86fb0d6e1bc47d386ef08f63b340f881db17ee01ac0658231048603d40ca40cb850e474205ac047019a151c00f82db008e0a5437d86910de23e9c763814d0c1902ae5e0824f01e9011e00f803106fe033c1d983ad008e04a47954047806207e406740318196011c17c800f066a04a41438af305b602ac05a80ff001a00c40c540ff8c3e076c5bf9141062e0aea018c00f07920be40188047066a0cbc57982f7035a0e64338866b1e8102d617c80cb111a011c0078335065e0a1c57982f7016902ae065888d008e0be40078335065e0a1c57982f7015602d609e81c3062208d41a8800d215a052c31a8159098a13441cb821304a202d407f866b052103fe24b8d010ff502d6256824f016902ae17c800f066a04a4197828707922bcc0338413081a11dc3c78f6d231e19ec05540cb95e63a6c065841301fd032e16d82f9001e0cd409485f915e63a5414c86fb0d6e0b341e481030196070c377800d049e07dc75140cb866a11dc74d878f231e032c055410395e63a6c07fc06705b60be40078335025217e45798e9505321bec35b82cd03861bbc751861d014e3faa048c0910bed03ee890836081f3180c30389da81ef24340b08367005d03d60cd800c800300040d440f3800208ea076c001030d0206000808081d7000413540e18002252206ec001070d036e0008550819b00044b940238002008a063c001095102c600080b0818b000410840bd80023412055c0010685029e0008340813f00044ef409b80020c9204ac001044501ee00082ce80eb000404d407180020b12033c0010559018600080f880bf0004416405d80020d5202ac001036501460008192808b0004500404380022a6201bc001131d00d60008102806700044d8402f8002243a015c00112f900a60008aac80430004534401b80022e0a00bc001126d005600089f2802700044c8401180022aea006c0010341002600080fb055d000e1ad8001801e003492c80030cc6017c855825900120004008801d0452092c93f809707060fbc1b4831f089e004c00792590006004400e927f0cc6025c006800104520da485581b704960c7c1c1800904b21a7c6a24013a0920e8c6a240118002000c0db8259045d000600080030cc60024855801080130c340008003003e08dc6e8860105b6150401982990dea3f642908ea0800706dc0048001000610ec0178011802e27d2004c00f0002000c336854b0a5a00d4010800906061e3c17e8013041500260008003001208b40fe822f03b619b400780210a9614b42979259001a0a8414f81350392004416391b71ee215040c286af0d621b147ec80151a8e16c46ad40158a8200547ef81f103c2362a00acd8503c235c2008c0030b22002633680010042152c1b58cc100221b82001c0010012006c01083030006173c00a4003801a05f4007800100120cd419784830872006c01082fd00060c0c18c8035082e0f7c053816280370024006800f00020cd4227801b0afe0144055401b801a0f9c2d982b6802b003c0008009066a0cbc006803519da0934241817d004210e407f82fc8013003c000829f002a003400484830652006c0e88151188a36bc01483ef071500a60078001053e0054006800909060ca400d81d102a2154c6d791a3042e0acc17980da8037003400780010012006c014801509060ca4227829f05420084116802b086a00dc11c81a3098232840229049008501160008475006a))) (q (q (ReplayFast.packedGroup 6 0xec1b3800f005224ec0198a9f08e6053c01280190ab21a4c496871500da3ba2019c06f002224ec005836702de017c22e8033058100a6008893b00de002c01480338eba1a5400cc00700de0064012402986ce40545ed845d1355009672a8928803300ec003814f00de002c1b38057125a1494497845d051e01bc005816f06ce004402f82c10eae1c54043803b000e053c1e282db00ae24b477480ad0aaa0c3c27b8fa504c90046005807704ba01bc008801711ba0d9c32d800f003a198466c825904962a7c01080730121004612e806f0076009412c841f22d626b400889ab019a03f432d869f100d004612c8021002e40543ac8ff522322372003c06f0076004412e916b0032010418e807b014a028c0128035000e041432d825920ae2ac401040198076004412e916b00de006401a80991922096412587590042057c7fa88430209006601d801104ba45ac0378019005200cc22a84a50eb23fd412c80212232092c3ab87430086033454a865b1f1500ce1208032805301bc008825d003200a409f841f007645ac12580450066269432d80610bd626b4182842e808b0044037825d003200a401d916b08aa12943ab87590e863fd40378455007609748b582590496008488c804380c2304c53740298116010c4d4865b04b225dc01080d51529006603b8011003a198403f8932802324ec04b893300222374497806f00be00ec008916b012e245425387570e86427c182800b1802005c8678f8b126224b447a8c8f058614044944011812e01bc03b803b002200a418e8019004b0d9c00b4019866e017c01a8025000e0b842f18105003204bc29382eb094e1d5c7fc8743019e012c0c684bd0852410c3cb813f033d006600385e31f6a448493e83050562012c0c68019085204e406c40298022045c04b806f00be00ec0148025000e0b8425187570e86003c022806d860a3bac01e40619f6a0d82022c5e305b6427409b8068805324ec04b806f144e025c499806f00be004403785e302de0b6c08b8068802301b404b806f00221404030401180da025c00885010051004603782d9007601040368117002200ec020860c802301bc02f84a30eba1a543ab87430eb61c1c28080350022178c3dc80af0086020c09f8089010a10bc2168045060a14f41a982b105e20fb408083a7197d01b601d8041022e025c037805f02360ddc4a680791502178c034c03d0c1a0a8c034806d085d025e037800b001a017c0078f8b212624b203bc755002d01be01d8934808303cc02080b08077005c280803b1251016e006800101da295406484208077005c02d803b12fe003c2dd892f09fe01bc49989390bc6115c3348413198649d450f88dd01fa11643a587430d4e1e9403b800d0a7a3ed424f83290f4e034c08f40778ada234a037c03b12fe24c201dc03b08261d5201dc92d00760d7c005403b807a0a4c01d82fb01420c0c1f08e9a8077003c933805b09fe01dc04b8aaf00762a6c4d985e306be022c22d803d00de1c5a04bc09700160d7c4964097807a0a4c27c83e1060501de191893880df0a4c244405b84c624ea02bc2c301f5014e02991a480ab042c6ea405384c61072028d12100a900be4c982631315002e029805104c6048c04b8057005e01dc037800b172e016a029c051033a014c037800b06e60dd441980b680a3034404b805700ee420c068819d00a6025c02b807700de002c017805b00a2019c06e8f6f20921bac1f782ab0dc603dc07787ae80a7025c029812304c603440ce80a9012e032c02b40538152015c017806f0016016c02980bb17bd014e017805700de002c054833d00ee014a04bc02f033a0954091809701a2027c12780e4812f01bc005819d04aa048c2f1802f00b603f4028864f051a328c073407780de002c017805b08aa116c0688263024501be017805b00a2025c091864f016601bc010807701a20b5c03380dd001e0c440ce820f00ca1f1c1c2814301ee090c155906b00ad01be12780b3012e048c017805b00a2015c19e8bdf0dd61d7c03780d100ce03742309049001e0c440ce87bb055603dc054406f817a025c091802f00b6015c5ef80b300de02a4007805108d616ec93a812506ae041a059c0b3012e048c017805b01ae03a4121814281d31a8c073c24f0041035e017805b0ffa015a04bc097001d032e017805b07fe41aa05ec2470285028e23887190195025e2f88051012e028a059c0d100ef0144007846b00ee49d4051c4ff015101de0288501020d01be3738791005e016c12d819c805f0974091825300de00bc0ce406f80de1d8423c800e80df0674131812304ae008402b80a30af201bc005845705d101be23782630246095c037846500ed028e13181230bca09240a14077815201bc12481430042035c059800f16b2039c35e925680df09240a185e500ae0984028864f016e003c03780a90ae6167c03b800b0b76049429282dd020501de22b85e70f3901be661800e805f014402b80d108ba420c7b7904900ce0374375800f07fe0aac2ca86e30152033c005402181fe01bc131802f11fe027c483802100de00bc47f809f01462442017c06f04c6244c01780bd01d201bc07a8911082619a407f816111b62f7c375800f0d4a1b8c93a83d5089e241c4858fed0bc611a465b80770809040e2cf83f51f4103fe074806f13d6244407ac4ff005d) (ReplayFast.packedGroup 6 0x3e9c005803903b6000c0cd802300320b8c02a86cf043e3e0c916400b800e09640fa81f304ae076c0048003033609e401180170016087c0098f8302e234ba009c2930056448401f833d129a03840088425007a0c1c235801b00e1002e003825904ae002c003800904ae000c12c829304f200f402886a11726004a00bc0231ee2076c0c286b30f06000c0cd8019043e009c0178f83245d001e0018009000e01347d1801f04f2004401480e1230a1b9c3c886eb0dc6003419a832f089e0c1400b8131026611cc344803705923f2200bc017129a038432e825f18aa0e3c602803524aa00fc0a3856d01c619da01ac9bd213e2baa014c003000e01340048023075e007e3448fc90fca00a401b4017803a2a8a003c009000609e4011803505c63e8c00f801101c24614375871b0dc600840068335224200ec0038133002d007e010802304c6007412e8661006610247e687b50b4e007c295403b84be31544a680e1065e4484182838f1dd226e484f8ad0806b000c7d1802b00121eac3348279001a08fc2129255006e1a24194814909c2171c02d830a805f008c017402b8526448402e803c8013000c0cd802307de00d40ed825703e607d412c8f71030a1abc7d38009007601341ec8039003200fc6d2802a8077066c011803b19fa2fbc5e08bec8077066c01cd0bb005900260fa800304f20a4c004804d0016087c01f801f0079002e00c8003009a09e400882010dd61b8c005929701e1002e4a680b50a7a0d2c046830511be427c4a24009804607cc7b881db03ea06143578fa704f2004410086eb0d2e000c19e819b004644843b68009007203840058809127d00e60118d2701f20ca41728c86806b001401a80378066008201ac5cf00a500ce0068023023100be17382ef1b69009e006802303e2356c6c58bfd1ba9005e00680230172354a006c00d0abe009c019400d801a009c010801704f200bc1298d24801b009c006855f0067005c437801d21c5003601a8027002e003401982250412081c10280370072030c0ab809d164e134c1f18cab144900de01a8027044a08140118d6f006a009c11282050042078c0184033802e00d40138021066600cc011803103c635ba01ac0270042005c06f802e804f009c00b403180463512016c023005900ae066807d12e1005e00b81ed008e1a240238279001a005c0f680050046081c102839f00620924093822f23d61af404781a709a2279c17f802a8063059c00b402b80463f34334805d1ac9005e01580230606011c00b81ef0d12011c13c800d0336005c01581ef004608146b48d2f1ada357c0358bc10d761a3c37c8031028a14d2018c02303fe38ac01891d9074900c601181448057005c04981eb008d005e01582790062079c010803500460484006819b002d00d60158031006600d200bc023002e27845eb86f11f4e2f046a381e31b0900d60118d6f17623512018c031005500ce13c81e7006500c60f38031004100ce0008f79022a2912018c0231a9a078c6d6402f804612da015c023096e00aa016cd351b562f046ba402b8042400c35786b51f4e1be4016800f066a46ac011802a805b008c69a8dab015635d2015c32f15be3692014c1df003a2f22011caf3008d007e075800c8037194c13b86e90da6006c48d820312f1006e5ef86eb0dc61a9423185e3069232dc1d58404800f017423c809a800b41c42da8007000a0bcc28784c520e2006c032911f066205d4694829a803741c400382f30a1e13140028039066234a413e8644800f019400f85c1238a006c018802107de029c0d68015045e089406d85c90a76001c0938025034e07a2003c007183a0e7c005806700460202012c9e3024d008e60e8d6f0af20e5200fc01b00ca00c4838812d014e16d401c86450346358200dc06500c6006c01c850f0fca447c26280c1017e16040ba825302c61dec6b0822f009e089200dc02100c6045c838801b003e03845ff83ef01a6094c12e80a7000e25340cd91850dd21b3401281e5037a04ec0118d84804b018c5ff80251a7e181c6a040258046360c3038d80804701ac0cb82a30a1a36aa00fcccf17de30fc67e8607140e2fb200dc5c100c600b200cc2db0045005e0f881e31ab50056209840d00620fbc00b8015001606b417e82b1003e004424e80370e4625a47da8305001e006c2dd801911dd007e2f7826300220314005816d04ee1ba439b801f20ba0f441d384ff0199007e27f802a802b005c0d6801504c61034209801f002500560058017002a007e007801b88f20cd200ac413002e06b4008826311de003c0b6849d018e1bac37180151f6a0c142dd8019890e00ba00ac26300ea003c4b4832f066a0d7c182846b002a427c00d4017835a104c206826305260bcc8908017007a004c005896906be00da009c33d0022031c374879b09fe033400981030055005e20982930c46007a008c06f000e004402f800b0032005c0148aa708a6178c019802506ce05bc16d8068806701bc0058077000e004400c801706ce05bc0148aa722621d5c3a1871507de322c1b98033153a09a401282b105861554496403380de002c00380110032005c1b3816f00522a9c89887570e86427c1828c8b0e2a0f1c2aa8061152900a6037800b0076001c00c801708a240543ae869506ce05bc0a7802500ae1ee44964019802e01bc0058011000e)) (q (ReplayFast.packedGroup 3 0x9c0118f7103b606143588fd90d5e3e9c00680ab0c5200441948d788023008c2a382b50a163602006c0231ee2076c00682ed0a8e16c2005c2f3002a036c13f81548013008c00081f31ee2076c0c286af1f4e000c0cd80059abe35b45e08d2e800300047d18007004600142e78302800b0084002803280033e8c00382db05420a7c2db80210306008c13c80030022066c0048033003a17342e78597107a00046af8d6d1a5e00c46b48d170a1a2f048c281970d761bac06a811d0d1e1d043af8059202a102a004c00d0d120e0c41d85ab035e0092002c0050091001e02380030336008c004800703b607cc7b881850d5e) (q (ReplayFast.packedGroup 2 0xc02004c0070002000c04a821f0336008c0f98f7103b606143578fa7000a3e0c89082db2176019c01e400580460012001c00705b600040ed90bb004607cc0018f71033600240c286af1f4e00b2004c023000e00040f98f710006096412b81f505b6076c85d81850d661e0c00481a3034a1a840fe800b007a) (ReplayFast.packedGroup 1 0x78047004600040f98f71000602540cd821f03b6001c0c286af1f4e00147c18009002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30728 : (runProg 6 (evenMask 217) (s30728,get4 s30728 0) p30728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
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
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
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
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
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
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h12 h18 h20 h38 h52 h76 h84 h86 h88 h94 h104 h106 h116
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u19 := (R u52 (R u20 (R u18 Z974 18) 20) 52)
  have u24 := (R u52 (R u20 (R u18 Z983 18) 20) 52)
  have u28 := (R u52 (R u20 (R u18 Z985 18) 20) 52)
  have u4 := (R u52 (R u20 (R u18 Z986 18) 20) 52)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u50 := (R u52 (R u49 (R u18 Z2545 18) 49) 52)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s30728 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4178,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1364 u28 28),Z5461,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2256,(R Z6112 u85 85),Z2256,Z2256⟩,⟨Z3177,(R (R Z6972 u28 28) u70 70),Z3177,Z3177⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4822,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u88 Z1650 88),Z5712,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2396 u106 106),(R Z6443 u118 118),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3326,Z7169,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4969 u12 12) u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5792 u38 38),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u52 (R u20 Z2666 20) 52),(R Z6651 u104 104),(R u52 (R u20 Z2666 20) 52),(R u52 (R u20 Z2666 20) 52)⟩,⟨Z3645,(R Z7647 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5047 u12 12) u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2107,Z5865,Z2107,Z2107⟩,⟨(R Z2990 u50 50),(R (R Z6789 u4 4) u85 85),(R Z2990 u50 50),(R Z2990 u50 50)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4578,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1427,Z5521,Z1427,Z1427⟩,⟨Z2300,(R Z6163 u118 118),Z2300,Z2300⟩,⟨(R u63 Z3234 63),(R (R Z7029 u70 70) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4863,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1751,(R Z5734 u106 106),Z1751,Z1751⟩,⟨Z2469,Z6536,Z2469,Z2469⟩,⟨Z3451,(R (R (R Z7341 u19 19) u28 28) u118 118),Z3451,Z3451⟩⟩,⟨⟨(R Z695 u30 30),(R (R (R Z4993 u12 12) u38 38) u76 76),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1919,(R Z5809 u38 38),Z1919,Z1919⟩,⟨(R (R (R Z2779 u22 22) u38 38) u50 50),(R Z6695 u118 118),(R (R (R Z2779 u22 22) u38 38) u50 50),(R (R (R Z2779 u22 22) u38 38) u50 50)⟩,⟨Z3691,(R Z7677 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R (R Z1154 u19 19) u24 24),Z5111,(R (R Z1154 u19 19) u24 24),(R (R Z1154 u19 19) u24 24)⟩,⟨Z2141,(R (R Z5968 u4 4) u19 19),Z2141,Z2141⟩,⟨(R u63 Z3025 63),(R Z6839 u4 4),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z113 u4 4) u19 19),Z4707,(R (R Z113 u4 4) u19 19),(R (R Z113 u4 4) u19 19)⟩,⟨(R Z1499 u85 85),Z5548,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2340,(R (R Z6266 u19 19) u104 104),Z2340,Z2340⟩,⟨(R u127 Z3258 127),(R Z7081 u85 85),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4886 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1789,(R (R Z5754 u38 38) u106 106),Z1789,Z1789⟩,⟨(R u49 Z2518 49),Z6572,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3539,(R Z7422 u85 85),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5014 u12 12) u76 76) u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2003,Z5825,Z2003,Z2003⟩,⟨Z2859,(R (R (R Z6729 u4 4) u70 70) u118 118),Z2859,Z2859⟩,⟨Z3730,Z7759,Z3730,Z3730⟩⟩,⟨⟨Z1242,Z5155,Z1242,Z1242⟩,⟨Z2157,(R Z6012 u4 4),Z2157,Z2157⟩,⟨(R u52 Z3088 52),(R Z6862 u4 4),(R u52 Z3088 52),(R u52 Z3088 52)⟩,Z4006⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4748 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5577,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2364,(R (R Z6323 u85 85) u104 104),Z2364,Z2364⟩,⟨(R u127 Z3291 127),Z7132,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z4912 u12 12) u38 38) u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u52 Z1821 52),(R Z5771 u106 106),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u113 Z2575 113),Z6608,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3596,(R (R Z7571 u28 28) u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5030 u12 12) u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2047,(R Z5845 u106 106),Z2047,Z2047⟩,⟨(R u113 Z2952 113),(R (R (R Z6767 u4 4) u19 19) u28 28),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3763,(R Z7829 u104 104),Z3763,Z3763⟩⟩,⟨⟨Z1298,(R Z5176 u106 106),Z1298,Z1298⟩,⟨Z2229,(R Z6067 u70 70),Z2229,Z2229⟩,⟨(R u63 Z3125 63),(R (R Z6886 u70 70) u85 85),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R (R (R Z4088 u12 12) u38 38) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4494,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1371,(R Z5477 u38 38),Z1371,Z1371⟩,⟨(R Z2266 u12 12),Z6132,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3198,(R (R Z6977 u28 28) u70 70),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z308 15),Z4849,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5716,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2400 u106 106),(R Z6460 u28 28),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3373,(R (R Z7306 u19 19) u85 85),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4973 u12 12) u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1892 u38 38),(R (R Z5796 u38 38) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2701 49),Z6659,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3661,(R Z7652 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z963,(R (R Z5051 u12 12) u76 76),Z963,Z963⟩,⟨Z2122,Z5870,Z2122,Z2122⟩,⟨Z3002,(R (R Z6811 u4 4) u104 104),Z3002,Z3002⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4611 u38 38),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1443 u76 76),(R Z5535 u106 106),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2316,(R (R Z6234 u19 19) u85 85),Z2316,Z2316⟩,⟨(R u63 Z3242 63),(R (R Z7056 u19 19) u28 28),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z353,(R (R Z4869 u38 38) u106 106),Z353,Z353⟩,⟨(R Z1760 u106 106),Z5740,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2478,(R Z6544 u104 104),Z2478,Z2478⟩,⟨Z3460,(R Z7357 u19 19),Z3460,Z3460⟩⟩,⟨⟨Z704,(R (R Z5002 u12 12) u76 76),Z704,Z704⟩,⟨Z1955,(R Z5813 u38 38),Z1955,Z1955⟩,⟨(R u63 Z2820 63),(R Z6711 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3697,(R (R Z7683 u28 28) u118 118),Z3697,Z3697⟩⟩,⟨⟨Z1174,Z5140,Z1174,Z1174⟩,⟨Z2145,(R (R Z5984 u4 4) u28 28),Z2145,Z2145⟩,⟨(R u127 Z3050 127),(R Z6844 u4 4),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4733 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z5555 u38 38),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2344,(R Z6276 u19 19),Z2344,Z2344⟩,⟨(R u127 Z3263 127),(R Z7100 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4895,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1799,(R Z5758 u38 38),Z1799,Z1799⟩,⟨(R u113 Z2527 113),Z6580,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3560,(R (R Z7429 u28 28) u85 85),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5018 u12 12) u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2022,Z5832,Z2022,Z2022⟩,⟨(R Z2883 u24 24),(R Z6735 u4 4),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3739,(R Z7768 u118 118),Z3739,Z3739⟩⟩,⟨⟨Z1265,(R Z5161 u38 38),Z1265,Z1265⟩,⟨Z2192,(R (R Z6024 u4 4) u118 118),Z2192,Z2192⟩,⟨Z3107,(R (R (R Z6867 u4 4) u104 104) u118 118),Z3107,Z3107⟩,(R Z4022 u106 106)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4757,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5585,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2372 u38 38),(R (R Z6344 u85 85) u118 118),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3296 127),Z7144,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4916 u12 12) u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1829,Z5776,Z1829,Z1829⟩,⟨(R u113 Z2632 113),(R Z6623 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3616,Z7596,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5034 u12 12) u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2051 u38 38),(R Z5849 u106 106),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u113 Z2958 113),(R (R Z6774 u4 4) u19 19),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3773,Z7839,Z3773,Z3773⟩⟩,⟨⟨Z1317,Z5183,Z1317,Z1317⟩,⟨Z2238,(R (R Z6076 u70 70) u104 104),Z2238,Z2238⟩,⟨(R u63 Z3138 63),(R (R Z6919 u19 19) u70 70),(R u63 Z3138 63),(R u63 Z3138 63)⟩,(R (R Z4100 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4526 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1382,(R Z5489 u106 106),Z1382,Z1382⟩,⟨Z2276,Z6140,Z2276,Z2276⟩,⟨Z3209,(R Z6995 u70 70),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z318 15),Z4853,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5721 u38 38),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6472 u28 28),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3380,(R (R Z7330 u19 19) u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4977 u12 12) u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1899,(R (R Z5800 u38 38) u106 106),Z1899,Z1899⟩,⟨(R u49 Z2719 49),Z6671,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3668,(R Z7662 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5055 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2131 u106 106),(R Z5906 u28 28),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3013,(R (R Z6820 u4 4) u28 28),Z3013,Z3013⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4642,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1447,Z5539,Z1447,Z1447⟩,⟨Z2326,(R (R Z6246 u19 19) u28 28),Z2326,Z2326⟩,⟨(R u127 Z3250 127),(R Z7063 u19 19),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4874 u38 38),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1765,Z5746,Z1765,Z1765⟩,⟨Z2496,Z6552,Z2496,Z2496⟩,⟨Z3491,(R (R Z7378 u19 19) u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z5006 u12 12) u76 76),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z5817 u106 106),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2840 127),(R (R Z6718 u4 4) u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3706,Z7736,Z3706,Z3706⟩⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),Z5145,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2149,(R Z5996 u4 4),Z2149,Z2149⟩,⟨(R u127 Z3061 127),(R (R Z6849 u4 4) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4740 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u94 Z1539 94),Z5561,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2349,(R (R Z6287 u19 19) u118 118),Z2349,Z2349⟩,⟨(R u63 Z3267 63),(R (R Z7111 u28 28) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z455,Z4900,Z455,Z455⟩,⟨Z1812,Z5763,Z1812,Z1812⟩,⟨(R u113 Z2531 113),Z6588,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3572,(R (R Z7446 u85 85) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R (R Z5022 u12 12) u38 38) u76 76) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2028 u104 104),Z5836,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2921 49),(R Z6740 u4 4),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3747,(R Z7778 u104 104),Z3747,Z3747⟩⟩,⟨⟨Z1282,Z5166,Z1282,Z1282⟩,⟨Z2210,(R Z6031 u70 70),Z2210,Z2210⟩,⟨Z3116,(R Z6873 u4 4),Z3116,Z3116⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4765,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),Z5658,(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨Z2382,Z6416,Z2382,Z2382⟩,⟨(R u127 Z3300 127),(R Z7157 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4920 u12 12) u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1840 u4 4),Z5783,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u113 Z2636 113),(R Z6631 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3632,(R (R Z7616 u104 104) u118 118),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5038 u12 12) u76 76) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2056 u38 38),Z5853,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2968,(R (R Z6780 u4 4) u85 85),Z2968,Z2968⟩,Z3795⟩,⟨⟨Z1324,Z5189,Z1324,Z1324⟩,⟨Z2243,(R Z6084 u70 70),Z2243,Z2243⟩,⟨(R u127 Z3153 127),(R (R (R Z6930 u19 19) u70 70) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4114 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4550,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1392,Z5503,Z1392,Z1392⟩,⟨(R (R Z2292 u76 76) u106 106),Z6148,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u94 Z3216 94),(R (R Z7017 u70 70) u104 104),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z334 79),Z4857,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1735 u38 38) u50 50),Z5729,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6487 u28 28) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3415,(R (R Z7335 u19 19) u28 28),Z3415,Z3415⟩⟩,⟨⟨Z676,(R (R (R Z4984 u12 12) u76 76) u106 106),Z676,Z676⟩,⟨Z1906,(R Z5804 u38 38),Z1906,Z1906⟩,⟨Z2755,(R Z6683 u118 118),Z2755,Z2755⟩,⟨Z3683,(R (R (R Z7671 u28 28) u104 104) u118 118),Z3683,Z3683⟩⟩,⟨⟨(R (R Z1048 u17 17) u22 22),Z5098,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2137,(R (R Z5956 u4 4) u70 70),Z2137,Z2137⟩,⟨(R Z3017 u106 106),(R (R Z6824 u4 4) u28 28),(R Z3017 u106 106),(R Z3017 u106 106)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4662 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u94 Z1479 94),(R Z5544 u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2330,(R Z6258 u19 19),Z2330,Z2330⟩,⟨(R u127 Z3254 127),(R Z7069 u85 85),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4881,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1785,Z5750,Z1785,Z1785⟩,⟨(R Z2504 u104 104),(R Z6564 u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3517,(R (R Z7390 u19 19) u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5010 u12 12) u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1978,(R Z5821 u106 106),Z1978,Z1978⟩,⟨(R u127 Z2849 127),(R (R Z6723 u4 4) u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3722,Z7754,Z3722,Z3722⟩⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),Z5149,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2153,(R (R Z6004 u4 4) u104 104),Z2153,Z2153⟩,⟨(R u52 Z3073 52),(R (R Z6854 u4 4) u118 118),(R u52 Z3073 52),(R u52 Z3073 52)⟩,Z3885⟩⟩,⟨⟨⟨Z180,(R (R (R Z4744 u12 12) u76 76) u106 106),Z180,Z180⟩,⟨(R u94 (R u86 Z1544 86) 94),(R Z5566 u106 106),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨Z2355,(R (R Z6304 u28 28) u85 85),Z2355,Z2355⟩,⟨(R u63 Z3271 63),(R (R Z7116 u28 28) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4906 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1817,Z5767,Z1817,Z1817⟩,⟨(R u113 Z2536 113),Z6600,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3589,(R Z7474 u85 85),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5026 u12 12) u38 38) u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2037,(R Z5840 u106 106),Z2037,Z2037⟩,⟨(R u113 Z2940 113),(R Z6744 u4 4),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3759,(R Z7819 u104 104),Z3759,Z3759⟩⟩,⟨⟨Z1287,(R Z5172 u106 106),Z1287,Z1287⟩,⟨Z2217,(R Z6052 u70 70),Z2217,Z2217⟩,⟨(R Z3121 u116 116),(R (R Z6879 u4 4) u118 118),(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R (R Z4070 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4815,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5689 u106 106),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2389,Z6428,Z2389,Z2389⟩,⟨Z3320,Z7162,Z3320,Z3320⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4959 u12 12) u76 76) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1859,Z5788,Z1859,Z1859⟩,⟨(R u52 (R u20 Z2656 20) 52),(R Z6639 u104 104),(R u52 (R u20 Z2656 20) 52),(R u52 (R u20 Z2656 20) 52)⟩,⟨Z3639,(R Z7632 u118 118),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5042 u12 12) u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2095,Z5857,Z2095,Z2095⟩,⟨Z2984,(R (R Z6785 u4 4) u85 85),Z2984,Z2984⟩,Z3811⟩,⟨⟨(R u94 Z1333 94),(R Z5436 u106 106),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2248,(R Z6099 u70 70),Z2248,Z2248⟩,⟨(R u127 Z3164 127),(R (R Z6941 u70 70) u85 85),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4182,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1366 u19 19) u28 28),Z5465,(R (R Z1366 u19 19) u28 28),(R (R Z1366 u19 19) u28 28)⟩,⟨Z2259,Z6120,Z2259,Z2259⟩,⟨Z3182,(R (R Z6973 u28 28) u70 70),Z3182,Z3182⟩⟩,⟨⟨Z300,Z4823,Z300,Z300⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5713,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2397 u106 106),(R Z6444 u118 118),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3327,(R Z7172 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4970 u12 12) u38 38) u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5793 u38 38),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u52 (R u20 Z2667 20) 52),(R Z6652 u104 104),(R u52 (R u20 Z2667 20) 52),(R u52 (R u20 Z2667 20) 52)⟩,⟨Z3647,(R Z7648 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u20 (R u18 Z878 18) 20),(R (R Z5048 u12 12) u76 76),(R u20 (R u18 Z878 18) 20),(R u20 (R u18 Z878 18) 20)⟩,⟨Z2108,Z5866,Z2108,Z2108⟩,⟨(R Z2991 u50 50),(R (R (R Z6791 u4 4) u85 85) u118 118),(R Z2991 u50 50),(R Z2991 u50 50)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4590 u38 38),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1433,Z5522,Z1433,Z1433⟩,⟨Z2302,(R Z6164 u118 118),Z2302,Z2302⟩,⟨(R u63 Z3235 63),(R (R Z7036 u70 70) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4866,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1754,(R Z5735 u106 106),Z1754,Z1754⟩,⟨Z2475,Z6539,Z2475,Z2475⟩,⟨Z3452,(R (R Z7342 u19 19) u28 28),Z3452,Z3452⟩⟩,⟨⟨(R Z696 u30 30),(R (R (R Z4995 u12 12) u76 76) u106 106),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1920,(R Z5810 u38 38),Z1920,Z1920⟩,⟨Z2806,(R Z6696 u118 118),Z2806,Z2806⟩,⟨Z3692,(R Z7678 u28 28),Z3692,Z3692⟩⟩,⟨⟨(R u88 Z1161 88),Z5114,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2142,(R (R Z5972 u4 4) u85 85),Z2142,Z2142⟩,⟨(R u63 Z3037 63),(R (R Z6841 u4 4) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4710,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5550,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨Z2341,(R (R Z6268 u19 19) u104 104),Z2341,Z2341⟩,⟨(R u127 Z3259 127),(R Z7095 u28 28),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4887 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1796,(R Z5755 u38 38),Z1796,Z1796⟩,⟨(R (R u49 (R Z2524 u17 17) 49) u50 50),(R Z6575 u104 104),(R (R u49 (R Z2524 u17 17) 49) u50 50),(R (R u49 (R Z2524 u17 17) 49) u50 50)⟩,⟨Z3542,(R (R Z7424 u28 28) u85 85),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5015 u12 12) u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2015,Z5828,Z2015,Z2015⟩,⟨(R u52 Z2860 52),(R (R Z6730 u4 4) u70 70),(R u52 Z2860 52),(R u52 Z2860 52)⟩,⟨Z3733,(R Z7761 u118 118),Z3733,Z3733⟩⟩,⟨⟨(R Z1259 u17 17),(R (R Z5158 u38 38) u106 106),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2160,(R Z6015 u4 4),Z2160,Z2160⟩,⟨(R Z3094 u28 28),(R (R Z6863 u4 4) u104 104),(R Z3094 u28 28),(R Z3094 u28 28)⟩,Z4010⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4749 u12 12) u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5578,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2367,(R (R Z6324 u85 85) u104 104),Z2367,Z2367⟩,⟨(R u127 Z3292 127),Z7133,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4913 u12 12) u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1823,(R Z5772 u106 106),Z1823,Z1823⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),Z6611,(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3613,(R Z7573 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5031 u12 12) u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2048,(R Z5846 u106 106),Z2048,Z2048⟩,⟨(R u113 Z2953 113),(R (R Z6769 u4 4) u19 19),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3764,Z7833,Z3764,Z3764⟩⟩,⟨⟨(R u18 Z1308 18),(R Z5177 u106 106),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2230,(R Z6068 u70 70),Z2230,Z2230⟩,⟨(R u63 Z3127 63),(R (R Z6889 u28 28) u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4090 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4502,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1375,(R Z5479 u38 38),Z1375,Z1375⟩,⟨(R Z2268 u12 12),Z6135,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R Z3199 u30 30),(R (R Z6978 u28 28) u70 70),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4850 u38 38),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5717 u38 38),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2401,(R Z6464 u28 28),Z2401,Z2401⟩,⟨Z3375,(R (R Z7320 u19 19) u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4974 u12 12) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1893 u38 38),(R (R Z5797 u38 38) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2706 49),Z6660,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3663,(R (R Z7653 u28 28) u104 104),Z3663,Z3663⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5052 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2125,Z5872,Z2125,Z2125⟩,⟨Z3004,(R (R Z6816 u4 4) u118 118),Z3004,Z3004⟩,Z3832⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4622 u106 106),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5536,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2317,(R (R Z6236 u19 19) u85 85),Z2317,Z2317⟩,⟨(R u63 Z3247 63),(R Z7058 u19 19),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z357,(R Z4871 u38 38),Z357,Z357⟩,⟨Z1761,Z5743,Z1761,Z1761⟩,⟨Z2479,Z6547,Z2479,Z2479⟩,⟨Z3464,(R Z7358 u19 19),Z3464,Z3464⟩⟩,⟨⟨(R u94 Z707 94),(R (R (R Z5003 u12 12) u38 38) u76 76),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5814 u38 38),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u63 Z2826 63),(R Z6712 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3701,(R Z7684 u28 28),Z3701,Z3701⟩⟩,⟨⟨(R Z1181 u85 85),(R Z5141 u106 106),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2146,(R Z5991 u4 4),Z2146,Z2146⟩,⟨(R u127 Z3051 127),(R (R Z6846 u4 4) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4737 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5556 u38 38),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨Z2345,(R Z6278 u19 19),Z2345,Z2345⟩,⟨Z3264,Z7102,Z3264,Z3264⟩⟩,⟨⟨(R u65 Z449 65),Z4896,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1800,(R Z5759 u38 38),Z1800,Z1800⟩,⟨(R u113 Z2528 113),Z6583,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3563,(R (R Z7430 u28 28) u85 85),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5019 u12 12) u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2024 u104 104),Z5833,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R Z6736 u4 4) u28 28),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,⟨Z3741,(R Z7769 u104 104),Z3741,Z3741⟩⟩,⟨⟨Z1268,(R Z5162 u38 38),Z1268,Z1268⟩,⟨Z2193,(R Z6025 u4 4),Z2193,Z2193⟩,⟨Z3109,(R (R Z6868 u4 4) u104 104),Z3109,Z3109⟩,Z4034⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4758,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5588,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2376,(R Z6347 u85 85),Z2376,Z2376⟩,⟨(R u127 Z3297 127),(R Z7152 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4917 u12 12) u76 76),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u52 Z1830 52),Z5779,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u113 Z2633 113),(R Z6624 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3618,Z7604,Z3618,Z3618⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5035 u12 12) u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2052 u38 38),(R Z5850 u106 106),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2961,(R (R Z6775 u4 4) u19 19),Z2961,Z2961⟩,⟨Z3774,(R Z7842 u118 118),Z3774,Z3774⟩⟩,⟨⟨Z1318,Z5184,Z1318,Z1318⟩,⟨Z2240,(R Z6079 u70 70),Z2240,Z2240⟩,⟨(R u63 Z3140 63),(R (R (R Z6920 u19 19) u28 28) u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4102 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4538,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1388,(R Z5490 u106 106),Z1388,Z1388⟩,⟨Z2285,(R Z6143 u104 104),Z2285,Z2285⟩,⟨(R u94 Z3210 94),(R Z7008 u70 70),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z320 15),Z4854,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1712,(R Z5722 u38 38),Z1712,Z1712⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6474 u28 28),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3392,(R Z7331 u19 19),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4978 u12 12) u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1900,(R (R Z5801 u38 38) u106 106),Z1900,Z1900⟩,⟨(R u113 Z2738 113),Z6672,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3670,(R (R Z7665 u28 28) u118 118),Z3670,Z3670⟩⟩,⟨⟨Z969,(R (R Z5056 u12 12) u76 76),Z969,Z969⟩,⟨(R Z2133 u106 106),Z5922,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3014 u106 106),(R (R Z6821 u4 4) u28 28),(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z3848⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4646,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1469 u30 30),Z5541,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2327,(R (R Z6248 u19 19) u28 28),Z2327,Z2327⟩,⟨(R u127 Z3251 127),(R Z7064 u19 19),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4875 u38 38),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1770,Z5747,Z1770,Z1770⟩,⟨(R Z2501 u104 104),Z6555,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3493,(R (R Z7379 u19 19) u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z5007 u12 12) u76 76),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z5818 u106 106),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u127 Z2841 127),(R (R (R Z6719 u4 4) u28 28) u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3710,(R Z7741 u104 104),Z3710,Z3710⟩⟩,⟨⟨(R u88 Z1216 88),Z5146,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2150,(R Z5999 u4 4),Z2150,Z2150⟩,⟨(R u127 Z3062 127),(R Z6850 u4 4),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4741 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5562,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨Z2351,(R (R Z6288 u19 19) u118 118),Z2351,Z2351⟩,⟨(R u63 Z3268 63),(R Z7112 u28 28),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z459,Z4901,Z459,Z459⟩,⟨Z1813,Z5764,Z1813,Z1813⟩,⟨(R u113 Z2532 113),(R Z6595 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3575,(R Z7463 u85 85),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5023 u12 12) u38 38) u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2029,Z5837,Z2029,Z2029⟩,⟨(R u49 Z2926 49),(R (R Z6741 u4 4) u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3749,(R Z7797 u104 104),Z3749,Z3749⟩⟩,⟨⟨Z1283,Z5167,Z1283,Z1283⟩,⟨Z2211,(R Z6032 u70 70),Z2211,Z2211⟩,⟨(R Z3118 u116 116),(R Z6874 u4 4),(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R (R Z4050 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4802,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),(R Z5663 u38 38),(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨Z2383,Z6420,Z2383,Z2383⟩,⟨Z3316,Z7158,Z3316,Z3316⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4952 u12 12) u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1846,Z5785,Z1846,Z1846⟩,⟨(R Z2645 u116 116),(R Z6632 u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3633,(R Z7617 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5039 u12 12) u76 76) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2083,Z5854,Z2083,Z2083⟩,⟨Z2977,(R (R (R Z6781 u4 4) u28 28) u85 85),Z2977,Z2977⟩,Z3799⟩,⟨⟨(R u94 Z1326 94),Z5190,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2244,(R Z6087 u70 70),Z2244,Z2244⟩,⟨(R u127 Z3154 127),(R (R Z6931 u19 19) u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4118 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4554 u38 38),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1393,Z5505,Z1393,Z1393⟩,⟨(R Z2293 u76 76),Z6151,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u94 Z3219 94),(R (R Z7021 u70 70) u104 104),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z335 79),Z4858,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1736 u50 50),Z5730,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6488 u28 28) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3417,(R (R (R Z7336 u19 19) u28 28) u104 104),Z3417,Z3417⟩⟩,⟨⟨Z682,(R (R Z4986 u12 12) u76 76),Z682,Z682⟩,⟨Z1911,(R Z5806 u38 38),Z1911,Z1911⟩,⟨(R (R Z2774 u38 38) u50 50),(R Z6684 u118 118),(R (R Z2774 u38 38) u50 50),(R (R Z2774 u38 38) u50 50)⟩,⟨Z3686,(R (R Z7672 u28 28) u104 104),Z3686,Z3686⟩⟩,⟨⟨Z1129,Z5104,Z1129,Z1129⟩,⟨Z2138,(R Z5959 u4 4),Z2138,Z2138⟩,⟨Z3018,(R (R Z6825 u4 4) u28 28),Z3018,Z3018⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R Z4666 u106 106),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u94 Z1480 94),Z5545,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2331,(R Z6260 u19 19),Z2331,Z2331⟩,⟨(R u127 Z3255 127),(R (R Z7070 u28 28) u85 85),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4882,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1786,Z5751,Z1786,Z1786⟩,⟨(R Z2505 u104 104),Z6567,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3524,(R Z7394 u19 19),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5011 u12 12) u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1983,(R Z5822 u106 106),Z1983,Z1983⟩,⟨(R u127 Z2850 127),(R (R (R Z6724 u4 4) u70 70) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3725,Z7755,Z3725,Z3725⟩⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),Z5152,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2154,(R Z6007 u4 4),Z2154,Z2154⟩,⟨(R u52 Z3079 52),(R Z6855 u4 4),(R u52 Z3079 52),(R u52 Z3079 52)⟩,Z3886⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4745 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u94 Z1545 94),(R Z5567 u106 106),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2358,(R Z6311 u85 85),Z2358,Z2358⟩,⟨(R u63 Z3272 63),(R Z7117 u28 28),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z484,(R (R Z4907 u12 12) u76 76),Z484,Z484⟩,⟨Z1818,(R Z5768 u106 106),Z1818,Z1818⟩,⟨(R u113 Z2537 113),(R Z6603 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3591,(R Z7479 u85 85),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5027 u12 12) u38 38) u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2038,(R Z5841 u106 106),Z2038,Z2038⟩,⟨(R u113 Z2943 113),(R (R Z6746 u4 4) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3760,(R Z7822 u104 104),Z3760,Z3760⟩⟩,⟨⟨Z1288,(R Z5173 u106 106),Z1288,Z1288⟩,⟨Z2219,(R (R Z6056 u28 28) u70 70),Z2219,Z2219⟩,⟨(R Z3122 u116 116),(R Z6880 u4 4),(R Z3122 u116 116),(R Z3122 u116 116)⟩,(R (R Z4074 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z4816,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u94 Z1645 94),(R Z5708 u38 38),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2390,Z6431,Z2390,Z2390⟩,⟨Z3322,Z7163,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4962 u12 12) u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5789 u38 38) u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u52 (R u20 Z2657 20) 52),(R Z6640 u104 104),(R u52 (R u20 Z2657 20) 52),(R u52 (R u20 Z2657 20) 52)⟩,⟨Z3641,(R Z7643 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5043 u12 12) u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2096,Z5859,Z2096,Z2096⟩,⟨(R Z2986 u50 50),(R (R (R Z6786 u4 4) u85 85) u104 104),(R Z2986 u50 50),(R Z2986 u50 50)⟩,Z3813⟩,⟨⟨(R Z1338 u82 82),Z5444,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2250,(R Z6100 u70 70),Z2250,Z2250⟩,⟨(R u127 Z3165 127),(R (R Z6945 u70 70) u85 85),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4162 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4378,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1369,Z5471,Z1369,Z1369⟩,⟨Z2263,(R Z6124 u28 28),Z2263,Z2263⟩,⟨Z3188,(R (R Z6974 u28 28) u70 70),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z302 15),Z4825,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5714,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2398,Z6448,Z2398,Z2398⟩,⟨Z3345,(R (R Z7294 u19 19) u85 85),Z3345,Z3345⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4971 u12 12) u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1871,(R Z5794 u38 38),Z1871,Z1871⟩,⟨(R u52 (R Z2668 u50 50) 52),Z6655,(R u52 (R Z2668 u50 50) 52),(R u52 (R Z2668 u50 50) 52)⟩,⟨Z3651,(R (R Z7650 u28 28) u118 118),Z3651,Z3651⟩⟩,⟨⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u50 50),(R (R Z5049 u12 12) u76 76),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u50 50),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u50 50)⟩,⟨Z2109,Z5867,Z2109,Z2109⟩,⟨Z2992,(R (R Z6792 u4 4) u85 85),Z2992,Z2992⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4606 u38 38),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5533 u38 38),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2303,Z6167,Z2303,Z2303⟩,⟨(R u63 Z3237 63),(R (R Z7053 u19 19) u85 85),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4867,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1757,(R Z5736 u106 106),Z1757,Z1757⟩,⟨Z2476,Z6540,Z2476,Z2476⟩,⟨Z3456,(R (R Z7355 u19 19) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4999 u12 12) u76 76),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1922,(R Z5811 u38 38),Z1922,Z1922⟩,⟨(R u63 Z2814 63),Z6699,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3694,(R (R Z7680 u28 28) u118 118),Z3694,Z3694⟩⟩,⟨⟨(R u88 Z1162 88),Z5127,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2143,(R Z5979 u4 4),Z2143,Z2143⟩,⟨(R u127 Z3045 127),(R Z6842 u4 4),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4726,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u94 Z1530 94),(R Z5551 u38 38),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2342,(R Z6270 u19 19),Z2342,Z2342⟩,⟨(R u127 Z3260 127),Z7097,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4888 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1797,(R Z5756 u38 38),Z1797,Z1797⟩,⟨(R u113 Z2525 113),(R Z6576 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3553,(R (R Z7426 u28 28) u85 85),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5016 u12 12) u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2016,Z5829,Z2016,Z2016⟩,⟨(R u52 Z2870 52),(R (R Z6732 u4 4) u19 19),(R u52 Z2870 52),(R u52 Z2870 52)⟩,⟨Z3735,Z7762,Z3735,Z3735⟩⟩,⟨⟨Z1262,(R Z5159 u38 38),Z1262,Z1262⟩,⟨Z2189,(R Z6016 u4 4),Z2189,Z2189⟩,⟨Z3100,(R (R Z6864 u4 4) u104 104),Z3100,Z3100⟩,(R Z4014 u38 38)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4750 u12 12) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5581,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2369 u38 38),(R Z6332 u85 85),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3293 127),(R Z7135 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z4914 u12 12) u76 76) u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u52 Z1824 52),(R Z5773 u106 106),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2594,Z6612,Z2594,Z2594⟩,⟨Z3614,(R (R Z7576 u28 28) u118 118),Z3614,Z3614⟩⟩,⟨⟨Z758,(R (R Z5032 u12 12) u76 76),Z758,Z758⟩,⟨Z2049,(R Z5847 u106 106),Z2049,Z2049⟩,⟨(R u113 Z2955 113),(R (R (R Z6772 u4 4) u19 19) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3765,(R Z7835 u118 118),Z3765,Z3765⟩⟩,⟨⟨(R (R Z1311 u28 28) u30 30),Z5179,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2236,(R Z6071 u70 70),Z2236,Z2236⟩,⟨(R u63 Z3128 63),(R Z6891 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R (R Z4094 u12 12) u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4515,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1376,Z5487,Z1376,Z1376⟩,⟨Z2273,Z6136,Z2273,Z2273⟩,⟨(R Z3200 u30 30),(R (R (R Z6980 u28 28) u70 70) u118 118),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z315 15),Z4851,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5718 u38 38) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6467 u28 28) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3376,(R Z7322 u19 19),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4975 u12 12) u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1894 u38 38),(R (R Z5798 u38 38) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2707 49),(R Z6667 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3665,(R Z7655 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R Z965 u84 84),(R (R Z5053 u12 12) u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2128,Z5882,Z2128,Z2128⟩,⟨Z3006,(R Z6817 u4 4),Z3006,Z3006⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4634,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5537,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2318,(R Z6242 u19 19),Z2318,Z2318⟩,⟨(R u127 Z3248 127),(R (R Z7061 u19 19) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4872 u38 38),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1762 u106 106),Z5744,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2492,Z6548,Z2492,Z2492⟩,⟨Z3465,(R (R Z7360 u19 19) u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z5004 u12 12) u76 76),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5815 u38 38),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u127 Z2834 127),(R (R Z6713 u4 4) u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3703,(R (R Z7687 u28 28) u118 118),Z3703,Z3703⟩⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),Z5143,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2147,(R Z5992 u4 4),Z2147,Z2147⟩,⟨(R u127 Z3056 127),(R Z6847 u4 4),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4738 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 Z1536 94),(R Z5558 u38 38),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2347,(R Z6280 u19 19),Z2347,Z2347⟩,⟨(R u63 Z3265 63),(R Z7105 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4897,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1808,(R Z5760 u38 38),Z1808,Z1808⟩,⟨(R u113 Z2529 113),Z6584,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3566,(R (R (R Z7432 u28 28) u85 85) u118 118),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5020 u12 12) u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2025 u104 104),Z5834,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2912,(R Z6738 u4 4),Z2912,Z2912⟩,⟨Z3745,(R Z7776 u104 104),Z3745,Z3745⟩⟩,⟨⟨Z1273,(R Z5164 u38 38),Z1273,Z1273⟩,⟨Z2203,(R Z6027 u4 4),Z2203,Z2203⟩,⟨Z3110,(R Z6870 u4 4),Z3110,Z3110⟩,Z4038⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4761 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5625 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2377,(R Z6404 u28 28),Z2377,Z2377⟩,⟨(R u127 Z3298 127),(R Z7153 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4918 u12 12) u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u52 Z1832 52),Z5780,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u113 Z2634 113),Z6627,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3619,(R Z7613 u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5036 u12 12) u76 76) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2053 u38 38),(R Z5851 u106 106),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2965,(R (R (R Z6777 u4 4) u19 19) u118 118),Z2965,Z2965⟩,⟨Z3793,(R Z7848 u118 118),Z3793,Z3793⟩⟩,⟨⟨(R u94 Z1320 94),Z5186,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2241,(R Z6080 u70 70),Z2241,Z2241⟩,⟨(R u127 Z3151 127),(R (R (R Z6925 u19 19) u70 70) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z4106 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4542,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1389,Z5496,Z1389,Z1389⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6144 u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u94 Z3213 94),(R Z7015 u70 70),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z328 79),Z4855,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1733 u38 38) u50 50),(R Z5725 u106 106),(R (R Z1733 u38 38) u50 50),(R (R Z1733 u38 38) u50 50)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6476 u28 28),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3395,(R (R Z7333 u19 19) u28 28),Z3395,Z3395⟩⟩,⟨⟨Z669,(R (R Z4980 u12 12) u76 76),Z669,Z669⟩,⟨Z1901,(R Z5802 u38 38),Z1901,Z1901⟩,⟨(R u113 Z2743 113),Z6675,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3680,(R (R Z7668 u28 28) u104 104),Z3680,Z3680⟩⟩,⟨⟨(R (R Z1044 u17 17) u22 22),Z5088,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R Z2134 u106 106),Z5951,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3015 u106 106),(R (R (R Z6822 u4 4) u28 28) u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4654 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1470 u30 30),(R Z5542 u38 38),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2328,(R Z6254 u19 19),Z2328,Z2328⟩,⟨(R u127 Z3252 127),(R (R Z7066 u19 19) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4876 u106 106),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1774,Z5748,Z1774,Z1774⟩,⟨(R Z2502 u104 104),Z6556,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3495,(R Z7387 u19 19),Z3495,Z3495⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z5008 u12 12) u76 76),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z5819 u106 106),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2846 127),(R (R Z6721 u4 4) u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3718,(R Z7749 u104 104),Z3718,Z3718⟩⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),Z5147,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2151,(R Z6000 u4 4),Z2151,Z2151⟩,⟨(R u127 Z3063 127),(R Z6851 u4 4),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3882⟩⟩,⟨⟨⟨Z139,(R (R (R Z4742 u12 12) u38 38) u76 76),Z139,Z139⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5563,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨Z2352,(R Z6290 u19 19),Z2352,Z2352⟩,⟨(R u63 Z3269 63),(R Z7113 u28 28),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z478,Z4902,Z478,Z478⟩,⟨Z1814,Z5765,Z1814,Z1814⟩,⟨(R u113 Z2533 113),(R Z6596 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3578,(R (R Z7469 u85 85) u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5024 u12 12) u38 38) u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2035,(R Z5838 u106 106),Z2035,Z2035⟩,⟨(R u49 Z2929 49),(R Z6742 u4 4),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3756,(R Z7799 u104 104),Z3756,Z3756⟩⟩,⟨⟨Z1285,Z5168,Z1285,Z1285⟩,⟨Z2212,(R (R Z6038 u19 19) u70 70),Z2212,Z2212⟩,⟨(R Z3119 u116 116),(R (R Z6876 u4 4) u118 118),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R (R Z4062 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z4804 u38 38),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R (R Z1629 u28 28) u30 30),(R Z5665 u106 106),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨Z2384,(R Z6423 u104 104),Z2384,Z2384⟩,⟨Z3317,Z7159,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4955 u12 12) u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1848,Z5786,Z1848,Z1848⟩,⟨(R u52 Z2653 52),(R Z6635 u104 104),(R u52 Z2653 52),(R u52 Z2653 52)⟩,⟨Z3635,(R Z7625 u118 118),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5040 u12 12) u76 76) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2084,Z5855,Z2084,Z2084⟩,⟨Z2978,(R (R Z6783 u4 4) u85 85),Z2978,Z2978⟩,Z3800⟩,⟨⟨(R u94 Z1327 94),Z5191,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2245,(R Z6088 u70 70),Z2245,Z2245⟩,⟨(R u127 Z3162 127),(R (R Z6933 u70 70) u85 85),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4558,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1421,Z5511,Z1421,Z1421⟩,⟨(R (R Z2294 u76 76) u106 106),Z6152,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u94 Z3222 94),(R Z7022 u70 70),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4859 u38 38),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1737 u38 38) u50 50),(R Z5732 u106 106),(R (R Z1737 u38 38) u50 50),(R (R Z1737 u38 38) u50 50)⟩,⟨Z2454,(R Z6492 u28 28),Z2454,Z2454⟩,⟨Z3418,(R (R Z7338 u19 19) u28 28),Z3418,Z3418⟩⟩,⟨⟨Z689,(R (R Z4987 u12 12) u76 76),Z689,Z689⟩,⟨Z1912,(R Z5807 u38 38),Z1912,Z1912⟩,⟨(R (R (R Z2776 u22 22) u38 38) u50 50),Z6687,(R (R (R Z2776 u22 22) u38 38) u50 50),(R (R (R Z2776 u22 22) u38 38) u50 50)⟩,⟨Z3689,(R Z7673 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R (R Z1151 u19 19) u24 24),Z5105,(R (R Z1151 u19 19) u24 24),(R (R Z1151 u19 19) u24 24)⟩,⟨Z2139,(R Z5960 u4 4),Z2139,Z2139⟩,⟨(R u63 Z3019 63),(R (R (R Z6827 u4 4) u28 28) u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3861⟩⟩,⟨⟨⟨Z88,Z4694,Z88,Z88⟩,⟨(R u94 Z1483 94),Z5546,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2338,(R Z6262 u19 19),Z2338,Z2338⟩,⟨(R u127 Z3256 127),(R Z7074 u85 85),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4884 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1787,Z5752,Z1787,Z1787⟩,⟨(R u49 Z2514 49),Z6568,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3525,(R (R Z7397 u19 19) u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5012 u12 12) u38 38) u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2001,Z5823,Z2001,Z2001⟩,⟨(R u127 Z2852 127),(R (R Z6726 u4 4) u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3726,(R Z7757 u118 118),Z3726,Z3726⟩⟩,⟨⟨Z1235,Z5153,Z1235,Z1235⟩,⟨Z2155,(R Z6008 u4 4),Z2155,Z2155⟩,⟨(R u52 Z3082 52),(R Z6857 u4 4),(R u52 Z3082 52),(R u52 Z3082 52)⟩,Z3978⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4746 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5568 u106 106),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨Z2360,(R Z6312 u85 85),Z2360,Z2360⟩,⟨(R u63 Z3273 63),(R Z7130 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z502,(R (R Z4910 u12 12) u76 76),Z502,Z502⟩,⟨Z1819,(R Z5769 u106 106),Z1819,Z1819⟩,⟨(R u113 Z2538 113),(R Z6604 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3593,(R (R Z7484 u85 85) u118 118),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5028 u12 12) u38 38) u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2039,(R Z5843 u106 106),Z2039,Z2039⟩,⟨(R u113 Z2946 113),(R Z6747 u4 4),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3761,(R (R Z7825 u104 104) u118 118),Z3761,Z3761⟩⟩,⟨⟨(R u18 Z1296 18),(R Z5174 u106 106),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2223,(R Z6063 u70 70),Z2223,Z2223⟩,⟨(R Z3123 u116 116),(R (R Z6883 u4 4) u118 118),(R Z3123 u116 116),(R Z3123 u116 116)⟩,(R (R Z4078 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),Z4818,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5709,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2394,Z6432,Z2394,Z2394⟩,⟨Z3324,(R Z7165 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4964 u12 12) u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5790 u38 38),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u52 Z2664 52),(R (R Z6647 u104 104) u118 118),(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3642,(R (R Z7645 u28 28) u104 104),Z3642,Z3642⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5044 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2104,Z5863,Z2104,Z2104⟩,⟨(R Z2987 u50 50),(R (R Z6787 u4 4) u85 85),(R Z2987 u50 50),(R Z2987 u50 50)⟩,Z3814⟩,⟨⟨Z1341,Z5454,Z1341,Z1341⟩,⟨Z2253,(R Z6106 u19 19),Z2253,Z2253⟩,⟨(R u127 Z3166 127),(R Z6961 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4170⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4406,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z1370,(R Z5473 u38 38),Z1370,Z1370⟩,⟨(R Z2264 u12 12),Z6131,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3194,(R (R (R Z6975 u28 28) u70 70) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z305 15),Z4838,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5715,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2399 u106 106),(R Z6456 u28 28),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3372,(R (R (R Z7295 u19 19) u28 28) u85 85),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4972 u12 12) u76 76) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1885,(R Z5795 u38 38),Z1885,Z1885⟩,⟨Z2700,Z6656,Z2700,Z2700⟩,⟨Z3654,(R Z7651 u28 28),Z3654,Z3654⟩⟩,⟨⟨Z961,(R (R Z5050 u12 12) u76 76),Z961,Z961⟩,⟨Z2121,Z5869,Z2121,Z2121⟩,⟨Z2995,(R (R Z6806 u4 4) u28 28),Z2995,Z2995⟩,Z3830⟩⟩,⟨⟨⟨Z35,(R Z4610 u38 38),Z35,Z35⟩,⟨(R Z1442 u84 84),Z5534,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2304,Z6168,Z2304,Z2304⟩,⟨(R u63 Z3241 63),(R Z7055 u19 19),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z349,(R Z4868 u38 38),Z349,Z349⟩,⟨(R Z1759 u106 106),(R Z5737 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2477,(R Z6543 u104 104),Z2477,Z2477⟩,⟨Z3458,(R Z7356 u19 19),Z3458,Z3458⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z5000 u12 12) u76 76),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1923,(R Z5812 u38 38),Z1923,Z1923⟩,⟨(R u63 Z2815 63),Z6700,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3696,(R Z7681 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u88 Z1165 88),Z5138,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2144,(R Z5980 u4 4),Z2144,Z2144⟩,⟨(R u127 Z3049 127),(R Z6843 u4 4),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4730,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R (R Z5552 u38 38) u106 106),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨Z2343,(R Z6272 u19 19),Z2343,Z2343⟩,⟨(R u127 Z3261 127),Z7098,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4894,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1798,(R Z5757 u38 38),Z1798,Z1798⟩,⟨(R u113 Z2526 113),Z6579,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3559,(R (R (R Z7427 u28 28) u85 85) u104 104),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5017 u12 12) u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2019,Z5831,Z2019,Z2019⟩,⟨(R u52 Z2871 52),(R (R Z6733 u4 4) u85 85),(R u52 Z2871 52),(R u52 Z2871 52)⟩,⟨Z3737,Z7765,Z3737,Z3737⟩⟩,⟨⟨Z1264,(R Z5160 u38 38),Z1264,Z1264⟩,⟨Z2191,(R (R Z6023 u4 4) u118 118),Z2191,Z2191⟩,⟨Z3101,(R (R Z6865 u4 4) u104 104),Z3101,Z3101⟩,Z4018⟩⟩,⟨⟨⟨Z194,Z4754,Z194,Z194⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5583,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2370 u38 38),(R Z6336 u85 85),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3295 127),Z7136,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4915 u12 12) u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u52 Z1826 52),Z5774,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 (R u49 Z2597 49) 52),Z6616,(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,⟨Z3615,(R Z7577 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5033 u12 12) u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2050,(R Z5848 u106 106),Z2050,Z2050⟩,⟨(R u113 Z2956 113),(R (R Z6773 u4 4) u19 19),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3771,Z7836,Z3771,Z3771⟩⟩,⟨⟨(R u94 Z1315 94),Z5182,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2237,(R (R Z6075 u70 70) u104 104),Z2237,Z2237⟩,⟨(R u63 Z3136 63),(R (R Z6899 u70 70) u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R (R Z4098 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4522,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1381,(R Z5488 u106 106),Z1381,Z1381⟩,⟨Z2274,Z6139,Z2274,Z2274⟩,⟨(R Z3201 u30 30),(R (R Z6981 u28 28) u70 70),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4852 u106 106),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5719 u38 38),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6468 u28 28) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3378,(R Z7328 u19 19),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4976 u12 12) u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1896 u38 38),(R (R Z5799 u38 38) u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2712 49),(R Z6668 u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3666,(R Z7659 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5054 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2130 u106 106),Z5902,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3012 u106 106),(R (R Z6819 u4 4) u28 28),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3845⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4638,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5538,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2319,(R Z6244 u19 19),Z2319,Z2319⟩,⟨(R u127 Z3249 127),(R Z7062 u19 19),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),(R Z4873 u38 38),(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨(R Z1763 u106 106),Z5745,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2493,Z6551,Z2493,Z2493⟩,⟨Z3488,(R Z7361 u19 19),Z3488,Z3488⟩⟩,⟨⟨Z710,(R (R (R Z5005 u12 12) u76 76) u106 106),Z710,Z710⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z5816 u38 38),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2837 127),(R (R (R Z6715 u4 4) u19 19) u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3704,(R Z7734 u104 104),Z3704,Z3704⟩⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),Z5144,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2148,(R Z5995 u4 4),Z2148,Z2148⟩,⟨(R u127 Z3057 127),(R Z6848 u4 4),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4739 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R Z5559 u106 106),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨Z2348,(R (R Z6286 u19 19) u118 118),Z2348,Z2348⟩,⟨(R u63 Z3266 63),(R Z7108 u28 28),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4899,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1809,(R Z5761 u106 106),Z1809,Z1809⟩,⟨(R u113 Z2530 113),Z6587,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3569,(R (R Z7433 u28 28) u85 85),Z3569,Z3569⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5021 u12 12) u38 38) u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2027 u104 104),Z5835,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2920 49),(R Z6739 u4 4),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3746,(R Z7777 u104 104),Z3746,Z3746⟩⟩,⟨⟨Z1274,(R Z5165 u106 106),Z1274,Z1274⟩,⟨Z2204,(R Z6028 u4 4),Z2204,Z2204⟩,⟨Z3113,(R (R Z6872 u4 4) u118 118),Z3113,Z3113⟩,Z4042⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4764,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5656 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2378,Z6412,Z2378,Z2378⟩,⟨(R u127 Z3299 127),(R Z7154 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4919 u12 12) u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u52 Z1835 52),Z5781,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u113 Z2635 113),Z6628,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3620,(R Z7614 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5037 u12 12) u76 76) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2054 u38 38),(R Z5852 u106 106),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2966,(R (R Z6778 u4 4) u19 19),Z2966,Z2966⟩,Z3794⟩,⟨⟨(R u94 Z1321 94),Z5187,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2242,(R Z6083 u70 70),Z2242,Z2242⟩,⟨(R u127 Z3152 127),(R (R Z6927 u19 19) u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4110 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4546,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1390,Z5499,Z1390,Z1390⟩,⟨(R (R Z2291 u76 76) u106 106),Z6147,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3215,(R (R Z7016 u70 70) u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z331 79),Z4856,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1734 u38 38),Z5728,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6480 u28 28),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3397,(R (R Z7334 u19 19) u28 28),Z3397,Z3397⟩⟩,⟨⟨Z671,(R (R (R Z4982 u12 12) u38 38) u76 76),Z671,Z671⟩,⟨Z1905,(R Z5803 u38 38),Z1905,Z1905⟩,⟨(R (R Z2750 u85 85) u118 118),Z6676,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3682,(R (R Z7669 u28 28) u104 104),Z3682,Z3682⟩⟩,⟨⟨(R (R Z1046 u17 17) u22 22),Z5091,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2135,(R (R Z5955 u4 4) u70 70),Z2135,Z2135⟩,⟨(R Z3016 u106 106),(R (R Z6823 u4 4) u28 28),(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4658 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1471 u30 30),Z5543,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2329,(R Z6256 u19 19),Z2329,Z2329⟩,⟨(R u127 Z3253 127),(R Z7067 u19 19),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z406,Z4878,Z406,Z406⟩,⟨Z1783,Z5749,Z1783,Z1783⟩,⟨Z2503,(R Z6563 u118 118),Z2503,Z2503⟩,⟨Z3496,(R Z7388 u19 19),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5009 u12 12) u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1977,(R Z5820 u106 106),Z1977,Z1977⟩,⟨(R u127 Z2847 127),(R (R Z6722 u4 4) u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3719,(R Z7753 u104 104),Z3719,Z3719⟩⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R Z5148 u38 38),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2152,(R (R Z6003 u4 4) u104 104),Z2152,Z2152⟩,⟨Z3071,(R Z6852 u4 4),Z3071,Z3071⟩,Z3883⟩⟩,⟨⟨⟨Z174,(R (R Z4743 u12 12) u76 76),Z174,Z174⟩,⟨(R u94 (R u86 Z1543 86) 94),Z5565,(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨Z2354,(R Z6292 u19 19),Z2354,Z2354⟩,⟨(R u63 Z3270 63),(R Z7114 u28 28),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z481 u12 12),Z4903,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1815,Z5766,Z1815,Z1815⟩,⟨(R u113 Z2534 113),Z6599,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3579,(R (R Z7470 u85 85) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5025 u12 12) u38 38) u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2036,(R Z5839 u106 106),Z2036,Z2036⟩,⟨(R u49 Z2932 49),(R Z6743 u4 4),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3758,(R Z7810 u118 118),Z3758,Z3758⟩⟩,⟨⟨Z1286,Z5169,Z1286,Z1286⟩,⟨Z2214,(R (R Z6040 u19 19) u70 70),Z2214,Z2214⟩,⟨Z3120,(R Z6877 u4 4),Z3120,Z3120⟩,(R (R Z4066 u12 12) u76 76)⟩⟩,⟨⟨⟨Z258,Z4814,Z258,Z258⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5680 u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2388,(R Z6424 u104 104),Z2388,Z2388⟩,⟨Z3318,(R Z7161 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4957 u12 12) u38 38) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1853,Z5787,Z1853,Z1853⟩,⟨(R u52 (R u20 Z2654 20) 52),(R Z6636 u104 104),(R u52 (R u20 Z2654 20) 52),(R u52 (R u20 Z2654 20) 52)⟩,⟨Z3637,Z7626,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z792 79),(R (R (R Z5041 u12 12) u76 76) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2086,Z5856,Z2086,Z2086⟩,⟨Z2981,(R (R Z6784 u4 4) u85 85),Z2981,Z2981⟩,Z3810⟩,⟨⟨Z1330,Z5427,Z1330,Z1330⟩,⟨Z2247,(R (R Z6095 u70 70) u118 118),Z2247,Z2247⟩,⟨(R u127 Z3163 127),(R (R (R Z6934 u28 28) u70 70) u85 85),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4574,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1424,Z5515,Z1424,Z1424⟩,⟨Z2295,Z6156,Z2295,Z2295⟩,⟨(R Z3224 u118 118),(R Z7027 u70 70),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4861 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1750,(R Z5733 u106 106),Z1750,Z1750⟩,⟨Z2465,Z6535,Z2465,Z2465⟩,⟨Z3420,(R (R Z7339 u19 19) u28 28),Z3420,Z3420⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4992 u12 12) u76 76),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1918,(R Z5808 u38 38),Z1918,Z1918⟩,⟨(R (R (R Z2778 u22 22) u38 38) u50 50),Z6688,(R (R (R Z2778 u22 22) u38 38) u50 50),(R (R (R Z2778 u22 22) u38 38) u50 50)⟩,⟨Z3690,(R Z7674 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R Z1153 u24 24),(R Z5108 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2140,(R (R Z5966 u4 4) u19 19),Z2140,Z2140⟩,⟨(R u63 Z3024 63),(R (R Z6828 u4 4) u28 28),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4696,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1492,Z5547,Z1492,Z1492⟩,⟨Z2339,(R Z6264 u19 19),Z2339,Z2339⟩,⟨(R u127 Z3257 127),(R (R Z7075 u85 85) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4885 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1788,(R Z5753 u38 38),Z1788,Z1788⟩,⟨(R u49 Z2515 49),Z6571,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3536,(R (R Z7416 u85 85) u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5013 u12 12) u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2002,Z5824,Z2002,Z2002⟩,⟨Z2855,(R (R Z6727 u4 4) u70 70),Z2855,Z2855⟩,⟨Z3729,Z7758,Z3729,Z3729⟩⟩,⟨⟨Z1236,Z5154,Z1236,Z1236⟩,⟨Z2156,(R Z6011 u4 4),Z2156,Z2156⟩,⟨(R u52 Z3085 52),(R (R Z6861 u4 4) u118 118),(R u52 Z3085 52),(R u52 Z3085 52)⟩,Z4002⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4747 u12 12) u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u94 Z1549 94),(R Z5569 u106 106),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2361,(R Z6316 u85 85),Z2361,Z2361⟩,⟨(R u63 Z3274 63),Z7131,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4911 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1820,(R Z5770 u106 106),Z1820,Z1820⟩,⟨(R u113 Z2540 113),Z6607,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3595,(R Z7568 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5029 u12 12) u76 76) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2040,(R Z5844 u106 106),Z2040,Z2040⟩,⟨(R u113 Z2947 113),(R (R (R Z6764 u4 4) u19 19) u85 85),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3762,(R Z7826 u104 104),Z3762,Z3762⟩⟩,⟨⟨(R u18 Z1297 18),(R Z5175 u106 106),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2224,(R Z6064 u70 70),Z2224,Z2224⟩,⟨Z3124,(R (R Z6885 u19 19) u70 70),Z3124,Z3124⟩,(R (R (R Z4086 u12 12) u38 38) u76 76)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R Z4819 u106 106),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u88 Z1649 88),(R Z5710 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2395 u106 106),Z6436,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3325,Z7166,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4968 u12 12) u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1868 u116 116),(R Z5791 u38 38),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u52 (R u20 Z2665 20) 52),(R (R Z6648 u104 104) u118 118),(R u52 (R u20 Z2665 20) 52),(R u52 (R u20 Z2665 20) 52)⟩,⟨Z3644,(R Z7646 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5045 u12 12) u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2105,Z5864,Z2105,Z2105⟩,⟨(R Z2989 u50 50),(R (R Z6788 u4 4) u85 85),(R Z2989 u50 50),(R Z2989 u50 50)⟩,Z3816⟩,⟨⟨(R (R Z1363 u19 19) u28 28),(R Z5457 u106 106),(R (R Z1363 u19 19) u28 28),(R (R Z1363 u19 19) u28 28)⟩,⟨Z2254,(R Z6108 u19 19),Z2254,Z2254⟩,⟨Z3175,(R (R Z6964 u70 70) u104 104),Z3175,Z3175⟩,Z4174⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30728 ok30728)
