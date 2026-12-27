import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s35431 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 8707836057283482812428) (lf 90117)) (node (lf 1368227) (lf 1008926176385433690) (lf 1368227) (lf 1368227)) (node (lf 1663173) (lf 113261375242286) (lf 1663173) (lf 1663173)) (node (lf 7584211051) (lf 1004393986301149204) (lf 7584211051) (lf 7584211051))) (node (node (lf 5033271307) (lf 3408241) (lf 990889780730806308) (lf 5033271307)) (node (lf 11142112669538808283150) (lf 8265006115321614434320) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 135804250415315) (lf 864791188845625398) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641320629) (lf 1004423674591936554) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1319057) (lf 864780749122306076) (lf 8560181056392919564330) (lf 1319057)) (node (lf 1499191) (lf 837755297430192156) (lf 1499191) (lf 1499191)) (node (lf 778319) (lf 8855446067257749012544) (lf 778319) (lf 778319)) (node (lf 16846250171) (lf 1099000919389798492) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111115) (lf 864793393975787578) (lf 14698111115) (lf 14698111115)) (node (lf 1581247) (lf 8264961094718503436332) (lf 1581247) (lf 1581247)) (node (lf 16040927463) (lf 9298276029010826690656) (lf 16040927463) (lf 16040927463)) (node (lf 9482761497348356702400) (lf 9002893888271801679880) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1597575) (lf 3424585) (lf 7231871355800711905300) (lf 1597575)) (node (lf 100617059360903) (lf 7600761199080276983824) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906611397) (lf 6863008549512073887796) (lf 15906611397) (lf 15906611397)) (node (lf 16040714415) (lf 1062972117538930708) (lf 16040714415) (lf 16040714415))) (node (node (lf 24740957921293) (lf 3506553) (lf 972888576092618788) (lf 24740957921293)) (node (lf 16174669997) (lf 136349106503696) (lf 16174669997) (lf 16174669997)) (node (lf 1549304248486510664) (lf 8855446061760190873654) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 16712130803) (lf 909834889686761540) (lf 16712130803) (lf 16712130803))) (node (node (lf 7748434236364146507923) (lf 810742501865848876) (lf 8117540267814424346674) (lf 7748434236364146507923)) (node (lf 2039991) (lf 927827290380369948) (lf 2039991) (lf 2039991)) (node (lf 876645) (lf 16912449608) (lf 876645) (lf 876645)) (node (lf 141304224653533) (lf 666607514057605128) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506572181645) (lf 1135009371618508858) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728707) (lf 927836086473392172) (lf 1728707) (lf 1728707)) (node (lf 8121032777) (lf 860285394489851912) (lf 8121032777) (lf 8121032777)) (node (lf 3326221) (lf 8707836055084459556872) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 9002902902068126203924) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 8264916043329066860560) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8781650092016033906830) (lf 105565196386356) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974509) (lf 122609640030244) (lf 1974509) (lf 1974509))) (node (node (lf 11610988677) (lf 810737552788455440) (lf 7453250308979743342630) (lf 11610988677)) (node (lf 63225878454323) (lf 94568469331996) (lf 63225878454323) (lf 63225878454323)) (node (lf 138003542139091) (lf 119859250413626) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872528070710259515480) (lf 1004423676470984774) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 5838921751) (lf 1080971124496269356) (lf 7969939303522319876164) (lf 5838921751)) (node (lf 1126004372998078618) (lf 138548935098396) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892515) (lf 138552290541646) (lf 1892515) (lf 1892515)) (node (lf 2105583) (lf 945830694041714696) (lf 2105583) (lf 2105583))) (node (node (lf 1319055) (lf 1597512) (lf 1319055) (lf 1319055)) (node (lf 98531217821735768159698950) (lf 136350985551916) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960235) (lf 1062954524547579912) (lf 16040960235) (lf 16040960235)) (node (lf 3490079) (lf 882782497342259212) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 972868784883023908) (lf 11208302727)) (node (lf 3020251173) (lf 8264952072126085890064) (lf 3020251173) (lf 3020251173)) (node (lf 12470512453668770955282) (lf 9298086853637220974644) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577880243) (lf 1004411579695415334) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706443) (lf 1008913528579162128) (lf 8707745999584586399782) (lf 13892706443)) (node (lf 1482805) (lf 6715425576528734748700) (lf 1482805) (lf 1482805)) (node (lf 68725987057693) (lf 1135012667535720512) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249018089) (lf 1044950575089516626) (lf 17249018089) (lf 17249018089))) (node (node (lf 14563844233) (lf 13087703092) (lf 8707908146763358076998) (lf 14563844233)) (node (lf 4362444829) (lf 95669054717996) (lf 4362444829) (lf 4362444829)) (node (lf 7852564549) (lf 136355548954736) (lf 7852564549) (lf 7852564549)) (node (lf 8658067553) (lf 7231889363602151653384) (lf 8658067553) (lf 8658067553))) (node (node (lf 4362346513) (lf 14362001443) (lf 4362346513) (lf 4362346513)) (node (lf 57729259970569) (lf 7084360467899201519662) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091627) (lf 1004411577950584844) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359023) (lf 7231889365801174908940) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 155655) (lf 3506497) (lf 747678904554389524) (lf 155655)) (node (lf 3020201989) (lf 1117015860944044099) (lf 3020201989) (lf 3020201989)) (node (lf 14832722117) (lf 9298086850338686091310) (lf 14832722117) (lf 14832722117)) (node (lf 7449960527) (lf 1004400583371014164) (lf 7449960527) (lf 7449960527))) (node (node (lf 11476770955) (lf 3506545) (lf 909834881834975268) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 9664266256) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804116164807) (lf 8855301946572114755638) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641205941) (lf 882810542271004722) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5570224147) (lf 927831143905607708) (lf 8707836073776157229098) (lf 5570224147)) (node (lf 11437512784544503480342) (lf 8855274910680699322396) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1827023) (lf 9298239982621621616704) (lf 1827023) (lf 1827023)) (node (lf 8658067573) (lf 1099005867393450088) (lf 8658067573) (lf 8658067573))) (node (node (lf 6241394717) (lf 927848738104918074) (lf 6241394717) (lf 6241394717)) (node (lf 1581121) (lf 8264979109117012951084) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 105014501302310) (lf 16040911047) (lf 16040911047)) (node (lf 3227907) (lf 8117459179931387346952) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3244363) (lf 7231925398996240449556) (lf 1335443)) (node (lf 1035923583015338118) (lf 8264843985735028801552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062970471896088716) (lf 7896026217641687826484) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13577380161132323242088) (lf 122606686879780) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887652997285959254020) (lf 3391869) (lf 990910671452045348) (lf 9887652997285959254020)) (node (lf 16174817453) (lf 9298140877041540218896) (lf 16174817453) (lf 16174817453)) (node (lf 16711885015) (lf 105565599039546) (lf 16711885015) (lf 16711885015)) (node (lf 16577880279) (lf 1004421477313478724) (lf 16577880279) (lf 16577880279))) (node (node (lf 1243022086335799314) (lf 864785697394393132) (lf 8707908135768241799218) (lf 1243022086335799314)) (node (lf 2040001) (lf 1008892084880998428) (lf 2040001) (lf 2040001)) (node (lf 942183) (lf 1135024762163740744) (lf 942183) (lf 942183)) (node (lf 1153060609606975708) (lf 7305577260705321746440) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 990879889489084556) (lf 12885426211) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11953940559313576148996) (lf 1080958476085690412) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1117024664621465828) (lf 891817738707189768) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490065) (lf 8707908112678497615880) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221568645) (lf 3277145) (lf 8117540251321749930004) (lf 13221568645)) (node (lf 102816082665643) (lf 95667175669776) (lf 102816082665643) (lf 102816082665643)) (node (lf 16175079631) (lf 8855301945472603127860) (lf 16175079631) (lf 16175079631)) (node (lf 2105585) (lf 122610311200804) (lf 2105585) (lf 2105585))) (node (node (lf 1140973579) (lf 837759150552727568) (lf 8707628905994274553894) (lf 1140973579)) (node (lf 92484965266054652776169490) (lf 9150359765465805717532) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 138003407855819) (lf 138550948364346) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775554777) (lf 1099000917913403462) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1761431) (lf 1135014320024813612) (lf 8707836088069808390212) (lf 1761431)) (node (lf 4362559533) (lf 8855419025868775440412) (lf 4362559533) (lf 4362559533)) (node (lf 1990851) (lf 9150593980134220103758) (lf 1990851) (lf 1990851)) (node (lf 2056431) (lf 1062924286098178056) (lf 2056431) (lf 2056431))) (node (node (lf 1269903) (lf 123158389325896) (lf 1269903) (lf 1269903)) (node (lf 963883583311200390) (lf 8855401020266358947884) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943787) (lf 860268902083624972) (lf 16040943787) (lf 16040943787)) (node (lf 3309861) (lf 990868890009763852) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3260771) (lf 801734195516096548) (lf 11208417415)) (node (lf 7315234859) (lf 8264961079325340647440) (lf 7315234859) (lf 7315234859)) (node (lf 1089988771729391762) (lf 131953475846196) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9224480056519836713138) (lf 1004418176765280294) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7600842263877932630150) (lf 1116999919636250640) (lf 8560262118987189125158) (lf 7600842263877932630150)) (node (lf 29140480991253) (lf 7600869292068403839004) (lf 29140480991253) (lf 29140480991253)) (node (lf 16980353243) (lf 8855365002464456196160) (lf 16980353243) (lf 16980353243)) (node (lf 2056315) (lf 1099000918718709842) (lf 2056315) (lf 2056315))) (node (node (lf 1777825) (lf 1080971125033140276) (lf 8117540285406610391122) (lf 1777825)) (node (lf 8389042221) (lf 7084360466799689891884) (lf 8389042221) (lf 8389042221)) (node (lf 16443580645) (lf 9150566962934502342742) (lf 16443580645) (lf 16443580645)) (node (lf 8658034753) (lf 8707628889501600137224) (lf 8658034753) (lf 8658034753))) (node (node (lf 10805813393) (lf 14631329882) (lf 10805813393) (lf 10805813393)) (node (lf 12101532535098123534344) (lf 9297969756748374245422) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15906726061) (lf 1004418175020449804) (lf 15906726061) (lf 15906726061)) (node (lf 3162419) (lf 8560090967907697573900) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 891794094777729044) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 1117024662070427760) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14832722061) (lf 136351119769646) (lf 14832722061) (lf 14832722061)) (node (lf 16175194347) (lf 1004413777510744084) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476885643) (lf 3277173) (lf 1044942872669356068) (lf 11476885643)) (node (lf 11745419407) (lf 1134986279256653840) (lf 11745419407) (lf 11745419407)) (node (lf 9076798002144061571222) (lf 1116992771199664182) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135043461982863540) (lf 972882534818578482) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10403094675) (lf 963877533110681628) (lf 7305793456577180106802) (lf 10403094675)) (node (lf 12282290327) (lf 7600923335263932383260) (lf 12282290327) (lf 12282290327)) (node (lf 12986944728738600517664) (lf 981897974504865864) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8389566557) (lf 6124949611188743929864) (lf 8389566557) (lf 8389566557))) (node (node (lf 6241361933) (lf 963877535123947578) (lf 6241361933) (lf 6241361933)) (node (lf 1597507) (lf 864785691287486508) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 860268901815189512) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 7969903241739952013320) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 3440975) (lf 9002812830075578630164) (lf 872488965)) (node (lf 7046750245) (lf 6641602564839673528336) (lf 7046750245) (lf 7046750245)) (node (lf 12322920488879339945998) (lf 7084387492795500675124) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657395039200706664) (lf 122607492284452) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10537246859) (lf 3506559) (lf 1044956066809085988) (lf 10537246859)) (node (lf 131954281660588) (lf 9150666003643397701648) (lf 131954281660588) (lf 131954281660588)) (node (lf 51133398278219) (lf 9298023806540972556346) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577650871) (lf 1044957722250641476) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537312403) (lf 927848737165393964) (lf 8117459212916736180292) (lf 10537312403)) (node (lf 8254873651) (lf 113260167282716) (lf 8254873651) (lf 8254873651)) (node (lf 1892581) (lf 1080987063388209224) (lf 1892581) (lf 1892581)) (node (lf 1056891) (lf 8707529810309797806088) (lf 1056891) (lf 1056891))) (node (node (lf 270359) (lf 981890282822516800) (lf 270359) (lf 270359)) (node (lf 125357547602052) (lf 7896134299634698403884) (lf 125357547602052) (lf 125357547602052)) (node (lf 136355549880550) (lf 945860934235734024) (lf 136355549880550) (lf 136355549880550)) (node (lf 3277077) (lf 6124985642184786214924) (lf 3277077) (lf 3277077)))) (node (node (node (lf 882786900221427845) (lf 3539291) (lf 9003001981259928535060) (lf 882786900221427845)) (node (lf 129205167038635) (lf 9297942718657935556624) (lf 129205167038635) (lf 129205167038635)) (node (lf 1974417) (lf 963869282075738164) (lf 1974417) (lf 1974417)) (node (lf 7986896947) (lf 129757338239012) (lf 7986896947) (lf 7986896947))) (node (node (lf 3154239499) (lf 89619861930000) (lf 7969795171841569341478) (lf 3154239499)) (node (lf 102816485367955) (lf 7084333436405832597532) (lf 102816485367955) (lf 102816485367955)) (node (lf 8191345281055680184474) (lf 9298239979323086733370) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712130777) (lf 1004423676739420234) (lf 16712130777) (lf 16712130777))) (node (node (lf 1237141) (lf 981891932828155950) (lf 8707908145663846449220) (lf 1237141)) (node (lf 3959857181) (lf 9298167905236374257692) (lf 3959857181) (lf 3959857181)) (node (lf 1876069) (lf 136353804124246) (lf 1876069) (lf 1876069)) (node (lf 2023647) (lf 7231871349203642138632) (lf 2023647) (lf 2023647))) (node (node (lf 1564823) (lf 138551552344136) (lf 1564823) (lf 1564823)) (node (lf 48933166964805) (lf 9298140892434703007788) (lf 48933166964805) (lf 48933166964805)) (node (lf 9224444023324234301610) (lf 860278797688422412) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457321) (lf 6272640659568023879692) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1122313) (lf 3506539) (lf 945849385739436068) (lf 1122313)) (node (lf 59926403915789) (lf 102264245534736) (lf 59926403915789) (lf 59926403915789)) (node (lf 48934106587207) (lf 8855401024664405458996) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727597867109) (lf 1044940128051331110) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1224996691971784716) (lf 878296495806578716) (lf 8707908129171172032550) (lf 1224996691971784716)) (node (lf 7852171301) (lf 8855247889082935050268) (lf 7852171301) (lf 7852171301)) (node (lf 15101304989) (lf 119859653066816) (lf 15101304989) (lf 15101304989)) (node (lf 8255135803) (lf 1044957723592818776) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107144219) (lf 878304194132918326) (lf 8560280160873489334360) (lf 6107144219)) (node (lf 11658900736126495326236) (lf 7896017206044386557996) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 16443547845) (lf 8855446081551400173658) (lf 16443547845) (lf 16443547845)) (node (lf 17249050873) (lf 8560090965708674318344) (lf 17249050873) (lf 17249050873))) (node (node (lf 1581217) (lf 16107724912) (lf 1581217) (lf 1581217)) (node (lf 50033081278475) (lf 8264979110216524578862) (lf 50033081278475) (lf 50033081278475)) (node (lf 139104396091565) (lf 1044940126306500620) (lf 139104396091565) (lf 139104396091565)) (node (lf 3359031) (lf 8117450174931155845132) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1044916484390027284) (lf 1597573)) (node (lf 6912663591) (lf 6715317483540607893520) (lf 6912663591) (lf 6912663591)) (node (lf 1613965) (lf 8855446057362144362542) (lf 1613965) (lf 1613965)) (node (lf 16040943823) (lf 1004423673115541524) (lf 16040943823) (lf 16040943823))) (node (node (lf 1155085) (lf 3375481) (lf 972886377069330468) (lf 1155085)) (node (lf 131403384971407) (lf 117657408552976) (lf 131403384971407) (lf 131403384971407)) (node (lf 53332287348809) (lf 8043744286519220420662) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023543) (lf 1062972119552196658) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 1080971123422527516) (lf 7969885250431186681906) (lf 14161207443)) (node (lf 1499317) (lf 8265006121918684200988) (lf 1499317) (lf 1499317)) (node (lf 15101305049) (lf 14630469704) (lf 15101305049) (lf 15101305049)) (node (lf 139105067245789) (lf 7969624018563054534664) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506572230797) (lf 1008913531397734458) (lf 121506572230797) (lf 121506572230797)) (node (lf 680003) (lf 8265006130714777223212) (lf 680003) (lf 680003)) (node (lf 8121032805) (lf 860278797419986952) (lf 8121032805) (lf 8121032805)) (node (lf 3178765) (lf 7969939270536971042824) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3227987) (lf 8560172037099036901396) (lf 1409392645)) (node (lf 162734700544008) (lf 774698305577123856) (lf 162734700544008) (lf 162734700544008)) (node (lf 13893197967) (lf 8855274923874838855732) (lf 13893197967) (lf 13893197967)) (node (lf 1974511) (lf 122608834625572) (lf 1974511) (lf 1974511))) (node (node (lf 10537279629) (lf 734172510832263184) (lf 1099005860212703268) (lf 10537279629)) (node (lf 131954281644176) (lf 6715389547731715719196) (lf 131954281644176) (lf 131954281644176)) (node (lf 104576584825608357357961290) (lf 1116994970222919738) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 70926621122665) (lf 1099000917779185732) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12147990677) (lf 981891932693938220) (lf 7969903274725300846660) (lf 12147990677)) (node (lf 138001260109979) (lf 119857237147676) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876131) (lf 117661569302606) (lf 1876131) (lf 1876131)) (node (lf 974959) (lf 801715503818375176) (lf 974959) (lf 974959))) (node (node (lf 188431) (lf 1080969474624847936) (lf 188431) (lf 188431)) (node (lf 47834057990151) (lf 117659287601196) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742763) (lf 990896930509520904) (lf 7315742763) (lf 7315742763)) (node (lf 3522845) (lf 9002677717688710758412) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764917767) (lf 3408225) (lf 765703198936973348) (lf 4764917767)) (node (lf 8633859947400709554314) (lf 7600869285471334072336) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 50033618214931) (lf 1135006070465953844) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846332147) (lf 860285396503117862) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956875) (lf 13087408144) (lf 9002812839971183280166) (lf 9731956875)) (node (lf 8929061901273753084066) (lf 8264925057125391384604) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1810525) (lf 963875879145504832) (lf 1810525) (lf 1810525)) (node (lf 136905641238745) (lf 1099000918181838922) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1777815) (lf 819754099167117364) (lf 8560262136579375169606) (lf 1777815)) (node (lf 8389091357) (lf 6641611587432091074604) (lf 8389091357) (lf 8389091357)) (node (lf 7047258149) (lf 138553095848026) (lf 7047258149) (lf 7047258149)) (node (lf 9445859000902036996286) (lf 8560036922513145774088) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1318945) (lf 1080977171206242382) (lf 1318945) (lf 1318945)) (node (lf 48933166964745) (lf 9150666019036560490540) (lf 48933166964745) (lf 48933166964745)) (node (lf 13429734148749317144620) (lf 860285394758287372) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3244331) (lf 8117315066942334484492) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79174032212100) (lf 3309933) (lf 1062942977795899428) (lf 79174032212100)) (node (lf 130303739125901) (lf 864770298124697616) (lf 130303739125901) (lf 130303739125901)) (node (lf 103367511432038939215151174) (lf 9298167918430513791028) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13724918087124272316468) (lf 882810541734133802) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 9731940489) (lf 819744752848519196) (lf 7305793452179133595690) (lf 9731940489)) (node (lf 16443154611) (lf 819740898920677404) (lf 16443154611) (lf 16443154611)) (node (lf 1826911) (lf 138551351017536) (lf 1826911) (lf 1826911)) (node (lf 16980598971) (lf 1099000919121363032) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698127515) (lf 981884785264377910) (lf 9003056061838852423768) (lf 14698127515)) (node (lf 532543) (lf 6863008545114027376684) (lf 532543) (lf 532543)) (node (lf 7986815079) (lf 9298239996915272777818) (lf 7986815079) (lf 7986815079)) (node (lf 17249018097) (lf 7969876220142187741192) (lf 17249018097) (lf 17249018097))) (node (node (lf 303139) (lf 16912769148) (lf 303139) (lf 303139)) (node (lf 14698537163) (lf 8855301942174068244526) (lf 14698537163) (lf 14698537163)) (node (lf 15906676909) (lf 1099000914021089292) (lf 15906676909) (lf 15906676909)) (node (lf 3359035) (lf 8560181039900245147660) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 8707908114877520871436) (lf 155653)) (node (lf 1400995) (lf 1135026963804553306) (lf 1400995) (lf 1400995)) (node (lf 1810635) (lf 7896134300734210031662) (lf 1810635) (lf 1810635)) (node (lf 7584211047) (lf 860280997248581652) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033517067) (lf 3441009) (lf 1044932977064558628) (lf 5033517067)) (node (lf 11142328850567594852390) (lf 8855301925681393827856) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119311441748119) (lf 7600923349557583544374) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664576181) (lf 1044940128319766570) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1204243) (lf 864776894858919964) (lf 8560199070791429079082) (lf 1204243)) (node (lf 65424633258023) (lf 7600896313666168111132) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843423) (lf 9150593972437638709312) (lf 1843423) (lf 1843423)) (node (lf 16846119099) (lf 1062977068226936936) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698373275) (lf 102265520717882) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 7084387488397454164012) (lf 1564859) (lf 1564859)) (node (lf 16577798375) (lf 9298276037806919712880) (lf 16577798375) (lf 16577798375)) (node (lf 3162371) (lf 7453376393276635529224) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3457353) (lf 8560036929110215540756) (lf 1204363)) (node (lf 127005338427527) (lf 85771570872336) (lf 127005338427527) (lf 127005338427527)) (node (lf 14832672909) (lf 7084369478396991160372) (lf 14832672909) (lf 14832672909)) (node (lf 8855513644349823500462) (lf 1098983322371915796) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 80999653353768227677749252) (lf 3539321) (lf 1044946171204288548) (lf 80999653353768227677749252)) (node (lf 12953444497) (lf 138548129792016) (lf 12953444497) (lf 12953444497)) (node (lf 1549304248956297288) (lf 9150593966940080570422) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 16712130791) (lf 1004413780731969604) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 819749701120606252) (lf 8560262125584258891826) (lf 1220629)) (node (lf 1581237) (lf 10469572636) (lf 1581237) (lf 1581237)) (node (lf 942181) (lf 981902372551442504) (lf 942181) (lf 942181)) (node (lf 139104664527069) (lf 6124985639985762959368) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 720662262378037388) (lf 105564055601216) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1613893) (lf 11543314476) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487820872) (lf 1004400582565707784) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3375377) (lf 9002983960264349253640) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630814725) (lf 3473751) (lf 8560199058696801173524) (lf 4630814725)) (node (lf 90068884532267570048622626) (lf 9150359758868735950864) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1843407) (lf 7896071253637961613364) (lf 1843407) (lf 1843407)) (node (lf 17248952553) (lf 118760074313764) (lf 17248952553) (lf 17248952553))) (node (node (lf 11611119757) (lf 878300893047848976) (lf 7748398214159633039398) (lf 11611119757)) (node (lf 32439284424723) (lf 8043555121041219354652) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510733439131) (lf 123157785346106) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872496543863466164312) (lf 1044943978019749958) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1237139) (lf 1116987276527599660) (lf 8560235113882099269700) (lf 1237139)) (node (lf 1126004372998013082) (lf 8265105201110486532124) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990891) (lf 8043744299713359953998) (lf 1990891) (lf 1990891)) (node (lf 2105567) (lf 972852292208590856) (lf 2105567) (lf 2105567))) (node (node (lf 1564833) (lf 117658683621448) (lf 1564833) (lf 1564833)) (node (lf 127008023109831) (lf 138550008840236) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846266603) (lf 1062972116733624328) (lf 16846266603) (lf 16846266603)) (node (lf 3178789) (lf 891789696731217932) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355786375) (lf 3539297) (lf 990883183660941348) (lf 13355786375)) (node (lf 24741897609229) (lf 8855247882485865283600) (lf 24741897609229) (lf 24741897609229)) (node (lf 133605092909203) (lf 117659824472116) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315731) (lf 909832139229970470) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222791) (lf 1080953530431176720) (lf 9002893904764476096550) (lf 11745222791)) (node (lf 3557187621) (lf 6862999529118679597084) (lf 3557187621) (lf 3557187621)) (node (lf 1567320846287716380) (lf 113262583201856) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 17249018073) (lf 1044957723190165586) (lf 17249018073) (lf 17249018073))) (node (node (lf 1777813) (lf 1008905283517022260) (lf 9003056051943247773766) (lf 1777813)) (node (lf 8389140525) (lf 7895990184446622285868) (lf 8389140525) (lf 8389140525)) (node (lf 7852564517) (lf 138554572243056) (lf 7852564517) (lf 7852564517)) (node (lf 8658067521) (lf 7305676339897124077576) (lf 8658067521) (lf 8658067521))) (node (node (lf 6509830161) (lf 14362632278) (lf 6509830161) (lf 6509830161)) (node (lf 57730333745161) (lf 810743595270570030) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175177963) (lf 909832137485139980) (lf 16175177963) (lf 16175177963)) (node (lf 3457327) (lf 7969759128750899150860) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 155659) (lf 3522881) (lf 765693303332306964) (lf 155659)) (node (lf 6778363941) (lf 1117015865977405536) (lf 6778363941) (lf 6778363941)) (node (lf 15906463941) (lf 117659421818926) (lf 15906463941) (lf 15906463941)) (node (lf 7449960495) (lf 882810540257738772) (lf 7449960495) (lf 7449960495))) (node (node (lf 13624254603) (lf 3539313) (lf 945863679390810148) (lf 13624254603)) (node (lf 11745452199) (lf 963849490866438160) (lf 11745452199) (lf 11745452199)) (node (lf 118211661586583) (lf 12214403126) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664461493) (lf 1004411580500721714) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5570256915) (lf 927848736091652124) (lf 8707854088174666743850) (lf 5570256915)) (node (lf 12282388647) (lf 9150422815860589019164) (lf 12282388647) (lf 12282388647)) (node (lf 1843297) (lf 9298276011418640646208) (lf 1843297) (lf 1843297)) (node (lf 8658067565) (lf 1099008064269221996) (lf 8658067565) (lf 8658067565))) (node (node (lf 1946329101) (lf 12483584058) (lf 1946329101) (lf 1946329101)) (node (lf 1441222253865320480) (lf 8855274919476792344620) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16040911015) (lf 127558314950719) (lf 16040911015) (lf 16040911015)) (node (lf 3260675) (lf 8560181037701221892104) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597587) (lf 3260747) (lf 7305712375291212873748) (lf 1597587)) (node (lf 1035927981061849222) (lf 8855139796094808195088) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 8264961099116549947444) (lf 1695823) (lf 1695823)) (node (lf 1657386792662171752) (lf 105014769303588) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9887652997286160605188) (lf 3416479) (lf 1044953867785797668) (lf 9887652997286160605188)) (node (lf 16174653585) (lf 8855446040869469945872) (lf 16174653585) (lf 16174653585)) (node (lf 16711950553) (lf 8265006138411358617658) (lf 16711950553) (lf 16711950553)) (node (lf 16577880247) (lf 990899682979577924) (lf 16577880247) (lf 16577880247))) (node (node (lf 1243022085866012676) (lf 94568939323436) (lf 9003056040948131495986) (lf 1243022085866012676)) (node (lf 136352328237236) (lf 1080949679992668188) (lf 136352328237236) (lf 136352328237236)) (node (lf 942187) (lf 1008926169741606984) (lf 942187) (lf 942187)) (node (lf 1153060609606910172) (lf 7453151213295266594824) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 990878240020267148) (lf 12886237248) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953940559313576148996) (lf 1116987273641525292) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1117024664621465828) (lf 1004411577682149384) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522833) (lf 9003056017858387312648) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 8560262109091584475156) (lf 10000375941)) (node (lf 96218878664843) (lf 7895990169053459496976) (lf 96218878664843) (lf 96218878664843)) (node (lf 15101190289) (lf 9298023803242437673012) (lf 15101190289) (lf 15101190289)) (node (lf 1990771) (lf 127556167467044) (lf 1990771) (lf 1990771))) (node (node (lf 1140973575) (lf 878304191582781456) (lf 9002776811174164250662) (lf 1140973575)) (node (lf 92487031319406406334308386) (lf 9297933718055750565916) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 138003407855771) (lf 8265123232001670463546) (lf 138003407855771) (lf 138003407855771)) (node (lf 16712130805) (lf 1004418179181199434) (lf 16712130805) (lf 16712130805))) (node (node (lf 14429642899) (lf 878304193596047406) (lf 9002983993249698086980) (lf 14429642899)) (node (lf 4362559517) (lf 9150566931048665137180) (lf 4362559517) (lf 4362559517)) (node (lf 1990819) (lf 119861129461846) (lf 1990819) (lf 1990819)) (node (lf 2056415) (lf 1098953083654012936) (lf 2056415) (lf 2056415))) (node (node (lf 1564827) (lf 131952334995528) (lf 1564827) (lf 1564827)) (node (lf 1035941177349128326) (lf 9150548925446248644652) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846250187) (lf 1004384090159480844) (lf 16846250187) (lf 16846250187)) (node (lf 3326245) (lf 1044912086343516172) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355901063) (lf 3309923) (lf 882798990016725028) (lf 13355901063)) (node (lf 59926403964941) (lf 9297978747454954586128) (lf 59926403964941) (lf 59926403964941)) (node (lf 1089990970752647314) (lf 136351522422836) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2007157) (lf 1004421475300212774) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 1134996725959720976) (lf 8560280133385698639910) (lf 1187857)) (node (lf 64324987412517) (lf 98966515908636) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832853149) (lf 9150512907644345892928) (lf 14832853149) (lf 14832853149)) (node (lf 8389615707) (lf 990910678095855704) (lf 8389615707) (lf 8389615707))) (node (node (lf 1777801) (lf 1135006073083625524) (lf 8560262143176444936274) (lf 1777801)) (node (lf 8389042205) (lf 810742495758942252) (lf 8389042205) (lf 8389042205)) (node (lf 15638241477) (lf 9150593984532266614870) (lf 15638241477) (lf 15638241477)) (node (lf 8657969249) (lf 7231925392399170682888) (lf 8657969249) (lf 8657969249))) (node (node (lf 12953329821) (lf 15033172003) (lf 12953329821) (lf 12953329821)) (node (lf 12101532535098123517960) (lf 7084387489496965791790) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 139104396091621) (lf 972882532268441612) (lf 139104396091621) (lf 139104396091621)) (node (lf 3227955) (lf 9002812825677532119052) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 909808493555646484) (lf 1138821)) (node (lf 1368103) (lf 1135039058432458864) (lf 1368103) (lf 1368103)) (node (lf 15906463885) (lf 138550143057966) (lf 15906463885) (lf 15906463885)) (node (lf 16175194343) (lf 1004418175557320724) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624369291) (lf 3309941) (lf 1062957271447273508) (lf 13624369291)) (node (lf 16040452263) (lf 113259361976336) (lf 16040452263) (lf 16040452263)) (node (lf 9076798002144061472918) (lf 117659958689846) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1117027414004498612) (lf 1004421476105519154) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12013707411) (lf 1008895937198424092) (lf 7969876243231931924530) (lf 12013707411)) (node (lf 16577388711) (lf 105563585773596) (lf 16577388711) (lf 16577388711)) (node (lf 106390194929471084095537184) (lf 1008919572671742024) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8389501021) (lf 6272523563778688778248) (lf 8389501021) (lf 8389501021))) (node (node (lf 85837127537679366701088780) (lf 981886984287633466) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 565315) (lf 7600923344060025405484) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 1004384089891045384) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326211) (lf 8560199052099731406856) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 7305793440084505690132) (lf 1409359877)) (node (lf 7046750217) (lf 6715389541134645952528) (lf 7046750217) (lf 7046750217)) (node (lf 12322920488879339913230) (lf 837768491569725492) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 132507192107241) (lf 107764957872164) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11610988683) (lf 3539327) (lf 1062970465587003428) (lf 11610988683)) (node (lf 131953073684624) (lf 9298275985030361579536) (lf 131953073684624) (lf 131953073684624)) (node (lf 67626206978131) (lf 927843783054786618) (lf 67626206978131) (lf 67626206978131)) (node (lf 9150697582724241866934) (lf 1062957277017636932) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12147925139) (lf 13087637548) (lf 8560181070686570725444) (lf 12147925139)) (node (lf 94905178124557991190806554) (lf 7896134290838605381660) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1925349) (lf 1117015860944044104) (lf 1925349) (lf 1925349)) (node (lf 1056887) (lf 9002677715489687502856) (lf 1056887) (lf 1056887))) (node (node (lf 270351) (lf 1008911876090232867) (lf 270351) (lf 270351)) (node (lf 1630279) (lf 8265069181109560524844) (lf 1630279) (lf 1630279)) (node (lf 136355549880548) (lf 1004418174752014344) (lf 136355549880548) (lf 136355549880548)) (node (lf 3293461) (lf 7231790286609372577804) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1105927) (lf 3244381) (lf 8707908119275567382548) (lf 1105927)) (node (lf 129205167055019) (lf 6715425569931664982032) (lf 129205167055019) (lf 129205167055019)) (node (lf 131956429406352) (lf 981883680853655604) (lf 131956429406352) (lf 131956429406352)) (node (lf 8255332403) (lf 134153237332004) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301723147) (lf 107212047974416) (lf 8117369124431514189862) (lf 5301723147)) (node (lf 133603213615283) (lf 7600842270470639566876) (lf 133603213615283) (lf 133603213615283)) (node (lf 9224371956933029675162) (lf 9298276008120105762874) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283625) (lf 1044946177043005514) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14563860629) (lf 1008913530592428078) (lf 9003056050843736145988) (lf 14563860629)) (node (lf 8389091381) (lf 9150666010240467468316) (lf 8389091381) (lf 8389091381)) (node (lf 7315726437) (lf 138552827412566) (lf 7315726437) (lf 7315726437)) (node (lf 2023615) (lf 7453232278088559411208) (lf 2023615) (lf 2023615))) (node (node (lf 1826967) (lf 13826023502) (lf 1826967) (lf 1826967)) (node (lf 57729259987013) (lf 8855446056262632734764) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 1004393985764278284) (lf 1941613) (lf 1941613)) (node (lf 3506473) (lf 6567788564747913576460) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1140924423) (lf 3178861) (lf 972870983906312228) (lf 1140924423)) (node (lf 7315234829) (lf 8043618164838932889616) (lf 7315234829) (lf 7315234829)) (node (lf 65426915254355) (lf 9298122882434240004148) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727597867061) (lf 1062954526560845862) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1224996691971784712) (lf 878297595318222876) (lf 9003056034351061729318) (lf 1224996691971784712)) (node (lf 7852171285) (lf 9297969746852769595420) (lf 7852171285) (lf 7852171285)) (node (lf 139103322218653) (lf 123158187999296) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599027) (lf 1062968272133914712) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361555) (lf 864791194952532022) (lf 8707854113463434182744) (lf 10537361555)) (node (lf 11658900732827557789724) (lf 8264952087519248678956) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 1099008067021611204) (lf 9150593986731289870426) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 17249050865) (lf 9002812823478508863496) (lf 17249050865) (lf 17249050865))) (node (node (lf 1843361) (lf 16643981347) (lf 1843361) (lf 1843361)) (node (lf 12175328513094792527882) (lf 864786790799114286) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177901) (lf 1044957718492545036) (lf 16175177901) (lf 16175177901)) (node (lf 3424567) (lf 8560172032700990390284) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 1062930883167944724) (lf 1138823)) (node (lf 30239724199943) (lf 6862891436130552741904) (lf 30239724199943) (lf 30239724199943)) (node (lf 1941725) (lf 9150593962542034059310) (lf 1941725) (lf 1941725)) (node (lf 16040943791) (lf 1044940126843371540) (lf 16040943791) (lf 16040943791))) (node (node (lf 15944059559947) (lf 3424633) (lf 1044943972181000228) (lf 15944059559947)) (node (lf 8781505959233624260750) (lf 119856431841296) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 66526963769431) (lf 8265105215404137693238) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147479) (lf 1098983324385181746) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 1116982328255512604) (lf 8560181060790966075442) (lf 12013756563)) (node (lf 16711606453) (lf 8855301932278463594524) (lf 16711606453) (lf 16711606453)) (node (lf 17248821465) (lf 15033172040) (lf 17248821465) (lf 17248821465)) (node (lf 139105067180253) (lf 8117197971152999383048) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88521223348365) (lf 1080966176089964602) (lf 88521223348365) (lf 88521223348365)) (node (lf 1614019) (lf 8855301941074556616748) (lf 1614019) (lf 1614019)) (node (lf 66528037642313) (lf 1004393985495842824) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244301) (lf 8560235080896750436360) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3277139) (lf 9002893894868871446548) (lf 2483134469)) (node (lf 162734700527624) (lf 94567664025616) (lf 162734700527624) (lf 162734700527624)) (node (lf 16040714439) (lf 9297996781644673400884) (lf 16040714439) (lf 16040714439)) (node (lf 16175177961) (lf 111063492804644) (lf 16175177961) (lf 16175177961))) (node (node (lf 11611021453) (lf 878287698908119056) (lf 1099008059235991588) (lf 11611021453)) (node (lf 1466419) (lf 6862963500321660567580) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 1135009369000837178) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528306077785) (lf 1004413780866187334) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12147925125) (lf 1008900885470511148) (lf 8560199085085080240196) (lf 12147925125)) (node (lf 138001260044443) (lf 123155772080156) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925351) (lf 123159127523406) (lf 1925351) (lf 1925351)) (node (lf 115457138689183988937637950) (lf 882780298319003656) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86441664369572614215221262) (lf 1116998271643877440) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98530627489893313900199942) (lf 119858310889516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960523) (lf 1004423672310235144) (lf 7449960523) (lf 7449960523)) (node (lf 3408159) (lf 747674506507878412) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4765048839) (lf 3440993) (lf 801731996492808228) (lf 4765048839)) (node (lf 8633913990596238000266) (lf 98965710602256) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 63228026183699) (lf 113261777895476) (lf 63228026183699) (lf 63228026183699)) (node (lf 16443662547) (lf 1004400584578973734) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956871) (lf 963859940119330832) (lf 7969876236634862157862) (lf 9731956871)) (node (lf 8929043885775664726162) (lf 8855220867485170778140) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 68725987057755) (lf 1008911876090298432) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712114409) (lf 972892981051457618) (lf 16712114409) (lf 16712114409))) (node (node (lf 1319061) (lf 837768497676632116) (lf 8707836089169320017990) (lf 1319061)) (node (lf 4362510381) (lf 6715398563727063498796) (lf 4362510381) (lf 4362510381)) (node (lf 7852630117) (lf 131956428636256) (lf 7852630117) (lf 7852630117)) (node (lf 2105473) (lf 8707610875103090622472) (lf 2105473) (lf 2105473))) (node (node (lf 2214830097) (lf 1080977173353726030) (lf 2214830097) (lf 2214830097)) (node (lf 57729259986953) (lf 9298276000423524368428) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788193594314407980) (lf 1004400582834143244) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3260715) (lf 8560036924712169029644) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1138699) (lf 3342701) (lf 882803388063301668) (lf 1138699)) (node (lf 15906218125) (lf 7600923328666862616592) (lf 15906218125) (lf 15906218125)) (node (lf 103367511432038939215151126) (lf 7084387493895012302902) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724936101522781798452) (lf 1004411579963850794) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9731940489) (lf 878301993364799516) (lf 7969876238833885413418) (lf 9731940489)) (node (lf 134702322573461) (lf 100066027552796) (lf 134702322573461) (lf 134702322573461)) (node (lf 794719) (lf 8265105220901695832128) (lf 794719) (lf 794719)) (node (lf 16846315739) (lf 1044956072647655516) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627475) (lf 1008913531129298998) (lf 9003056064037875679324) (lf 12550627475)) (node (lf 516155) (lf 7084369473998944649260) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 9298276025712291807322) (lf 7047274567) (lf 7047274567)) (node (lf 17249018081) (lf 8117450172732132589576) (lf 17249018081) (lf 17249018081))) (node (node (lf 319523) (lf 16913031292) (lf 319523) (lf 319523)) (node (lf 15772377291) (lf 9298023799943902789678) (lf 15772377291) (lf 15772377291)) (node (lf 16980484269) (lf 105013292859412) (lf 16980484269) (lf 16980484269)) (node (lf 3244349) (lf 8560235083095773691916) (lf 3244349) (lf 3244349)))))) (node (node (node (node (node (lf 286725) (lf 3440961) (lf 9003056020057410568204) (lf 286725)) (node (lf 1466531) (lf 1080987068958376032) (lf 1466531) (lf 1466531)) (node (lf 1941707) (lf 8265069182209072152622) (lf 1941707) (lf 1941707)) (node (lf 7584211023) (lf 1004396185324437524) (lf 7584211023) (lf 7584211023))) (node (node (lf 9597722763) (lf 3457393) (lf 1098976173398310948) (lf 9597722763)) (node (lf 11142328850567594852366) (lf 9150449830861283524624) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804250415303) (lf 105565330604086) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104933028069) (lf 1062954526829281322) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3422724115) (lf 89620667236380) (lf 8117540263416377835562) (lf 3422724115)) (node (lf 11437512784544503578662) (lf 102265050841116) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1827035) (lf 9298167925027583557696) (lf 1827035) (lf 1827035)) (node (lf 9298289549712696230074) (lf 1062977070374420584) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8043618171440365453450) (lf 107214866546746) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564855) (lf 837764093523214380) (lf 1564855) (lf 1564855)) (node (lf 15638257863) (lf 122605479125012) (lf 15638257863) (lf 15638257863)) (node (lf 3187075) (lf 7748524298456525225992) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 3490121) (lf 9002758786880050085908) (lf 1335435)) (node (lf 819750800901554310) (lf 7895909104260166680592) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15906414733) (lf 819754093060210740) (lf 15906414733) (lf 15906414733)) (node (lf 1974385) (lf 1099000914557960212) (lf 1974385) (lf 1974385))) (node (node (lf 9887652990688889487364) (lf 3187075) (lf 972892974139195428) (lf 9887652990688889487364)) (node (lf 16174817455) (lf 8265105194513416765456) (lf 16174817455) (lf 16174817455)) (node (lf 136904298930391) (lf 9150666024534118629430) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130775) (lf 945863686705791044) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182836931262867980292) (lf 837764099630121004) (lf 9002983983354093436978) (lf 10182836931262867980292)) (node (lf 16711688373) (lf 963856087936204828) (lf 16711688373) (lf 16711688373)) (node (lf 827459) (lf 1008923970718318664) (lf 827459) (lf 827459)) (node (lf 9445872513900345131228) (lf 6567707497755597504520) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8117288054694580748428) (lf 107215269199936) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1459221259681833026) (lf 963864884029227052) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 136905372803303) (lf 882810539452432392) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440913) (lf 8560280116893024223240) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9463472261) (lf 3490135) (lf 9002920916466635718676) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 9297933711458680799248) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1974479) (lf 8043645206227906461748) (lf 1974479) (lf 1974479)) (node (lf 17248952553) (lf 122610042732580) (lf 17248952553) (lf 17248952553))) (node (node (lf 6346382602072256233604) (lf 819744752043212816) (lf 8117333095634495160358) (lf 6346382602072256233604)) (node (lf 63225878470707) (lf 8264916049926136627228) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003542139083) (lf 131953878499386) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710259417176) (lf 1044957722384859206) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 1237127) (lf 1116999921515298860) (lf 8117540277710028996676) (lf 1237127)) (node (lf 9224227823600260169882) (lf 9150548916650155622428) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925315) (lf 8265105228598277226574) (lf 1925315) (lf 1925315)) (node (lf 2105535) (lf 990866690986508296) (lf 2105535) (lf 2105535))) (node (node (lf 1826977) (lf 117660831105096) (lf 1826977) (lf 1826977)) (node (lf 118211393151111) (lf 8043744281021662281772) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906726091) (lf 1098983321566609416) (lf 15906726091) (lf 15906726091)) (node (lf 3227941) (lf 945832893064970252) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 3162467) (lf 1062940778772611108) (lf 11208351879)) (node (lf 59926403964965) (lf 9297969740255699828752) (lf 59926403964965) (lf 59926403964965)) (node (lf 1089990970954113218) (lf 119858847760436) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315699) (lf 1004413778718703654) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706439) (lf 1080971122617221136) (lf 8707773021182350671910) (lf 13892706439)) (node (lf 3557187605) (lf 7084360458003596869660) (lf 3557187605) (lf 3557187605)) (node (lf 15101305051) (lf 7896134310629814681664) (lf 15101305051) (lf 15101305051)) (node (lf 16712016089) (lf 1062972121699680338) (lf 16712016089) (lf 16712016089))) (node (node (lf 1319049) (lf 1008913530995081268) (lf 8560262138778398425162) (lf 1319049)) (node (lf 8389140509) (lf 6715425585324827770924) (lf 8389140509) (lf 8389140509)) (node (lf 6778560549) (lf 138555109113976) (lf 6778560549) (lf 6778560549)) (node (lf 8658034801) (lf 7453250292487068925960) (lf 8658034801) (lf 8658034801))) (node (node (lf 6510092321) (lf 14362894422) (lf 6510092321) (lf 6510092321)) (node (lf 12101532535098123534404) (lf 98967723868206) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16980484331) (lf 1004413776973873164) (lf 16980484331) (lf 16980484331)) (node (lf 3506479) (lf 8560054939110678544396) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 286739) (lf 3547567) (lf 801722100888141844) (lf 286739)) (node (lf 3557072901) (lf 1135030262339436640) (lf 3557072901) (lf 3557072901)) (node (lf 13624713357) (lf 123156980039726) (lf 13624713357) (lf 13624713357)) (node (lf 7449927759) (lf 1004410478975811604) (lf 7449927759) (lf 7449927759))) (node (node (lf 11476787339) (lf 3178869) (lf 972885277557686308) (lf 11476787339)) (node (lf 11745452175) (lf 1008885487811231760) (lf 11745452175) (lf 11745452175)) (node (lf 9076798002144061571270) (lf 963870381587365942) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135043461982863588) (lf 1004413779524010034) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5570453523) (lf 10940022812) (lf 8707908131370195288106) (lf 5570453523)) (node (lf 12282388631) (lf 9297996768450533867548) (lf 12282388631) (lf 12282388631)) (node (lf 53332555800609) (lf 13825065032) (lf 53332555800609) (lf 53332555800609)) (node (lf 68727329366109) (lf 5460866824533992112136) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129237020685) (lf 13087752250) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581217) (lf 9150422824656682041388) (lf 1581217) (lf 1581217)) (node (lf 16577781959) (lf 860264503768612872) (lf 16577781959) (lf 16577781959)) (node (lf 3285391) (lf 8707754990291166740488) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 3293515) (lf 7969795161945964691476) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 9150287701274697891856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 61028197556295) (lf 8855256909476329340980) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395039200723052) (lf 122606955348004) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 86321394720907) (lf 3359103) (lf 1062968266563715108) (lf 86321394720907)) (node (lf 16174817425) (lf 9150593946049359642640) (lf 16174817425) (lf 16174817425)) (node (lf 136354476007638) (lf 8855301948771138011194) (lf 136354476007638) (lf 136354476007638)) (node (lf 16577781975) (lf 1004423676336767044) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182836931262867980292) (lf 107213927022636) (lf 9003074055346641010738) (lf 10182836931262867980292)) (node (lf 1531963) (lf 1116978477548503068) (lf 1531963) (lf 1531963)) (node (lf 942115) (lf 1080983764853276744) (lf 942115) (lf 942115)) (node (lf 1139548161054703836) (lf 8117233999950018412552) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 990879889489035404) (lf 13087801408) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1459221259480481796) (lf 1135001672419442732) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 131957033582820) (lf 909832137216704520) (lf 131957033582820) (lf 131957033582820)) (node (lf 3178773) (lf 9003074032256896827400) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 8707836061681529323540) (lf 13221601413)) (node (lf 129204361732267) (lf 8264925050528321617936) (lf 129204361732267) (lf 129204361732267)) (node (lf 1974497) (lf 927840484519903284) (lf 1974497) (lf 1974497)) (node (lf 7852679251) (lf 127558314950692) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154255887) (lf 864780748316999696) (lf 7231925408891845099558) (lf 3154255887)) (node (lf 92487031301390908245950482) (lf 6641611578635998052380) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003407790235) (lf 9150593969139103825978) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905775456473) (lf 972888583004946506) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14429642887) (lf 11678277678) (lf 8560280149878373056580) (lf 14429642887)) (node (lf 8389140539) (lf 8855446047466539712540) (lf 8389140539) (lf 8389140539)) (node (lf 1597603) (lf 123159664394326) (lf 1597603) (lf 1597603)) (node (lf 2056383) (lf 6272640657369000624136) (lf 2056383) (lf 2056383))) (node (node (lf 1826971) (lf 136350381572168) (lf 1826971) (lf 1826971)) (node (lf 1035945575395639430) (lf 8265123224305089069100) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250155) (lf 105012755988492) (lf 16846250155) (lf 16846250155)) (node (lf 3375401) (lf 1062926485121433612) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13356032135) (lf 3342691) (lf 891806189405683748) (lf 13356032135)) (node (lf 3020201997) (lf 7084387473004291375120) (lf 3020201997) (lf 3020201997)) (node (lf 8929206034056095482002) (lf 138550545711156) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867123) (lf 990896932522786854) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10035172900632860393480) (lf 1135014318145765392) (lf 8707854085975643488294) (lf 10035172900632860393480)) (node (lf 64324987412501) (lf 8043591149838238384156) (lf 64324987412501) (lf 64324987412501)) (node (lf 139103053766813) (lf 9298086860234290741312) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615675) (lf 1004423677678944344) (lf 8389615675) (lf 8389615675))) (node (node (lf 972865490509791368) (lf 1135014320561684532) (lf 8707836095766389784658) (lf 972865490509791368)) (node (lf 8388976669) (lf 7600869300864496861228) (lf 8388976669) (lf 8388976669)) (node (lf 16443613413) (lf 9298167937122211463254) (lf 16443613413) (lf 16443613413)) (node (lf 8657969217) (lf 7305712368694143107080) (lf 8657969217) (lf 8657969217))) (node (node (lf 15100813469) (lf 15033720928) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 837765193034842158) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 1004421473555382284) (lf 16175177957) (lf 16175177957)) (node (lf 3277107) (lf 7305793435686459179020) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 945837291111481364) (lf 1204357)) (node (lf 3691372583) (lf 6420169578360718196752) (lf 3691372583) (lf 3691372583)) (node (lf 1810629) (lf 8265105211006091182126) (lf 1810629) (lf 1810629)) (node (lf 16175194319) (lf 972882532805312532) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624500363) (lf 3342709) (lf 1098986069003108388) (lf 13624500363)) (node (lf 96218744414351) (lf 7896134284241535614992) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798001593970114710) (lf 123157516910646) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135041812513980596) (lf 1004423675128807474) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14161191059) (lf 1008913529384468508) (lf 8560172053591711318066) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 7896071240443822080028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450695200) (lf 1117005965339246664) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792889672658419804) (lf 7231754255613330292744) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 86322065875085) (lf 981891933633462330) (lf 86322065875085) (lf 86322065875085)) (node (lf 581699) (lf 105564659515436) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 105012487553032) (lf 1908841) (lf 1908841)) (node (lf 3211529) (lf 8707773004689676255240) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3490127) (lf 7969876226739257507860) (lf 2483101701)) (node (lf 7046733833) (lf 6862963493724590800912) (lf 7046733833) (lf 7046733833)) (node (lf 13893198023) (lf 102266661453876) (lf 13893198023) (lf 13893198023)) (node (lf 16175194349) (lf 122608700391460) (lf 16175194349) (lf 16175194349))) (node (node (lf 86321394720901) (lf 13086818339) (lf 1098999263142838308) (lf 86321394720901)) (node (lf 1080969475363537040) (lf 6420241642551826022428) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 67626206978123) (lf 1008908577555415098) (lf 67626206978123) (lf 67626206978123)) (node (lf 2039929) (lf 1062972120760156228) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626131) (lf 963864889196724268) (lf 8707755023276515573828) (lf 99516339626131)) (node (lf 102816351084699) (lf 9298086840443081441308) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 1135030259721961544) (lf 1990885) (lf 1990885)) (node (lf 1056879) (lf 747672307484622856) (lf 1056879) (lf 1056879))) (node (node (lf 221207) (lf 1008911880586788928) (lf 221207) (lf 221207)) (node (lf 47834058006599) (lf 9150512896649229615148) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925227) (lf 972882532000006152) (lf 1925227) (lf 1925227)) (node (lf 3326229) (lf 7969660049559096819724) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 9003056024455457079316) (lf 2617319431)) (node (lf 6862972516324592599178) (lf 7084360451406527102992) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1728595) (lf 1008905279020531764) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 134155384815652) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301723143) (lf 927831143100301328) (lf 8560090982201348735014) (lf 5301723143)) (node (lf 102816619585683) (lf 95667980976156) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029609626) (lf 927847081589669952) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956283609) (lf 1044957722653294666) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1237129) (lf 1080971124630487086) (lf 9003074065242245660740) (lf 1237129)) (node (lf 3959791645) (lf 9298239962830412316700) (lf 3959791645) (lf 3959791645)) (node (lf 7852597349) (lf 123159932829786) (lf 7852597349) (lf 7852597349)) (node (lf 1958111) (lf 7969741112153366380552) (lf 1958111) (lf 1958111))) (node (node (lf 1564815) (lf 981897981551394894) (lf 1564815) (lf 1564815)) (node (lf 40136939708425) (lf 9150593961442522431532) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930605) (lf 860280996711710732) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522857) (lf 7231871351402665394188) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4899086345) (lf 3244397) (lf 990885382684229668) (lf 4899086345)) (node (lf 11611234445) (lf 8264979093723850162192) (lf 11611234445) (lf 11611234445)) (node (lf 48934106587159) (lf 8265123228703135580212) (lf 48934106587159) (lf 48934106587159)) (node (lf 13724936103172250681444) (lf 1098983323579875366) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1224996691971768328) (lf 810737553593761820) (lf 8560090984400371990570) (lf 1224996691971768328)) (node (lf 64324987297813) (lf 6863008536317934354460) (lf 64324987297813) (lf 64324987297813)) (node (lf 16980353181) (lf 131954281152576) (lf 16980353181) (lf 16980353181)) (node (lf 16980599019) (lf 1062972122102333528) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361547) (lf 107214598111286) (lf 9003002018643323879512) (lf 10537361547)) (node (lf 11658900736126092673052) (lf 8855247897879028072492) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 1892455) (lf 9298167939321234718810) (lf 1892455) (lf 1892455)) (node (lf 17249050849) (lf 7305793433487435923464) (lf 17249050849) (lf 17249050849))) (node (node (lf 15100813457) (lf 16644333688) (lf 15100813457) (lf 15100813457)) (node (lf 12175328519691862294538) (lf 105564793733166) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980484325) (lf 1062954524816015372) (lf 16980484325) (lf 16980484325)) (node (lf 3506487) (lf 8707745985290935238668) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204359) (lf 3260743) (lf 1098959680723779604) (lf 1204359)) (node (lf 56628540203047) (lf 7084252365015470014480) (lf 56628540203047) (lf 56628540203047)) (node (lf 1810573) (lf 9298167915131978907694) (lf 1810573) (lf 1810573)) (node (lf 16040911055) (lf 1044957719029415956) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944059559941) (lf 3449251) (lf 1062958370958917668) (lf 15944059559941)) (node (lf 12953444525) (lf 123154966773776) (lf 12953444525) (lf 12953444525)) (node (lf 66526426882121) (lf 8855401025763917086774) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147447) (lf 1099000916571226162) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 1116999920441557020) (lf 9002902918560800620594) (lf 14161240211)) (node (lf 1581239) (lf 9150449837458353291292) (lf 1581239) (lf 1581239)) (node (lf 15101272225) (lf 16107044936) (lf 15101272225) (lf 15101272225)) (node (lf 141304224719085) (lf 8559919828922833928200) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121506840682645) (lf 1080971125435793466) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630403) (lf 9150449846254446313516) (lf 1630403) (lf 1630403)) (node (lf 8121098345) (lf 860280996443275272) (lf 8121098345) (lf 8121098345)) (node (lf 3260685) (lf 8117540244724680163336) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630618117) (lf 3293523) (lf 7969885233938512265236) (lf 4630618117)) (node (lf 1400875) (lf 7895981161854204739600) (lf 1400875) (lf 1400875)) (node (lf 13893165199) (lf 864790089333997620) (lf 13893165199) (lf 13893165199)) (node (lf 16175177961) (lf 122609103093796) (lf 16175177961) (lf 16175177961))) (node (node (lf 95118293049477) (lf 774708755769425936) (lf 6567806593440074252326) (lf 95118293049477)) (node (lf 32439284441139) (lf 7084324429206577840156) (lf 32439284441139) (lf 32439284441139)) (node (lf 104576584825608357357895706) (lf 9298086856935755857978) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955258445950943320) (lf 1004418178912763974) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 810733704834072708) (lf 1008913530458210348) (lf 8707773037675025088580) (lf 810733704834072708)) (node (lf 855786745484361882) (lf 131951865233436) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990887) (lf 131955220676686) (lf 1990887) (lf 1990887)) (node (lf 2105595) (lf 891787497707962376) (lf 2105595) (lf 2105595))) (node (node (lf 1319067) (lf 1135012670153392192) (lf 1319067) (lf 1319067)) (node (lf 98531217785703672605851654) (lf 123156845821996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181262891) (lf 1044940126038065160) (lf 7181262891) (lf 7181262891)) (node (lf 3440927) (lf 765688905285795852) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597689991) (lf 3473761) (lf 882796790993436708) (lf 9597689991)) (node (lf 8633913991695749628042) (lf 7896017190651223769104) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12470512453668972421186) (lf 8265069185507607035956) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16443662515) (lf 882810541465698342) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745239183) (lf 963877532305375248) (lf 8117450189224807006246) (lf 11745239183)) (node (lf 8929061900174174208146) (lf 9150368772665060474908) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53332555816989) (lf 1080969471201968192) (lf 53332555816989) (lf 53332555816989)) (node (lf 16712114393) (lf 1004421478253002834) (lf 16712114393) (lf 16712114393))) (node (node (lf 14563942549) (lf 864790095440904244) (lf 9002983994349209714758) (lf 14563942549)) (node (lf 4362510365) (lf 6862972516317008347180) (lf 4362510365) (lf 4362510365)) (node (lf 7315693637) (lf 136354475212896) (lf 7315693637) (lf 7315693637)) (node (lf 8658067577) (lf 9002758780282980319240) (lf 8658067577) (lf 8658067577))) (node (node (lf 4362346525) (lf 1117005968225271886) (lf 4362346525) (lf 4362346525)) (node (lf 57730333745221) (lf 6715425586424339398702) (lf 57730333745221) (lf 57730333745221)) (node (lf 13429788191944845590572) (lf 882810539720867852) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3309867) (lf 8707610877302113878028) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1812045835) (lf 3285391) (lf 891810587452260388) (lf 1812045835)) (node (lf 129753983303820) (lf 105562780467216) (lf 129753983303820) (lf 129753983303820)) (node (lf 103367511432038939215052822) (lf 837769591081353270) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13724936103172250566708) (lf 909832139498405930) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1187981) (lf 837759151358033948) (lf 8560172049193664806954) (lf 1187981)) (node (lf 16443154581) (lf 8264961085922410414108) (lf 16443154581) (lf 16443154581)) (node (lf 778331) (lf 9298122889031309770816) (lf 778331) (lf 778331)) (node (lf 16846315707) (lf 1044957723861254236) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111123) (lf 1080971125167358006) (lf 9003074085033454960744) (lf 14698111123)) (node (lf 516151) (lf 100067101294636) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 9150666047623862812768) (lf 7047274535) (lf 7047274535)) (node (lf 17248952513) (lf 8560172030501967134728) (lf 17248952513) (lf 17248952513))) (node (node (lf 352291) (lf 1008923977362178134) (lf 352291) (lf 352291)) (node (lf 14698504331) (lf 11677532206) (lf 14698504331) (lf 14698504331)) (node (lf 9298240007368016167084) (lf 122605478903828) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3277117) (lf 8117540246923703418892) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 548869) (lf 3473729) (lf 9003074034455920082956) (lf 548869)) (node (lf 3557138469) (lf 1117015860944044067) (lf 3557138469) (lf 3557138469)) (node (lf 1663117) (lf 9150512897748741242926) (lf 1663117) (lf 1663117)) (node (lf 7584210991) (lf 860285395295158292) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403029131) (lf 3482023) (lf 891820483057057828) (lf 10403029131)) (node (lf 11142328850567594819598) (lf 9298023783451228373008) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119311441649815) (lf 8265006136212335362102) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104933028021) (lf 1062972119015325738) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5570207763) (lf 107212853280796) (lf 8560262121186212380714) (lf 5570207763)) (node (lf 11437512784544503578646) (lf 8264979100320919928860) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827031) (lf 9150666030031676768320) (lf 1827031) (lf 1827031)) (node (lf 2072701) (lf 1099005865245966440) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 927843788759089210) (lf 1286173) (lf 1286173)) (node (lf 1564847) (lf 102266124582956) (lf 1564847) (lf 1564847)) (node (lf 15638257831) (lf 14965792804) (lf 15638257831) (lf 15638257831)) (node (lf 3219847) (lf 7969885227341442498568) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597579) (lf 3162443) (lf 9002776801278559600660) (lf 1597579)) (node (lf 1035927981531652258) (lf 8043483056850111528976) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15906611341) (lf 100067638165556) (lf 15906611341) (lf 15906611341)) (node (lf 13577380161132323242088) (lf 105014500835364) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887652997286160605194) (lf 3219847) (lf 1044950569250865188) (lf 9887652997286160605194)) (node (lf 12953428113) (lf 8265123208911926280208) (lf 12953428113) (lf 12953428113)) (node (lf 15101272279) (lf 864793387868880954) (lf 15101272279) (lf 15101272279)) (node (lf 16712130743) (lf 1004418178778546244) (lf 16712130743) (lf 16712130743))) (node (node (lf 1243008891726479364) (lf 837764093187670060) (lf 9003001997752602951730) (lf 1243008891726479364)) (node (lf 2039989) (lf 981870486714122268) (lf 2039989) (lf 2039989)) (node (lf 876647) (lf 1117010363385823304) (lf 876647) (lf 876647)) (node (lf 1153060609606975724) (lf 7231790284410349322248) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 990879889489084564) (lf 927847087293972544) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1459205866317692932) (lf 1008900880974020652) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 136905372803301) (lf 1004410478170505224) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457297) (lf 9003001974662858768392) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000343173) (lf 3211609) (lf 9002956945263654748180) (lf 10000343173)) (node (lf 90068884532266470469812234) (lf 7084333429808762830864) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695889) (lf 8265006135112823734324) (lf 1695889) (lf 1695889)) (node (lf 1974505) (lf 120959097602084) (lf 1974505) (lf 1974505))) (node (node (lf 1171471) (lf 878301992559493136) (lf 8560054953404329705510) (lf 1171471)) (node (lf 63225878437907) (lf 8855211860285916020764) (lf 63225878437907) (lf 63225878437907)) (node (lf 138003542139035) (lf 136351925076026) (lf 138003542139035) (lf 138003542139035)) (node (lf 13872528070710125199448) (lf 1062972120894373958) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 1499287) (lf 1135001675037114412) (lf 8560262135479863541828) (lf 1499287)) (node (lf 4362559541) (lf 9298122869240100470812) (lf 4362559541) (lf 4362559541)) (node (lf 1925283) (lf 9298122896727891165262) (lf 1925283) (lf 1925283)) (node (lf 2056439) (lf 1044909887320260616) (lf 2056439) (lf 2056439))) (node (node (lf 1269911) (lf 119859854393416) (lf 1269911) (lf 1269911)) (node (lf 1035945575865442498) (lf 8265105209906579554348) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906726059) (lf 1099000913752653832) (lf 15906726059) (lf 15906726059)) (node (lf 3260709) (lf 972854491231846412) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355835527) (lf 3228003) (lf 1098969576328445988) (lf 13355835527)) (node (lf 3020251149) (lf 7084369458605781860368) (lf 3020251149) (lf 3020251149)) (node (lf 981902380672499858) (lf 123157382692916) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16309182643) (lf 945860936248999974) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892968591) (lf 1116982327450206224) (lf 8117540261217354580006) (lf 13892968591)) (node (lf 7852171315) (lf 810733699665920028) (lf 7852171315) (lf 7852171315)) (node (lf 139103322218715) (lf 8265069192104676802624) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445854497302812360920) (lf 1098993770618060882) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14563942537) (lf 1080962877555081268) (lf 8707854105766852788298) (lf 14563942537)) (node (lf 3557138461) (lf 6862999537914772619308) (lf 3557138461) (lf 3557138461)) (node (lf 15906709733) (lf 8265123247394833252438) (lf 15906709733) (lf 15906709733)) (node (lf 8658034785) (lf 8560054936911655288840) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319069) (lf 14631067738) (lf 1319069) (lf 1319069)) (node (lf 12101532526851584983048) (lf 8264952088618760306734) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 139104127639725) (lf 945860934504169484) (lf 139104127639725) (lf 139104127639725)) (node (lf 3522863) (lf 8707628891700623392780) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 882786895388770324) (lf 77978150488493595035746308)) (node (lf 6778429477) (lf 1117024659922944112) (lf 6778429477) (lf 6778429477)) (node (lf 15906611403) (lf 131953073193006) (lf 15906611403) (lf 15906611403)) (node (lf 7449731119) (lf 1004411578487455764) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624270987) (lf 3228021) (lf 990899676335603748) (lf 13624270987)) (node (lf 16040452267) (lf 1116971880478736400) (lf 16040452267) (lf 16040452267)) (node (lf 8191327264458147414166) (lf 1008906378532159542) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9298276040563618513076) (lf 1004418177570586674) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10134659219) (lf 13087506460) (lf 9003056036550084984874) (lf 10134659219)) (node (lf 16577388723) (lf 864776895194464284) (lf 16577388723) (lf 16577388723)) (node (lf 12987084341976450695256) (lf 963883575726948424) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8389566573) (lf 630578717038575624) (lf 8389566573) (lf 8389566573))) (node (node (lf 6241361941) (lf 963872585778118714) (lf 6241361941) (lf 6241361941)) (node (lf 2105537) (lf 9297996777246626889772) (lf 2105537) (lf 2105537)) (node (lf 16577781927) (lf 1004379691844468744) (lf 16577781927) (lf 16577781927)) (node (lf 3293443) (lf 9002902895471056437256) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3359055) (lf 8560090972305744085012) (lf 1089541)) (node (lf 2617548809) (lf 9297861653864642740240) (lf 2617548809) (lf 2617548809)) (node (lf 12322848423038629232654) (lf 9297978767246163886132) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1657395039200723048) (lf 105015306240036) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 95118293049483) (lf 3383707) (lf 1098997064119549988) (lf 95118293049483)) (node (lf 105564794618000) (lf 9298167898639304491024) (lf 105564794618000) (lf 105564794618000)) (node (lf 1794139) (lf 9150449853951027707962) (lf 1794139) (lf 1794139)) (node (lf 16577781943) (lf 1044942878508122180) (lf 16577781943) (lf 16577781943))) (node (node (lf 1243022086335799300) (lf 927836092177694764) (lf 7969885260326791331908) (lf 1243022086335799300)) (node (lf 3959840811) (lf 1134992876326420508) (lf 3959840811) (lf 3959840811)) (node (lf 106994141370981130044981282) (lf 1117012562409111624) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153060609204256988) (lf 8559955857719852957704) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 270363) (lf 963875884313002048) (lf 270363) (lf 270363)) (node (lf 15369543813) (lf 113261241024556) (lf 15369543813) (lf 15369543813)) (node (lf 136355080093924) (lf 1004413776705437704) (lf 136355080093924) (lf 136355080093924)) (node (lf 3227925) (lf 666609713080860684) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221666949) (lf 3473755) (lf 9002983966861419020308) (lf 13221666949)) (node (lf 102815948431499) (lf 9150368766067990708240) (lf 102815948431499) (lf 102815948431499)) (node (lf 1843345) (lf 12080185396) (lf 1843345) (lf 1843345)) (node (lf 7852679219) (lf 129755190755364) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301739535) (lf 864770297789153296) (lf 7453286337776762372134) (lf 5301739535)) (node (lf 92487031319405306755432466) (lf 6862972507520915324956) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9224371956933029675210) (lf 9298167921729048674362) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130793) (lf 1004421477716131914) (lf 16712130793) (lf 16712130793))) (node (node (lf 14429905047) (lf 13087653934) (lf 8707854102468317904964) (lf 14429905047)) (node (lf 3959857197) (lf 9150593952646429409308) (lf 3959857197) (lf 3959857197)) (node (lf 8929278100447367282850) (lf 131955757547606) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2023663) (lf 6567788562548890320904) (lf 2023663) (lf 2023663))) (node (node (lf 1237135) (lf 138549404860488) (lf 1237135) (lf 1237135)) (node (lf 8486466157489704943750) (lf 9150566939844758159404) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772246187) (lf 122604942032908) (lf 15772246187) (lf 15772246187)) (node (lf 3424553) (lf 1098955282677268492) (lf 3424553) (lf 3424553)))) (node (node (node (lf 7305658333200028598407) (lf 3211625) (lf 909820588183601188) (lf 7305658333200028598407)) (node (lf 7315234853) (lf 837748700360425488) (lf 7315234853) (lf 7315234853)) (node (lf 1761367) (lf 8265105214304626065460) (lf 1761367) (lf 1761367)) (node (lf 66528306159669) (lf 1004423674323501094) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1224988445433233416) (lf 774708756574732316) (lf 9003001991155533185062) (lf 1224988445433233416)) (node (lf 3557072917) (lf 8264952078723155656732) (lf 3557072917) (lf 3557072917)) (node (lf 16980386013) (lf 117660629778496) (lf 16980386013) (lf 16980386013)) (node (lf 8255332411) (lf 1044953873624399960) (lf 8255332411) (lf 8255332411))) (node (node (lf 1269787) (lf 837769597188259894) (lf 8707908153360427843666) (lf 1269787)) (node (lf 11658900736126495391788) (lf 98967589650476) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 15906676933) (lf 9298276023513268551766) (lf 15906676933) (lf 15906676933)) (node (lf 8657838145) (lf 7969795155348894924808) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319057) (lf 15033983072) (lf 1319057) (lf 1319057)) (node (lf 58829979639883) (lf 102266258800686) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980517101) (lf 1004423672578670604) (lf 16980517101) (lf 16980517101)) (node (lf 3309875) (lf 7969876222341210996748) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 972858889278357524) (lf 1335429)) (node (lf 3154436103) (lf 6641530507245635469328) (lf 3154436103) (lf 3154436103)) (node (lf 1941701) (lf 9150566940944269787182) (lf 1941701) (lf 1941701)) (node (lf 16175194287) (lf 1004421474092253204) (lf 16175194287) (lf 16175194287))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 909835981346619428) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 9298086833846011674640) (lf 131403384971431) (lf 131403384971431)) (node (lf 1777753) (lf 131953610063926) (lf 1777753) (lf 1777753)) (node (lf 1135043461982748852) (lf 1044940128856637490) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12013723795) (lf 1080953531236483100) (lf 9002893911361545863218) (lf 12013723795)) (node (lf 12953510069) (lf 8043645193033766928412) (lf 12953510069) (lf 12953510069)) (node (lf 12987084341976450662432) (lf 14362001480) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 139105067245805) (lf 7305541231908302716936) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121506572230805) (lf 1008908582051905594) (lf 121506572230805) (lf 121506572230805)) (node (lf 614467) (lf 7896071249239915102252) (lf 614467) (lf 614467)) (node (lf 7584161895) (lf 122604673597448) (lf 7584161895) (lf 7584161895)) (node (lf 3326217) (lf 9002920909869565952008) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3162451) (lf 8117450179329202356244) (lf 4630585349)) (node (lf 162734700544036) (lf 7084324422609508073488) (lf 162734700544036) (lf 162734700544036)) (node (lf 16040714443) (lf 8264979113515059462196) (lf 16040714443) (lf 16040714443)) (node (lf 16175194345) (lf 108864469516324) (lf 16175194345) (lf 16175194345))) (node (node (lf 95118293082253) (lf 1597475) (lf 1062977062656868388) (lf 95118293082253)) (node (lf 131954281660560) (lf 6641602571436743295004) (lf 131954281660560) (lf 131954281660560)) (node (lf 50033349713947) (lf 1080966172667084858) (lf 50033349713947) (lf 50033349713947)) (node (lf 66528440393833) (lf 1098986074036666436) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537312389) (lf 981879287706239020) (lf 9002902928456405270596) (lf 10537312389)) (node (lf 138001260109995) (lf 117658213859356) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876163) (lf 1135043453861691464) (lf 1876163) (lf 1876163)) (node (lf 1007727) (lf 765686706262540296) (lf 1007727) (lf 1007727))) (node (node (lf 221199) (lf 1008911876090257472) (lf 221199) (lf 221199)) (node (lf 56630687948871) (lf 9298086849239174463532) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742795) (lf 1004421473286946824) (lf 7315742795) (lf 7315742795)) (node (lf 3391773) (lf 8559955859918876213260) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3375457) (lf 9003074038853966594068) (lf 4764803079)) (node (lf 8633913991695816810658) (lf 810727102596153360) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 63228026216531) (lf 1080962874132201524) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577896691) (lf 860280998456541222) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301985295) (lf 927848735286345744) (lf 8707664934791293583398) (lf 5301985295)) (node (lf 6863008549520194945170) (lf 7895990175650529263644) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9224371956382669815962) (lf 12885491776) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018101) (lf 1062972121162809418) (lf 17249018101) (lf 17249018101))) (node (node (lf 14563860617) (lf 1116999921649516590) (lf 8560235114981610897478) (lf 14563860617)) (node (lf 8389091373) (lf 9298275991627431346204) (lf 8389091373) (lf 8389091373)) (node (lf 7047258181) (lf 136354072559706) (lf 7047258181) (lf 7047258181)) (node (lf 1958079) (lf 8117315064743311228936) (lf 1958079) (lf 1958079))) (node (node (lf 8191210140627507527822) (lf 1008919579315667022) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57730333745223) (lf 9298167914032467279916) (lf 57730333745223) (lf 57730333745223)) (node (lf 110016824881924623630630956) (lf 1004396184787566604) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3162411) (lf 7453232280287582666764) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740205138888510980100) (lf 3260781) (lf 1044928579017981988) (lf 9740205138888510980100)) (node (lf 15906218155) (lf 9297996761853464100880) (lf 15906218155) (lf 15906218155)) (node (lf 65426915254295) (lf 8855446060660679245876) (lf 65426915254295) (lf 65426915254295)) (node (lf 13724936103172250681396) (lf 1099000915765919782) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1187983) (lf 878300893853155356) (lf 9002812842170206535722) (lf 1187983)) (node (lf 12148170901) (lf 7084369465202851627036) (lf 12148170901) (lf 12148170901)) (node (lf 1135030266232520860) (lf 136352327729216) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599003) (lf 1098997069152944216) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550643867) (lf 13087719478) (lf 8707908156658962727000) (lf 12550643867)) (node (lf 1564735) (lf 9297969755648862617644) (lf 1564735) (lf 1564735)) (node (lf 7449944167) (lf 9150666044325327929434) (lf 7449944167) (lf 7449944167)) (node (lf 17249050817) (lf 7453367386077380771848) (lf 17249050817) (lf 17249050817))) (node (node (lf 15101075617) (lf 16644595832) (lf 15101075617) (lf 15101075617)) (node (lf 99740291233317385788735498) (lf 8265006131814288850990) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104127590573) (lf 1098983321835044876) (lf 139104127590573) (lf 139104127590573)) (node (lf 3522871) (lf 7969885229540465754124) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335431) (lf 3375433) (lf 6567788569145960087572) (lf 1335431)) (node (lf 56628540137479) (lf 702640711539064848) (lf 56628540137479) (lf 56628540137479)) (node (lf 1941645) (lf 9150666020136072118318) (lf 1941645) (lf 1941645)) (node (lf 16040911023) (lf 1062954525352886292) (lf 16040911023) (lf 16040911023))) (node (node (lf 24740152582149) (lf 3473785) (lf 1098987168514752548) (lf 24740152582149)) (node (lf 11745468561) (lf 131951059927056) (lf 11745468561) (lf 11745468561)) (node (lf 66526963769417) (lf 9298122883533751631926) (lf 66526963769417) (lf 66526963769417)) (node (lf 7986667575) (lf 1004411581708681284) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161436819) (lf 1134996726765027356) (lf 9002920932959310135346) (lf 14161436819)) (node (lf 16711688375) (lf 9298023790048298139676) (lf 16711688375) (lf 16711688375)) (node (lf 9445746397716005191840) (lf 16643981384) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 141304224719069) (lf 8707493781512778776584) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506840682637) (lf 1116994973108994106) (lf 121506840682637) (lf 121506840682637)) (node (lf 1663171) (lf 9298023798844391161900) (lf 1663171) (lf 1663171)) (node (lf 7584161865) (lf 1004396184519131144) (lf 7584161865) (lf 7584161865)) (node (lf 3293453) (lf 8560262102494514708488) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 8560181044298291658772) (lf 2483200005)) (node (lf 32438747504683) (lf 8043555114444149587984) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714383) (lf 7600923348458071916596) (lf 16040714383) (lf 16040714383)) (node (lf 17248952557) (lf 115461539381284) (lf 17248952557) (lf 17248952557))) (node (node (lf 10537246853) (lf 878296495001272336) (lf 7231889380094826070054) (lf 10537246853)) (node (lf 30240126951443) (lf 774704902646890524) (lf 30240126951443) (lf 30240126951443)) (node (lf 121510733439179) (lf 117660227125306) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259515496) (lf 1004421477447696454) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3691175955) (lf 1080958479508570156) (lf 9002920942854914785348) (lf 3691175955)) (node (lf 1126004372998078634) (lf 136349911810076) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892547) (lf 136353267253326) (lf 1892547) (lf 1892547)) (node (lf 2105591) (lf 909801896485879816) (lf 2105591) (lf 2105591))) (node (node (lf 1319063) (lf 113260637044808) (lf 1319063) (lf 1319063)) (node (lf 98531217821732469624815622) (lf 131952938975276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 109412288176133265261412394) (lf 1044957718224109576) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3473695) (lf 801717702841630732) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10134560903) (lf 3490145) (lf 909818389160312868) (lf 10134560903)) (node (lf 1417261) (lf 8043591143241168617488) (lf 1417261) (lf 1417261)) (node (lf 12470512451469747699730) (lf 8855364995867386429492) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880275) (lf 1004410480183771174) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222795) (lf 981891930814890000) (lf 8560172046994641551398) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 9297942725255005323292) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605853) (lf 1116998268757803072) (lf 68725718605853) (lf 68725718605853)) (node (lf 141303956185305) (lf 1004423677276291154) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1220745) (lf 107214463893556) (lf 8560280150977884684358) (lf 1220745)) (node (lf 8389140533) (lf 7084333445201925619756) (lf 8389140533) (lf 8389140533)) (node (lf 7315693605) (lf 138553498501216) (lf 7315693605) (lf 7315693605)) (node (lf 8658067569) (lf 6567806576947399835656) (lf 8658067569) (lf 8658067569))) (node (node (lf 6509830173) (lf 1135020366734786638) (lf 6509830173) (lf 6509830173)) (node (lf 48933166948361) (lf 6862999539014284247086) (lf 48933166948361) (lf 48933166948361)) (node (lf 13429788193594314358828) (lf 1004410478438940684) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3326251) (lf 9002758782482003574796) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2885787659) (lf 3375473) (lf 972875381952888868) (lf 2885787659)) (node (lf 1433647) (lf 7896071233846752313360) (lf 1433647) (lf 1433647)) (node (lf 119311441748167) (lf 8264979114614571089974) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104933028083) (lf 972882534281707562) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1187977) (lf 878304192388087836) (lf 8707746001783609655338) (lf 1187977)) (node (lf 134152566751380) (lf 7084387479601361141788) (lf 134152566751380) (lf 134152566751380)) (node (lf 778327) (lf 8265123235300205346880) (lf 778327) (lf 778327)) (node (lf 16846250203) (lf 1062972122370768988) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627467) (lf 1135007172595253302) (lf 12550627467) (lf 12550627467)) (node (lf 516143) (lf 7896026213243641315372) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 9298240000213807661152) (lf 6912794663) (lf 6912794663)) (node (lf 17248821441) (lf 8707745983091911983112) (lf 17248821441) (lf 17248821441))) (node (node (lf 417827) (lf 1080981571400237142) (lf 417827) (lf 417827)) (node (lf 8634058124478159274122) (lf 1008901980485648430) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 860278798225293332) (lf 1957999) (lf 1957999)) (node (lf 3326269) (lf 8560262104693537964044) (lf 3326269) (lf 3326269)))))))
set_option maxRecDepth 524288 in
private def p35431 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x80411243cd873a0f3224ac5070929124e28384928923141c24842df840a0b7a16cc20505b10b7610282dc84bb080c12e43cf873a0f3a1e5c39d07950f1e1ce83c687930e741e4446b874211aa246c5070919123e283848e8a3f140c28f44d78a0a135a269c50509a5134628284d089ab141426a528d873a4aba940c3a12501499e10192668a9b153494651db8a0e476a906c205241908a62c882288f771eec0dd52c980820eaa963d24b07554b1629e868e8f9f22743e7529182924a440b6484590c221123f9c89d0fe54b0e124833ca58305dc0d152bf8cf20eac95ec81711254aee0829294a5730a340468258a56f489c3e652b58f66224a959c0652556466a958c5e10bd6153a957c06d0b220f3a956c2050df21bcc16f52ab81c6037c01643ab87260eaa954c53f0042466a953c4fb0ede144a234c3a108d14a962b385ae8f7320343dc52a38df20cfa28bc4fb0a2d0ec602483b0a543141c28184aca53f161c2d7529d8c2618442a7529b90b6226e44e889a9e373c740c58f2e9e1b3c6c0c781911e193c6e796818b1e354a662c385aaa52f1cfc3a38724a52b0e4c020812b24960eaa234c66708d12e365c68b1d16160d2456452938ee617c439352918a0e2d8c94186ad092511a608f8468a4f70e7c2e7854e971b49ec5ce834b17194a3e02582750d994a3629f802104550d061c183408fbf20043ef528b83ce4a260e381a6a50f0454235528582fe0d0a941c06104554a06282850708c949fe2c7858b0eb149f6124833e859b07fc166527b86aa0d846574cc7967e331c1a58cf6a4f30e8408a8468a4ef1be41a052118ee6484293ac3a108d149ce1ce8585079549c61008587044d49be066837d0c0e1dac90f91bf8c5e1f868df87e0a4db0334143434387060d0a935c3830df20d0a934c1770351499e2e7809504b5499630f861b0a9d128623884a0a2b307f403f8246a25f45648a383db225d49561359254a2b30f841ea9158a4c70f842ab83aaa4c3052424851b9872e16f48dc9258a4bf00f492b525d837a071c0b6525b8706196432e833ea4b307f40418246a4af15741d652558aba16e41c981fd00fe00f412387d70759205e42a8816a4a7041c01f82f523ba49468eb812a8f6721543d9524f8c8a18dc3ac524d840a051408b822b0a7a0b6a925c8190f6b20043da52498a7614f43824b638b222d8a923c5670b0e4892922c74d0e92088c14d52438eee1caa920c60706fe03341424881915222ac440523f89f61dac28a51c18ab6470291ec55f0b7207f403f91f7048a48ee8e287c2a4731fa43d65237a44a1dc43ac5235873a142428383cea4671b3c3708758a463020c12247e9914a1fa28aad2310ac6157c8aa5231a126156c84a522f823e11b2183c37d060d1e563ca8810a42f0de490b43a9806e0ea2114c20100da0a4c114522d86162d8a915c3790ed6486490f92299006489e45787e08f6f13ec28a819310b222ac3db52158d3a4852912c6f50de6153a8cdc20104512d8e100919a94971bdc276872a947b28f415182a716c528f6525829d1479488e0b884bca443181c317521f8c0e0854143521d89f6079490b85152437202442fc86110bd48661be921783ca0e2a90ac37d042a181c14381b90611484e1c18701242318443ac520f8a0a0e0c3818758a41b199c08f82da835b195c2a786a30d2506ae0d581bd035947e629791f90bb9482e2bf805b077d1e564538794a41303ec03c520785e209bc10852058df21d62901c7730e49480643a87c4a3ff1c342ee51fd8f0a203a8fdc5370a620f2a8fcc873114a21928fbc1f9007609c410851f58b6e17628f9c1f905e2098410851f1818a06540cd81d6a3df0ea42ee91ed902621d644b8874a3d70bc48f3c70f0cf51f5e8f387d68f1b1e34448867aa3d303fc03c4827904e479e452880ea3cb006c0098078a3c7158402083aca3c3199438182dca3bf041c09651dd8ac60bd410851db8d62053c24851d9825a475e3e387b190fa1ec28eac827114a1e628e9c6c50dbf1fc445788988d9b022406245df8d9a1b7c3ac45db8bbe14842ed51d182b605440eb51cf8b6e17728e6c701067d472e2a786230cb21d62088c08905160962087c111021e075a8dec5090c421102397c26920e91cb6396873d0e5d463610282fb2319001e00380012379472613491c2a36346c43eb51c78e7618bc45691bf915e21fa40dc8a5104d1e163c2881a800b001400182e7237d471645287d6a387001400085b9048921be0a481d690771e3441d47878f0e21ba8e0c70f0bb946fe197864f059d1fb63c687eca37b16dc1f951bb9052225c41c51b987e61e443ee51b787360ec28dac5dd2367209c8d8c8a510e546be32391ad8db616c28d5c6470b5920b6089813c8f231e4441651a98fd61f6644b87d8a34f045409e51a581ea468e42e87a7910e1e9a8d0c14b029a00b28cfc145028600b28cec0cd01e5466e036822aa3330234146825ca32f0bdc08982da8d2f028407646918d2e14d43485193a3260d6c8cac347170d464e5ca9191869e32a28c7caa1153a126c54c518d8226197416d518b837e071c0d451898e8a1d0c0cb819d03ad461e0e081c9035146161e983e107ba3e1a8c1c113005a152416e5181809604f21d3c393074d45fe8bf9181006200d47d75181a2fe3c8401d8f0ca2ff00cc01c803f1e1d) (ReplayFast.packedGroup 6 0x68a9d1c11d0232075a9d0c59f07d14e7e0d4926902ea096a9cec4df07e94e6e1c1817703ad4e660bb8342a70b05049c2539781124e562e38258a6bf05dc93b45b390d24d7a2d8c5b10a6216ca9c9d1a301e14e4602280c4a653077c994538f8186068a9c6c11305ad4e2e0a78492a713052424947f78fee1cea9c3c177034d4e1634f8306a6330ff40c084d490634c64418538380e203ca929c0550afa494a9c0c04b01894dfe1098238a6fb1e3c3ee4047808e017c016537b84b24de629985430d254dde2b48692a6eb079c0d45373909a21629b8c10d24a54dbe06780f0a6db052424a536b849249aa9b4c607243e1f84316536782e605d4016536590160e2a9b1c17903514d8632d92788f57167c03a862b0f5603d23dec7a70f794d7e43f862ca6bb167c03a92b2a6b705dc93553598f4e201c92c53578ae21a4a9aac73f0e8e1caa9a9c5dd26a31e8443d534f818617ec93481a90e5605d49a6c6f504ba09f29a5c1e724d14d2699392caa68f1be439553458bde1caa9a1c6a90eb14d063078430a67f19843ac533d8c1e0a1299dc1eb24d14ce69668428a66f202442f8516a66b00f405453338b9a0972998c6f709ce1caa997c5d30e554936066860724994cb606680f0a6571d3c14d532989c21d8428a532790ba21f43d38857244e03343039221115608cc07953258bf61be43ba932389de1caa990c5c704ad4c7e2b891b690df141c437531d9046217298dc137026200b298cc84108f94b7e96f862ca62f174c21453158f962062989d1a30a2d4c4691387a2a61f07cc28f530d81ae10ca985c70309ad4c2624c83b50d3e050423e53079fc609c4884530580ea488a981c1c1039e05b2980c06123354bfe0bc84d4a5fb181421852fb80ea03ca97cc59107994bde0b884df25eb1bac25e52f3819e181407982350c5d4bc62af92ef84e247dc90085dca5db060c38184d48c631d3c249462b8c621cd431552eb8f522022974c14706554b9e2b485aea5cb21f431752e38c0a0ed421952e19016222a96fd2d50a2d4b761da83e8a5b7017c03c52d98c0a18ba96bc51525ab217c44452d38f5603ca968c0cf0c0a0ed40798433105e1e8a967c59f24414b0e3078286a57f161c94152b381e61eac31752919076205293ed1a301e549b61d59263902e1efa3efc7df0f81495e434885680bf017402f81d6a4a71e3c3df51a5a34a4b2a926c0f10c5a1eae3d5888aa48f158495f523d8ace4a62918c6eb1109488e06780f2a43b1d842708512a433047c33382dca423004400e813ca3e3012c8f851ef872647ba8ffc20125211ede0ef87b6a3e7080495951eb8ac647aa8eec55b23fd46e61bc921c8d2f076c34b5183840a460a459c383258522c601b9262915f1bd490848ad810646e2455c37f24d922a61c3927c914f051c92648a58402491a44ec1f924a5225e1c99256912309c491e43a987260ea2443c5bd2461221627e922290c300fc8ee48558ac647ca41ac76f2431203602292088223080c08842c983fe0b221c5c37907150a161bf8284848707f4121424783fa091a122c1fd04890fde1cb83f68a2b13ec28a43bf872a0efa184c37d06110a1e1bf828685030dfc14043f3872e0fca182c37d06090a261bf828885070dfc141424183fa0902108c1f904210b3e0ff82ce859707fc16543a587260e921d6c3930759117e1cc845e87770e541dd43bd872a0ef21e0c395078111761cc845c897b13f425e44318a0210c225cc4fd0971202e406880a8fef20343fb47e7901a1f9a3eac80d0fa91eae40687aa837721840dd482590c220d23d4c8610f5120064308824801f200400747ff90021ffa3e5c8010f951e8640087a08f2f20043cb478f90aa1e3a3cfc8550f3d20f642a883c90fb221c4424833910e20ca411c88710451f8e44387e28fa3221c3e84841913a2102410c89d104121c645588a8909b22ac4264869915e21a2425c8af109520fe457883e905f22bc41747f9915e1fe23f8c8af0fe121b643e8890909321f442447fd90fa1ff2429c89710a520a644b88288ff7225c3fd479b912e1e6a423c8a7108d219645288648f0722943c14837914a20da39dc8b30e7521ae458873a90d322b439d45bf90e216fa297c8690a5d219e433852e90cb219429747c190da14ba3dfc86b0a5d06ee3e081ba8f7b1efc0dd47938f7a06ea007c793001d1e3e3c7800e8f171e2c00747898f12003a3c1c783001d4b3621a83fea40f07e42ad920686670dec19944bb89fa12ea23cc4ff08f111ee27f847a88fb13fc23e442f8a0210ba219c50108650fd61cb83f488c30e64230451389f6144a287c4fb0a1d144627d8510a573080c95c52a783ca4a9a951c38325450ec61cd83b0a507080494152618a0e498293dc20324f549de1c19276a50f0e84943522d8b2248b2965c1e3247d49663b79216a48b16f492c40e381c64912917c667245d478e1c991e2a3ef157c8fb51fb80c647ea8f0c20523c1482e1ca920aa55f15ac8db51cd8706473214dc38705351106284844084ab080c12a42598406096212bc20304ad133e28284ce87ff0e7c1ff5197840a465a18ac385062911961d08464868b0e0c1a2433f87060cfa19ec383067908ae100822a844f0804113422d840208b212dc20304b54666101919885af081416b42db840a0b6a236c3a108d9119e1d08466844b)) (q (ReplayFast.packedGroup 6 0x39b475054138fae0eaa6d4c3d307c236a257bc383070a0e1c12b8af704a9503ea0785590aae38caa07ceaf0aca392a3c9c7f30f254fa69e78282a7cf0e0c1c2811305bd4f861c28387044e14f41c18385252a040c08282df1c5d4d862a1868e845b0b8411693611c660b8c744536185c208b49f08e2f26c2394c17693d51bf54d869f082e1045a38bc9b082e51bf54d866e88e37279e365402b80371c960f4c2bd81d10ea6058c2498e430756203c3c283bf08e24d8471f53e185c20b8c1168e97046a4f3c6d053d5870a0e049ea53dd87060e141c38225003a0b7c29e8226845b0e0c1c2838705b20b5c29e801d04594f5e1c183851d6e502c7444e7587a60f8473a53d3811209729e8c07f01494e769e78da49ceb4f3c6d44e73a79e3672738c0fd056d39b61c183871ccf173c04a825c9cc716e44324beb97d60a0a72ec7b3025939662de83f29caf00d40198dfa9c4f15541768e26903b20ec40e4e278c9e0cc26ffc5631e0d37461c283870b2201b41164beb870a0e1c9384af78a76006c11643758abe084490091ce85070dd472e82831cda389c57b8dd100762fac3e187c90f8a206c3cf8875082e10047398e630abe4f7413891cf1b1302049ce80a897d7389c57b8dd106ea39749e882e123ee4f4a57bc37508323972568c25f055d240e1c383810c8209ec07e82b486eb389c021856527a20b841d688190f960dd2141cbeb0506389c9e882e1082a106c20e84031cba39cc6e88e630aca010c9ee91f701021f243e2879f10ea02a41b285dc8fcf1e7c054470b80c60f322bcc0830b7a0fd22bbc34b06ca33221bbc6db0c7a16c21bacbeb04210cc635d867885072fac6ff81230706070c0e583811cce396473a8dd10346062c55e8aff065e395c13b8e671cb20e046ff81230386072c73a81a3070637440c58aff065e0cc41c28af7058a389c3f38e710ab24f441708beb007e08443e387fd06ea240c1c38ad10f8607e46c483771ce64f7438588650aee15e41414e759cce39645f593e727ae0cbc73a53d787060e046544e7584ea395a733ce671cea0be49e84e679c4e1f9c738855927a20b845f58dff007e08443e3886d0f921ecc0918383070219aca0982ff282e399c8ef818b0cf647ac6e883591ce609ec5c14dff9bfe1f9c7388e2702be4f823f3ce27070e0e043f3825f27ae395c132940f1ce54f5e12f8e27282250349f447e7a7ae1f9aa0dc1a30846069a3f3ce270fce00fc9e882e104221f243d9941aa843196c346541f86b232a2a09c64f28263962a0dd41b020e041473394171cb1507601f812aa837389c01f93d128330b84095541787060e14a0ac11f0cce0b7aa09c383070a192c32682df023e399a3f3c7e71bfd503e31e82b0a807013c95747e78fce396417b93d0a7bb16e4a018e569b334ff405247e797d64f743f34c7b8002000c12391a9059d2fae713825f04de0984a0747e79c4e366401a93d105c21f9c9f3827504f6395c739832f0abe08443e187c7238a1ff4922836f1cc61c4c2088e6c8fcf366471393d105c20e0c1c08dd10fce2e0c5f58e7304fa47dca0187c510ea470417e8e7497d70e0c1c085950ba618f4656838707060e045f5838518f64f44315888310fe1fcc9139215064e32ba3f3ce27006a0cbc72b873b01d61f9c739827728191f9e71393d105c2157c8fb94030f921f143cf887501560d642ee473b870e0e049ed428385061f9c39d53e787060e045c193e728230e0c1c393f2a81f39cc72b940d87060e1c990540b8cba0b62a04c34b1875501e9a880a8a80b01fc054540387060e1c2da85b704ba025473154018e0e1a529ffc32f0b7245629fec79b0f894fee0d09180a7f31c8c34853f795ca2b8c1a68af2a7eb1aec63553f3811209529f8c58507994fbe32a810d08bd4fb6108867927d721b43e353e99ce609c46e853e7865e395a9f2c7b302554f569ea832aa7af389c2b2855f1cba4f4e20b8e72a7a34f5c71393d10ab2158c9e953e38ae20ec29e8d3e302be37fc9f28e27007e4f4409587b10f8e084412f93e3070e0e0407f82aea7cb0e0c1c28103020a0b5c72c53e3a7c60e141c08e2727ae1ad49e881d10706070c1c38d9902da00d49c68e5927ca39c436d8e750ac6193c33c88950f96084412f864705614f9611a8e26a7c7389c9eb86e502d639c49f0c2351b314f7e2b583b0a7bb0e1c1c080ff27b7191c15b53d98cb64a1a9ebc38507020caa9eac7450ea64f529e8d3d11cb20b8c71353d582c61b9a9e8c383070a4f429e9ce710db639d29e8c2d9271a19746ff8e7505ea389a9e7c385070e4f360308224a71f07040e4938ea7974f2c61e834d18654f2e1a9835f194d4f265738c5906b230ca231c53d0796118c24a533f8cca4cfa9e3c1f30292147c39f8492a78b1a6c24e86bca787166c315534181ae4d029e0c14902d9210e05c81e9035120ce0678843107e20cc42b84330e6a4eba9dfc1830e06134a9dec0d901b600b29ddc77b27614ee6975838aa76f17ec39553b58d5e0c529d9c76109b614529d8c1ed0a3d4dbe0f1936ea75f078c28b53ad8d3e050418453ab8f961f0296cc6050c592f4626f8d5e95872b0c5e884dd15952b0e26d84e1158535be2ce92d89a5335bc694849b1a5e136c69b4d29964a13846944d6f893e12646b484db1add4ea60a78494a74f1a6c36053a582e6) (q (ReplayFast.packedGroup 6 0x4f9c6fd8383070a0b7c08194171c7e1934170873b084e378c72751bb8f6204aa741c27b1c9d379ea0b8e3f0c9a150c6dc8e2b1bce393c7418427884e104c7238e3b010616f4742c4b108c246ec1fa4e839bce393ca0b8e3f0c9a0b8400183ad102a21b433d8711084e391a6f3c5431b7238ac2dc94171c7e1934170870f04d2223e33d888f10ea47026c8d41707060e1416b938d05b2040c32e8e531c7e38cc6fd81c303960bcc6f38d911c9e109c72381a70e22063c5794de78e9a1d1439384270e513646020838307020bcc3878de31876312c449834b1cb92b466f1873b9126205c8f14525856a14942b08e328a4b0ad4a0b8383070a38cc729865d05be0b6417d81031c7e37ec02085570aba148c29281d503f60e0c1c2865d05be0b6400e82e11c9637347278cb31c5604ac3d6883708be11bc2098e3b01061e0c02d93f11c6d0ad615d82b50aca158c74142b5856a37446d48d910086505c0ea81fb070e0e046f3873b1dc2479c17a8e8515a1479e73a8f0695a32b444304eef8b721762773c53d0a6a16ba755c3ad23da1762739d1eb27d6481a6f3c73b1c353726948845e9b63040c7734d91856a37446d481d5045e36c46e480f91b2136c60ea8043282e07ec6d88df11bce39cc73a8df705ea3a144304e7587060e1473a4e73870e0e0412f82b10c7a09bc6fa4db183aa08bc73982f51b6139ce07c8e729ceb197417c82d89ce70e141c08dc51b7a1b6c17c832a9b6307541178043282e367410880f91d0a36c26cec25f282207541178387070203e41588dbd1b3a18f41328dc0856b37446d482bb03aa3abc6ee8e0b1ce60ad41178e749d0b041c9284e83a7ae0be475b4e7581f23692739c2e105ea4f5a15ac2b51ce63aca15ac387070218f415a4e73807e505c7528383070a09bc10887c30f921f1c3e291c50f6621b443a8de31d6e197416f80150046477c0c3818f1d5610447508e73018a09d473c4e738b7217741ac92449bc719348f34dd187060e1417b938c9b730e0c1c393d29b5308c40ea4d8d820e04aa6c4c275282132de3e4881707590ad613d82b499670e0c1c385c727a531f61c38381056d2fae3f987a495ef16e48ee428389620fd20eacaf717d607541418235279e4f746d04c7ba402176257bcc7b08320a0c9e78cb315ee31f40ea8beb0ab208d46c68e710f8a21d43e4879f0f86206c63d841508022bdc63e81d517d615646dc8dad239e16dc6c44cb3996607545f58283279e08d46e04cb3882e31ea57bcc7b03aa0a0c12f8af7196632dc1318271082e3a1265bc28304be2bdc0ea8dd504ca105c6fa4cb3883231ee1418cb71b5232cc63d828304be2bdc0ea82631ce536a60ea8beb046a31f40ea8beb0ab239c463e81d517d615641418dd10f92205c6d4939d050532de1418cb719664e7265bccb718fa07545f585591bc639c617182109bc707545f58559050637443e488171b5339d41d54cb785064f3c141825f15ee07546598d9d04ca107c6e04cb383aa08d45f54c7d85064f3c0ea80350076010c6d284191b1931ee9e78d8c97d70a0c9e78beb18f631f420f8f0298fb07545f5828318fa097c1328da898fb2fac6de8c7b196632dc7578c7d102621d45378387070217643128e70996f106463d4cb383aa2faca07855f084a3c0a63dcbeb18f63c0c65b8beb1be232cc0ea8beb0506097c1318da995ee3a0a65bcbeb082e503a659cbeb18f63c0c0ea8dbd006a0a0c659821127ba0b8c74b4cb397d61f2440b8c7d082e3aba646c08107e531f60ea8035191931ee5f58df103aa36f401a855f04e229bc63d8ed3010231f43e187c90f8a206c3cf881710ea0fd405485dd09be3bec20a8eaf191b50c41d54c7d97d629bc0ea855f050637447618057006a0e540fc81d1070a1d4c1c391f7044e4f7429e85751d2e0ba470d8163092649e4770865526e131ee5f58a6f03aa37c4138855f1b7a00d41418e6d1d0631ec8fb93dd1d2e100463e82e91c3531f65f58eaf050607546de803504e2157c5378c7b27ba3a5c1c38385044e14f48fb8dd11d8607443a9816309263bbc93c83d11dc2495423882bd191931ee03f87c30f921f148e2879f10ea091405285d90bba181c3af91bf115529be2dc85b71d0639b476941d585064f3c53781d51b2a00c46e64bed865e31ea537d3e903aa50a420c8e32858f37547368de283ab36a4719841707060e1c1418385044e14ec112801b04ba36a4715805317d6392c6e88e371c664f3c6ca83db0832373403f93dd1c5e07fc1ca85750eae075472785530b7209ac2008441058e1894228844d0bb22fb453742c783fe0e1c1c082b7286a113c3cc82c7196d2fb6163887294df0e0c1c28387070229bc6538c7d17da32d4659860f115648a441a42c78f060b1c4324cb787060e141c38381194e31f45f68cb5196e32cc06b922a9b532fac7258383070e0a0c1c282270a76089400d825d0aea155c6e893cf1b520eac408878710321e841c08e2b286a18942d186b528660cac6fd82e127c150d61c3838105620adc12f80eb01764f446e65433870a0e0435a832b02c60bf472186bb1ca550c65f582831ba20f841ea8ec2a85f15a48db542d8e260dd2a15c32f1cf150a602180371b29509e2a1825c9dcf041c1c18385282e0b7c32e8ee6a84b04140838e2f282e38fa3cac7950755508e03f80811cf2) (ReplayFast.packedGroup 6 0x1ed43e5886d1bae37e437386bb06620bcc63543318d76376c17083310cfa04b46e7852d06da21826ebcdcb1be6500435a8041240a155c1d588110f0e15b440c87cb0f6a376c28385091b9e08c41778dd3025a38ac946818f04be09846f08def1bae15ec39185c70b4618942fe54019b9601049028557075620643da8ddb283250046e552f9a5f237ca6edc5070a0a040c08381051bd2376c333846ca80315b434886930e46196c32e8def1bd2376c0c7810705ca04b29d4c5070a0a4ea29d8c65b25014ea608a8466a5f305ac6c782351b9d49461d0922ea47337849468dd2a40b141c28483e107a6363c6f091dd80c60f22279c77509e64ec28ddcb411f5b136c59c4f978e06060c1a14f958b6e3aae2ae8eaa9e6301b497c4f2d8ee64812095c1050c9e0bb40959239059d3cae196825a9d0b161c9be428381020a0a3c5c2631ed10f3e1e782eb05da3c821e7cf2505ea3ce21dbc26d28710ebe02483af1e960edc083802f079e3e5c04082ef04da11760c580a9025a1ec43ce43cf80920ebc7a583b7020e00bc20594011f590ebe20b83b7009200bc1d783cf1e920fde2ad93a8879f041c01782f524760bd40fc8107009200bc009801107320fdc22e8fa90b0e16147ad8f8d00b61e2c04084011f290ebe1db83af009200bc0098011079e3d241fb91ab1f51117608391ba87ef0bd4083925128650f3e1fb83b7079e10541db864d020e01247a284011e7e020474243f7876e01241e785b708023cfa1e7c107005e0bd491d43b7809e012479984171e6201240278f2104e219342b181f900220e6420084151e563cb404085b70e1a477425891f910e615d41db400988be00241df43b78732206c41b886507ee117421583b708de0f3c794544385e209b4108544185e6062c8ef543f8dee133aa1ec28b272950ee29e822aa8730bbca1bc18b286b4764108543383f2218412f826304623da47ad828b04b250c629d919aa8030bbc91d53eb810202929f4c891221d01f61cc810b00fa1e0a9f3c16902b2075a9f2c17909ad4f860f381a2a7a702042db83f2a79f041c9f253a985e6378c0c588930f66477a9cec5b904d645629bec30b04554dc637c8726a6cb0c2c16d52918f6a04aa91dd25123ed48a60a4848ea36b1a2c3934e5d8d624ea271bc07f04c6091c91d8e2b80860842703c0810b6e46d41f94e03807600d478a4de7849e05fc19e4cb7821a0b8c1678cb70421375601f832f020a091c3ed91c50fda1f0c1678523042136760ea8385070208c4117832b02be1b6c6de44bf8cb612fc9434cb78fd21f0a659c10d0caa11825aec7230f5f15b434a42c98a4a0ad4164821d9bba3764021856505c61ebc610421b83aa07ec1c18387043a086c3e087830b6a01ec12e492787060e045b38b6906962ada3d7c25f04c209bc6ea940d1be90b2629282b50f5e382c01f8e8905c6249c759855f04de36443e191c50fd232dc08281d5065e16e46ce82c8924f041401f81d503f60e0c1c28387196639e4130832f04f6104c4938b7916ba3a8410d808326fa491265bcd891cf11ebe02185650f5e0b8465b4db980160b3a6cec215048536460ea83870702364265bc1d5070e0e0465b8d91842208c412f8d9d055d308665b82108f5f0e0c6108e0705c630d419787ae98431594021838307020bbc61a8c4106920d2c10887c90f6604ba5efc5b90bb922b61a68b68911f14cc34948778dba1a423d7c5650086380ca088cb31b72097c70f85b50a66150c10887c510ea47042ee94011c451cee40588a28a4b0ad47178e331b9a149439d8dfb05ca38cc0ea8383070a0e1c3d78e2b065e1fee5ef821518411ebe17281050ff51cee15a8dcd1c5e0e141c0873b0f5e0af41a38c848f5f1d341c18745070232a41ae835b06be2c145c38cc9034209ec395473b87060ad47178e331b9a14946c48e2b065e0e1461081d5070e08545ef45259c5e0b842928dfb05fa394c2b0864f0e7638aca088cb31b72097c72785b50e1e223a3c7c86d10ed1cee17e8e530c9e1584170832f0e7619ec44687e905960cbc1c1838724522fba39dc38307021c4472381a1160a0d94654452585c238bc0e181cb0246041402082ff0e76061c0d38327024a1ebc292878e8ff7504412f8de68a4b21d43fd87070e46393c2928e2b065e09a41b9478fa5221e3c727825f04d25044715478f9b220104082839303aa07ec1978e5d0d1a14c42088e3b0106491445687dd08561e3c029805b079638da72ec041020a3972948c041020a32cc2b68e2b0d1a0cbc72ec64b059e39743f74af5842a2bd2915c7690d824d944515229842a07528f5c7690715479e5bc8e83842a2d7239dc38307021ceca088e2b065e3a0c582836119513a0e1c18b868fd70d945c7473b820a0b843f5852b0a463a0c12f873a8fd70b84082825f1bce38ac1978041059e1fbc3f587b30fb204b4922818f1c7610447234de7996636e472785b50aba1cea6c8ce2b1b722b4629989038a861a32292c55d282236e412f85b50bb9109e1c1838507023084611834b15c10ad615a85251c6637346c882e1084e394c17d8dfb1b62240c6fd8d891c56393c2dc82690e7701041c18381075a206440987b510ea04b42ee8365283d109e15a85251b9a364417094171c7e38cc6f393e71bf6109c7158cb315a2393a213c2b51c6614946e68d911bce)))) (q (q (ReplayFast.packedGroup 6 0x115c415cd5d09ba2cfa293cb2d09ba34ca006c555147a384c32685271c1e15ec00645278a0e14241e38575001b003420b85b71c4100262958527001119d638886748f23033c0f18283a62603ca007c163001d00362588397050620ac3c8883b0f7e003423049f380c20c2c14582248b7f14f41e344578a0a355a007c75101a61d0c373800f01aa16fc22b86bb01aa057c6db82351c8927ae28385091cd64a3475f45bf81aa39540af82351b8d116e28385091cee4a3476444578e961d0c28185051aae357426d87291ac90ee608982dc801f034c00742fb81fe114a007c00f00763922007cf0127523b7c32680d5077215547688081072e1d0c28387510a0a115c77f85b702c61b9c77686bb1aa2355c4f9845908e21f0417d800e88af115c20b8eac88af115c9d48edf0c9a0ee42aa8ed101020e5c28283ad101e20643d087cb10ca116c72485bf04da2eea2dfc50504be17ec0548efd06d6356222dd3a91dbe0e5c283850913d60fbc69c43b98a0e14242be857b1cde4a3476042fb8b7e3b02069c09901aa492c76280d307723ab4214803d0aae4ec476f8081038a073428283ad101e20dc22d8cb31d2a0bec6328e49035238ac1b38b3888b7115c2b680d50aae4ec476f83970a0e14244f589e51a72278c1f78daf021a116c74a88650cba0bec2ba86950bca153a6d7c0d50a0e1e0c2df8ec107a6345a4f5c4590f0616fc760847100ae3bb40b08dba8b7f014c28385090791115e0fc8e488773034c04093b1077212c47538557007a0eb440c87a108ae12ce0c880a888af09b472044318b8e17f21dcc505013207140e6819103522ce2069d3b11d963b447518557007a0eb4407883724de3b5c2b680d319663a3432e82fb0d2a064494040d39da24ec47658ed7007a155c1d6880f0732140c283850909664a446a68d3b13d6115c22c80d31b5e3aec2bd83b910ca1e0c304807f086220942df4daf8a06141c28483c91a36018c1f08daea5233b4404c81c5039a136c26e928103522d02940c099038a07342fd81a91c7a09b4560526f81324c5a925d3b1013207140e685051c3238440d28e1309622ce40c88e189dfb156401d82109dab12c46594e4d8cba044c17d82dc9c5700ec2ac88190f421f2c7158231046a39940408e4d015139961718e651d1a3ac6185918c9c9b06440af8dba9be715947154dbf80b615fc1de4c998caa117a44bc64d1932477a3c4c78910524f4a445d29b0d890356726888b1d6237cc77e8dbf1daa03542ae85b70086225c40988750e2609bc2ee52358a66096a778c063246937ce28185051de213dc0c3888b1d6210746f9803d1b7e3b5404080d5112e3c2640c87a104e602a2778c41d1be61c1c4458eb1007a36fc76a80d50aba16dc13985dd1dc721e440b88969117105451e8ee311163c2406a85d31b7e3b543a587430a0a3bf439284b10e1a356251ec5070a0a119c94080150a6a46da445ca3d11163bc490bc6dd25413b162b89204911715c444581d3038a125c2388ec51e0a05b4902c04f236d3c16283850923b938763c6881481ab03546f9841f1e0903567828dbf1daa035420d8efd27623b8c258879d242e38726ebc5051a311e7604c81c5039a1414091818d034a12c459c40d59e0a035420d8efc81ab3c246df8ed501023c149258dd701aa38740c680a90f3a1ec4902524b807a105c75840d581aa36fc76a84b1242f222c28185051aaa346424c81631de1481601c818d05e604ba57bc26b15ed46fe94888189b7f36fc2038df29bb7140c2828b411ab213746af4dbf9b16101478280991c9a09c413e84031e0a02643a58743038a073477e872b03521c4c0c88aca9b1714142848d6b812a173c1ff4d4f8cba0b726a3c70709ed350e00d80c481ab4ea477140d381a603543c14d2590da19d2672c89b0d89327e283850524a1326695a867a982b1d2c3a1872a9817035c99e4bc98bde114a5e2c41f0e552a660ef8b970a29222e44586251532106c2018415083a3c1476a8eb11be600f41398f949533140c2838d4d1dfa1d2c3a18bc5268a2a625e2c5070a0a2a9626d8d4a9533141c6a94a95a496049a423c847102128f69d88ee2911728f444585071a9d222e283850915322a943b5888b19ca079490b8809100e217c43e8bc9152a0a7c5e2862e9793141428485071a861d2c3a192cb276618ac26c932f1a8d222e3b58a990c0a18bc445880b1bb52a9654c85030a0e14246a28cfb16fe2a9414f8c150a12140c2838d4501ae2dfc552876d0c0a362c31780ff111221fc6928dbf104a489c219921f07b2326c778832125412dfe3b6860503c214b6296838a9533362c28185070a120c74194829d054e2f1454c8d45193635ac60a8aa5019e487c3b291be95330a745e282a70e96141c5bf85fb248613645d88a98978b141c28486070c0a300a5d8c76b25962e5e96a862e96ff0a9c14e831d0a0e2a6460581e30ed6141c282926f264e32649d98c9e947b362c281850709f21414284920517922f1c5e28bb10ed618143178883111221fc44587f310be2094913880b24b22e5c18e832916fe2f2c34e921510d228f406792cb096a10c2902d2051e0a09bc7265205883e375c6f94ddb8a0e49646774dd784da3932296d2e5100d0cc61988df31b9e08d40af8d8e86634be46f68df3240a155c3a187511b9601041d58819102a) (ReplayFast.packedGroup 6 0x15f42bd845b0b7614a417189ea8a5315d42be857b0a52366c6cfcef11c0135e618582db003a4df24f5c5070a12372a22dc57b0afa116c4f5816b1b3614a611a85ba86030c041858e8b020a0b3222dc57b0afa165422d80590b76057c3f7445b8af615f4294845b092e35e42ba812303a607140b683191e0a367a700ce6100c24df2294c57b0afa14a49d88dae8a5314a42dd857d0af61fbe11a8d9a8a5315ec2be85290aea16547828e61250601849be83011d1616ec08682cd0fde1ecca0e8dd782be01626e5ce8b251a396a6d7c5070a1239a49468ebc9b3f4a0c7304d9b8a0e14246d5928d1b3535e6335857b0afa1d0c3a885950dce4fd44f54d57a75239a26a2c5070a1248e269cc231046a366a2ddc5070a1216ea659c64105652bde0448258947b012c3a581cd0226393401680890685003e006841f001d01660068dcb00b2107c710484586160b6225bc56d0d2501660068dcb147a03540068dcb096e016457b44b79bfa07e46a284b71c4a211406a8d390ab20e5c3df8817196638346aac043075532ce00684191b9512de0068dcb01aa12dc02c8cb30ae2383225bcd45096d022e282850901160ffa6a2c5b70b7238446c58e049967016470689f3809a46da25bc4b71bfa00346e580d513e62bde20c8e0c93e727cc51ec4071c2127ce20e81f90ab234e41cc80430756203c43286551c12206c70c84b107ea020c7028231046a38044f98d92908b141c282864d0c9e384c9288e088f7b0f5c1e98ea88967078c8d2447983fa154c73144759dae12c47724331908a2d52007c331082e377a006c00d080a003a1dec2670965003e00680d5077a11d423c8d8b1c0a154c2048e0d007a016400783aa88f303541de8475001a362c7028e19147a16e41358553007a016423c44b7a762384a23cc71323dd11d61de82c1001a362c06a8e2d0806392423a84011c6911d62dc826b00fe154c1c9803d08ea39549d48e4124be4954407881910260cb441b87a110ea393405485dd1c62137c659400f8b7209ac03f803d001d11d61c98af723da497a1dece51058303541de82c11c42057c11a8dc2858311e40068d8b077a11d406a84b7058234e470982311c0216e403f855903f208d46c980611a8a100c3de4d458732471443282450caa09fc704830b04492cce04c827c8f7b38642dc803b0ab2140c282879910e61ef4a0242c1896e11e400680d5073e141c282922f1c120b0451ec4011c190b0669c803b0ab20e4c16083ab00b301641e98e0e858316e40fc880f1032471443287cb273a0b048fb44b788f216e40068d8b077a11d401d80d50ab212dc0c394050f42206443d85d9046a167c1d584011cc912de00683bd096e11e2422cd7909ba35fa3dec5dd0d73137c33ac4e11aa912de2dc8d8b08ea03542ac80990e961d0c0e6827d06861004201872b0cea064425b8ead0bba0dac1ac8e368ceb00eca028abb15961e7c1a987c923ed12de439887b238a1f2c9ce835123ed11e60068d8b01aa38146c5823502be367a23ac27104c63a1a1dec4050019003e28185051bad003623c800d001e1ae44228a3d0cea16dc0408b3301aa154c6d783bd02be08d49038dc6877b11e4006800f0d7219d49d480d51c8239543de83bd1b2e1054006800f0d7219d46a28e34877b361c3a185030a0e13e43a885050a1201c407f81611c8a1b9c6ae918f1aa2355c69f81e3019e11d425b83bc88f3003400786b9108a28f433a8b33010216dc06a85531d921c1c2ee8879102e36bc75d84789d93003400786b9108a28f406a8553166619d404085b71b5e3aec281850509ee061c05487a1103211e620a8e351a8a11e46cb81611c8936be28185050f921f143cf8dae9d77035451e823523ee08c40af8d9b05c63ac46d14e6582be369a33acb3301aa28f471e8e651d7619d48fb4ebba7523b2c3e488171d7610547514ebb8732497a746c3e10751399606a8ed927523b2c32685530e1e481c1788e2b8f1a1f1a6ebc81910261e846d7c875015217746c2c1871a8d351606a8845001a003c35c8a3d0b6e020459985530a0614141f083a923de206438387a10152061c27b4b33807600f420a8e34947b057c6e180d5046a3942422c6b904e609b472847bd8d76058c72246b98836003235bc5c704b519d61188e648b7715f42bd847b9c524a3471c447987ba0eaa069c1e50ede0e2c90d92a6801f003470880d3001d0ef63de80f281a71054706803d01aa155c1e983ab08363884040881310ea140c28283bd030e13dc38380d2877b106c7108e0d007a03542ab83d31e120eaa007c00d001e00347088e0f01aa026428181c5039a14142ab803d00b20eac20d8e21077a1c1c1f7c1a309ed0ef640988750aae034e13991ce80b3141c28483e10792018c6c9400f882a3832006c09901aa141c0e281cd0a12034c0078e191c2206940068a3d00b2383c9468f051c0208cc6c940599c4a38647068099038a07340d2849700b238341e98dd680b334e42aa803d075a2054436880f0f0a0e5c6c2850709f2141425884b51c260e849178e0903fe193c33a86b70d7221942dd83ef10d62114599847908f60f4c02c83bc9667140c28385091a8a13745994d398a0e14242be857b1c024a3470746758c9e19d251ece251c3203543a185030ea2141470b86e70d7620ae4158d56801b389400680d488af)) (q (ReplayFast.packedGroup 6 0x4cb63f88308a63b412c1749122a62f4e8c2355313a6263e847c683d11efd4c4e989913507b24522989c3d507be456a97cc6e50b610f3e1e78f3305d23dca8dac7490e8246d2972c2f50f394b76034822aa59342dc7a483e121254ad619485b0a13f427c80882ed20f94a463b380aaa51b01b48cd5281879e3d2a937c73b0d8946167cf91851ef149b67c78fab07a63e02931c46b0929497e3ae86730d81350e0088d42a4ab4024176905a907f20fc92a8f3b07a23cf292ac3d907be421a925c4a7271120fe7a1908d07aa426240fc3b525ba11f441f881ea4774c7428b403380663cea91cc1df015548be1da847ca43f044c16d521787b60f8489a52098de2495a903cb6f178619cc5e051ef80460312055c49f1116145a053c69d0d8900060558001014d473e93191e2a373018c93951a5a536145a8c7c177068140ae44d8882852f0a5c3114b8fa0560d7c1a38b8ea0572e0c1a98b9e9e5b07a40d14f2b80c60f2a784c01b04b13bc629a853106164df400e82de996f195465b4ee5807648ea6eac2e51ba93b5e2ae91ee843b0ad410e43bd80fe0ef2116d40f0459372608d8dc89073077c41c4c2183c63082029c55700a53b561c18f2c9b3b0bf46ce4ed180725102767c03d07593b2e2ae91ce9d9309a49ff4bd189ba2f4275ec1e126593aee1bf921e9aab15946aa4e8784d63a1a701c0431c053ac625393c69d330e4c92f488783fa221a430c1f910c1044613a81109d1f09e49cb4e8d9d1a3a3c4d0834b123d3a3e1a6836511f93a364c089bd06b22402745c5571d191e762b2879c9d0f01fc2dc82449cf715841ef83aa9cd7043c09e4e698d624e2a732c5810b061d62731c65d05f21a4a730c69d060d397e1248f969c6f45948b884b122d5389e0bc84d29c4314fc29b85a89c2301ac1e44463803a052c2314e058b120f2a700c7570e9e141c0a684931bd3019c0eb4de59bca40b417190169bcb0bbc172907e9baf375c17582e92081375e81582f52239374e6e9912b05ea40ba6e9c2eb05d241526e5d13705d644426e4c1cd039636be99f82dc90a708041ce8591244920e626e8512824f126c09344e389623b5427188531071352e7a182e31edd351660d80cd155932661a3834b15dd186630c854e984303349c992ca93871dbc8dc48b1819e181421947b183ee1dfc28f479d80863082294c08904b5116e3a087490e490ede3b886e6859b18145d841278ece4e9a081c64f0599022e17a82ed1c61014e1e992c88013485c00493b10116014c6f68edd082a16540068eed0f3a1004767405380124ec40298103082a3b7a081c053011600242ca81030246003420a8dee82070b040048471082a165402c808b00a6141c0e281cd1bde06940c58b3680a70b0404580090b2a014c23884d90a0e07140e68103166e0694091800d024e12c42008de4820711c42818507024e13746a64053811616549d88de9001a063401c805302061ec43e38e4105de09b477e41278a0e14142388d4a81171064004d21705820e5422d85950f7a0edc2ab8009001a016400793a9024e14a46f68e451dea3b7474981f90086195493685b50b6e022c7674529824e165400480592752485c1db859500b20b043de839502be22c47188e410a5211c432a810d1b9122c62ab80430756203c41b82351b66368c23893ee8a5322c46cb41278b2a002402c8eb100a50026004812688db0be416d4127876e155c90b82c10f7a049c7498105252a0ba47224127876e485c16087bd0aae327c76e8e45020e0bbc94a400980a614a403083b7242e0b043de855700820eac409887510321ed440788370f0a140c28480ff08a601e4320801508da270c6a29295193200240934c9985d239042388c9880133a3c7188e9908e20024103836b0bb9351608381051d1d040e097812705c2040c082846d1d1e19749b2446d8a0e141432d846c8a53048c90b8528876f0edc9d88ea6876f35140838e350ab200fc1db92171bbe0b047548471080e3a8c20e85070a0a38047564d458b2a016471a815f1a89367e8dd8b3a93870be44e14d57831e392251ec2e505de38c24e1c74b039a197418582db05b200746cf43bf808a0184904405380a639ac0b58d391c51014e0e981c50b2a125c0298e5f077e048c6d7816c877f00346e5405385820f5c22d85950aae38146eb800d00b2374c71481f91aae0e542838471138627141d5880f0f0a20dc00483bf10ca014c32686551cee28f472d4dd79c0a155c16083d70a0e0eac40a886d1bae39a4707c4711a2d375e28385051bad2d0e26f8b429c0b010c7144e018962352a6ebc3a1245e4ec472d8e271ced372e20c8dd29b5f012416083d7092e1d0c3a88595263e1b9c68f8e770d7639aa6cfc2251b370a2c1a14d45846a369a4f5c01d28751fbe39384f685830b0423d45c59b161d2c3a181cd0a0a142439583430b8a0b7401183fe8b770d2c096452983a607140b6447b8a0e142423d42c185821fba180c30b06550b067828e390582351407d80451cc2018403c42c1860214f42ca8559058214a42bac2ef007e09b4a1b45298a0e1414081810708da36ba180c3011b3e27aa0ffc7e903fe219416785b51e550c067788e6125064c0471c85290ab20ba413f8e6100c20a2c73d8301101a3512180c03f04c601fc10887c3238a1fa4122852b060114a62ca8dd688b7) (q (ReplayFast.packedGroup 6 0xe7470283c7003e11fc334854eaa7b3c5c1e98f1caa770f841ea9162aa7316842cf8d609cb3020c72c5537972a2b041a58b869eaf09b41308fd09e2709847894f459eae3d141188fa49fb73f2c1178fdaaa6b54c478782671e6d54ce9e887990f3e47143e488871dfa3e4aa98cf1104c6544a788cf1104623c72a97cfcb04663eeaa96d0b10466418aa95d501045e08d41318fdaaa07162ca815529913a3e6aa93c56121715496851823320bd548e8328233216d4a560839294aa4337cc98a8d54aa3f15648be551d8aba155c85b551b8ab2157c2b29150a9ab00dc92347558eae1d5400e806b29a954662748184aa2f193c33d5515a12241741198f3aaa273d9c1188f4c904f193433d43f3904e0fcaa88c9f7093a2792a87c2fd02d92e2e2ce8b8aaa1b1604a85c5670b595416a3695050a9d4db69b684ac97a71a2c5e955098e921d0439391b517a71a0c94e4b9b9736270c5e955078d0e0edaa82c9a306c22412a81c29305620c5c1135501aa0208cc11a9058aa0341dc11790c6a9ff3c4c1328f0ea9fb098c886478b9e3e1e2c7a4530784ca4c1aa7dd09304c243faa55c667295553e601f8f26a9ef16e4135807f26a60292a7ac55d22a953b6a768b18a9e71a2c2b954c1a9822c3c5c88355194d18663a487410e4e46d430c54f18e921d0439546198d061862a77c76b172d53b6655835517315306a60836106962e12a60cabf06922c025c5c76929820e2a563cb8b158e0d2458454eb847e302aa74d3a70b362e5aa73c59b0c5d53963a7858928ae522a98bc7570eaa4c5a334c7490e9e19a2a71c76d0715538634e8304a9bf1db431652d5a5aa18aaa6ed33724b1536e1ea8ff8a9b31ca417e81aaa9af535c583834915892e2e1b0834b1715535e1b0834b171153560c281d682ff4a8c0bf9276a9a7534c1a68365160d534e667834b16a153461249398a99f1bac0b884df0975533616f82fea95b187ca6586832959532e3a487410e4e46d43419264a9930d1c66954a5a94a0d341b28b0aa94b2d5c1a58cd2a34b1d3ca5241278ece126c8d28126a98f286c54354c5838e073c04b919ea9871d5c3aa85c904ba523c04681d6a9831cec36154bf950e0dac52a54af86be52ba9dbc7490e8213d49db4a1b943628741ac8a6ca97b1a0c17f54bb86a20d4c58f54b986be0d4c657549f8ed2527a602c0cf019a301250dc34d06ca286a991c5fb264552de20e87b0962f136c58b54b583ca145aa59c3cb092952c62fd9242a95f0d4c65654ad8b8217dc2a754ab823e11aa991c7490e824c8a532c1e32521285e532835f06ca285a532ca2f06ba2992a54c3c500dd529e1ea915ca94b10ec92554a386a62c02a50c5b91dad04d609a81a28513035c1444fb5a02e00ec7da549f8eba3412a4ec351194d523e048948ea47748ec1f4549b963232ac1ac8d04997b0d2c65e46278b361d9431353ad869a2c02693d3ad1a4d52663498724a8e351c46e954978cba0b6a578caf1189232b41a88b1aa92b1d9c3b48d00a927036c0374c9d8d361a7464e4c5398b2315426d8c52a63b4c74855549186d6342aa47c5c904b9523626e8d18a91716241e341f583ea147aa3fc53128fd52266848b1b06b232b2a43c68325251b1ea2a86c6a90b0d1c1ae835f1619520e6778cf7093a335a5a2c4991689520624f849b19b151fe2998622a8fb1a6c6144cfb86ba0d7c5ab443397ee33ec67380d708652bc6a3e8af1069630e2a3ec35d068e2c228afd15f07aa4532219ccdb19ce10cc64349a5934a241c1ae895ea8f7021c04281d6a8f3004400980e8a30b019c1e5447d8d360ed48c2847ca8ef172412c54758122075a9cbd2d5272d38063a0874f094e492c28f85891c0151ce1f08f18a8e319ac361520989f6482441c546fa0561b0a8c7c2d3231d19a63418668a8db24b4495854ea8d7209440454698b0216b2a33c01f07954ffe10a8f589c034ffc70054658a7a150c3114abb95762adc1a58b6695770d741a38aba82ff05fc12c54638e921d0439354618b0216a230cc61d0c31517e1698340a8bb0dac55e545ba8962e8aa2cc59b014d515e248848d029a0f2aa2ac3a1073a1232a29c2050742199c2a75451928625142a7493d927624f42a7544f8e821d3c0a484a90dce196c248544d85e642ba5e5c2ed20fd2f1e5e38bd509322f2a5e3c49f093a2f1aa25cbb9093a2f02a24d09b07aa4242399c0cf08651b1e8d084928d871b1c39986c29c033cac1e383cb2782007470081970279511e0bc81a4a88b03a40eb544183be2872a1dc69d014e0af4055889903621fc473052398ece48e20a5c49302961232a1cc08d04b150de06b843382820ed434f8432a8670d94562541d8b420faa97fc4ed25fd50663b38516a503008c00e80e8829f053c18a509f9ba6375c1ed83ce9ba7374c84f941921710f3e1e792808c4f189c81586c6a8330bb417a90828fef0df434f87f7275920c67a382eb1ee110ce41884328297052c235503da06a40f41e9904aa803071c18a53ff80220f2a9fac2bb1cc14f1e26a84cf02fa49d29d3c76b0a2d4e5e3b5850ea13f374c80c4dd79bae427a8c2c1b9086544be8979184a7170f841ed9086a6fb1d5c3aa874f062a0cd40eb5365830605ec235515ba2920f4c8ad51619f5245441ea9160a67b00d40218f60903f050440f51d3a3a64eb2997c8250865) (ReplayFast.packedGroup 6 0x4a1c98d85430a6a01b41ff91b7053610a413b825a8b7f1134278881f2a92110c0d5954b0b7d313629891b68b7f04e40f6851f0ef61cfc27992690352462c8c38c4d02ea0cac09b81390b7e0804110931a8b7f0c548c183b90b7e01baaa5c4f1103e057c0d5554989e2519c22687b12a8f113c15b554380ce0f22aa0c35306be32a2626c39d0736515462693cb13a1544609c81aaa9cf33841a38cbaa8e3181c14387e1245d519e40f84f12513058c0d5522f8eca539a097c60f268204bc14351918c0a1d942cd862f110622244209190a32b4ee40785191904a11f2481c56d120617f27cdcf9b232246545b7519186b60d2461a4f9b972a46446204ce58b361b1264ec54128cd317e62f8b6b17220d7c5d64c5f98be30f41b18c5898bf0d6c1b48ce0989b3884a88912e985b1a6c24e922e925724ac496802c903f030c05c84f1089a207c3d882b8903f030c05c844d103e298e19182b894bb343468f8a891a3a335c52cc59d16fd28fe298853b0bf9207e22180c3103e2e8c51f80c3089a02e440f84ab0b62129c24b80b109e207b428182b905661dfcaa1841f14b231346288c6b0c0a1a6c3b2859d0c5e33944414a599a3e081c2ce90b714a709a483b4a3f889a347440fc44d095616c42538497018602e405884f103da140c15c82b30efe0c8c221841f080e5504aa1816b02c64a2415c954507020acc0c3954703ae0c740bc817308ce5524383872d248619ac3a4829b0426207c51f8a5900ea167c5294a599ac201d42d08a539f363e4c7d284e31ee128fe5508a93153e18142cd876528e240ac317481f8dd231ac40f8a63147e296452e8a530eca13f430287f6903f552c6168c7118be327403a85a1103d552e2cd86c311461f5403a8238aa931a4484f8c5b184e318c6348a5b0e6718143995547aa8a0e049cd81d7063a05cc16b55458392069aaa1c381051a0a3caa1853b0a8617343ac831d0d65550e12d81772736054c0d35541a9163cc41e38e11079214ec033939b04b60a6a456cb67115a2ddaa9fc06300f149be937838a94e717ec3964a5f8b8617f251fc6f70df229cc52f832b053a0d3c51f54e98eca53a254dc6f715354cde3b481e524b2127c99b55338b4e1694912412f904a1f92004c00901a904a60978003025154b66348c4114b62dfc62d552ba56a0ae2a8ec5850b5954362b3853b0b8648cc2d54a998ed62a628aed17907b64572a65c39d29952d561a68b54a937534ca4d55038ed61d846844d719ae235fc26f8b4ca9ff34d466d8365165153f62cf862a87ef00e41fb5285849e4a1214bc5c9052d53d62b2951ca9df174ca7a549f8ece527aa4ac7652929521e3799486a61b183c98644638d52118a73dc0371cf5463e37e918ea5ff1bdc97f528d8b224a329b4c37f26d14d3e27a934ea9db53bc9d354d788763812319c6332a19532e2c4854ea62b4c548fb54619a36347c24d8d169fc33f84138826b20d53f867f082651f81514e11c87cf10094c1e85b94fd20053ef6139826904de3ef2095c32f025546d6048833502360612311c0631c0916062c08622a2f715bc1d8443381fe10ca878cfbb04ce4162871d1530462438a810d00f204208c481c508f9fbe3f3c1189004a0473f547e082311fe52e6e8bd90b5046243ba5c6d0dd211e08c48a644338c7210ca563d30721e110ce22784328cd3127459b46199e1a18640c882352a5d186678d8fdb0316406423fc22f204510ce23f8b9b236a1d243a087270d0e518439584d901fa07bc14f82a706320bf413e82030b922e343348ac7278203dc12e80270c3210cca4189c328972cec3aac34b198510ce26c85ff0eaa43ac65a8432a1d7034c66b4b8d88fe2e6c07e827d0b921d243a0872705f21a1c34181ef053e1d3c0ac94c324ee05ec0c1846b171a4db2334c1390cd13d167a2952d046a08bc8754cb596520d2c65a458b8b16089a96bcafd069631fa3efc5bd0fbe221a796c76b25ae18b25cdc5fb08fd19a692e8f2c852f162c14b447f88fe1d243a0952b064619a23aac41509ea13a43aa4669889e0ac4310861f0c3603dc08094ff2a0616c4a6b847f29e2136407e80eb0e9e105420184f509d253cca7694d91736167c3349453225e4e24a2547558eaa44ba334c27f0e0e0b843a784ad02b2058ca65849522fe4c5c34194f52a663d1c3348f66aa675404a7b8fdaa9b35364a6054eda9fe16c4a6b847f29e21364a7695319722270c5d354cb8c420e74702801f2995535e23f87490e82535ca95c6870e4d535e2d894d6a9cb09b47f35453a9ca1d54a2992a28eab381400d8754aa0f136439554ff851e0ac27cfcf9f1eaa08c47a154ed81fa5304a8194d9aa0254ac135952ea9af11fca818626a9835304a7f5307a60e41cc1358fc6a98309ac1388f36a1e3442480082632159189e31390f1216e08bc7d446278c4e3d241188f5a8c4f08d4a91447f889e1d3ca86847f2a0e03f4313841b0e921d04a6c46278646189a5c6c5890876188a313c47f2a1a189c5c694c10b42540ca98849f29ae53b2a98cf9f2a0b43a411790aa958f0be417e925d24ed189e23f874905620a3c951834305ee497223fc323092e17042e980fd0e921d042ff874f089e17d4158861f0c420a3c20d87290cd61a0c34382f905fa11fc95181ab26da0e84a829265171a189c56389b88cd354c4a998f1088ff))))) (q (q (q (ReplayFast.packedGroup 6 0x14f434a4e79844e089429d8f089c934b5496544ed82f24bfc2768a4b082606a2719c4f50e59382e12a808d28e9377637b872a9b4b0854066860711564c440794b978c0e2de63b58b972ab92d7e2ce8238843b08746e64b5b9f9a09847f3481f840609f23fdd0f9222e0ba481d47e78aae549a051c03b04224ff405145218a8214e42d543778a7614cc2d442418406207a10dcfe121fe424c1318ff480071f9c170821b04be38cc1c18387000639e4733827704ea3a847598ddd0b6e157c8fb942325de1f24387879f1d6e39bc17e8e0a8007000c1978e89048239d475b424180060cbc74482b51c6600ec1c28383282a3a943f388550f921ecc7688eae80071f9c7198383070a000c7449415056a3a9401d82f71cea0ddc7058eb70f921ecc768400384821f9c10d825f1c660e1c1c0800310e60ddc01d80351bba0b246d2827b01f20bf475982b71d6e16e431285d686ef1f9c170821b04be38cc10888550abe503c75b83771d650b2e36d85b080071f9c170821b04be38cc3f487fb0a4214ac1088003059d09063f382e10436097c0ea87c3238a1fa43fd852b059e0b2c005821504811fee3f491c50fce0b8410d825f22b2091c164800b05fa392416747e79c6607541c18385070e2d6c3f382e30ff51f9e5ad8e3316be377401d82e30fcd2d7e10d827528551f9e5ad821b04be38cc1c18387065e39e4733827704ea3a847598ddd0b6e157c8fb942325de1f241ac87e696b7086c12f8e3307060e1474493d7282a4e34752889d1c15086e7198b791d2a086c5af8e0b16b63a249eb82f51d052d6e0ea838505d22d6c756c21516c92d7e7198e9504362de40ea8383070a4e347448b5b042a2d941758d9d1d6d2d6e1c2838716b20af45ad421b96f23ab4744821b1bba5044a15421b87020e1410d8b7b070e0b845bc8e3307062d7c73c940d04ae3acc2da855f069a4bba5afcead1d120cbc5bc421b9d5a3a241708b79058a0b0c7198383070e0e041978e7924ce5034a0882571d423acc6ee85b5072e157c8fb803b25de1f0c3e5834d04362d7a756cead1d5f0bdc7054ead85c23a0e1c28383282a3a9408382b51c6607541c3838104620ac4757863d1dca3aca5bccb7903aa0e0c1c38e951d052de61c2838316f23a56719826f04c23acca068e789d030ac422882ae95eb07541c1838515e939be01c818b015139263278eb69c331b649734dc9828e0e143588759062a0c6419c8dc89bdf183ca1b40ab893e1d9c2d08215014e02ac44c81b1265936ee7248dbb1d5a10646f74dbb9bde3a542b28eed1b763b0478086251c320ea4409822f10ea39bc31e8eff1dde176474085b5022138660218e951c313c067768dbb1d8215940218e950752206470c822f0f9639bc6f98587235a0bc47804eed80863a5470c8def0a06142407d8eec9bdf37bc01d8e951c32191c28491af1b76140c17d51afa35e3c042b18def00763a5470c822f1cde161cad88ead1d820ea440c87cb05e237caad8c56b235546be6f7803b1d2a38641178e6f0b0e46ba776c64708a53b06283850907c20f5406a95ad1d813b7e76792bd104d3a56136826f1bde107c77f4e1981aa08d41188dbb00123c0474a8e1905ea4fb435d816b1dd938660af8e189d2b193c3268e95193e3b7a230c64d08c1486eaae921b29c556be0f480b7035156b62c283c6ab57196c930417d830205f2ad4c1e702d9569e2b8868cab4b09d47cb55a183064c2c23495a0ab47060cad0c70306811c2e2c2870aab3f1cec35f559d8a72152c346559b8ae246dc00b854eab330ca415b417d82fa00b2acbc1cf09294c2e0c1930a8df71bec37f854eab2b158c38882f1104d564e145928cab230bc43ce558f8c6a1d62ac6c7792b171a943735589809254faac3c1a12701561627a8a72ab07130c23584670d524e22abcc5b707e91f7e25495528baf1c3c2ad85d6825f035c09741fd83fa1f7a353c3850d4e1d62a24c76d2aa1169e03695848b4b169c2d2854ea1f355e417a82eb20513d8687c90fd07b63d827fbcfef1fee0f4c7ff538bab064e2ca24509f82d6058c84f55858b220f2aac1cf471e760f4c79e55819ba60f5c6eb557f8d5a124aabec3cf2af70f646eb5579a01e0bb483d55778a7614cc2d75575a67e0b62ab9cd21189e19cc68f53ed8ac64fb2ab8cf6f1eda0f447b5465f8cc6197c3ac556f8d521d643318494aadb161c115556b8cb2195c3ac52fb83c24bea961c0d7258555a63078215115553763b794dcaacf1db4a6ec1e529b9559635186a10a9d0c1e0f08306aac70784067876d0c0a4acaab0c3270b61557e26c89c2860f4ee407942bf857e0c1aaaec76b275d1f862ce8765019a48843f08ebaaab71d949d7885b10ba226c43e86bd2ab31ce431755578cfe0edaaaac48b00d60f32aa9c6a50925554630380cd26b9553e02692aea8af14c429a9457029611ac00e83caaa9b0f1ca45954b8b1a1d62944c5330a864a22a73d3cb29cd552692e81a4a94f15bc8db5499a296529c7d1546f893a4642a33c77b0956147aa2ac13702620e1c95581d702ea4c6a995c59f16fd4a2637a9498903f080414d41ed903e13c40f692890f61492e933829aa307166ca37922e8b7f4cac18a41eda8ce55241c3881f09e207b4281851f0e7e1d0422181ab026204dc2df94550292492c9308c9d255621bc9cd817902ea) (ReplayFast.packedGroup 6 0x181422089d2a58f0e6c1cf842892674b1c49991bf1fea05dc1cd839f085217ec4fd898d054e0d344d652c79fea05dc4c68537004e151429f825f04b60d244d682ad13e2270415180ff129e4aa42d6823f0b3e54047b351bf9fea05dc4c691bf135a030c1a48932a3cf4dbc9888c0aa37f3fd40ca81770a9200ac29b83230652258416e86930e4143fe1ce839f019a033c87f4ff59fea46c44b051bd81ce46f28d8c1e70272069a76fc5611dbd46be4bb8e5d13c943fe4e991bd129d3fd69ba8ff513f60da40618932a05b07b44f74ff585c2152429b902d0d261cb47fa841f26953fd617085370a9240b434989f700560e741d0898d05ba079c0d3816302a213cc24789ef13ca126c7fa8977057a449487cc2f120fd3fd618e8ff4a05b0b842a4802b06420b6c9af898d06523fd61a389ac9fcf079c9cd4fe186ca087a784c21f290a5022780c1e7288d3bde24f8cf69de71bdc23547218e42102e178840a8e431c8480e82e720191c8617282f321091c6e390871b0eb13bae24f8c669db73e5471d40ab8d3a02aa767c49f0b4248ea766c09307fd1fee87c87fa8b8717042e187589d9351eca224eb38ada3a4632d869499a3413c80b82eb20592d562fc85e90a9d2c26a448b5516120d946684b5586962d52747c53326c139fe32d846a9ce3546ca7a90930aa64242721c67f0d0a153a715c38701be024c0eb4e158eee4dc26f5c25904aa36e62e683409b6b1a942484db1865e43526c8d01905ca420a6c6c32f1b72091a6c4cfcb031a4062672c1490d4a12a42484af584920a6a567d3a710b620849d0488183c65062314c715110218a2566d2c70251053e358814e8ff71fec84a49278b363aca3fec2510e020d122eec4351c2116a636484ac8aeb10d42d344d38cbe11aa25fc53d0a6a16a222ec6470b61109e2b8869488170bbc171903088134bac07743738d361274672412d84d217748d89244820b14cc2a186948207040c00181c3039604b470a941b020a062c0c78deb08463baa082c10506e6109c0ea8387042a2b321b9c12d1c2a0bbc721421fa7ee5214a5d8afe825b390c1c18105070a4e347488103000604b41b98eeb0842108c2048ef31bd63b342af803b043d0dce0818003025a15c41c18105070a4e3474882e30e9a070c0e584d906e61a54636865b0e263b6c2698ef3084a102c6f581a91d9a06442588aec86e7040c0018383020a0e149c68e9105c61d343a281c303961cac2fd842506e606a4493412d9dee0e0c0828385271a3a441718103000607543a68745070e04b477584211de61c9c3878c6c825b13643888729185e08545f44105820a3a4409682f71c2904b672181051d22505c76d845d1dd6063c08382e1007e04b43d988932b2a39d477b445d8206105400141059c86117425f81050206000c210842304f904162ba8eeb038612fc73f832f0706072c1c38e15034e063c08245758aea00d40af8db48aeb3bac25f8e7f05c20bf477b864f10aa158c3888e2a897f117425f803b04ea37aa25fc3870706399c76685751de616dc25f457584ee117225fc45d04be0b842af942d04223bac3e487c50f3e21d425f91c11ded12fe2af81030006108c6f580811cde087c70a445d85c2040c0018383070e0dcc22e8e7f281a399ca088ef31d9a37ac01d942d082a3baa22ec37303aa0e0c1c2838707270cbc8f3437384de0984779940d1cfd041657a8ace820711741b98e43020a3a440818ef3072615b4021856507460e1c6f582c91d1e39fc1978261196e3b6c32d82fd0d290dce72181051d220b8c1c980430aca040c77983a3070e1c1c22e8deb05923a3c6c88e7f0f8e0cbc13087fd196e0dcc76d8187022a0bf48c0445d9c86041474882e3082709b43ce43939c863bdc1c98565008604443e488171d9d0e4e7218deb02063bcc1c38e8f1cfe0414748804304c2215419787c3238a49142098ecc820b505c76d81051dee0e8c15a8383070a0e1c1c9938d05b20b5c70a85430046097473f826311390e4e17b94171db60e8c15a85651c2a041c2ba410587460ad42b283830cd6393470a8db10ae9040e1d18383070a040c77b81051d220ad432e8e4305b209c4170879c820b390c1c991c50f86041473f855d0086099473843939c86041473f82650aba010c17182110f8a21d41c9809907460b240818ef717be09941978713196e49147758edb097e3b321c9c1051cfe37ac7218ec905c647143e191f6820b04140218e42820b0e1c1c18e671d9a040c77b855d020a36246f58e43043f020413985b705c647dc97787c30f92206c3cf83f5015212bc1ac93d9196e3b6a082c3870706399c76683a31c2a0414172821f01320b2210fcdeb04e6020422e41038aba0e4c1c183871e1239fc7338ecd1fc237ac01e8e990102203c40c87b51e02385417985b703aa040c74894171b1a3b6a081c7e903f6193c08288650f06087c0814f018f96390c1c1838523ee0b841758f009fc3504412f95911c853f3602091be9e13390c1c1838504ca1e7417082f505d63854780d38d1d213bfe004956a9ddb141c9a14ed1a67e0b7a760c291233504462b1944281eb0a2ca18811081df03bc0d980f49d6f1d944028807113621f4aac86c49d67127c3b5943a9d5f1c9c951827702fd3a960e181d102d93a8628a937309793a5637e945e9d131be49214e838a62)) (q (ReplayFast.packedGroup 6 0x22fc434887f12a648bc4e447bb94161eec46c8447126618144e94933941627dc1ce83a1126625de34d869d235d24ce1bd81412412243c27a89328f771bc427e837b13ee0504aae885712ee1a6c3dd49778282557442b84fd13ee0e741d089e51cba25dc34e87bb90d2181430387bb13a528167bd8f8907a63e924bac5a114c923c61ce839f07421d1c3a488f09283050436086c30d3a25d2239c5d30bf617bc9e1894080571524015854508e605fa4ffc857105e216c4208c2d076a06e4217490b8c0e2a6241cc767107123ce06780cd121642cc479497d84f606aa4bac9750b3625f24d2c1e324f923ee0e491b0917f0e741d0869b0d3a22fa251c39d07421a6c34e88fa8377030c0d54141892e26940dd84970282128c3c189ee93fb1dec28f48478df21ca20ddc1bb13c9128e4f289c1093a27da167c655059d0e9e0f392c086fb128c42383a6828305041be89ee92a7181430389d72166254a1bec9fd037712644e0414193fa13bc4e0849d09b227dc4fd84f109ca0c8448789e912ee113c226844302e21bac1be814111b227c44e981db0ebe033c30281ba93fb125c4d289e493b71d7c4e8c1db138f033c302935c909b0c748cb47bba166253a239c31d05b506ee27e81bb0f7621ac4268472938b020413185bd048d26961ce83a1245125ee0e6875892db03ec9c849698c820ae24b2c2cd129d0b3e086832f059e46a4922495f82ee0cf20fcc1f90abe16dc9d5821092af01e402d495580b603fc885805a925b0bc4177904e91a70aa44d6454d9fc23c221f8c0ff00b714dc1cd853f073a016c8d5912e80b714dc29f805b0a9a0fc48d588b5aa0a08d4279c23320c10fc67cf85370a7e46aa02dc3190736016c7bc908d07e20e6c11a8955228d0fc61cd895f0a9200ac4ba82db22260bac17482bd229640d41f8898480b7257c2a4802b116a016c4ba82db20fe0af44c2907f05ce37941f890ae80b722d402d83a1214a0e7c850895f125a0d1c27984b111a524b629b853f059a26b4954831f20c216bc11990aa89e7257c1c4835f01a626944e884f3139122d602d895f116a0b8c49648b580b622d411a822f12aa0c2c87449558a6e14fc19085ae925b257c29b853f040e08d4117892d224643442d682a1255122d62a4802b05b622d4117854d21a122d6171895e8f071dec98743f18a9200ac29b80190d2a4d7c09e405b92be1524015805b05b6352a02dcf430aca25544af8d4b073a0e8472e89c5073e3e447cc8f87116a1524015839106160b747aa832d00b6234c22c83ab101e1e143c183f11b7d255601b80431e850ea62ae83a8929347f41d54945865226b2498c7470e4d244628582cd0042009c48880e91257061c87f89ad0eee0e0416685490056008429b80270a8a0e6c29f8019073a0e8403c85af225e4db425681f106461d1c72e886f05b61a4c7578184922326b416682ad122225544ab8605237d24462888857105e4c341da892b0b3e2442495c39d074228444ff8e5d015625f2488c60f153123c6acb844091db078c078447388e612ea474c1e327261452472c6071e59230e0a488c2859b0b3415189ac859b26b447882cd054a243c27890b308a5237649581a291af1d9406786050b3a4aca280c31304550b364d688f1059a0a7428048c3873a0e84253848e8a03140485988c31262033c4a481db054a2504302875f26ba24b2469c39f0742261498589c691870c8c1b3836d12d90b364d688f10a02136427788c3054a061c0138019018a42cc2a485370a8a14fc4698931128224f4166859d06522512469c1db2166028446989db140a4dbc3d3885d0a2a282c192836712d1234e05080210a7e0ca418e83231c4208ac46384b306ce2592463d52f046a3f6a461c29d135922fe4bd8e5d13f9140628088e1053a13c445d84ef117e0db447645018a020a9447245018a020ca4474488b8ba618b2280c4d90a0222ec85988d70c0a167454c4501a166235c28084d9073e0e8444588c706fa230c47487670d3a0a94472860511a6215c43486e927ca237c37584f511d9234e3b3850f093e234a461c325118613d4476829d06d222fa445c88b063e23a2445c39d0742397446e869b09361d9c15288e50b3a222c28748f191b226b448888f094174b1c505876b14214b1e3b28767140940ae31387131e8924ae0bb82de923b461c14d4911854a42cc0f6845291e326b4013801911e20a7406248fb91f6397448848f1854a23c496385370a8a0a742fe48f1a58e174c859802b0042009c00c85fb0bde23c40ed8323123a24c44a080cf12563c4ea7e807525a524760ed80a106ce4baa47bcf131e1d23c696385fb0bde174c4788919063a0c8c3bb854900560b6c47b86f90e5219ac37c90b312161ddc1c39277067e073414787590d321b2c48e87650b3a4b6481586be91ef23dc1a788fea5d725a43d5895ea5ab09cc9b751bf893e53a2898c1f328cd442e010801900f143fe1cf83a10dee13a426750b38c4242ca419c3b52612126441950b3873a0e7c07384408e5f43fc39790b2a1ff0984137910aa05b0f6c8984ff5921e24ce8168477a37e06ac7fa817913d205dc4c681c9038e05bc49988d908ee27ec1a9813912c111de87f81e3258e174c27e86f106f60e741d085ef13e21dac96a862d25be222443f8497037621a4247847713c94b561ce839f0bfe) (q (ReplayFast.packedGroup 6 0x7c03c8c9d0a9623540f98eb102924f042729287091d235646a88f113c612744fa48ff916e327424b85190a3a519c75888d591e223544ee88e7141e4cac4dd48d58b42235447189d9137201d446dc0cf0e29235675b88db11aa269c479c1e129c5236e8c888db16fe26ba478c9bf11a2272c4d18a591399238649489bd06ae260246fc93f13720d244cd48d98b3a0b32469c20504060cf419f81c90e920902465c01f002e01e2461c201117f231c7888f0e8f7f1efc17f48bb92ba25ac1a6895a916f039c310824090e3030c2f9881e90b3152c29c94670d2521062fd827c907b030c13e483984c63faa2d5c6470b550d160c183448f7f14e42a5959d064e1a523c5c32906461a4238ac769060d1bb62ce86bc8dab1d9c05346c986820cf42e68af68d7b0794338c605059919b614582b08c1b1b2436a87588c1334d459484df1a55152617a8861007e47622a2c74f0e821b9a29fc6a30b2514de0208107152a0eaa296c1c12a8913f60248078897312644f144a389c2270a23ed197068111ce00c86fd0e021692217c8c900ea260a216c8b900ea24121f8c8eb00ea273a1d6c2eb27d90e861ac8c4a873f077c0ee81db15010d1610282030e060d121cec1dd03b623321cdc37906be0d745a0437998da0d9457542cd8eda14b20a0c5610755042e25582cc803305044aa8019095627bc085814129b90b3627787828217251400c405b819e0a0a015d4c10f15009e3a4872880430f8488040198032008401383ad13dd009e02d83ad073a0e849b6810b059a17ec013837905460c8c0154379873a0e841d684ad1cba1cfc08585ef13ee1d9c37c8141135a52d442d889b128219ac20d8728859b11444fb87670216009c37c83ad02820e741d0805b095a4db472e873f059a13644a8885b11361c9c3358940859b4d1c085405b82820fc2013c447021643fc1d686ed13ee05044cc88ff132a26144c4883910b6215c420889b105e009c228899c804f1bb41d6899913ee1d9c0a0860528b211f44994019803200860c3810b09ea3fd200cc0211176006420d83ad122a241c4fb8141110221743d3885b1136078c479839d0742009c9b6938300b5009e39f810b0dda23fc37c89f7075a24543b384a302821c9c33585a10d7900661d689151176241c4fb81411102217443e810b073a0e8400c895508e64d549b64019875a245445d89f70282220442e887d0216009c1cd8019073e097c06284290ba617bc9e1891880430eb40a0802100320b342568956859b0eb40858537073a0e7c1d08149092a1cfc3a78747085a0b3420d8453216611041bc81c90e4e398c1a042cd885a0e741d08149092a1d1c34c810b088a13641d686ed02820084013842f09720b344d680e9064624ac0158984897313641d683610a7d10be1d6810b13ee050415489ad252619ac21788a110be1ea44a889d71392238423bc0cf25f510be4fb89ad0ed20504360442d873a0e840a484950e8e1cfc0859345073a0e840a484950e9e1cfc1d6839f08a642cc4788441039210b41bcc3ad0dda27dc0a08999130a26744658379129510b61d684532166042c013854524d61cac2fd8258875b230c1d6844313a50eb64fb8141089a27c44e0919113c90e46302922e86f3166c5cb410b8dda27dc1cf83a1117e26344fd930b0eba27a427e86eb06f2042c4e988d911a5042e4fd83a1073e1bb44c6930b13d21bac4fb875d02160de41d0839f0dda263498589e909fa22fc4fb844d13e2237c4e0410b93f60e7c2a485370d1a0e6c4f78953121e11dc1d6810b227e106c387913c82170eb40a089f713f60e841cf86ed131a4c2c4f489ef09b6254442b882f10964bd40db842f0dd612e408584fd0eba22fc1bc88690c1a182442d889b116e0e4421686710cda21943df880f107a0e944ff845e885b27dc4fd875d117e050435e83d313810eb64f78953121e05044fb89fb07420e7c376898d261627a426d895109fa1d7442b86eb117e0de4434860f129e0b341af896108ee1814306860910b221c445b85490a6e1a341c8839d085a259438a8939059a07944fb875d116e0e44338866d10ca203c1d283ad006e3b3a4b2c39b073a44dc20d870f22691c56375875d0082259438a83631f292596338866d239d254e1d0839f0dda263498589e909fa27dc4fd875d028227bc26d895110ae1bac45f837912a621a21bcc37906fe25924a9c60f129e0d9416649518ece143a49ec69d0d811eee3b986f90f7514fe0a085490a6e151429f80d3127924ce1ce83a1132239744b8486b8e8e1ca23ddc6410e4d1bb63dd81ed0dd91eee499890e8ddb1bb44998ff48ddb13644fb87bb0eba1bb41bd8141117e27bc27d886a927304e4820486b91b2274c49c886b0c1e253c1a682cc9273217c28748d9828242cc2238445129e23644f8955d0c0e495a3ddc7bb13f524ce3dd835913f5234e22189ee8f7743fc1bd89f70f7627a427e86f111a6113445f89c113e21d9446fc6050b36471a469c9d308861eea45fc9f7073a0e844bb47bb93ee05043dd88bf14021d9c49989390556237c0f1851710c6202c92c88d292671d9c22289d51266114446f493382824ebc42b922706920b34a75895092233d5c87848bf8f7627bc22288bf121e13744e989c10696077c0a08910917f13d423b47bb93e227a41bd86f10f7613f4505895313ee) (ReplayFast.packedGroup 6 0x9f41a289b109be0dac02d8205067a05dc0fe82ad042a0cb410090c520c63f6403f803b09761f0c3e491c50f3e27148ac92310c16213c3f188ab014912ee10090631be6105c86e442d925209ec0c9c32d0402080c83290c921da10448729245238a1f0c2118df321c100ae1a2801f06ca26c426f892906d6080c2e9827d073a00ac0c9439d868a0cb42a58205005208041019059217a43142af8423217e010c65b846b2185064e00f89290406174c13e82010326107483141938b72007c49482030ba609f404c832d040a08042af819321a6108c8668df30f8647149228411219d064e1a2801f136225741028203067a05bc19f86e9065a0dec25d88510f72064c09187be86f719545f68cb6855b25cc1b288f8805702ec1ce401f803e0a9c015805b06f6007c15385390a8e0ab42fe82150406080448880f9065216ac290862704d254021bdc01f054e0814101837b12be07f447c897f06da248a1bdc01f054e0c743c1892283fb08141008203067e0cf43a39400803f007c1548653003e0aa40fe820504060c8c4b3835306d6266c4af891683fb1a3c00f837b03fa10b402d86070ec2080406681e3264e4b2c99493b309b222ec04c924d01e2174c3d4902b1112194245dc05b019a080c13e85d326d222ec45e831d11f122f60f5936291770c744bc48b78ba62cca347c01f05520ca4191831d0a72152c34788b7097312e446048b7840a057c39044b980b6259c25c8c6a803f016c13f801f05651e0e4bf835712dd16ae10082031e6a09847a643f192be247a015c05b0a96081429c8201128e0ca419189430d1e248418e86731246085486c82e320cd007e2a585390a8e15041f8802b085a007c03a946c803f0fc40158205004a080c00b801f018a257c1ab842e803f005c00f80790a72150419485af118510b619185aa80570dec0fe83f10ec2005c00f8079004a1e0c21680c50c8200aa3c1c05b0a9614e42a38541117a51b406681e301e61e9c42e93af093e0ca4a28442d840a080c4af835706d2256c464805b03c646748d187612766145426c899302f246c21f8c017003e01e402d837b03fa081410188eb128e0fc40f1919d0f46489c216895f134208fc605844513bd10b64a388eb004a080c00b878286f7016c13f837b08591e0e062891f014223da1bdc37b0552194e509805b040a08044658653139e0fc42cf8f591e8e3dc410a82e312fe0c5c4b546538a7215042d6442d889a0aca1bdc05b004a0804101801706f610b4062865306da0da448888f5042a0c5c47c465386f610b4477836b06462482216c37b040a080c4af832311750dee194832306f60aa402d85ab085a31ac4b3831d09731f844ac442d86d607b4216437b8552016c2a582050a72080c18e83290646148434785ab019a194c1a9836b0e42057c25c895f06f5194e02d8c6b12ce25642ce82151d764adc11c45ab840a080c460835306d623244af88b886f7016c100891712360dec47c44b980b608044cd899f12de0dee2ce93fe83fb28340fe82418646258a0fec20504060d4c1b5899712be244a02dc05b0f062534469899703fa26d41a4834d069624ec5068915122507f64a682a30ca5016e4a6805b01ba0a7c12082a311a607f4494898111c20d3c219895c83fb07f41a4836306b62684219895a83fb24941a68347128e10cc490405b80b60ca425c94dd129a234c02d84b909f622dc46689a71302078c067837b0b5626e43b5955d0c0a215c42e92df105e1e9c43e92d503f916ae4a688d31302081401286410542191c49488e1069e257434382ff0e5a057cac388c280b712e44a688b70402080c32985ab123a23344d389bb03c61d9c440885d0f4e21f449582a11252016c46f936e925735bc4dc491d8972537248cc863101649622d5c5390a8216aa47dc59d0c5d230e1008203118512e632984b89187230ca9a88df84ce540246ac8d511be24941b388fc91bf0d3c1a888ee91ab24844ad835511e922ee45d892112b60d5c4b548bb91760d4c1b489249177251c1a789a08973246425c894d11a6235445d82a115e122ee4a688d3122a22ec43894af142523564a688d31f3512e625c89192abe0b844a688d311aa237c4cd88bb0696245a46ac2010406185c150829b11f6235225cc919129a234c4dc82a111aa23841008203129a185c14d81cf0c82125c45b84f5193a268c9aa8493097124664a688b70f06189422948bb929a234c10180c3122a09f445d841b2a211f7e0a487de90d30ca42904653929a22dc3c182a508a519462ca862e83fb03cc10282010406181445892d925fa4bcc31783950b2a154c2cb82332a02416c0fe86510ca621a248ac201040613d49db80c31239243e0678306920f244c1a58996920b2334464834b117123fe4f6890d09ba279a478c34d12491e0e22781ed0f05234622682b88f0725343c1829d11a222f445c88d306aa2322468c94d0f060a74465844d0a7215042d688d1002e009406288b7040a080c478892f127e23bc06788c30b3e01d40ed8f711ece3d1c78982e3112123c629c85410b5a232c100820311e210b4a9a48d1802e0094062854b0a72151c2a088d1120a51b4478c0a111852356469881f125224041aa8980903f207c477834b1249207e1a4836111f900ae101802a8f07253445b844d11fe235415c87830836107440f48d5802e)))) (q (q (ReplayFast.packedGroup 6 0x16ca120c02b01fa05bc01585390a8203fc228893f0b5a230a0b7c01f005602dc0028203108100ae120800500560aa40b7805b0402080c19482af042a0ac411f905904de17bc86442b180b608542a582050a7208041918921057a416c178869321b10abe1a2834f06460c744ac416f82de0906015805b04fe0abc438801e82df0014015820504064a8c02d820105520c8c18e892512b625bc10a820720b209a42f790648057016c00f827f000a09040f58777269e0aca00fc20504060014951802b11fa007c0b7840d11ea1c8427788f5068e24040fb885882df0c8c0b7402b840a080c00292a300b60804015837511920ac447183f102de0d4446083170652231447382150b3a36c4863440d8052005c09e43f180b60dd413f8869056d0dd6227801e8563113400f42ab8eea4cc2120c05b04fe0ada015c02b02df05bc00f402b80b60014102820325460c8c46a82a900560d444b3831d06ea0ca40fec7e118d500ae002820504064a8c4c5401f840a080c00292a3005609040fe802b003e081410180052546266c48b8351097107f601581fd054e080c02d8607055609f404c82b1184222e454c859d0652239a158c1fd0056001426c83f129610aae21781fc805726ac0fe8203000a21041028203000a4a8c483801f03fa016c155834b1336181c05d802a855703f41028203000a4a8c02d801f122e181c0fe8907005724140159258803f0ac40fe82050406001495182a90be20aac13e89050132007c483805b106a20243d48ebc803f07f410180050be209f415486250562097c00f820525461c1c02d8201136a24044c0832f06a2085486b905b0bb621cc43d881b0f9637cc866840d0846433c86984dd0af10ac60fe820504060014951842d05620aa44b9890113020d4418c895c856307f4158820504060014951831d12de0c8c1ba442d8406001410292a3085a23f447c8347063223d2216c203000a0814951834b085912e61918966885f17ec00243f18dee23fa0fec1fd040a080c00292a311aa207c1918928873b077c91f4345863a248a0fec01f040a080c00292a300b608fc1a2401f873a007c15481fc803f0e741028203000a4a8c0fe801f0483265c48983510481007e1ce820504060014951805b054e0fc44cd88c90c0e1dac920922710fe222c00f43f180b60814100820306520c8c18e84b906ea085415e90bc86eb23e41a88958803f0e74153820304fa007c00282010a82107420384190e5a232c1ba91ad2a010dd60028707040a080c7b48f371ebe3d9499e82e306e90e761f8839d136a0ac4002805b04060aac2f888cd04fa02648f38445134d0e761f8839d040a080c00292a300b60d2c489842f055617c4482827d0132479c2228908885f0fc4158c2b100090fc600f820504060014951881f12510e7600f8205040600149518925132e0814101800525460e744c0805b04fe0adc1028203000a4a8c02d88c9019a23f40ef85f104fa02641f88281042a10b64b7835d0632256a1f8c05b119203343f287a9085e03b21cec00505560ac62fd82b0803f081410180052546097c00f8345868a207c4c0434584be07f61028203000a4a8c0fe401f84be081410180052546007c1aa890103fb0c8c46a41938406539483c401f84be081410180052546207a002c193000a097c00f820504060d8c1b688e112be24020c9c005003e081410189bd06920d841f889a08057201c43e88090f52016c10194df116e3af2002c9f9073a001400f82051d1a10b40fe8193055600ac2e9834513020d4c4ae81390f7d0d161a68993132e136c1a242b180b609fc01582b0873b001402d827f003e0abc1ce82b6885b23c4494440f828e0c521cec8711d190d160f2805b11ca266a0fec17909d656ba0c9c01f02df113402d827f2a8d00ae02d827f040609f405d82b6800b007c02d820504060d1419f833d03fa1ba40b78177005626f44bf8a03123e077410a8005032610b425e419380b6213c42887e310164b0c92c94e313be28342248a12800b016c01581fd12fe085400f89bd040a080c19e8177123e0d145018947065a08041f6800504fa0d742168193073a418c20791c510e63b2c211905c873b064c196839d0abe04b62de812c885b016c13f84dd141a0ab6227844d056d0016015894703fa25fc1028203067a05dc48f827b07da016c10a801f137a08041ae800520b23f440c882ad218a1e7c21087c91be642fa002c02b003e26f41028203067a05dc48f835d12d6251c19681fd12fe09ec1f6805b042a080492285bd01061f743cf8005085a0ab47e98fdf1baa0bf47d842ad855a251a216c2011f76419c0c582fd201100161969245238a1f0c3ed87ed0fba1e7c015801f040a251c0fe897f04f60fb402d8215040210b482d8fbb000a1482216c20504022154002803b1fa500ae1028203067a05dc015890c881f08041019059248a417a156c03b0a4100ae02d801f040a080c19e817703fa0ab410a833f0dd20d14196820106ca0dac49489b109be00ac216827d0976103c2d5905920be3eec92287dd08421e7c82e803d0a4116ae1b582010c1616ac8e287c31be610847ea460b86ca24a41b5805b007617cc29089b90f3e181c3af87c91dfa044431445ab8402080c7e892451fad148602d827f0402080c2f982b701d64f440528081218112ee10183651252) (q (ReplayFast.packedGroup 6 0xe4c731929f1cb5003e0078e5505de38940af8dc7001e395402b82ef1c4a0e4c74e82e10e96073411781091ced015e17783931d3a389408982e108ae36ec00693fb1bf1003e461864d05e20bcc6fe88c11c6a158402b80d510d2057c35d8d97001e39ec72888150e1e349202bc2f1118238d41798dfd072638c443483bb101e1e141588e290b0e0c2c9418056877739ec0af8d9685630bc417988691186230471a850900ae46e471c83d10d71015e1788d9700ae230a084c30b24e2366c9c6407d8e1e3b5a02bc2f1118238d401b82f31bfa0e4c71881131b0e193404582e108ae36ec281850709f24fec6e788691cf60f7c4078819102a1e1441b87971092232c23d8e2908e2015c250830b13c2324c22f83bb1a9a01f403b869d02120ac406781e30f25232e35c88ca9187022c72082f11dd1022e22a93b12752022a3a8c02304b50e4e17082e705ca0b8c72a80590ad21b6c1c9929f1c510e4e15d875103a6084c18a86db08ae36ec9fc8e510ad21a4c2a1853d0e9607341a0832b235a0a9415482571c5a09a41c9405981aa0164004815f118520761eb881c919718fc71c48c188ae10546dd44719c8211c423d48bb988a311c26d8c4a85db0bb495d4835906a138426d8aec917309945ef481d88e21ae440e93ee90e321c46db83d51d5121c61ec83d11b4d0dee197837a90ab1ef428385091d523a7c1f191dd1b4d1ae6238920a81171414283808b24a221547094461aaf2002c230463f8a0e1424ad645ef8ac60baca8b45c58c9a193c7208c9f1c6116665178a2709b628a229bc63f165d11d67e691e288af232c23a8457117617bc00480d511824ec426c82310b42166471a8e4102be01646ab853688eb22ec2f786b90d0e22e433f800901aa4ec423a84d90a0a08c460a800f147a355c2e288711671232e2f788bb10b3002446180d488af11d428184568bdf22ec35c88590bde0b2a42cc8590d710bee32385030a120bea464cb3b118b2cdc24d8b3e9187084c69c82331b2d230635c84d90e961d0c20b872a8d7311d435c8dda917711d426c874b0e861ae43948dda8d7311d428185050d723eb459d46b98a06141435c48b988ea140c2828c6718ca137457548b78a06141ca30849f111712746a6447d8936359223ac4d9038a073428281a90186222c23a847d114b2f0c26d8bba88fb073426c81c5034e222c23a93a90e9611f426d88a518da0d3c66493991b16081c43848a5839a46c223ec74b039a14146ac836906c60d5c6328cf108fa330223ac1cd09b207140d480c308ea140c5de4475911611d445284d9038a07340d3874b0a060da41b18357117212c445b8cc31b164e6245cc74b0a0607342828c7519fe332c23ec317231e11f223ac88b09b207140e681a7275206a406185031172101c20f84750e262f5c1378e409173140c2828bcd1aea0da43888c7505fa3ba245bc503039a13640e281a901862ef40d3871106d23b6417e8c66914b140c6af488b89b207140e681a90e961d0c5e248719c7a12c472048699c8a058c6fe485989b2305242acee905ea3902045c08b1c4a37f41758e088117022c74e82e91ca9214641a8c78909f0c5418c82dc8d1313c49dd463fa75a2c3a2f6c63f2b1d178e2f185ed08591a0634486810859210e9468e689083060c3818f970682173c906930a906b2bbc26f8c74903f1dac31747f78db64dda3f6c3d11ff11f9e25a816c8d2b15a434a47e58ace17f2035c06b1bd111a60c18703277e11a41a04047808e06922e7c0950b9e09623f1c1770fb7079c0d347bf853a4d3a05ac0e5005902b60f381c7034602b405a84b48f73499c1508e668f0715042c3858500de00b237dc1cd1b911bc637b87268513183c14446e997c230f461f8c231bde310a347c5870b5916262c4954a80330064721465380322d52328c019295918b600c959a8c53006437d417d803205f2305c01926cd17c600c95328b7b0064ab245b3803251522d2c0190b4916ae00c8bd28af30064a84454f803253122a6c0192779152e00c931a8a8f006493240478032011a290c01923e513fe00c92b089f7006494e44e38032229225ec019246d06b600c81ac8977006491244b98032472a25ac019233d10be00c91a0805b0064016442d8032153a1d6c64f07591036a8095131e6d0fc62d0923886ff072c4bd43758d3a25d21b9c3890a990d160ea8efe86071d941b942bf83ca486a15ec1e128910ac609f82be826b07cc09a411180760442157c5650fcd090613b943c847f1a84aab41938ede540a0b7c01904fe016c9554135a34a3802015c4ff0fed00a61a394ba804b05cc09a401f8ed2029a002c16f0482064c1028203000a4a8c492801f005613d44218179126e1bc4227893b0ed613ec05c918b00b6181c1bf854b005214e401285470a82111c4978c9d07fe51b406b823f0ba618b42d988890d3220949719263126908fe00f800509ea14e400b91b70851064e157805b047e00ac00f8201040602e47de891103261014158826d01fe08bc47b42b1803e001427a884302f2061c383854b040a00a4101906920de41d4271846b20e10abe02d82410c0e00ac00f820504060014951837f040202e422784f510863ef4488899702f2111c27d876b1326261c4c1862d01ae222443f8825244e4d049718c0b131e0984133814f1f7e3f244b784b50606) (ReplayFast.packedGroup 6 0x35942708b3e929716241e543d5929640e479783d5207d252e4a583e107a63ca24a5cf2707b640ca4a4c6af0d5610b24a3c25b0a860b7a4a2c7650ece34c24a1c6cb0dae074a4a0d0ab211a0f4c84c493f9e8642ac1f0908c927711e48cb49398da21b8c0e94937811a03a249ad161242e3dfc1e98f8c80433d8449a80211ec524d61e983d51ecd24ce68d948d164524be0508b0e92573ffca398fee925329b41ab8a86924b164c25d492381121b2412a4921810e0312280c58f0a01245e48b85fc923f1dc4393490d923e2434587491f86c60d84597419f833e066406a491d923a0d8c1b08b40923b33e41b68b129237079c43749178b7a0e4a48ac4b50e95244e38e8568922315a4216490d86da3382243c487079124260b281550c7d059e0b2815501a9055e0ab816701a9241e30580d4920b15c474849018ee212ec39248ff84a2174247ec629099d23e62af856320ad23de217848e91eb00ec9f541cd84e20732250c4a118d5230e34e88c291e30cd413e48ef88f20b6a475cc7906ca311a266c4cd0b95239e31b94688b97172c1ff48e589960dfa465c8cb1461219e19d825a9077514c1c5482986760972326c6f7030914be1c1847303a512c604081cc88c3156c2db839709621934433852f105220ec23043fd84de05f61369000812f05f41fe809691c7334417a82e9224923861fe84d091bf2f1c5d58ba509362e9a46ac4e109b62c9a015c2150055234e0bd802c919b126462148cb96e62d941ba8b6a918708548e948c1870a051c06a48b79f2e52aa457c76703c601d476740dd83de037406a463b8c7621c62b3951c89cf1dd4273851e90d3122426084c303a60024a6b48598eea13bc28f48558a8e21260b7829a8b9f0a2c2e7483780d2019406a48278c8e03fca9548158dba14c434947f789f21fbe0ca80d481170e1c1c2808b03a91b7e3b2859d270a1b7c35f47bd81220352271c1eb258101ae2b384e314bd0026004806a8b1300242c440478012011a2f6c0090bd91836004860c8f2f0024aba4793801238aa3acc0091d91170e00485c289a70024269474b80123f9a38dc0090e35177e00485de8e8700249f346b98012382a353c0091da119e6004956e8cbf00246d745b3801216ca31fc00928f51716004865e8ad30024ab5450980125532283c00925b51416004950c8a07002435344f9801239aa25ec0091cc912e6004924e894b002476a447980124cfa238c0092735117e00493a280bf002402f4457801247c2211c009115d104e004927e87df00249194393801212f217dc00924250b0600491d083af002425c410f8012043a0e9c0090eb1035600481d680af002403583ca801f002410087170e3a179493f842c801b1dec252958a8013003c0e9800900ae0e8c2848507001a477475f87bd05f60352004c1d3001a003c004815f1c2d002602b804103a600340b5839307de3be40a08819102a1ed4436800905823b72004c0570082002422b8dbb0a0614148ef8d85104d0fbe1c9805700124ec494a8edc8727015c2b28e448583015c9d88c9f1df20bb474941d380ae074c1e884788563191cab041d383a6003478280d5058208c471c41d380ae003422b8dbb0a1246e41c98de108363b1c74c800d0a1246e400488190f9647dc71c412f842a04ba02bc8c11c6a0e4c6ef80571d72002422b8dbb0a0614242b181d308a6100c20d86251d463ad48fb8271240247d20e9c0ff0019028e0c5826d014507368fb803b1b31071629e85350b59022e647821517fd016624c8d5080af230402b83931bbd015e460800d00ae057c70640579182115c6dd81230132140c0e281cd0a0a015c0458eb480af23049d88ea7020e00247728e34801f05ac006c00f2542016400783ef1c6a015c1c98dcf001a048c0e986dd05610fbe02c8d97001e00241f786b50dca1b7406a8e5507c21714a6a43efa542003a045c72307dd0166007805925421b9422f405988ae36ec02c808a83a7115c2108dba80b30e4c6c780090825003e00780591b6e391401a800908ae36ec0e98565083a106c1d58ded262a3bd20e9c45703a636ea02ccdb708ae36ec02c80d507c2074e20a8ea8801f11c4007408b882a369a007c00f1b8e022c36d88588117074c0e2950f09f1003e0e981c5001e05b202cc8c10115003e6cb85630cd600249d48db30c9a15a433c88950f96108c6d3800f00b1108e6cb800908ae36ec21184211b1e47dc6e140599b2e369c02180588ad31ad445b400f87460f4400744f9801231ac00485030a0e1286633849b18c511ee145827c88e311c423cc0090a06141ca308327189d11c622b8dbb07b21054007445f846a0352176c56105d90eee32684788727115c20e8dba856307140e681a308ae36ec3a587430a0614143f7408b8c7e022a084c53d0d25022e438800f1d7d01660048da7248e371a02bc5030a0e1b94256400f801e035431f8dab07be3a7a007c3dd10a90026007810900120354118800f00ae0e4c718865d05c2042402c808b0012115c6dd8b5d118205ac72285070a1247747208e391ca238d41e886b90aba01044a44109801e15a402b86db0726398c51e815f1c11015e007839305c2115c6dd80571b2e368c177865d1b26044c9fd8d8f0fee003202bc05701aa003c119800880af003c1c986db0ad2015c7318e3080af003c11785690db6))) (q (ReplayFast.packedGroup 6 0x1b9a692c5312589255616e94650cbd045e08b8d24928325544a04dfd8ef61dd43484be197c2238a5d4cbab0b3a2ea22fec56d0b861c5c2fe44c9899210a2472cc5529ba30f22e5c7190dee172c214445f91ca117a6fcd4970cba27de08d811713ee0b6262bcc6b0b42167462b4def8eda243a6f6c59f1aa937a6a32856883d307a49604de198ce31a4ab38c409bbf1c646dd4ddb86da0d8462549fb8b9a17244a149798e4625e2318c63113f5371e0218dc69baf17344334dd58b42167c6834b1f963e2e426e7c7710e5125c61c289709b970cd4a1382de9b9314ec29985ac99271734649825a8d8f00f43634dc7807600fc7d94dc382ee30826dfc06329ad36ee3a3873d0dcd36de73395a31ad536cea6e8b0e9b630d946534bcb8ee22f2a6d7cb0516820d345894dab8a6a17f26d3c59f0b422d4a6d1c7470e92164a6cdc2ef05c640ba6ccc763121d365e83d82e5201d364e7da80391f8d2b2e17895208dbf06fc0d143318a160cc2297c7790a5d1a7e34f86de801f17d400740a385de028a427c147109d2aee3798ef28b67079c2d94a1194222aea4d1c9a3159528461ad8a1092f707444bd48b98abe22e249ec769127902b600280ac8ca3001432842d38dfa0b4a4c8c765132123860ef921c88db197423641818302238206ec38701b9211e3bb88469427199450944138426104a6c7c58f03a5362e07f88b49b0f0474ac145c183ce5522282c5c10a0915e600285789b0b2d545ce4d7581d203526a6c7a90fa5266600289989a97352c6a6835f06ca2bba6b7c2f105ce4202640cc8106ba0daca408d0a9aaf00142a593e091d723ac577482fa9222c72144d227105e0a249a0823d07da17426a6cc4706d62c626a5cb511a0a0d7463c4d39873634ae67c836b1625199e33393652431349608d80d485a70b4c19f488b9116357267fc0050a9932660a493890ea627ea583cb071932311c1a88caa993332641ae8c36960f2c6464c8b0699a30b4419e4ccb9abe330c1a68cf2998356044714c9f8eba19cc35f4c9d9dee335a1d0c3a11861324e19b82fe9903320424f8cfb16393206592849b165931167338e9524f52f4e5e9926098870d2c65d499989f62662616c6f10309308e5f9821519013086048825c982b142ca308059893e01622f5cae7187a0d9462c445f88be134a27fc5eb0ee613fc25d8eec974b2e945c8495b92b6074a58bcacb162d22b65c788ac95972b2ca2e8b9e98171dcc3954b27964e2e625f6d38b05de0f525d3cba729ba2e425f0cdd707a21fea5e9c74712b52f2e2de89850e2e074a5e2c65b05fd2eee2708bda974b2afc1ae8b6a970707741c54b5d86b22e0a5adc56926ed2d56564836517b51fae1a587ea96931be44d64b39a9ba2f52593d43317ad22d645a8f9e963f2eb41b28abe95970d7c1ae8aca962f2da45bb8365156d2c3635884ac95db084c113841383aa104a566cb9d06ba2b2254acba31782127c5de4a5f9c22297a17dc53b0a861acc17d4a5fa51a4ed41e341f9872e07e252cc7790c6e1b3c29748439086053a529cca906aa2c4a51ec9a315ca0d8c5794a2786aa2b92463d5352a02099c4634a138672046c16f4a1186920d845714a0f868605ec477833e941b28347f182611f8d2836133826d20e5237646e82fe941713845914a0397a20d946ac4a0182d60eda4ffc5690d1927ee33c957f08591b1e0208fae8bc71ab42c9442f885e1b1cabf86a90bc527e685f823121f927de1c180d493eb12a4a4549f184de294a4f7c9ef1e9123567a286098c122354a468b2e93bb277483249df84de277a4f7c2611ed127b613782691e6d27a6a928f3e93cf2d6c133826d20f10ff61fe8fc693cb14c429e868c93c7098488449e191321afa4efc26920b1277613090c8936b173412b49b1936226d457f8357163d27662e681d282fb05f485649d7a4b21cec36a49c58ef21b9c3a989c492ff0e0c19a897e93ab080c0a8810f009e035403780910059274e13890aa939f3ef498344878012121c06a49c58ef21b9cac689c4939b400c78f82331fb9272e13982691fc927264b1802104d624d2265c147070a1ac472e867903a6047426549c58e8e14224e0c14f0b4e39a24dfcfa122ee08d485644cb838e1254265846a937b189c1378273118e3c3a4ddd38b126a09c44b149b986760dfa4dac34906c62c324d8c36106da0d5465849af80de182a4d5c9ab19c20d5c65349ad8ee61c9a4d5c363069232ea4d3c56908f20bfa4d1c35b06ce0da458f49a198d63bac627499f87be0f646e5499d91c61fec1ef83ce9337013ca5344898912074a4ccc5d10859265e048825a932b12f48d649938eca1b124c8c7670eba35fa4c7c5610aca53bc85d498d8ad21a4a198c33109c2136c5a4498b8706074c4aec2fb12b926263a981d10925261e24786b2930b16f43734983a2b645da4c0c4e1162d25fe06a897b822e23ba4bcc56d1d1e17f24bbc009079925d62b486930a621aca4b9c837044925c64a481d292df129c1e4496392c654f41f094da92d7010456649678a7a49d24b2c41b0f61258e7f68ff307b63c524b0c31303a5257637e842c92b73bb4356842c92b3374c3fd83dd11c733444718bcb215d255e2a1825a8fdb1fb47f683d71fe51fb61ee87ec92ab255484383d7212125561ee83d12135254e0f884f8929f117c93a494d9aba) (q (ReplayFast.packedGroup 6 0x358c2ce8b969c27089c4b98dfd9426104a5e9cf4b217208cc8334b319e960b9c79c45e997a617a40b2816b16621c8c38e851e96632f4c2f4816502d637f4193831902be27948d68b309bfb37f420d851e9bdf05bc71c4bd382d6057c2f48def06320c9cab08b3184ee09ec12f80ff03da0c8c1708071056e2f4c2218a5d12821e7420d8e13166137be2f481ed0bd237bc7d6829f1cca174c7d98c571882296c63488f31e534b843154e6582be05ac2f48def1f5a1c847cf829f02ca01c413b827b0bf63ecc195830123b63b1c20d8b310a3e3ca43ad948306be39927d9c41b22613eb607f82b69bdf05ac4b285e896632c4c59e8a231bde2cc27cfd4ab1cbe48627ccd01905e642e27cacf9505b251943cb4f958686283c0e494651ded0b3e852907321420b3c83f4f91a11e1aec7e54b9ba8ca269a1dec2f11736083410790e3074a20643d0908f077a432c118910e9f1b002c7374f899b360bbc1718231203d35be6b790b505c6449a445c88b05ce43e2445d12505c642ba2f4c0ff11160c740b58165056e0c841c2800504ee17ec2fc85e90f02252422984050c42039c76391bd11823cc422f91da911703fc4454d538e8e1d3c3a9895a93ef27dc16d4bd3870e00145b1953f1d8e00548ee8f2b0d5a14c429d9261178a22dc17f89e50e3a1bdc77a488b91160adc13b8453080a3e1a445cd53054e05ac0af829d06524ad4191838f0702001413d825f0bf617e42f4878b1f121c84906841b03562bec7948059245236fc5e9405980b2222a7c4cc57134236ba6a9c27b1aa60c6418e815f0bf6106c0d585ea9aa709dc07f8453080a3e1c15b83231aa53e1e7638b632379354e07f815f04f6106c0d5816b02aa17ec1c0838f053a0ca43c58d5300c6535ca9f801511de3dee3908c4e9ccb33e47328d40916f22dca0a4d53800a09ec2fd85f9083617a434886311aa63de66358be518d2309c3f08a5a9aa72bec794836b08f92bee59f8b3d15f62b543f08a2288fb354c23e8d5e9e5324b47e3819121512f16a558bc508d5176679485d89d5f089c20986f90c9b084c0ea8227044a25cc209801b003a1932705d26d2a7644dc1ed915290cf024443347518b9a0cdc3a886a696a34ce4037408f811e152a593cb51164d3416705801b003a3aba5a8cb511a0a0db458c4b5186c60d845a84f759d0218e414d49af935e06a27b3c4bb0e4d2af655e94dd15893d9600480d5011a00b2771cee30bb51ef604687bc9ec700548f74f15817e02c425a415382a62c7e31f938088c7044c32f405788c6015c1e5801b030924ae4958b1f1e3a0f7478a4b1f87be0f8c7f949ab93562e445c2834d175924364868b1e9ec32c4c67884df19f126be8c389ae9ebf05e492449ef926a0084132938a93db069c20e81a2925f24bc53c46a3973e53745eb46a18d461a82297c9ed13dd05363bc80050a5e197a072c14d01c93d5e6e2870f1b813d562dc8c7a81cb0394a544a17942e52fc50e45eb9c8a17aa4ecd41113b214a279fca3729ba2902755c03d1d553ca68f683aa925324a41b18f289317164c4c54f29950e0d2453b489785e6225a793c7470b250d561aa8cd296170db41ab8b0a9e23137c6b94f09a50a0cfc1688343005a071c0e4806e9e0b0a849464c7b8abe31ec1084eff8b8a1192640c4a11902352a44bc70f112d32bea528cae9d7b007475e4bd98b3e2f6277ec41522613be62b889f29def045c16d4ef58292256c318874f2b56532a779c04f09f13bb61f18f749dd709bc49a4ee9829239a4abf822a9dcb088474046a18e8e1a844cc44578406012c0449411096a115a76ec499177125de5c8835d157d16162c289769db318848de80e724953b56066927c9da3117c06a4a0da72a2832763c6211d8d3b3e2288d431d4711141e549e39d4609bc4f14ea39d4642b2764cf4307b64262763c0e7053523b69ac88ec9cf30a2c73c4ebf83a616243594ebd8036061441b4077806e01da75dc18b02513ae60e4829a9d6b045c16f4eaf830a002233ec335030919de15c8e8101ee0a6a291c67d0a4619da754c0891d4f0a3ca3b4ea384d241ca553c4df154d3a7e32c87190d2912368ed8b63091a123c2c792dc9d3b0e041c38e809d2b046c1a14e93822e0b72748d3bf241a568a747cfbb03164022492cb09124a1674657475596761d546794e8da9c60e2ca4a8d7c9c2f30dc1a68c78995f385c65783591a1534ae1cd8d2b188139167228ce106d62c3a73dd0eb1a3539ae73590349cef0d7c6af4e6ba11a0ba48894e2d8dae15a47164e65921e2a8a72dd0db211a08c48a34e5584da400a4e9cfff13a645da6d5c5431b55337666f859d19b939468a6879d216136be8a3879d215515de2bb8daf283e33e2722c35f06ba2cba705ce0b0799390e68d8e419386335a71eccab06a63412602d3cb29ce31621feccd71a420d94591417d82fa09cc1fe492596121674a52402980520dcc65445778aee36ba183cc05060d116e22d89249c731d2414d4e35992a30340978d3a9c632e544e18bbc93cf3ef44f34cbd86ca32f2716c705128538ae71582f105c6445a715d09505ce41ea714d113228244e416790fa9c4b2e541b28ac09c4316746634e139c263fc40c78fb29c2f529458e4e138322062c81b4e0d9b8e0842705d2490b112a965528d528dbf071c36f4e0985de37ca700c7530e8a) (ReplayFast.packedGroup 6 0x2b9a6d8c30b0e412fbe5f2834717dd35d66208ca906a22c4a67dc837062235d265dcb0f293a30f20e0c1c90382068a47ec30d061e0ce41bf80d490d721ac47e48c5a7922314a518b2e918b0dac1a88cba8a6f14dc4628cfb1b61384e1c08383005133ee19683590a6d2c061188f50905f33ec417499185e6406247ec2f111bb3eac11790f291ab34dc1b58b2c90d70bc41d0c23504623d721bcce1706f20b9c598905b0466420a10fc2311e4500a6014821e86e74a34112858b00ca110210fc3730742087a051c0a307a917a67d390b5045e43ba012c02511b903864c887610ed6360a05ac0e10169103e1a38b00804f1d040134345822e1a9a167c73f10d509ee0df8e12845b0b3ca908e2883eb062c80c41d7881e0caa080c22d0ada17a413b827b1c7a39dc2fd8eb30f5e106c20280051d0623f408286dd0d961b5c36d81012262041436b86db000a114c0eb8ec72b31075e32c821311ce0d148de858b063e0ada080c005053e04040fa844703ae0e140e58e27044e06a446a4845908a319a73bc3271c7b08b473b8e3c9d7301648974e77845a106c13d82fd035615b413b83230bf61a3492d85769c7b17ec3484e3996c63d122f1c3c30bc5389e001810307be0f746de4e1786f22f4a709cd53092137f66318be518d2329c6134dcf833a05b269cd08320b608cc79c419d833a065c06a4ce1829e38e48ed4cb79ed64334117907a89833d441188f7c89134a1c2608489196d329e3b288c2845b106c11647558eaa32164e18c9c825f2fd4642812f19c529c653e8a23069629c2621ca7d15460d945114afb86b2329a4b8c2331b2925be1178dc491cf2d8c1148970908b346478445f989761ca2225c66527310ce606a83391d250cfe15785630ab2454a116c22d03da0cfa1cdc27b2a210de617182f11ee608d4895433f845a09dc1bc833f0ace1ec42d8877b0a3e07d40e082b711ce16b42c3829a867f08b41bc87b104ee112c0f991310a3e0cac39e87410eea0cfc1808e3923b617e41a181c905360adc1cd94831b1517e60f9851f0eea1ec42bb433f83e6147c3ba87b1067e15da225c379045a17a4002827704f6112c17b805103e605b4202854e889708b41bc87b104ee0cfc0f9851f0eea15da19fc33f067a1cf40de851e86f34be41bc822d0bd209ec2258381071a0a9c1c7829d02c644c418e8afb1c2617de30c8f4488970de411685f91a56001413b85f70eea1ca43a387490e9a1bcc25d86f90cbe21142c9801d12de112c76382b68bf317ec1bc822d0a3609ec2f482f700a2113c2fc82b686f317a413d8379054e0c8c0b1872115d6296c7868075189d0de62fd8c4302c61c841bc4cb78b8a49e2621c16305fd23166218ce0877b3e1c15b422d84ee09ec1de822d196e34e471c88c50356462c8c381130bf6373c6fe8d190e9633226fed1e11c4d373e73b8c669a7332dc11683bd04ee09ec462895f03ce06a40bc85fb197e332468ccc6d09b63192664d54119f20d1c6644ccf85360ada65fcdfd1c7a0d7c1a38cce996f09eca8888c5845a0ef413b85fb118a3ae2501cf2929c523162bb8f9714063d822f3c4db1a3111f6798912e845b08b41de85e904ee09ec23e8f091ade179c69c81ab2316461c65f874b271a0c8418584bf1e89179e7848d6f1c722cdc65b83011e8a12fc65f88c50bcd32fe0f38c12996f0c843b88fcd1b9d23161808fd1118a0d747e94b3799ca476c19545e799e63eb41a3935b198511f611683bd0bd209dc13d8319064e544465b82f7116e3a9492e85e70aee3ae41a18e170e8e498423e88c506ca3f4a2f3c27b2a22001413b85f70bce49ac66387551c2e126c7c88b3719de0d2c65f4f918292124439f8f90996f097c2f4822d04f6544419383bd04ee17ec2bb8eb9065a198c19f874724c232dc4e18fd3a90233da65bcf9d1ffa45148549169224200c42b28cb69fa33e74854822f21cd39de73b8cf29e1331044e18c669d7333cc59d83651abd385e7fe80d32092062c5894dfd9c2e311a331cf9729560cfc19e866326c937862ce862a85a30014169833d0a8e3ae2116c5fb1bc208b41de827b02c6544417f827b0bd2058c0288781063205a413b85f9056e0b44329d3dd1c250b4618c80050aee0e0c16982d10ca615343a18a130b123c222fcc5f902c60c640028277070e3f441498291134e1d0c6fe86529fa300142bb885585a60b4442a4de1864e08b2501ca03237508b61de85e904ee09ec11685fb1bc13eb6679835d167537860b181ab1bc20de61bc8c409bc3058c0d5872106024be47d6422d892e0ef42f4827704f61b8c37281690642058c0d58de10e4208b43948fcd8e921d347e4c6f90f2d08b63908fad045a384c1498291022e23ba7decc411f6b53746334fad9e8a00a46a5839b1f2e26064c08cf8877b0c8c1de4f918e8e1d3c4ad458fa51a089c4b9858b0b1e071c0e4845f09293de60d481750a9539968cb82db028605b271cce392955304e0d5926907710ef614e82a7063a0ca47bc83290b6209ec13b85e907020e34153838f053a17ec18e8329182639941de928d044e163c9c4894c877b17ec00283bd035606a48c5918702ea152c037894d078b0f14229494d80b251821decf4515f625340c8892b077a3e42732c88b1c2622d2609c49702c606ac57d836b182538e67cb92189827357c5518c131aca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c8468ccd1916dd3a5614d8027134539de2b886910e3e30ca447cb4d06ba34020bfc38302fe37a44474e738cba046a2eec5710d2246dc3499355002214f432d94b28a8305142ee83cd0a82153a628c963271600844488934966352745874977866a29da169d1cd05a5251659882e305e23dca461cc6b18ae30946288be30942230a418c83112ed230e4a288c290630d6c1b38b0e8f2b000c081942907be0eb203bc077006e1e52175d571107e3acc41882eb07a2526270ed12f07b612825eccfd3086125fe2238e1088eb25fc6994107820e11d25d4cba90b422f626c8d38b0042098c4b14ac587ae444255ccd9b1b212ad655a8abf158a2b240558ab89b8b01b42c88447079536862288447085237247664d299e760f8c84843ad9b4237141d68d949a4724ac1ed883f262612c47884d079e620a6c763948a85db258c7f98fb7200a0bb47f44ca78ac23872095d10d2006414c8be9129007204aa1fbc27307ed2d5e801916f22a23b7c8be43f787ee3a6401e88190f424fac000818b20850fde81c914307ee454a051c83f014624aa4bdc38f12f62d5c4de88de96af37945ab4c79822e23c46a74c75a9ba352a637ce0b0e1e24d2601c2271d5e34925abcc5718d626f45ba8b7116ca329c5ac4b558e8e1cf42fe4a119422289a375d38b04da258a33ec3851182045c33e43db8dd60f6a466cb5506c60d845ab48519a4642e2418cc031e791bae73b883107b23a521edced107b6214485543db9a520bac7b783db223117160f78451063a0a8c1c78d0686f744148909173215245a42dc837a80571cb42e28e7309420c844668be718f231bc63b8c751856181c3af86eb005523364e188cc9ce744847ce917322ea3ff4854864f006239ca764c56b0d1e4ad4a3486768cfb024433e40e5891a039237fd3bf24ce096c37f84ce906320c47d54e95a136458c175911a9cef0f5c1f18d2918073db41758f8e90a30bac89146bd83ca214424c86bc919b233461e46bd8d7a300c1664dd596b22d945b980ab16d52646435899117a52d165a294dd19b934c62cd8eb69a0f2b0c5098f9485a70b4c2164cdd9baa33725a2c97f168a341a4bfc5a10b3a34c21d7d30324ba23041958dbb0a8a097c002816d028a4f04127834112fe12d4732920d0ee214f41e683af116935b673b8e64962b0d9c58a4d6984e63f2a1d7c3af0bd5359e20b89bd93ce39e44de4d299d920f8c1eb8f3c9a4740149f4917c98e708d411884b11ea525ee732946512f531c67d58f2f05ea3d1a428cc71093231da1d7c3af10a20f647d58f2f2a523d1a1d7c3d707c63e141d78f1696871d343934ac381aa045c6e548bb9dee50e474a4851a2c6455c81f889d21351ff61c189251df5146e00283410ffa146a26fcac309bd1716428860918e622ec19884992acd127630485c51a5212746b68b431acd2d162cf8d328a4f149c24f849b1a45149e6b4852709ba2d126b4cd2f093235a2691cb2509ba348a79cd2a70a26077c58d4b0ba41e0c3cad1484990923a021aacb0b06aa2d5a793c62704d210325e1c7271e4e3d9a4e6d4d91786099c4e64bc3a21a43241198f688aaf372c13e43a58aae0e9251ec385001d268e4d18a3c824300140168121018923be79c88ee962b2c7458c849b16292e1e5e18b6f06a62e1a579c08501d120d67a288bf06f220d40c88af295c73d1445f837903222b8c55b835715e53e8e7d18c469bcf07849dc80ec91a70cf46f388d29e333ffc78c8d8f846a3f1a49bc2270b1649246c74295852a24da7b0c5f3145d0486305812086f709841bd4dcb8122372a258c271096132c63b592ce971f32c45c7461d80ca3d822f1c61d0bc5038628580e0899b191c97c41e9816e07a214cc5c90531024e04984cc9c4b1dac99349d582be27524bac73f12e91fde02587f686f70b8c1bd49538702254a6edc1911b3d3466575836118812f3668c8c6689bf2f5c5e684df158935ee7538fcc96974bb437b93190d6d17162e28b4f16ae136c5a54b17923a389257fc349160928461b38a11069e2bfa51ecb171bb628f2658c35b069e0da465845c58b8a138426e8d7a9d2b0b6c74a82d89bb7376c58b4fd79fae0d9c1ae8b989faf2b141ad8b189fab044c90f844b05ad3f4e2e3817f26413f465bd94dd17013f363a881d29f5b33dca6e8d5c82370b6c16c811b24d5289e5088c31144e2da214cc29928713e9e1dc921f028e1d2a683cd7d29ba341a6a9c73f1aa53e8e0f18a549f2f09241dc4f8383c651027c0c16f056d29de08b82d6925b24b4a269016945f105c0804a1ba98e286c53b834b145d20be4178c6a9ef3005402794cc9807181c6014c73906a31ca7bbc3cf2af6238a7b5c06109f90dce5b191bd06e53d8614a82249ebb17048c3806e9da345747d14da3870a3804195451b9b4610b2241c51b0f010cfea618440855f0cfc15790950aaa42420c6ce47031a37ea240c48309023b42093c1e3024d3d4608e802c9e730e0c16b4f299a3a167468f4f119e220f8c1ef913a9e471a74a3e4f119f063e4c1e98f7694bf053c52f4f0d866e118a759cf8105d63daa73bc2d70cca0d0a033c08d00ce03a22e2cf111b0117060028f790b810886110832a891317142444e3d835249a46104e29806e010479045e78bce34822a5c0af017a079c2a587e69c2f1c74619cde90d252b9e6198c3d0696) (ReplayFast.packedGroup 6 0x15c418c91b7002208943cc8b4507ca0004a10868d0cae4db2000c49708a216c415384150ae246dc00882250f3219ac383868326aa10cc00047998bee36cc5944001892e0a9c17091b70022089400a800508a216c412f80eb168a0f949b68593178a10b425785b50bee22fc313800125e21e64851881b09af0204abc43e587460a9c24b83b307ca208c44f86c31f59037622780dc839b369c596859d1655037600782af001e02ec1538159039a037422885b103de09f407b816302d61d0c46087450e9a39b4195872715da0bfca0b84d709ee1ff42fb8d9e92af36f42abc22f1c95073600782af039915264e18cb4855f114451742ad984209f20e6c1c903de072c0e68117001e02ec14f82ad0632155a156c1c902d607bc00780bb053e0a9c15684ad039a23c40b1917f088e072c08b84510b6203ac195866705ba0c044aa8e5d0a7a150c241805718421c1c274943f08020abc45f862729ee1032176cc6b18d2318c62d946f189d07360078451145e003c05d829f054e0ab42568163039a0bfc195814f251a466c72e853b0a7a09f49b28c20839b05ac00780bb053e0a9c1568163092e25844ab82ff08a216c412f80eb0e42315c47282ed07aa4e2c705893503160734005854892af003c14f82a712ad2586008816b001e0a7c15382ad095a111c2288159082a46dc298947f12c2524c11384cb0e5a120a4b0c00f053e255e15684ad02c6371424282ff03ad251e29989fe923b54e4794400f81fe003a0bfcbbd17462b045e0817f16f9244e1ae8b6e92170d6c66b45bf974616fc5de400f81fa003a45bcaf71246150c4fb485190a20dfa447c71f0e320dfa428c33b13b121064c791548e2337f463546ed99ae346c68f8d1d0dda3432384c20100da00b2263c4c70e591aaea3f94688d4714cc34643f7926a0fdc4b14677882a1cb22dfcb6116fa02ac5e041098a6204222a7c6f7278d046e028854e801f113c74e815902c607bc228811b064e0c641918e8101ee09fc06e805b001e0a3c04886190b7e1adc2e3833b05fe240c38e856d12b612b22dfc1ef1d3a046c18c832301ee056474080dd001e1864048828f1cf209fc02d84cd064e058c22885bf09b20bfc20a84ad137a54c445f862707ee120c27b89ff2b4648d21fbc2e10e0e1a2c38f871912b6074c2da848525e24e2a083cb5707ee40147fd8ff3020e3eda30cc091022e0cd44a345bf82360c8c00783191cf213340b18497137a3d1430c8abc896f045c19a86a687e3125c73d89c916c62732007c00f0836003c26c811b0646279c718430593ce1364718400f82360c1419183271d3a058c22884b7001e0c8c18c832702c60bfc45b849707e22c5c35144b786460c9c74e816308a212dc007c2f9120610cca5e800f0ced12de18c816305fe22dc1918327123a0fc62288433059e19dc5b1936c860b056408d83231d02037426680f706320c9c1708163092e11444f3830505f20fc45b182931d0209fc74e8451096e120c4ff857118a2243225bc9e7254654da1f8c29b086640ac3514305892e279c7e88e8104fe0b8474e82ff0e5a0aec50984830d4640ac109829303a61a641828ba90fea2144593870910be1c44287417f8d3a0fc208dce9d02b207bc22884b7063a0ca4151838f02361aac34889790b7e279c35c84471bd205fc07b89f68b7f3a7425b838f08a21aac08d83290d221c644ca82a3063a13640b185bf088e1a4438c8e771bd21a4ca3f81d312ea12145f68ba28d57046c25b82a3063a3a740ac81ef0d561ae442084f70836385237dce1518591aae74e80f70e86046c25b815902c6106c26c82a306523a7422889e70b7e1aac39045bf98d62adc5ba8b5916e61674485411b896e0e3c15183291d3a1bec348871b0e561be44da86fb096e0ca4348838f1d3a0a8c38d872b0cb21d245ad831d02c6046c2df471b8d2211442b684471c2d16fe0f78c0308a2279c2df8ba9156a366c6c48f448df712dc1c782a306520c7474e81ef0df6163c25646fb896e0a8c18e8e9d02b207bc37d86b91082211c07b84cd0e8625dc41a46fb896e3a740ac816301ee13343a186ab0e423d144638619156d1aae22385c48b7f375463544c7a546546225bc1591d02037426680f702c612dc2df83210dba131c149828f0d55131e36e86d11d3a24e450984c70e4213dc5b7871b13791aae14d87490836247c4d145bf896e3a040ac80dd01ee3a7424b832b0b7e1a4438f8719111e1aac14786fb09591aae228897913ce1aaa447c29312c11aae26c8b6f0cd6114414d85ff159a52545d48ba50d86460c450888f10be3ce22dfc32b096e056474080dd03de03dc74e816308a216fc336867d029e12b233ec091066a255c74945bf81ee3a042df83010e422dbc20d89e68b7f0a6c3a0874908361c9c4d144b782b23a0406e81ef01ee114457186dd0d220cac2df866d0cfa075c35584b726a916fe57186dd06561a44740815901ee3a742df830105264a8c58589e7122628f2585d19316dd16fe14d85bf0e821d2473185f50e55177620b84470bb92b8e0ac8e8101ba3a745718b0b051e02446eb893896172b8c19081591d02037407b8e9d02c63a54149893914263aca571c1591d0203740f784cd01ee11441958ecd051e19b433e81d70e7e0b3c41a8b0b15c519f6048867d0cce1bfa766c16301ee3a0474a83011d67)) (q (ReplayFast.packedGroup 6 0x2520bfc01700021d4c9c481031c4e035c193844f28c1035e713838307021772015c6f90eea1c9a00bc00103de114400b80d727be10542b58419038a372490291b70b62558495a93c12606497422784170802004c00a83210db6253c16d84d100563b2412d9277134500ae00081ef2782114414f87210055035e07f801703de035c20c8447089e105c200823f02fe03dc7798319137905fe00b80d70832111c2278417080208fc00081ef075e0c9c18c817e875f2e8c90285311d8a013c779882d16de46141ed423f800207bc0b68147047e0b8419389bd08a203ac54a8ba9137e3c6425890aa847f00040f7816d028e0ebc6b3823e875f00040f7816d028e4f042288329054625ea11fc00103de05b49e08ba316de08fc45383b71bc908fe1db8d8a825f15c436b89fb1221035e1538017000207bc06b8319025e071c92e950f08320abc902829f04fa113c20a84010a6214cc1138c210e5a4bb445f8ddb1e8904be06b831903de03dc43780d5028a0a7c112844f064e000409794611b15035e00b800103de035c0e48ef324b9035e00b800103de114414f80fd01ee3bcc43780d51182050c0a2832b044a0abc13e80d7047e15c436b89fb236e111c0098e111bd2146c12e423f84fa36ec1d7891f0051035e53b9497075d01de2f592770bb901661e78dd3046a08cc92a8bd2802f03fc000801700b2114495a80d701ee16c4190956103de071473286db047e484427c8013088e49cc03b89a3144e4a8c37c8ea707dd08fe4ce8d1881af005c02c84512ac24ad40514059889e03f402c82a306520c7419180f7002e000406b823f000207bc9e0816d079a2f1c2508c1506ce2cea1e6c97f225d035e1518329063a0c8c00081ef08a2035c11fc9532422004c1128d8b152a26f49ca88c681af4f040b688c328c2050c496846d1bc90166227805880f73ac46c3922880b303dc07e8017000207bc03d815101aa01641908327242208fc49589a301ae1dc41e6955319ca1a94a6b845e879b0edc508826d0df225042c483cc876f2dbc76e8fd6847f0c9c051c831189d016607b81ef002e03f403d815101aa000402c80a3063239a48ed86b10cce37140eb40a381fa0004051892b01ae2a54136894116c6545409dc3df07ba3d1a06bd12f16c6362a051c451088e1bb202cc00100b101ee00081ef278205b492e814700b20c9c4d1823f1cca49dc7cd405980f6016423e8d8a80f71144a308ba71b162d1478c866d2156098c883401781fe03f422880172ac20c8c18c832705c204040f7829f01ee01ec17b815105fa04ec099800504fa0354048802d089e111c000845101d636dc21484d9014637141db892b0866130c6428d3b1aba32546068d5b01ae0854a3844c3927e45dc258c4b122c910ce22880eb168a0f8c1ee8f7f18e654521dbc4510dd9025604a812f80b222d2051c4d9000203aca498d87091a04bc04ad4611cf501ee00084510202005cab081ef053e0c64193816d00a2001425a807b089e07bc000925d12e605b49e08e7101d6111c70888b50146518200bc0fd002e025414f844708a216c437086cf02a204040f786ab04fa03dc00780d4825f348c8974017889e111c228810104fa07bc04a80f709f2005c0a880d5021e0a9c908829f04be0004075812f064210cc1e48eb90dd904be1958dcb1b6e10a426c812f19ca0edc26184f6825f089473883c9116a22fc313812f107e3c4469585b711ea1c1c9a9412f989e390466d809786ba2ca204ac44f000207bc0b69303054e051c19580512782025c10187e7049e29dc04a86db0e42046e6278c4118ce318c24c94dc812b025c0f780510002080c3f38095049e01ec0b682a7028a4f042288101088e39c407583c9085213640518548812f00040f7816d26060a9c0a3832b028a01449e0829f08a2150400287e702360fb43268595038a1b6c7328447025e38d404b94dd138624ccabe86bc8c9b111c22881011ce200040f7816d27820144002811b07da1f9c0a3829f24ba25cc981814522fe03ac45a80970806103445f86271e8a53dc4998e350e0e126455245dd95ce103e598835d081d15262a48cba87ef00143f343b78d4a33941db877115760fda219d1db0cce210a1fbc68513f63bd21f2c0050ae63d9a175c4bf26ed046e0a8811a80ef222c41f899f05d5015602a807686ff4a6c4c942979a5e1674696400f81220dfc2e688288003000419483210956125c254800f053e03f42238297000a03dc15783270dba1b8c372815902c607bc13e857307ee0f9406a87570706384c3268bc287cb072c4bb83e487ef111c25584a9092e0f244fa801d11de0f963908fb50dd10a5e00780f7055e03f413e829f00020ca419386dd064212ac254815903de111c20a872d052e384c561429782c6125c3908c750dd103761e483c700223132000c00f055e113c007816b03de0a9c22885b102b2125c07b800101aa07545a289568003072c00782a701760a7c22380dd08a209f400082970d221e0417c8de91b6e1a34214853309ee060c61042978002003c05d827d039603dc2568005054e05ac0f7829f088e037422885b1092e0a5c17c84331b6e10a426c888f090a0fdc73d429784fa0cac35883e51b6e053c2148297111d0f960e58c78800312b400782a702d602ec14f80dd0cd611442d8815902c6125c20a84010bba) (q (ReplayFast.packedGroup 6 0x1e6614582b688131024479479581860f3476295848f071cb40ce918916851d5e13a8cce8ea71cfc498471b8ed21afa384cb6d18d628c45b485a511b51bfe2b5868e81f7011407d85068ddb110c6b546e9a7b24a1c37987248c9b1b7473145fda80a4d445ef45a5946201d45b5456f8b4a36ea0c0c6c7080a0004320856f0dc6259422991bd01ce17d420d8387075e193420f856d0ace14d429985310302555437493650bf91ba60738387063a3e1c4cb85fd871a03520c0d1bd01ce25942fe81810dfe3b1c2468d068bfb039c2fe831d03e227da2fec6e90bfa1c841b6cc6d06da2baa374d21102be0c7411588348dc700044b446d78c0a181c60346c78c821af600082b28d57064456046a3918e2daa326c0010c82193415c466d9c86179c68d464d8c82106c20f85350a6632cc3d88453080a46f43268f31035622f4943848c8c9b07ac3d8939f0c873b1c229417f839205dc0bf45fd96de25645d145c591fa27da2e0c5350a6235e21ddc399077516fe0a886de8b5b000415c454d89362202181d22f1106226c181454983a2074a282c505122d1506506817c8a7322fc4638273272a189a261d17b020112c67568b58848f16e4123449d8a0a1f92241cdc70d8d12065e78bdb25ee2b2223ed1a301dd116e37086430b61111e0e9830f0f2d10ce10184b504b609640b7874a87e32a3c0508b2c879f136499c43cd89ea06aa1e1c015003a01e2074c05d01d10ede1e18492875b0f7c1d643af8c823d8453143ad87a23e2a1bdc313044d0d0e3208100855b499c21442a7a2a245dc1ef8fa8847f167c6c14221a51a297a0f7cd7b1bd507a6303918283a3173412c41078e724a4207bc77128c63f2448f40db94ee27dc0bb86fd116e0d0a06cc70d1a41035e4668d0b06da2c7205ccb2d19be0d9469b40b7861a19f406a40ad96722e72048cb6b175a0d4c5c2408b96ba2e7a02ac725252e116a000c0ff000202441c38381015a11440f7809103a2015405b816301ae07540e58385070e0e0400081a909b23b147138c23138613c40454055816e057c04881d504260e0400080b702721d4c1c18385271a075c35a80b902c6114407594031d3a040412f884100a902e600080b702724f5404840b78122072c1c3838100024f84056c0b71d01024600080b901fe114404880db03de03dc00080ad01aa05b46e7817502e605e409b940301b1036e22892f9012103663c185ad0ace3682056c00102a202b2048c0ff0121024e1108e80812303f400081ef020e04e409b8131012248144cd8ec5088e07b420a85310aa214cc29a85390a9a3e9c11f815101261d2c06a80dd02ea05e4a2b872d055a4a1c352825b13ce2a541bd888b1799024e00081370262153409c81ef02a21d2c06a81750e5a26bc15683ad04b60a8c4f388ac8123041c153809301ee08fc0008137026204e40f7815103d21d2c06a8d4f02ea05e438493d901b603641948ce50122341c74040d980021d2c0f780d501b605e40ba869101b20a8c1c7871b0e561bd499c40d99d022cdc0eb8d070d6e4d52049c2a7020e08fc06c8001026204dc09c81ef08a205440f4874b01aa17047ae80db075e0ca436b86cb1d020a4c4a185fd088e024c21443af82120eb41518220875b3a04182c31d044d036e228810104fa0ab4299854313f61a4a06cc0010392036406d8d56854f0004083813702620c1407b823f03de05440f4874b01aa05d438482a7075a0c7419482a30f621ae446385be875b00040a8874b000204e47cd42a78002054407b82a6860b08fc08380f7000204dc09881ef02a207a42e08f5d060a0eb418e8ee4875b000409c8137026205440f481ef060a3d743a5938d075a0ca47cd43ad83de114419582a30f620e3c2c78e1d11865184445430582a20004153c74b08a20a7c080827d1cce10a211fc163020d07a667f819c820f00040f7823f020e00040f481ab27c20ca4190832702ee13d420d89bd115907a608384ab000207bc0f482a70356070419083270dba136453b82af8e423c22095cbcd1e89041e00081ef047e00040f7845102564b0419181ab27c21464157844709ea100c20d8483075a3a040838305051e251c4cb4107875a0c8c00081ef25820c6417080011d02114424b8b45095a06ac26c81c127c207bc07583af051e265c24085cd03a61bb4083848518dd0ebe1f88e30875b00049f081ef2582114414f83ad1bd21a8c15643ad80020a7c18c81ef08a22e6c01242af800210540d5412b82b2000422881ab27c2070428c817502ee111c27a841b0d220abc18e82a70546171412a891d0b7e272c09542af800206ac27a8519095a4f840bb81ef274a0704228832b09060abc14f8f9a855f0004223817702f207bc2288955029e37142658e5d28ca4c5a156c29f055908fe056816c82ff265c14d4091812227ec12d40958ae6261200bd4391b721ae2000c0011d3a005a000c0ff012a097c000801703a207bc22880eb1d4a3744a01810101ae21042d886b500ab000ca1481d5075a1e5402a40d7aa1e1b6c175409581fe005c3a681cb0ea600040f78ea5012a0abc06b804f236e1004223841501ba1354a2b40d783a205fca8780d682ff389c3a683830e8a0e043938536812b005c0008ea503aa084c081874d0e8a1d4c1c09389055e05fc02791b71d8a113c20a84010a6a38049e38725093a) (ReplayFast.packedGroup 6 0x7b455f843d86a22e12212c31f1d01099e7e5826720ed0f4e248848f0b1a0f2a17ac53d1029098e13a92b8845308a43b3876919b508a6699876f19bd057617a915282434074090815d20a90486131812120ae40741e9903b04523ee41389521046a08c47999025084a36c49e6442587a640ec13184c30242415c2ae82291f720eac40791c51061098e212904f07a640ec1ef83dd04c508a680e822902bb10f40ae8f328453415480e82291e66011411886cf2049130e1e9903b008640720aec22f02ba4092212d01d02d63ccc11a84cd20a9048600084c31e660f4c090822920aa040421244c3a03a130c20f841b20a23ee40d5826d0d55130e09084c287a740741e9843d1e6615ac090822f0d1e40921e9c3d31e6603fc1e98f33203a41541188f6b20490f4e11490548243161c0908f33045308d480e4121a03a10f482a812100c208c481241218242410431d83d2824310f482a901d0ab211443128e2304625624812903b245a164478295931d8208a4813812102d6415c2ba83dd209d0f4e312843d20aa407481d857b07a60ecc2ac8231204a01842808d5510221e1c2d186b502d60554249904f089a51822c3c64720a905763ec864702ba0cb4711828b0526409c385832f00a505760ae879b20ad0576419858702ba089a419c5d3087a3ccc13f828b204e16e480e803511f2099412191c50f860844170868f0b821c82385c30b1d0a3bc400e86a70dc2191494c46cf80c247a2131cf33087a4152114c22920aa01b42c8930123d24074145822b008a409c7dc82630c8203fc5d4831f057118ee02491e88453388c31e806b247a08a41f7460d854a0c749e645758b723ee4306826b0bb110f621e93df207510f60b586470b62071407f83c3209e15d407f863b2a7e407482b8045087a3ee22bad0410fbe0f4493a8e0f208d116e20191bc887b413c07f95891b7e40ec2ba905523721c2c21e816508ba3394711886f08ba116c367845e8aeb0f746aa8231101e409440d85a70aea10ac9e9904490630a2c13f8e87204d20b629e800512924ed425282dc90533cc476395431a0d0cc61988d70904f13845534823865e432a40bc1a10e591ff63ce825f1d3903f607e8c7d0c8e1ff404c8e9d04be106429293d505c2000c0af81631c4e54823fec0990832367429247e580020ada3d7ca6f1e051cfe7ba82b88e672dac5b68a3116ca2dd43998b708cc314a44cb81a28a9700142a54551971e15446258b77069230ea2a8c707115a0d5c1b18c308a3705dc1c18507008a4b021d3c275051a3a020d3c4f5034d04be09783a688e705dc4f6412f826204dc19481510e9605bc74084730e7e05441c18137000200140f3813102ee1f947b283210e9605bc4b980b50652057c09c825f0cc24d7c1a08db70e8e1d2437e8dbb0b26146c3d7812f0aa209d48c382b70c4a113426c8187117e189c45a8e43107e3c4401d91f50102501a330c3210652057c09c81e7000239948c686610dce1de415b447382a21d2c09b813102de0ca41c18001000a1b3c15b847309710746046829903a20fba3f2c32102721f8e0bb8fd506791f7600095988e7f058c1d3c7e3083a0e9a37fc28f0b01141611885048b8b37e46f2456788f21712282c26f04da3f72209c00108d6119494383c327810dee3a3873f08260dea27ec73f061e23ba1d4c76924dd0a0e3b3849f00ea0a0a1a9cba314762df45de8bb910662eba14fca8f1516126c546424183162b0203fc18f025101e607f953e80a7421402990d9046244ac1178f7327be445c0af882704be1c843ce4053a10a014c03c912b00fe0a841208f73053e1bfc88b92f9224a0f7c6aa429f80fe01e4895858700a60a84a85912d04823dcc8428035051643dc2dc855f04be09fc4078819102647143e58875048608441a988b88483014c03c912b00fe0a8495f815d864216c203fc079225601fc4138f7280ff01e4895807f0b6201e4323912a80ff01e4895864700a601e48958e9b04020a4c2c3815d225a01fc7f586e5224a421414590f704ca09fc120856b222e0f7c203911f110e1f5c1d4424180f21a3c895415d8c7a159c28292a480ff01e403f912a82a705740a94079a10a1f94842855900a60a2c87b829104fe3a6c030824100f209940908feb1d0e1f748e291e9102e21cc0248eef1bda445a090c0610402011407c815f02aa059448481211ea20352120c24100f301e4896424180a60a7c030828b21ee09fc842816b224a47a47b58045222e3fac1ee8d550fae3a1a029c24104be42143ec912b0ab208d47b9815f206200fc02987210421014e3ec912b210a08d47b9800102be40c43e48817251a4474030805309fa445a120c7d9225609047b993cd063a3a023f2c2351ee5090611a908482a700040a9407f8fb242143cd912d04e200d4145824121ee1f7403f879f102e029432380751aaa1bfc88b47d980024f6c2c38304848309fc14582408f37161c31e950a84833a1c87b407981fe090412f80792256109631e952a848342140af903102d6449407f82411fd61c840c5842522f6445a212ce0923ae04a2120d085008a1094a9f91170e4244741e8952080f3421407f80790462436203cd1e500c2090403c90f7008a20e2054c07f0fb21e6c43a939d01520d645ef47b18656397490c814e8c1b010401e8fb8835b074c30693790359)))) (q (q (ReplayFast.packedGroup 6 0x19d46ac42a3989e31a45758a5b18b607de3b289d0835b14a415640578efe07dc227885908860bb4277805729e206b4744844d05e60c8c17a816325f20a8c48e8ab885eb000c6a792810acd0a8e62b8497094e0c7438841d180061ef412e41ad8646000c277805705da0aac74481f710b207b40d68ebd05ea0c7411541ad889e07dc42c844305e61dfc17684ef00ae3a24395829d26aa196425381ad02d61bd4a788163089a4be424b82f50c5a0c740ac81d113b20a8c793873285472ae47938ba883a3172c3c98428835b0c74a054057800607dc42c877f05da058c1798443089e001427781ed089a105c202841f0bea17ec1d78b550c9a1a4c61981ad03a2196c92d8293287e0a8c02b948a854705ac97c8497094e0c7419a8bed05450cd63998d910d450bb6277872d03ee113c1d7844d10b20bcc22184a700061dfc0b18027108e0c743cb872105d90bce0fb84ab10b10b0619485ac811726c456087eb0115095e12b805305e640a479283e1205d095e17282e70241080e3a3895c83a30a3c5ec414d88420402026c04d04ae0534026828f03a105360ad8003009a095c08982f709fa053437f86e1058210fc10181511585095e00186e105ee3c341f74203861a0c2c9be94c2809b000c17b811309fa056c101830d009a095c1608343097e0ddc1dc8337066a074c06a843f0b010d0e00186371e1a12e212bc2f7022613f40ad8203009a0004322838f097e3e5c15b420385ee095c1c7832a809b000c18680b70f7a4ae4146804d0c8a0dda0a6c0030c6e05320e8c00305ee080c74081d1063e0e340008a7714b20aca160c00304920a3c2314257a32e20d431b84be81bf000c12d8257132e037c1604107a37e166c083433f8d061a2c21642c98006079c4834079809201e2163ce67067d0ad61fc8440843b000c16041f9800638b434841d58aba504c44341cb8aba0eaa0e1c00316b506962b5951c831b06341368273217506367e7826f200d040e0018500810316841d4407d800a09d406088d2809b000c14c85488007000c0268e7500fa38bc9f180030102105c7274081820637340018ec51b2a395c6fd9425122e392c2b881d503f61d340e58553082a10048db8e3b09aa00541cb80810b6e39fc92986551c7d058604085b724a5040e77c800280fb013400193e30205013603e804d122e36a4783404d80fa0584026818d0206245c0ea81fb070e0e040af8e810002386c12f807918fa22744308ec30be63b843e183950afe1ebca0b88650c9e3a5a0c6cda900fb000c20c8dcd1ca6245c725855503aa15f4026800303f601f4727818d1c8e1c342008e3b072e16dc2308e3f282e38bc327827323f1063620a800280fb529c001404d9222013403e80030092040a0b0c9170ab237fa026c04d1221040e48b81d5046208bc6de404d8ba61894001804f0092013401780130e9a0e0c3a281cb070e113420a84010e4a135408181610b6a16dc2dc825d1cf9058648b81d5042622fc48b81d504e231ec118822f18e1040e001804d0386013c0e581a51b9a06346cf8e4681fb0e5c040878880fb1904727400380060d0c74e40039d3a245c001807d1b7a155c0ea407d800607541188970800701f412f8917000607541c18387281e03f404c803d04fa399c0af80ff02d639d463e81030c4a05841ee83ab0462204c7278e3b10ea20ca0b0ce4b1e061ebc6cd8c7a81fb087407e82c880fb097c48b800303aa01f415a85250592010c07e8df11bb237d46fb827d05e215f4327823d03f20b1a03ec25f122e000c1c183871666399c0b0807d1e06393c7858dc107c22b2a03ec003007a01f42d181d505e225ba2d1c0031be654843e288750b463b4c1f08dac8b470754765822f1ead01f67258e3b1ca636541f085b700f90586001838707062ccc733803d04be245c0b080ff02d631f42d1862505c21ff476d416184be3c0c7278f0b159623f41ee81610205245e1c3838100024f6a488c00118f923f678592e51c3d23ee3b68b82884b109411248a7914e53ea47cc777071a0a2c757412d8aba04b2123c2730b6e02048e093511cdd020e134832f0106091a47acb35069a2c0a473c70f0bb61e3e3c7852291b710a42228d6a919b078434e83a8918f07748f548bd864616b20a0cca7028119ee2ad867b257a3a623f4c70f0ab616e45ef8873238a1fa445e48c3865e04b245ec64f1b1922b6137901886230c444b948a784de09a4835488fa44e1fc490a48559e1e09cc7a448438b3e2ae2143c607050d20fe3b288fa8d9f01243674839885a12ec2e1872a88bf072c22f47f781fa1fda41acdd112751bfe2e486fe82a703f40a948338aba47d203dc4a700f51cf612f8a108d5717ec35543398e9a0ce22bdc73d0af5115e000845689fb1d3c27e43b78d5a0eda241c3a3090505ee0bd8cd0852b019414a47ef809603140cd80fd0fdd20c60f280011f0520560f38f5c80af14f402b481183c638921c2c38519f51f6692c8e8c8f37056c4ea4205840a2152100c20111cd17662ae85d88f0f080c7b247518706283a385c5711319117e0de845e8b971c5c2e54631931218c2217c005085d1aae2748b4a8b470e046d143398cca0ce22c3c0fd163d15ee3a487508aeb13bc53943fb885a0fec4cc45018f7a0962261c04f234d0f6e84f83da85470a941518ec7083e0ebc22988c70d46) (q (ReplayFast.packedGroup 6 0x39e411384f90672257c7af47e78e422112365c6dd075912a615480c3083a1904365872d09511f0e49a88e71c151b2e1548647018602bc254c3271a5511e60328af2810b021433a446188f20bfa19ac01d08c101663bc8445089a169c36582ed0952007419a86e50dba0c840b189f5064e0ca447780591f7912a617685a724e622d425483c88e932e9c48588e48d97125c19ac4450ef21f0c36d80af064e0ca436587e70e920cd474183c6866b3a0c8c283351a551f9e3bc87c58c72074a3e1c4450c8e27123cac3dd07c62c0209dc13b1a511e3678f826f1e1d1b16a4f86c48e4728b41b28ab28e2f1f1c295878c8d2700d4a7c45998b32209c55484dd155d195e5188b7316b2078c24f8ed51101178604493908b7f3b64159456d92262e52283c9df13b90b5601182d504b9098e242863e834f0a3412a41738cba141c345826305ba05cc72681e7034d098e2b6918d0df24d6c283868b0a6619740ad830d061e11c4131828d18261c7c0e9831d0c720ada2b6c17726b6141c345853303ce4f8413188c11bf1141e0e88e6289f71c5c38e839b03a6141c2fd86bd0c4200040f68bc887371c8c27d839b0a8f190445e44fb8cae15b434981d18d0a074438b800509f617842de850689f7074438b855903a219fc342805b000217ec1594377800a13ea02dc27f00b6151a0e8c12f0f86030c3e181e700021b2c2df83772b320e0c0e8827c86ef16fc3e1879503ce1b2c3b88a4b000a19fc342854703a60ddc38c86f50356461c0d4815f0b6605d41118b508f870ca40f386cb000a19fc34287710f860b0474084fb0706074c1bb871903564e7c07185b28f871b6c05782c08b6705442d9474da68e27621c2c43f070910ce0f386a70865164668d8a0b1a4102be34280050cfe13ec36584a50ef202bc4ec86870c82156437b837707061b746ef83291d021f0c4f985910e9a0eb414886750bba3c54ad4467582a2056c3fb45918b2220a414d867527b24c0a3e1c6410ef2114400284fb0f8502be3428451000a19fc27d85590dba377c36586410ef21a1c1508321015e0114a9f93cd0e9902be6ef913108a2001415482a109f6129404c87c5015e2c1c3a18d7514e2033447647c593e60eb406185dc8f870014022953f101a01843a644f98622149427c46d9980a257c2f546d38ace1c8234ac1f12781179636c845c8a1315b438e85e50a1210b22c4c0050b110e5636986951d3e0e5400c47bd8e0e1a423d7c00115391e6e0008a8c839700f40e5479786ea2e623c9ccc9188230d41a68c6c8f134ba4ad4478791e651ac4584745807e50d22a5c1e123290f5e002816f04961d120fcc28b1c79041608281f8858f46f41634199808a06641f740bda0660f5c81c40af83ce00142a580af017a00240ca87e6875b0eb48974745896a03521d6c74507ba0eb23a2c74507b20f5c7be47459dda44ca0d1c139028b56a40a2925d03ce152c0d147438e860ca45fa832717ca1d14097835d15a91d163a1832917ea0c9c5f74743800229243a18c01019e2ff46088745181a0004524828383c60a0a040c1e101011d166088743089a303c3b28c0117fa00045248c0f138e07b40ed8ad48e872ff460880011492110c60681e3088a041c6074711871254dc1b08afe8a3f0d2c61a42eb8baa3cb2165c2eb0ee6070a13dc647059503762778775261e1d0c06e8419089e50bc00986d9264a17ec3ba8e190b620e54150934c81bb10643a2844f0bf613bc3ba872b0dea0aac99187430d064c94388800503da09f48cc8443236e004c00a8185269a39fc145874d01ba1e1c13d851e8f0f1474243474582161d0c38887750e8a1d6621186928e9b4d542c986fe8e8b13bc22785fb29e11d0e27784170e591cce1518c6a8e4b015c15c47118bea13bc2b8872c889f015c22788d082af021404381568e1b1acc0e941f583ea3f2a385cfb11f5e08c47db400380062422188c00306211bfe001883882cf000c0b346b980063ad2353c0030f7903ee00180fa893b000c24e41ef800607ba07bc00301ed111e0018446816f000c05b45678006159a06dc00301b5005e0018016896f000c25b46198006186233ec0030cf91a960018a768d47000c45d4679800624da2c7c0030b1d12260018488833b000c0ce467580063e421a2c0030689197e0018efe8cb7000c682419f8006067a32cc0030f0d15ee001857a8c9b000c385464580063bd231fc0031d7d18b60018e2c8bdb000c74945858006161208bc003022d177e0018b548ba7000c4fd45c38006253a27fc00309fd168e001879a8b13000c4ad458180062f2a2bec003134d121e001848682af000c0ab45698006252a2acc0031285155e00189388aab000c4b94549800621a2292c003106d002600180088a13000c2c440478006011a283c0030bd91406001879689f3000c3ac44d58006170a269c00309a512fe00185de897b000c3a144b980061ae223cc0030d4d118e001867888c3000c32f443f800618fa211c0030ad11086001850887df000c28343a9800613e21cbc00310dd0e5600184bc8727000c25c4387800611e202fc00300bd0e0e00184228703000c1f7437780060e4a087c003021d074e00181d281ab000c06a4343851a51e219ac00319ca1a9422f891a85eb2a245d180a116450806429820085e70fe48de42ed80c62032156cd9f17a2) (ReplayFast.packedGroup 6 0xe3c18e832902be099c0a88139026204dc09181e70d2203940e4816f0aaa1af404293fb002e112c4f387e3240e184c0f7864706f107be5b384b11045005e0e4829911de005a042c16f039215548c3808508e21f8c36484fd03dd11c65c393f30c8e3c9a072c4bb065204e4348838f063a058c1338151026207b40f3821d0cea11c40ce8179271a039473c84f913ce0a4c2bc920709a635bc8ba848d0941039610e817902a2067409c867509760ca4348815f04ce07b407289e70af2481c2f440e582be054409b8001000a0b2403784bb063a079c238821d02f205d41c7832902c604c40f6843309723a9c2a185cd054a134c31f80e508a512ee1338151027204c409b81e700020014740816f0b6619d4238819d09f6024c25d44fb826204dc740816f04ce054427d81d10f0513ee0a881e7026204dc740816f08e204e42a844bb8f1a1cfa133c26702a204c409b85c70865099e0a88131026e0014371838f04ce13ec32086bd02de16cc0ce872901c617d425d42678dc6099c09c831d0fc62e1a133c6e30d8e0ca409c8131026e0a940b785b10cea2474133478d826204dc2199267085214cc8db4059875a01623abcc49069a30e23a6c1e503c62a12173c2e70fd1090613982408e931be420e8c0a86b70d741ad8ac08e8f033c14147018e0223fa25bc1c70621122e0e484b688bf072422f41198232122a241c4830e8d177e3b685de834f02340d3469380861a4a30cc1c90c31188e0e486228e3f114438f470b8a6220b229cc25f0a71131e71984c68df700145e143fb800a0fea373c75705711ade3bb86fa8bfb462c40a454184be1502135c26b0bf902a613480a8802f005c06a45278a16149a33ec3890fb112de0de84b685a70014169466d827624fa30cc1bd0c31188e0de867c8c2b1ae417f448b8916259caaa461380a64e34090453f85de3f2a21cc28f04b61bd40e94437813206aa21ad35f08a205cc5a443958f1a09b442a437d83da2532013c2b906fa1ddc27d82cf004e4a2c29684d505350df615c877726aa53c40d5852d0e9a0a6a16dc7ed1fed080e20f841d0e55046e01480ff849209f200cc6e1064e1b9432381c51b9203fc1e180050d6a046c898839502be0c8400c832905b6110c07f93df0b2a46e428584432a5a238c3fd8be106f9046e36d864701fe07141e193df02be0c84194816505b6080c3908f09023613643ef88710851080e2298435086e10e43ef830d023500de3a18a5b18ce2e5c6344031806e380c79d80311f8100668bf80ff0406006424187471dfa114a101c53f09061d1c8bf93df005e184c00283c3016a01e410193e30a89184e07f917e8a7f05ac8bf403b81fe0f0a01cc0050d6e114a00cc4830e8e45fc9ef8327000a14fc3098611007205ac2a28019120900e6309874f0ef2120c3a3917f27be00e401d816b0dcd00ee2b8865d06ed00e68bf84830e8e0c8429f928327be00e401f803b0e1500e68bf86130c2a188c3a487c309061d1c8bf93df0f1e0c8429f928300724034804816b103a364a01cc4830e8e45fc9ef878f064214fc94180391f7e3eec40e816b1f8d184e8bf84830e8e1de49ef861308a200bc0b291e900ba56243ef832706420f0c477832902d6100420a844d0cda46da3e1d01500723f123c7d01900723f2a3a4cfc300724042336c5350ae2170c6dd9203099e19b466088448c27120c3a3802f294d14fe228861327be3dacac4853e8e8f371c7e08039201d1c7e30b86152501099e133826104da3f9206bc0d7121a127c593471d8e22395485b471184de35a2369c8ad20a51ade05a82028aa7235463541618062154c0b045838b0654da26ac4d525721a9c35b828f13720352350ca2f057119e61bd93888be305440ad81028bc320c41cf8b1885e70bcc229419b833609f2020c0431c5100ce020803f0065177e3b487631b05175e5488a7906ca287a225c2d708960b6a186c2e10da50b7e17f8117061a0b7a2e9c2ef05e20482132c2651ea9038607085168b071c4452945098bbe1c74211850881af035c6c24579914a2ef21c9c5830725155e4e18b9c89f315540bc8678897f0ae412682b6807b07ac9c34037807a00dc0218f0e89530744396445b8c6a15e21cdd35507360b3a22bc7190e3e074a223c5f1097d10b60f18106884b092415c43878ed20d16067854a86731dd4987432588b6114a101c401088102be9cb881e811311f444040698e1e1e3c2eb4055864e015202cc9e3174d015602c84190952191c02a80690dba0eb4057832918bd01a619483bf0c72011402a84a908a201a41e1884880d311442f08089008a00141e184b50ba610ca02ac4a9089a1074320877908a2001431c8055008a479440680c5096a0c84194805d0e5a04bc0f387ef01aa0d140bc82ff0fcd0156194832700b2106420e84070952191c740863900d214fc3208779000a15cc02a832504061a844c58550840700141c3842d0406094c22343258c821de4002857300aa3a0419281c9051a0cf42a843258c821de422885730a7e1cfc1018557075a115c7bd4203800a1d1c10189d88337066c3fb40698ef2191c3208419095215cc2038059083a111422684510c7201a414586a10dce074c14882a5064e125c32086b50c4a05640b1816906721d2439089ef0f8501a6740842508f20dec192831f071a350c034872d03a6))) (q (ReplayFast.packedGroup 6 0x144200fc06703ce00949c384d9258202640bb80b506320c9c19181ed0002034c00f804300ea02040638de70ec636041d3935a810300040f68327063202d4012817700ce079c9c384d901a6007c03a851b064612f47a1826f12d23e82021c1e100ce079c9c384d901a64b0404c817703da47ac40487a9008601d404080ed0d36031c1cb8c9a808707848f5880511361fcc3b4893d0cd60bfc15d8e610372152a00fcaad14d21da42d0801f1132228c3f8880b06c60e2c55781b127ea49da012c0b5063207b400080e5004a010c04288051136537453485a1003d021692c834914e9010e01280e5016a0c640f680430d3a0202021d4dd069231fa012c0e5016a0c641918001004a010c03a8a66808700040f6869d00ea2a042d080ab0ece4a440538a470362228444c885f0fe2143c18484d9042624a4013c06703ce0004013877308b646c41cd852d0356214439f402581ca02d418c832300ce07b40f3800100862a0464385a10d3a021411c87d30f9a1f443d487f1113e03bca7086c30d8a026415d866b297a0092042c0e5064607b418c8043190e168465580011502019c0f38213010a0b0c09581390e7e051409f408583da010c1918319190e26cc4db80011502021409881a70562086410980e50b42027c05a813705c2019c0c3814d0b6a171c3e087b5024a1b4a0a6c00104b6265c8f284bd116904fe05a813e828b1ae42a18660826307b402183230632321c10a8bf701ca16846558001150202d403381e70c960b1409886b9027f0ac4891816b1ee104c6073813119cd027e04f820901de353411d41398fea1ea409c41378b42082c11d87d30fa2200444f941d0ac21b0a098c2c50dde04c409b813981de02640e041378f4a1e8c3e787f9047609841994131836a06bc7308beb244502160f6832300860c64643800104261cfc07285a1016a1a745408131010a04b627a86c4810b228445187a90faa03bc136823a8087039405a8319064600043b3812d14da299c46785a10d3a02ac0539291148e228444c88a30362217c40087f10faa39841848951283a0fa4095823b058a084c10c84d90aca010c1d98ed914f60ed453f8149010a1cfc098c0670a5902161d180b5064e0b8403381e7030e1a9c12d81ff2aee1eb40928085207904b63b381e30f22041c1ba8c83088a3222072c0b5064e0c8c0f680e519ed040621c829a81cb537409640b5864e0c8c05a80e50202127c191832719ee00041938aa124b220243d489c309b2019c038843701dd04b61a48ccc820307b40808cf282570b0c09f8e608203019c0f380010a3607b41a48cc281cb125c03381ed03ce4f044a640b583da2a52046c5a1015902160b5806707460c641ea8b63010a0234047c47f1e5d02361f0821e810b40641ee83e1202e05ac790406da036402c8069013065e04b201bc1e7006e1ddc3df4037806e05ac15492b5063a0c8c0368067065206ec348800100ce07b40f381992582070435284030e421a4462b89a122f245dc8259165048e3ffa01bc1e70646019c06181c1063a4b0435281ab00de125c154832903da000414e84f50d221c8462b803680df019c0a2406d80ce0aa40a6897c80cf04dc036806f0552039403380c300d9019e047918709d60214047806d00de09f48cc854303ce00040028131011a0ca42e6853b026e05bc0e794c3016a019c943800502c60c741c788f70e19023e036806f053a04e4036821d038e066c0008005026e08743058175032e0214037808f063a01b4154832903da09d4a478c212666150c0b1815f071e17f41e2863e811f01b40378085026204dc0f380c304fa0a740478dc3033a0972047c53b060901be0368137011e01bc072d4a7020101be047815100da01bc0988137027200047c087990335023e0a8806d00de030c0728131026e04e40f3808f133646dc29885330a4207e40cd408f82a201b403780c301ca04e40f380050be610a40958525011e0872095c5f3039205e446d819a80df01bc0f680010256190c15b412b80de01b4320883c80df04ac762806e8257068403681ed026e04c407281e707ae05e413b808502721cb403792af02be46dc29a83b906f204aa037c1e7026201b409b81a107ae0394125819502f209dc002860b038e09340b78429259a057c03741a9803216c20d0c06d04ea079c0728e3d00da068400084bf035205e42998137236e236a0d0c2790b8e38f2072c41b01c906761eb83110d4d0396000806d027204c49fd81e7032e04dc13e83d7056e021407286110b9a06742ac9378833b09f42e68001056e4a4c3c940e580da04e409893fb032e09f40429199043902160728001000a04c409b8177043a02d4042806d056e19040ce80c3052a09f20cec12f027200040728085065604c409b817702a2057c0b181ed03ce06744a693db11690676734865919c103960008005026204dc0bb821d016a01b40f682a908a502160368177026204dc09c81e702de534445988c10dfa27da036c4bb071e079c04284ed0652057c0b1826702a204e40988137000a039410e8675059206743c1817529e24a24165864d0866279c5a8806d075a2e8a072c4bb063a04e4000838f03ce0214276832902be058c1338151026204dc00281c902de02d42aa80e50342205c57994f10dd20e6c00482cb092a0df445a40e5839213d40d440858976) (q (ReplayFast.packedGroup 6 0x425c836907d18a60da446141cf8b2a07c40aa84b71e4d040e32081f1063a0c8c00b81c1035e036c2ca80c505520a941948103038e055449189bc8383036c0628017054a0aa4191831d065207c40b581590382040e9bc810283831904152852f0466141c0848226835f00042368df907864c0a06dc329002e0c8c15482a5063a07c400080db08da502c32e8143078605b443b93790df21a8a06dc0db0652117455c40db86520c8c63580c5002e19ac152831d0002036c52b8c2517c61a740668215035e1afc44c88a3244e1f541408261046d06be19180db065231ac3ae876718b2015c62a40db86520c8c0628017005e0a9418e800114b631ac335807501b606bc11c87d1113e1afc34e81c0835f036c635866b039e2f741ba87bd035d073e03a80cd042a070445087a90d2e2b840f682831855070600093c50d7e1b0c6148699092e1a54a9f938881b731ac3ae876701b606bc10a8c2f00ae30aa0d7cbe900ae2f9a06dc73500ea08e43e6922711561d0a062c0170cd60a941548323063a0ca400080c518d62dac5188b5909622d942d285a104721a743e687d1244e227c45587350d7d031600b80c501b60aa4017877d065207c400081af1bca18e4211878b28b6139c0a48695082654fc24741af802e0314191805710ed036e1528323063a07c4000846d1bf2112494040c5802e0c8c194869100020ca418e8323055207e400b81f1018a237c06d81cf02b2171206dc3290552031446f8001063a0c8c0fc8017054a1df40f881c11ce612b46f240c58e0e0004194831d06460aa40fc8017005e0a943be81f1071205240d780db263e04249bc858f03fe10fc9738af7018a39c47398187157210343138bdf10f61ffc1b8832f1a7208d40f7c2311e9d06be0b583c308da2a546f240db82920004194831d06460aa400b802f054a1df40f8816d263e4de42c781ff020618e473992a302124b9c38381f90efa036c0e98719035617dc56040db9ce245fc2428bed170a22fc206862706a209aa00bc1af0552036c0f883230efa0c740008329089a07e4390819525822b041528653002e05ac22e81ee835f005c0ac816b01b60c7419482a5055207c40d78e7902061a9cabb8538802f036c226832305520a943be831d065207c4104801702da4c0c9e0820b096e18d431e830d094222d200bc1f106520c7419182a9005e113410480db054a1df4000815523ca0f0c1f7953f0a82072400b8635085e0c34250420980020822105c17d26064f04250830d0c6e26f206dc20b089a0c8c154802f054a0c7419481f10002036c0018f6312421b349e08d6d0e4207e4250841f13c5036e00080051e2a05bc1f781c902ee036c25c872103f2107c4d089e28417113419182a9005e0a9418e832903e200040ac843f018a082c0e489ec8417000421f80c5000a245406a819f01b612e40bc872103f2107c7198bcd0e5d07be45f899110d6062c74782331e410636194845c805f0aa4191831d065207c40008013002a00bc0af8155008a05ac0c681ef089a08260fc8a95125907e64658c6a838718dc0e141ef802a0c74236800103e20ca419182a900260a94008802f02be0554022818d02d604240f794790796059c5b78de528b601ec54a41ef8002112454a8de503f106360b582a50efa15040c6864126f6279a0c6c641002f279c0c68ea704b2005cabb830d18d61aec38e4051841631aa017c1ef054a0c741548329005e190402889e70be255dc4de405186520a9418e8011044a00bc0b182a908ba22d42268a94805f0ca418e83230efa00540f7805100020aa4017863911de1934390402f854a1894320802f0411082e5b584b10b4a16847ac4209854a11344de81f8805f0044112802f002655dc12c89e7096216947ad8f4d1eaa3cd20f7c41f03dd07fe31a8323065200143c5810909fd07be0f7804b0d2a129c0a482a5063a004400a877d06460ca431c88ef03fe1c843c581090846107460593550dee11ac751849483ff31ac3a18c4f184e02ac63341ef889a012c15482a5063a0044112801506460ca40f88001095a253492e9303116e35b445a81ef0c7a278a0f7c8df116a37942ca81ee83f331ac2d2865716d507be6358f2314622dcc5328b6a838312e417d8102836b0a943be831d03e2183425b816f1d5d04a63da81288363101c22041af8c82279a0d3c067007906560ca850083431ddc0f587be833b05e427580a68337110c6714199a8de33ba0cbc2f70271065616b871f0d49000e001939082eb2da46358b73266e2daa0b7c0672b5103ee0b291e50786061407d414d8b9a219a0a2c647035104fe2af951e827b00142fc4009830a002209cc11300ce04f209bc163125504c609a8488825b019c9c3412ba4322702072c8dd17a502d62ce88d907161ce4acf40a780ce1f6a04fc00102b605442c3408d83da33ca044c0670799021611f8d36808731aca5c8c6b2992342a012d4af0ead007e18c8327064607b400080b5003e023401280431482290c4eb8a32808753745ea88cd1701009651b8b7b0f2e2e7200fc0b506320c9c191806703da079c0008025270e136400f80431502299c54285a10daa228442f89508087007c03381e7004a4e1c26c92c10132000405a8319064e0c8c0f680430102321c34e80750b4203bc3d2889b0259020603a80888087340c03a874d08fa) (ReplayFast.packedGroup 6 0x1dcc25281d30dee149c8ed84450255011e3b98641086a18e40e986f3092e00140a381e702de47941e1884f077e2534023845f23b507964e184d901d619049aa40eb828e0bd4000876f03ca142c1c594dd05ce202424b885f02de01c4075829f121e111416740eb85ea051ca6e849702de34844e184db09b2019c2858e6901d60bb478084451a210bd6285859113850b9e02a850b1386136417385e713850b9e08b859081d70524000842b08a61dbc24b838905aa03ac487807102de0a8448642d580022a22075c0eb0856114c17389c309b2190424b82d507664d549c442e7892e34840a4890f094601c40b78b2285ab07841c58809104a4c343a1408983c20e241c58803244e202441294dd1a26033c2a5809905aa2e9c050808916510b5606782a10202183c98682852ad24b0c1d9823d191e084c72e83190f62053c333926a8597113416542cf9a2a344c2a68d0e85972534a6e8d1a858b19044e184d918150b0e37b893284d31974000831d292e0f0c732415784d20b9a07cc0f902ae4e4215ec28d049217b215cc067251d0ace27a81ba8533319c5b794dd0552310214ac1e326b2488a140c4e90a9d086e10d83dd139d09e61c78323063a23ba06ac4b7001e035213bc31906be3152135cc991299045e0338f00821f28148af83e1205901de0ad80398072500c01c81631d8a36ec193810300ce0ca408b8321082a44c400087dd057222a422980770802039c12584cf043a043c0c2407784d6114a01cc415226200043ee807700f201241e184530c4200e203bc32900020ae420a81bb0652000415c87dd064e01ac20a80770dba1cb420c811a80ef0ca400082b90fba0c9c08b8321082a44c492e93c11166114c200841906e646f42c285f700ee2bc44218aea84d710041de4117882a00141358321022e01ac193832913ee1a9429e8535025e240469541178642045c236426b80021054898845301ce1f7209fc563027d099e20e92ec84b709bc63d4007a366001a12cc793258234aa123c59f08e908fe4d181770aa108e62b585ae8273013c09c423384fa006c99942318abe08420cbc30b071a0e3c329404b8096065a10cc0ad174e041c5cc94e31a6202b2105cc210542265a104c3c307de47940c242018d26084205dc0bb083a44c20ffc71b0e7647aa0d6c2750359070e30281c2806700cc80741f999be32e41a58b2c839f4d541c141c38eca18ba05dc0bb08a5070613e841d0e5906d6230832a833f0c5c30a419985aa213a0c0c19901b60ca4679818119860d346af4199865233cca2581819a3605141948cf30eda2a740f082bd0b3e271c03a87431a760314109883a828b06640c08b3d036a358c0c08b3d028a0dac6344199828a31a40c08b3d06ba33d20a2c327064633d40a28319192d05166b08001153e05146ad83751a39051668e8181167a231c40487a90002051454f418180022a7c0cf8cf503c206646b1876303da356c0c084d9123214520cfc1991ac6019c01b8bbf033e138c1ab8cc4833f07b46ad81991ac61d840c084d900022a7c00280991e2a067c06388e8836b015c6ad8001153e34740da8bbf014207041948d608383000454f849f010106d614e8329063a1d0c6b080ab192d06be0358e88833313d40c0c1e700ce06ec45e8bbf270e33141a78c68828b11dc2218d3c826f04dc09ec00114f904de323813701d6114c09e8647056e039c31085b1064e1b6c3708321188205140af81650619051662085b10dca1b6c15b8cd7028a55b45b1868f242217047bb4145818a35d209ec647057216c406181450dca01ba09bc64719ea110c66b8ce303e604dc67c88590216129c0cc8cf6826f07b44ed8b1282431cc439b862e823309f4159410380ce130a04fc067013d04065f994dd17fd01ae000810100d617ec320872482033d842a3810300d619047d98a3f093a07b4000841f082e110c15c896502d6129c0b183c7020255cc090891d0e660bd429f410380d619047d989028203382c375920680d701ac32080011ec20ae42298405063a0dca06fc567157101ae7b080010c820ae41c6838f0566001420d840508a646f40738ec70c42171c035815901aa1a9c26a814d020212143688dab063a18fa035c0010c820ae420d82b308a63b1c2e3862101ce10148de838d071e0ebc0358005030210c428486ab0b02040409e88470d4e178c06f8119129a0c3448e8e3718c901ae31e8a2f000218cc2d88871093a0e0437c806b0b7e114a080c5f50a12080416788470201036e08180db06521a82081c4f50951036e0e886411c6503162128ec680a307cc25393c0805f190400b8067055207c400081510b0e058c0af83230efa0c74194802f018a036c0e1918d1d8a279c56082a50c4a014434892a3087a279c09b866d05c6189c2068cb70b723aaa06dc01702c60a94191831d0652089c0da8d24818b063419182a9002e019c0f8800102a2161c01789e702be0a943be831d0652031418e8323054a005c03392110449031602883790c7220d2017c01700ce0aa40f88151064600bc152831d0be212e42a185cd232e0d040e483a8802f07c418e8323002e07040d780db0b2a0314154802f054a0ca400086410206278c4f38407039e05b430683ef2a7e000c226841d0832141c0bc872f1ce2229c1ee8231074a203c3c2894d08de124c9059355213a))))) (q (q (q (ReplayFast.packedGroup 6 0xca433f86850d0e07443b88aeb18820d841a58b6f186a074c035872b09b24c9423941d38a06074c3a88251085d11ce63383cd00b60ddc3a18145073b20441ce443b86521a1c21d8c4103a22bac37c851e88771be4194868703a210d66ba842d868e0d7458243fb8ee21bdc274872a8417190410541cf8c82073a1e7c6f911510b7e3208c0a82a7019c0a942c780d638ca15fc64113590ace035924284c709d4754425980d60f3a0fdc25f137905860fd81608237046c4d141bf837e0b7a11fc26303a5082e21a83fa83cf156c44b41a98c82236a0cac55f23ee1c5c978410585aa346c15f8cd6815f005c97c85ad00de030c0d44025802e009406185ac804b019c0d580af09ea0092057c10500ce079c06d82588087019c3c44025820a005c0f681e700ce082c0c992c10356301402184d9266e127c0ca850f004a216c2cd8107015e226c24a873924bd082e08281ed03ce019c2398cbe832b3424216811c820b005c0f6806b03ce019c170956106320c9c19183d7020a097c0dd80c3056613642758403082a4e3c96086df04fa1e0425b82c7087615f438281d304c624746658c851b5d041600b88bc814f11141e9401780ce082c02a93e102f2079c190812f064e1de40ca80a701b6136400b81ed0c720414157420b814e13d411f831900ce005c03581e7083a27b49d292c1094209f4324863904162b440da44a1803e26aa11fc0a7083a029c27a81e700ce005c12c40a780ce06ec03381ab004e029a0bac6490f8904b6035817518d612842d089d2814f019c00b80a7003e079c09689aa814f019c00b823f014d025e02a809689ab222441f40a1965202843cd44bb83be076c1dc4353873e20c41a984ba899f0ca45ca445b934a557221cc45b12990fc61f88baa84ab10e412a42d985ae27ac16c44cb89d6045a261c59d107e1ce464f435383c20882020c317053a0892019c0410d2600ca04bc0470161000600080968573000415c426b80020d4a002c00504d508260008208830300040c040c58002031208cc0010231036e00080da897f00043a640038002000a19fc005067d02560028094897700042f044b98002175a25bc001097d0c96000832485e7000417944b580021c8a258c0010b3112a600085be888f00142234173800205ca1a1c00106850a8e00082a2894b0004373429f80020a7a251c0010e111276002856e81d3000407443f180020fc224ac0011f4512160028d5288ff0004621447d800229c223cc0011ec511c6000858688cb000449744618002285a22fc0011e7d116e002864488a700046a144518002286a225c0050c61112600091e4887b00144a44437800a1a021cfc001073d10d600286288867000454d443180022972217c0050b790fbe00083ee884b0004a3c43f5800235121ebc00108a50f360008a5a878b000452a43c380022982016c00500590ef60008a448773000452043b5800228da1d7c00114850ea60008a32874f000453a43a5800228d21c2c00114d90e0e0008a1487030004528437d8002291a1bdc00114990de60008a9686e300045564349800229e21a0c00114710cd60008a9286670004511432f80022a8a188c00115410c260008aaa860b000454142fb800229a217ac001151d0b9e0008a4e859f000453542cb80022aca164c00114390ade0008a2a84ef000450c422d800228b2110c001145107960008a1e83af000455841ad80022a020bfc001150905be0008a2482970004510412b80022aba08ec001150d03ee48695a50a6d03ae29485c913b1038e5dd8bd481ab141438e40bda07a02f41e883dd207d02fe2db880f1026206c43a83f51d9612bc6a3409785160dec15b8317071a0e3c30e858b01a9024e8a48983209a4a548b64027883a009a044c5730df5009e320872d01121064013408981261dcc3208451008a05940368ddd041101b632086f91815009e036864700aa02c43b98445004e1904044853129e2302c22686f9012d02c6017832a812f1144023809707960cd41104097875a0c74256815902d21ec42658384811301b402a87730c8253c43ac406d8126009c3b9870708a2001432082e10d0e16ac345868313e60c8c32382fd05f211142268c0b039e4d547408275080e1bdc37c825f01f602243208e710c4a189c7a285db10f221ec3d987cb00fe0804036900e811327cc00285a708f2025c04484bd023a4db204bc14b075a09ac232822c8127009c0618059805e3a02013c64108a2185c02a82a50542027c0138059017e024c0f3878907de0efc0e7817e8127016405f80050c8202c425a84350ee60a8404f86170832108c3458c0b039e4d5429686ff035a025a02cc0270c8209ec150809f0c2e106422682a500aa11142288f630006024c3a48c0b039e4d5437b81ad178a4c0c930829b129a3cc402c409388a2000c7b18d430ee60cac0a38047075a169c2b48ecf0dea1c2a013c0270c820a9415087490b05009e22682a1054a015422881730126009c1958b0d03ad024e02a80bf000a190415280b1096a0a84148828b1816073c049833f012f038c164409381260b22044ce7f26d9011e0178cd7089a011c18c8c55008e025c2228001008e07b45468389064208a40a38d13121e01c40b7849704ee07b41c482291a6a02241654047864253744e184d901d6142c320800103ca011c18c94f1092e) (ReplayFast.packedGroup 6 0x740658047004e19043b99463290e0afc3dd87530c8e09f415085cd2666003c11991990036008c04484bd043a06fc1e4846b014d00d6320801d004e011c32486f10c720a84323857304fa00d401f857681034664011821d036900fe38182510b12568201ac6390c9200fc20187b9188a11a4356920e803b009c32080470552113412d80cb002e0d4c150827d05fa120c17c827b0cd6097c17084450c9218e41d0857d085204b4274871908ae1a6404985b50e02007424b816b047e02e4114810103f21b04915889918460a2466a401d804e1904023827b05f2096c06582a9002e18e422283a104be0a84324844d04fa10a409684e90e32115c04987010a7608cc26c801d1e561d5445a401d84b6032c0138641008e0aa417c827b002e11141d084290c72113413e82a1025a115c17e86490afa097c2748719012614ec35981490b6a08cc24182e10c4a123c269801d007602041ce8c7b0069024e0658047046609ec32094f30e0e096c01382fd090639c4170844d0c4a0cfc2c4858d095a253432f8e5b1dc6024a096c27b13ca2b4427b95a304ba30848cc801b089212f41e583ad0a6d032e18c804681630e4c11c4059817a25041748e6b158a4452023c4450c8e02c412d844d004e190402380cb052a279c38e8059054a0a3400b81470d6206640b5817d025a0d6c58a41998162011c0658295004e1904323871d00b2279c14681470d62096c22684ad0729051e320802713ce05d40a684bd02ce0e52065c0b1008e032c323825b089a009c320827d05520a8414c81470d5e1ac418783c703324de421e8571092a16a40af894105de02f20ccc3db213e057c0154147828e05d418a86650b9a0cdc0cc429984b6113463582990ed24cdc1e18075060d0a5601780b1008e096c22684a3002e3f5c1638bb5173a0ebc03a8294858f127c99b845f0e8e2e4a065c25b084631ac16384450b4e02c4023844d004e0c4c0ba8461005e032c14c8449002e4cdc2e58d4a8197191c3208e71004e0eb401880cb2716258c10881630f9204941ea446184b618e4324864d058d108e31c8649058e108c22285a70162011c323825b08c24d5c24acbed02c60eb2230c0b1088a169c1638495062605d412d844d004e112400b80610d9e057c0b5802f0b9637947748c80858f11142d380b1008e191c163830b08c10b1e01782c70532096c63580b1008e113499b801711d50b1e14c825b089a0b1c3dd89a129ba2c1a24ac30b01611186390815f07b50e86013864107410ff603381aa87430a846db827c846700bc3b980270c822bb41128e810df208ca058c0b104b700bc00b825a86ff1b2c705426587722ecc5eb8b9900ea366212dc32704af036c695421b8e1e03965e983a101c906a625a817e8307009c32081fa8197009c32089ba80ff009c320821b158d015606580f2807f009c0c187b880530bfc18c848a804f00a40b5801700aa00a422e844912da0aa412f802707fa00a4176841912821904738841d077e057c05e803f05de08443e487b300fe1e745c6419f8afa067a014c6470051043e775938a81731904312938b04b624d204bc1a922e10206320837f0c4d00d62ec95148053113400b802906320c9c0178027083210742228081006a243429b94ff012e099c05c860909363d144e18cd905422d8c33c4035802e00a418c832705c200bc01386410c4a0eb43368b630c4e22d4815826f01ae1e542ed827510f610343e582651be600d47be40818052106424b8445080e107400b8319064e00bc0138099012e010c24b82ad25da32bc22880812935025e04c82290a6e53fc25c826729ba182412b8cd4808738e40874029805e009c021849700aa005c2268097083a00a441784611a96099c2d094dd00ea26047d2404380aa00bc02180271a5511ce3048075096106a67ce82352151060e0c1840303510f8e21195a6872b0e541f1817c888f023458c4267880e099a21ac7e50b5a0a2c41e402b8e42111c18782e100564864a55870302ea10ea015c721088e0c848ed892d00d60b844a681ed1a5600ac1708434888f00ec170832b01b60b5c0978d2a887716b472f87e48317169c8c2829a824b062c3d9879f1f1a0492136c26d031639bc0058744885f016435e42c184fa0b02216c23521bd0f162ad866f23f104c6898877b2aa604c46da439d88ba0eb21bfc2a104490dde06287e486c3129c98743338b3a0abe5bc93a70e720dfa14cc44d0532312c1e28c47092a00945728c3d265221743d38445260a30fa14cc44d187a311c1e280db18d611143a38c3e84af033c474410b8e720b3207bc3d7080246f206dc3270216016c035872d123e1be4a31875301b6105419482af092e0ccc2238a0102c60c8407b85dd0e7a095c14c433380d6016c15783290e5a1dc408584d928c61f940b1816907ae039c1868f08855f01ac02d872d0ee21bc4085891f0dea1bcc06d8dbb093a0c8407b83290fba136419282af24224a1c67293f083a7004c98f41d182ca00e20c0c1a904f9016e342868703a21dc4194843b06c2016c0c08b131aea0d9c0e9856c830310b40e9835a80b701ac21d87712a0e19fc3428377028a016c3a18361065207440c0833316260784216876d06b64d249928b3a83030ca433f868500b60ddc0a287430d0e0d840e8835d06ce35d409e84cf264a0e740c043618876)) (q (ReplayFast.packedGroup 6 0x1cc04981e30ed6167405a8a03266e0362039c14501264b2c431880b00e6070e14e815582aa2dba039c8f318810156039805482ab05141e6815501b631ac049825302aa036c4d0415582aa31b20cec25f0652009a0aac707079a0db40aa841d06c60d5c62081eb00ce4b0461a415586da0ff40aa80e90856175404981e300d6026420c8407033a1eac629419d8baa1dac0f182eb1c92459c47484b3229e180406483f31d1505560ce836c820713ac0bc81ab09a2040c214411981b6352c0978cbe8127024c1e18c550232167c0aa81c3188200a4012876d03c2243c577883b18ba084c062834b186d070e04983c3053a0ca418e81fd17cd055662a80930b3e01ac5b98027031a05547d4826f1e8d05565b98027031a3154049859f078601ac19481550e3a31ac04c880d05da000c1df80ef00ba1d2c3d4820b1112070c62e41fd83fa30aa08cc3c300ea315206ec06b1d8e046204ad28727b21bcc3934057812a08cc2e8402189de110c02b80db02ea113c06e85fb05560a5413e80c10eea0d842ba83390bca1474992825f03da1c1c14b827f1052082449a8021271622e4439887b238a1f2c8e4849504610a5e02b8028852b1bb413a8428851309f41248028822f030c08b4271888633aa135c7d7039509960ed8da482bb057481c425d84be009a12dcd210baa0512042cd210b4202120fbcd2103da09640fb413583da129c0a4805106c204d4908848907a507de19781451aca35040fb8b40826312ac0a4813100a10966898841d064e0ca403581ed0236005a12ac59d0289094e0f18332800f16dc76580071dad0016002843484a3001421d424f800a0b02123c00506ed074600281d081ef001407b4001800a000203bc00500ed00e600280388483001412340bb800a02ea0a2c0050289031600280c48233001408c4085800a021211fc005177d08e600285de81c300140704233800a12da114c0050649086e00282f28417001425441a5800a06920fcc0050545075e002829683a7001419841cf800a12920e6c00508e907160028b44837f00140e641b5800a24720ccc00519b9064e0028ba8830b001433e4183800a24920c0c005038905f60028da682eb00142184167800a064a0a3c005161104b600294948203001467a40e9800a0f5a071c00517f1035e0028ce8819700145a640b9800a3282058c005061102b60028304814f001415b40a1800a2c6a04bc0051911024e0028c76811700146804089800a32b2040c005183d01fe00281d680db001460c4063800a2b6a029c0051aed011e0028d7c807f00146524035800a2d4a017c0051a1100b60028d7e805300143f24027800a16b2011c32d2829006e70a8777063a140200bc0050fb9004e18582d880130024016400f85c6014a002c25b005e003c0b5800504be005c22680270c82004c06b817c801f001406580470036003c17f827b0305003e00280cb001e500c0c1401b802600bc002825f1d02190401389e7051a032c00b800f0af6186400d84bd0e3a0e544864013800a190401389e704be003c20a87730c821cb416f9355263e1be400982548037096c05840118436189a002c00f00360a84013864104fa105401186390c8e1004324844504b6032c01783e3000a14c429982270022097461080808023096c0078027008e190413e841500460f8c2008445002e1134976824f055a3d140af80e90052059a002c25b001e009c023864104fa008c1f180cb002e113490291b707620bfc2be80111ef210942458337007e1c0425e8569055a001404b40238c8201b439681cf03a6097200dc25b005e005c0078047089a009c32084150c8e006c39693e3152a0bf40118ba680371114226825b005e005c560890d04ca0b1c5ce80e31385003e01780cb001e113400d8035092e05ac2668183174d00d600d844d04b608a400b800f088a24343238063006a2a545d340639a2a0bd466f83f1068900d600b844d00c6028401a846480c711340318cdb0f360e1c6894063889a096c1148017004e190401a834919aa32743c88d8f13a500d622689c305860b1200dc25b0196006c0b1816b092e005c007844d004e191c0c18023958202b422f85a100ea3c6a00dc00f1d02185c12d80cb089a009c320801b0c8e008c1ce866d12562d8c01a402380461dcc3238445002e003c065844d0c82112401d816502aa018c3dd86f104120614269801102ce0f4c1a1807f04d5018e01d8449008e1dcc32384450c8253cc00780cb04b6009c34185cb05be05d42748e7f00c614ec795898680c7111412d844d004e1904242843923ba260c16d82410179006e0078e810c2e005c02386470c92006c0a4802300c60eb4231922900760594044841304b6032c0a4844b2afe003c740861708c6082c346825303690226320857309a60be4ad1808a80c7032c011800f0c8e192400d8149088a009c3208b63011211240b291fb00c63cac05385690a76024c2a484c88127111412d800f008e113401382592842324c03f8265058e155a044c02704b61134320866d125600d645a862704e22a52011c647001e032c12d844d02be0e740c18b63003b2a5445a401b888a096c0658017001e113400d83ad02be009c16d825b002e003c2268641017a2534120898280372d8c8ee80d71169003e1548017006a003c22680270c8213dc0c0400f888a) (q (ReplayFast.packedGroup 6 0x238442e887d0692167c91d8cb10766086c1be402f812e059c3c8800d073e145c42e87a701e60334044802f19da2fec1fc91bd1a420ecc2cf923a811300341cf809702ce145c42e87a701e6033405d818704ba02242cf8b91017b2fcc72f853681130d6404440bb812e13840b3800d073e145c42e87a701e603343c8825d017603a41cf851710ba1e9c07980cd018e0ad41d9923b17222fcc72f8afa817717fc5d880d70c42038a046c00d056a03a2045c0db00730664006825d0072017c0398cf7025a02ec04589b3136e111c66d808d073e01d44e38ce70262084c5af87d10f9e227c44180bd0c5504c60068247160d02ee67b803903c6066405d4109820e051205ec62f09861ce43008603078a1afa02fccf7001a00941a980390332017c66d80bb993a0abc0a24097801a33ca02fc00d19e600e4012837500be0c6404b407b819a0a0a02fc00d08ba22bc1d9849f00ea220442d8821283a0e8c074835305c20664035825d08b646fcaad80c70bfe19ac220804308061cb44c08e5080af0efc043403982fe0d2400681ad015a00941a98106801b003466b8075027900661938130801b017c8988027083613c4272814519ae167c02f80390ef600840f984ab0642110c05d8403001a00ec00c810902be339401d83a3005201ec0aa80bd1b76015a05ec3a3017a2504193846d029a01ca0aac3a31282187c30d8545086e057c2368073017a0536174931d07a2446a084c41308ce513c269400d80be12ac0f984f109ca335c01c83a30ef600840148137001a0eb403d8ce527b24f0203dc07b105100361d1800c80f7092432d400d801a1dec2218519075a36ec210405f80be01ec0f68b1c80f7017c66f814502fe0084685875f03b6271c138405f83da0514589813d03b6235c0cd4039826e00e202cc02715ea00a201cc1f3028a00e408489fd082a3df42cf8cd68073042402f805902be00e202cd131083a006201cc32700760c840f980390ef6016447794970a89016603980210ff63a0c2218f2b00b2335a02fc1f3021211740cc814d0c7601e402e805f004e097c0f983b127c601ec29a94830b8642ac8bc916b02be2274825414d833211740f981ed02120084848914700d6057c8a89483029a009c014827f02aa05747f9889113f209242bb415d85da03d20aac2e10d2205720a6d1ff06320c2c03986910ff504260b58cd7028a167c0848519099a3e92084c4d9028a008489884a708ba04246858cfd28de110c67641098b3e3df420b87131f510226128808881eb129c0f9814909263ac491486a909ca104a043c47b0051006e00d8720807b097c217800384be009c04380030d6a01ac22e85a1007a0534084871d083203d20a6c003010e168401e86b508ba01ac0a682a704de19b20a6c08700061ad422e85a10832055201ec0030d6a1174035825f0646057c01d871d063a01cc01e810e810f0514001859d0316096c01080e901ce021c763825d0d6a117408480030d6a117413790ab00420e343bb825f129a0e5c0a682030e21062e00186b504ba11740a2859d019e01ac10390b682ab01ac38e410984be009c1468003097a0c8c0b1862300e6095455c400384be009c194800281d73b1c0c5400384be009c035825f02aa03ac0848323000601cc38e8367037d0426075838f02aa01ac043825f02123c9c13988bf007a14a41aa85cd0405043e16b8ab881d7097c0338177021e007c039831d031e0e3c0aa806b010e07ec7938369069e03ac20e839b19a5063e0aa810f010e097c0b58323007610bc0f6831d00ce01cc0bb820705ae37940748ab91db20f7403c8d9682ef00f4271415584be054e0c68026821f067468f410980d6021c0c6862682073b1c07440f18086040a043c08701e201ac4f340f9852237e2078c25f051610ba043c25f004e0c8c12f80f1004e021c07c83730652043c22981090455043e0f680e881f3097c18e802681eb14bc45383e113e2443413092c881e3097c013842f013e00f41498291071e0e34186819f00e5021e12f85cf080e10144f3404387f203a201ec08702a610bc021841d0079010e0c68093010e114c07c804301e2099c20e841f088603d426f8f45063a2d8a07ac10f01ea189c7a2825b04de074c239859f1e8d043e29784730e5d03c6043804308a6169c7028479071a0e3c2b480f10536072413c815481e3069c19d84868087021c07c809308320364021810f1a420da4067c32300e5010e04c823f1582010c1a08ba103b6181406780f106521ea426a8baa8087021c20c80f9099a2fb41ea8073031e107418b8042821f01ac266810e81b3188407381b0810f03640bb808712da06f40e3847124b90556364828d067903660aa800308f20c8c0f8831d013e01cc06c87211ada098c13c40d986460ca406c41a7851a10ba0aac41d034d036634880938df21ddc101407380e6024c620832918d607b422181f8812701cc049802104b1024e1e681e100e6008463591eb03da20243d4809308ee110c630836515d1024e0398021047231ac1e681e1028a55cc05a4073879a01cc014814501260ca4635831d0fc2309a049c74300e7070c62080d900e613640aa809315d6036c0fe4093812601ac1b284dd18da0fec63240d9988201cc04981e318d603640a2809309b21dac035872d0cd602d20fec1171799036663581451882) (ReplayFast.packedGroup 6 0x8401f804315ae51bc2218ad280870c8c039867303da19a40f4403f95be010c5a340358eca007c00e8021007e01d40ed88d72aa2011c191829d006a110c6044047807e076c03a88d7003a00f402380350042110c5db40478646007a01fc01f003a00f401f8323004200d41de403f8eca007c2d0801d00420a7401f8381244221fc447831d059d010e3038302807f007c191803586d601ca00fc01f003a00340a285a103da008401a847f0ed2078405a870f140500d60f680211681007e00e8029003e051400687690b4207b401081dd06ca0d7441d88fb0426201440488070f9e1ea443e823b072200d422880c506f100d63b48de1016a0654046401f828a00342d0801d08ba01d400f83d908860cd41c886050ce222240d9932e803f01c400f84a701ea110c2d388b4803f00340f68d31118e05bca3784430295007601a801d001a4cdc01a801d003e0d4c014803f004e010c3d78249001a0d4c8f588090f5201ac599808c80870034021822106960e9a021c00d06a647ac40487a9100a1fcc3e785a100ea023438a823b03722c1c08894d30f8e1c1c436831925ae17bc730403f801a16840ff873911b2051201cc10b03fd007601a85a108ba0074016c1f102d60c8c0af8073157209a42e98f98803b007c01a803d003a00b40ef8108805b2b0414e802d00c601ec053402d820e078c1c180ab063a09da00ec0350b420c8c039801f007a00e418e801d15822bf4065829d0fc22b6200ec03d006a168400f832300e6117401c8075063a0e3c0f8836b003a08fc05c802d053a3abc9ff806c803b00f401a85a1003e0c8c039803903b60dac03a876511ae554400e8bd7053a307200ec0e908ba01cc1a8836b063a0e3c01e803f085e2e2404986210df23c6c3a881630516007201fc06b1f520a745f88e890806105420e8f931ce2381c78e403980d600e40588221053a1d941b5835106f604ac1d38e15063a19ac17d869d111e278201cc23f158212ec08383b8803f00d40128039006e019c0bb842f03d6168422e801f063a3cbc074832301ce01cc35282e51ee1007e01b806702ee168401d801f00e60c740874039806e019c0bb803d047e0c7403a83a507720ea4493801f00e500d601f8025007e009c01a8039092e25340a48cc70492198c2489229091a1d3c35680ea807f00d401c803d053a2a5201ac039005210bc01b804300a6011c040807f006a01d40ed80cd01e61e8c3d3922710ba145439a88ab063a085401f40538086167c0298c1b06e22d3c03a81db1b4a0c7465140538ed6014c1168add03c65542029c05f1531010e0a28d5d0ed61434021822d2aa22b72021c76b09b2137427080432aa21d0a021c2cb08660aca01cc039005210bc029859f00aa016404580530b3e010c54c81df0a221cdc2ff86070dae215c173884b00ea022422d83b3018e110415a83ed110a305a021c0530b3e00f41fa8c1b06e2281c504860700ea076c9ae80f31e261cc43af87a50f463604410922710960fac1f48287248215742bf82170b7203a421591f917be192c439878510360f0472c846f110a35cc02182808117014c02c806b09b2062404583f518360dc478995510e261d6c6c0872b0dee20aa045d4ed00bf181c3a14059845a2b745cb8b4e80ab00e40148037085d014e0358047010201fc066807503c603cc3d3885d01c214443bb84d90e561bdc02984dd034200d201cc03d0072011c11f829d29ba003201cc03d00aa00e401e805900ab015414e800d097e07841b84059851601ac01e8059053a2f541d7876b274e02244e3885707662ed442591bd04363b6411483ed080e3a2499d848080b30a2c147828d0b3e003402c876d071653741668a03199a201440483710c020d341a387cf0f5201d411d92f1011901565ea81e3075d00e62cf805f00720a745ea83af0ed64e9c03a89c710b62ed43e7805480bf1db41c594dd0ce220141b88d490f9e01d402ad37f1d8d00be191831900be034c0e6879b1a662334647400d801a0094589400d812e04f401c808b001a078c67c93b310ae212ca678455005e3394677402f812e00bc24c8cd6801b051401c825d001a133c0568cf0801b022c67c8097027a022c0b3802f0072003412e805510ba21f43d3885b1042078c993806b099e33c4589874319ae126403a808d0b3e271ca7e8cef0132026c67187df07f20ecc1f383a31d3210a440780bf238a3a1c1ac8ca9049204dc8814055a6522c4a017c08b19f200bc02a8cf0811301d45674055827a025c0b3800d004a00bc4c0825d00aa0d4c28980a110ba1e9c587808901190156006802506a6025c0b3802f1302144c09e88571096533c01c845519ca040497b885d10fa1e9c677845900aa01d466b40559352015491184b3013a03f4a7e8cd6811b01d407740898b3e53b430086050a1e217443e812110b6208403a845b07d606dc0648ea1266a4754646402f812e0974017808900ea2e4404680ad89d6045a046c07503c6059c0a28517264e02f2044c00d012e097405683b5023a0d242cf802506a60b24a76860706fa397c1ac8384805f00a404b816701121e440f1802f0a2e21743d380f3018e02ec58780a116222b3c31083b3011902ee044809702ce078c28b885d0f4e03bc04c84ca811300bc164817904ba0ed406184eb26e900be04b8167001a0e7c01780ad023a)))) (q (q (ReplayFast.packedGroup 6 0x5454a91801129421032007c41904f9002e001807305fe097c7a48f471e863c847a58f370d761c3c2dc80690a46165c4468893112a47141dd87b30ffe3d04005827f00520e2418b802306dd002e2dc825f0e86091412191c3053a002c2dd800c800701ac0078027002a027c06780030816013413d807a802b003c0138323001e054c00a800f004e0ca403982e3001e081c107842f003a064c0168e03000644547b88fe922520eac117881321aa02a414590f4802b003c013832300ba01ca007c00f064e0054007832304be0b8400e9521018600a4006801d028a117418c841900c62d8c06c80e9004234841b281bf03ca2dfc590400f802a003c19480db04ea000c36c807700e60174001802d010200a403b807300ba00b400c83ac801f005403980c304ea097c001845d003a02140ad8043071e0a74001845d008601cc02e800f041a0c743c5802d0e0e3abc20680632942189a021c0730db24a8c207401584fa017c0438015064e097c1709521000211740314015802a09f4043800105c2017c0168047053a0924146824b117e189c2af91f70f921e7c00a82e104da010c17e804f0b4604cc0ad8067001214dc2748a72810f017c04380db1a4209f400b829d04924f2a043c07300be09f4016845d010a058c043829d049201bc2074087805201cc22e800f000600b401b831d05c6021c04481ef1ee10226001822f046a4352043c02911f2349411340858006366c11a804c80bb017400a8003046a366c762800e80f708d46cd405f803a0c9c00e827d00be0a74124828f049a01ea040c27b1c5625141ef888a80f701dc03980db001e046c316868901e101de03980030dba058c390405d800600b44a28ec500990066414802d064200645b18102809b000c01682ef05c63c92007c00305e2003a001c0030cba013402e4003809a000c09c804d0ba601ca02ec003084e016c9ab404d809a1064001404d80fe0c8c035802d05f2097c17b917f05c2000c00a813f04221f243d9808700863aec45f404b89d21cb2009c0cd01a20292001c00308ba004c001806b00e609ec2e9804d0096093a009c2b100070174001805d005a01ec0398013004e0e341c780770102463441a829310d5020603982ef0ba603e4021407780f601cc17782f10026009c1c6806b00ba09fc016830b063e01dc31380630086039400e840d013e39342dc88bf065a09ac121401380f601cc02e802d053a0034040922d00260c0409780db05e20d741af837f165d020603d805d00e601ac01682ef10d6010c32e811300ce0202021c02d008502060ad82bd230209f203dc07b00ff0c8c013407b805a01ac73882e105ee08043e3886d00ba0aec040807b064e0074a90807f028a018c2468d171a3e322c0da869f2286378c8a8408180ba0a74006849700f60c9c00e8d1f19160b540da88cc80ff047c5e28e5f282901ee170830b0636018c00e952080ef0a3405b4075952a086202fc01700390176023802900ba017c00b8ee7063a487a02fc04700ba00a40cb807300be1974426406380c608bc2164063805a130202fc02d10d50176023807300ba09ec2e9405d8052065c0238073005a0bbc021c043046a087a023c323005100ee194801c805b01ac031805d004e09f401d8327003a0b84031802900ba00b40af848300d60974145804705fe09ec738805f1c1a408481181250f91011e0318029004e0924146828b00760c9c00e831905c20174016815f09060594035825d05f2505435c88411dce3834a9081b50f9240849e79142807701d403180270052017401d80770642011c12482d680ef01cc031815f02d600ac03180750076009c014805d00d6353c478936b0d21011e023802680eb01cc03a827b00c6009c014815f00d6017423d8f8880eb05ac0af802b00c701c40f880cf05c2081c0b5815f063a0ca40c6801d028a01d41348063157101d60af85d3019d00b6367802c809300a423d8026805b45ec00a805d01aa01d4024829d0652064c00a802c8093012403a81f107de00ec224801506520074217803700ee0514194802d064616742a94077a2f64f8c35b407580f245ec02e8029004e09f412481d1003a01b201fc00d08a2051c01f81832ac501b607b802103da14da02fc0d52a41017601e807100ba0ca400e8145063a017c031c59d03260bd46488037053a06fc132874280bf0634016405d901a01741df8029039e1d04310816b01d21074987405981be01ca02ac76b2691014e03381768087023c80c403f997a23d200ac15304f600fc266940327be010c0398015034a3dda00ac04308ba01ac2b580170302553c8db801501fe0b72021c18d08ba15ac021403f88ba06342b5803f0087106418d818100d609f401482491ef246da01fc03f1a420634039835f001900fe22e8021002e069407b403580ee007200fceb71a65007600e803f003e03d4021877f0646110c09a401f80a601cc01f801f003a07b4010845d105e00d4042836b02f9014e00e803f02ba007c0f68021064600a4013800d294a0924023c06b04f9010e013801d004207b400f806b00520034a52824904fa02640d480750812051201fc01f003a07b42218311028a354459f8d3f00ea076c968401f803e051201ac77f0085007e00e801f0efe16840f6845d007a00d45608323053a00fc021c44301ea00b409a403f83da) (q (ReplayFast.packedGroup 5 0x41747e0908b20f642241cc8655021a0582002c2e11a550006039800102d60c8c0138001092e01cc1938163003a00140f6802f09b206ea002c005004e00a400582751d8e03a40018073000a009c0058275081a00040b18419006600a413f862704ba0c9c00e951503aa27a4763816902b210fc01081f701f6004456883fe801701cc0028327003a05140008163004e00a4006849704fa22fc124828d0a6e12f40108023005e0d4c335819117162cb2002c073064e007400081630632125c1098005028a0034005835329ba071400f81848017051401080511a42002c1b2880511e60792005c003028a1fcc3e782370b3a349c6484009800642dc38790b8800301cc03f8073064601cc0008009064e00740af800d0052002c738800f04ea092400a80191c420512011c2ff0e5a13a48da4019835607b4aaf81cc802b000c84881f512d64062007c073001a0c9c038827d01320114061800f00420d4c0c288090f52070417c8651079e0a6c06380ed08f9003e7638073001e0be401f88a902f637ba007cec700e60bfc2b98205007d002e0148327003a01e4007824900d90026030804100ad0006001807300160bdc17e80150572000431388bf1a720044072864f0cf65454191832700520a34000801d049609240d1804f05fa056c2d181330012012c29b4015800601cc00582fd05ee0054313840d1a72055c072401580e60c8c0398327001601cc00782fd0ae60074014829104fa019c17b8133043a02cc00c84c70a6d002e039832300060054039800b04ea000445f8627005208cc124828f005a19b4a8a81cb101e206c01180db0c5a156425784d713d213140d585768047000c039866d117e189ca8a81cb102621d440c800d04be00e4383833f1d96068c4f48403004500e603981a30006060c0fa8129203100b6014828f049208cc0008275064e003400e81a30aee0cfc20a8023804222d42fb93551192164c0a483b707660514590878703c900560018073001609d4000862722fe097c00880e5002a19b4a8a81410a563b5a00ac00b00e6000419180290492039417f82750c4e19dc001917f06320c9c0379415030607d480c81e7214d002e001825f00e609f400582f9001e39c43368033002a0a7418b80232a2a189c2068d39075616e44078ed7238a40ac041841113d1008ea5b82250b164a34074806503610056039800b002a09f200cc07d05a6088c16840158182030c059802905f219ac18c8327260649741fb833d03b207cc00a8651039e2d8c06c80e8802b00340c18caf0072051a005c00b000601cc00780330cda0bfc13e825f019e00a400a922d01b20c9c0ba40158006) (ReplayFast.packedGroup 4 0xc4274842b076e39c41b98007012a0f9406e8241037e064c0eb918d047a077c3b58515053a05c400587b710ae1d0c1d592270c0e206414287a10025008e19492430e5a4d5437b93d924c2000c4a681b5215500460078329063a00640008d210046003c6908329063a000417080e908060dcc34880108047000c17088c506d63a440df86092161007e007832900320e340008695260605b40a1801f004600b60018707001e00f4194831d01d21054201842b129a0dcc00384f31e85008e0008329003e00f418e8145071e0e34170924329e21bdc95680591bca09040df8193053e077c2938022803f007c6904023853a01543a1401f85c2154c1b5867303ca2ca40938b248033003c00080211a420ca40a282e1063a00f42a9836b1582079457c829d0fc21d0a007c025000600640b1800f006a19b2007c00105c200bc00c81450002007c1a9800f05c2058c014832b002a253459b81151f3e4604024814e8033000400c8023005a0074006800305c204eca6e8118805b008412c801c804700040118027028a00b492e8497020900be06d85ea805b0b8401485eb26d6103a011c001003f0b8401085ea80330b8400c825700390066170840f01461064144401580060714855400f84ba01d2003c003216e424400390a28017000c79d90912126))) (q (ReplayFast.packedGroup 3 0x241b581be801f003c06d800f0042001c014802702be05940b5800105c20cac00a802b00ae004432e82bd19c22532008c3cf081d003e7228000800f001c01d800e800f003c00080070022006601e80db00ce00dc009819302e62ae2008c007001e00041708d2106d2002e01b80530121001e00c800f06520044003800a80270b84a31801a800f1c1c01e80e9082a100c21581b5000d002e008800f007a0ca418e800105c2002c0b18019028a0e3c1c69243035e1cb437b940b157209040df819303ae0a7426e8eaf1e89002e0078019003e004401184d90e0e0544091803d06520c740a2838f083a03a420a802d0806) (q (ReplayFast.packedGroup 2 0x6001800105c2001c0b58009003a074419480171282009417680db0235002601e800105c20024006801900150036003800903da057c0b5800105c2009c006835f0056015c690805b02e60cac00a814f12990026003815f02ca05ac00082e1001e0ca4004801304d206d455c4009801e0ca4690878b0002) (ReplayFast.packedGroup 0 0xd6000422e818d01b602bc00282b100e5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35431 : (runProg 6 (evenMask 217) (s35431,get4 s35431 0) p35431).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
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
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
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
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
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
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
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
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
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
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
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
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h42 h76 h82 h84 h88 h92 h94 h100 h102 h104 h106
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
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
  have good : Claims4 f s35431 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,Z7029,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4696,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5481 u42 42) u106 106),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z2808 63),Z6108,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3827,(R Z7223 u82 82),(R u1 Z201 1)⟩,⟨(R Z1150 u24 24),Z4855,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2218,(R Z5598 u100 100),Z2218,Z2218⟩,⟨Z2995,Z6336,Z2995,Z2995⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4146,Z7458,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1341,(R Z5128 u100 100),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5747,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3165 127),Z6700,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4470,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5348,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2621 113),Z5871,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3316,Z6847,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3654,Z7058,(R u65 Z27 65)⟩,⟨Z960,Z4760,Z960,Z960⟩,⟨(R u102 Z1967 102),Z5509,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2852 127),Z6164,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z261,Z3863,(R Z7267 u82 82),Z261⟩,⟨(R u88 Z1212 88),(R (R Z4887 u42 42) u106 106),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R (R Z2266 u12 12) u42 42),Z5647,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u127 Z3045 127),Z6538,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z455,Z4258,Z7623,Z455⟩,⟨(R u92 (R u76 Z1430 76) 92),(R Z5149 u100 100),(R u92 (R u76 Z1430 76) 92),(R u92 (R u76 Z1430 76) 92)⟩,⟨(R u49 Z2510 49),(R (R (R Z5773 u42 42) u100 100) u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3217,(R Z6731 u82 82),Z3217,Z3217⟩⟩,⟨⟨Z715,Z4510,Z715,Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5374 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u20 Z2667 20),Z5978,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3380,Z6876,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,Z7144,(R u1 Z44 1)⟩,⟨Z1044,Z4795,Z1044,Z1044⟩,⟨Z2029,(R (R Z5535 u42 42) u106 106),Z2029,Z2029⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6212 u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u102 Z292 102),Z3994,Z7299,(R u102 Z292 102)⟩,⟨Z1242,(R (R Z5081 u42 42) u106 106),Z1242,Z1242⟩,⟨Z2327,(R (R Z5688 u42 42) u106 106),Z2327,Z2327⟩,⟨(R Z3094 u28 28),Z6588,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u15 Z531 15),Z4304,Z7754,(R u15 Z531 15)⟩,⟨(R Z1496 u94 94),(R (R Z5177 u42 42) u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2533 113),(R (R Z5822 u42 42) u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3250 127),(R Z6758 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4564 u42 42) u100 100) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1791,(R (R Z5401 u42 42) u106 106),Z1791,Z1791⟩,⟨(R u113 Z2727 113),Z6022,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3465,(R Z6907 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R Z7183 u82 82),(R u65 Z117 65)⟩,⟨(R u30 Z1081 30),Z4822,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z2108 u42 42),Z5565,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2953 113),Z6260,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4036,Z7360,(R u79 Z341 79)⟩,⟨Z1288,Z5102,Z1288,Z1288⟩,⟨Z2364,(R Z5716 u100 100),Z2364,Z2364⟩,⟨(R u92 Z3115 92),Z6662,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z4396 u42 42) u106 106),Z7794,(R u76 Z606 76)⟩,⟨(R u30 Z1514 30),(R (R Z5320 u42 42) u106 106),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u49 Z2549 49),(R (R Z5850 u42 42) u106 106),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3267 63),Z6783,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4649 u42 42) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1834,Z5420,Z1834,Z1834⟩,⟨Z2781,Z6068,Z2781,Z2781⟩,⟨Z3536,Z6936,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3618,(R Z7037 u82 82),(R u1 Z9 1)⟩,⟨(R u20 Z876 20),Z4715,(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R u102 Z1955 102),Z5487,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2820 63),Z6120,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3831,(R Z7249 u82 82),(R u65 Z226 65)⟩,⟨Z1155,(R (R (R Z4861 u42 42) u100 100) u106 106),Z1155,Z1155⟩,⟨Z2229,Z5605,Z2229,Z2229⟩,⟨Z3006,Z6410,Z3006,Z3006⟩⟩,⟨⟨(R u1 Z421 1),Z4158,Z7481,(R u1 Z421 1)⟩,⟨(R Z1366 u28 28),Z5135,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5751,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u30 Z3190 30),Z6708,(R u30 Z3190 30),(R u30 Z3190 30)⟩⟩,⟨⟨(R u30 Z687 30),Z4484,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨Z1606,Z5359,Z1606,Z1606⟩,⟨(R u113 Z2632 113),Z5891,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3321,Z6852,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,Z7097,(R u65 Z31 65)⟩,⟨(R Z966 u84 84),Z4764,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1975 102),Z5515,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2881 u24 24),(R Z6172 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z272 u38 38),Z3874,(R Z7283 u82 82),(R Z272 u38 38)⟩,⟨(R u88 Z1223 88),Z4897,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u76 Z2278 76),(R (R Z5656 u42 42) u106 106),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3056 127),Z6552,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4270,Z7630,(R (R Z482 u12 12) u42 42)⟩,⟨(R u92 (R u76 Z1439 76) 92),(R Z5153 u100 100),(R u92 (R u76 Z1439 76) 92),(R u92 (R u76 Z1439 76) 92)⟩,⟨(R u49 Z2515 49),(R Z5778 u100 100),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3226 u94 94),Z6739,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4525 u42 42) u106 106),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1735 u38 38),(R Z5379 u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2694 u100 100),Z5994,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3397,Z6881,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3729,Z7163,(R u65 Z65 65)⟩,⟨Z1051,(R (R Z4806 u42 42) u106 106),Z1051,Z1051⟩,⟨(R u104 Z2064 104),Z5539,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6220 u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u15 Z302 15),Z4002,Z7305,(R u15 Z302 15)⟩,⟨Z1256,Z5086,Z1256,Z1256⟩,⟨Z2338,(R (R Z5692 u42 42) u106 106),Z2338,Z2338⟩,⟨Z3100,Z6600,Z3100,Z3100⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4312,Z7761,(R u79 (R u76 Z545 76) 79)⟩,⟨(R u30 Z1502 30),Z5184,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u113 Z2537 113),Z5833,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3254 127),(R Z6762 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4576 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1813 u100 100),Z5405,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2739 113),Z6030,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3495,(R Z6913 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3771,(R Z7189 u82 82),(R u65 Z128 65)⟩,⟨(R u30 Z1085 30),Z4834,(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨(R Z2133 u106 106),(R (R Z5569 u42 42) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2961,Z6272,Z2961,Z2961⟩⟩,⟨⟨Z349,Z4044,Z7389,Z349⟩,⟨Z1296,Z5107,Z1296,Z1296⟩,⟨(R u102 Z2382 102),Z5729,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3124,Z6672,Z3124,Z3124⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z4412,Z7833,(R u92 (R u76 Z610 76) 92)⟩,⟨(R u30 Z1518 30),Z5329,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u113 Z2569 113),Z5855,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3271 63),Z6791,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4656 u42 42) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1843 u40 40),Z5430,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u102 Z2789 102),Z6080,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3553,Z6968,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R Z7044 u82 82),(R u65 Z19 65)⟩,⟨Z889,Z4724,Z889,Z889⟩,⟨(R u102 Z1959 102),(R (R Z5492 u42 42) u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2834 127),Z6140,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3847,(R Z7254 u82 82),(R u65 Z237 65)⟩,⟨(R u88 Z1161 88),(R Z4867 u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2238,(R Z5615 u100 100),Z2238,Z2238⟩,⟨(R Z3014 u106 106),Z6430,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u65 Z437 65),Z4168,Z7588,(R u65 Z437 65)⟩,⟨(R u92 Z1375 92),Z5140,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R Z2476 u40 40),(R Z5763 u100 100),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u30 Z3196 30),Z6715,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u30 Z691 30),Z4492,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1659,(R Z5363 u100 100),Z1659,Z1659⟩,⟨(R u113 Z2636 113),Z5958,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3326,Z6858,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3683,Z7106,(R u1 Z36 1)⟩,⟨(R u20 Z974 20),Z4785,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z2001 u40 40),Z5521,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6184 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u102 Z282 102),Z3885,(R Z7287 u82 82),(R u102 Z282 102)⟩,⟨(R u88 (R Z1230 u84 84) 88),Z4901,(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2300,Z5662,Z2300,Z2300⟩,⟨(R u127 Z3063 127),Z6560,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4284,Z7737,(R u76 Z486 76)⟩,⟨(R u30 Z1454 30),(R (R Z5165 u42 42) u106 106),(R u30 Z1454 30),(R u30 Z1454 30)⟩,⟨(R u113 Z2525 113),(R Z5783 u100 100),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3232 63),Z6746,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4534,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5391,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6006,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3417,Z6885,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3741,Z7169,(R Z87 u82 82)⟩,⟨Z1058,Z4812,Z1058,Z1058⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5545 u100 100),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u49 Z2927 49),(R Z6228 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4010 u100 100),Z7327,(R u15 Z314 15)⟩,⟨Z1267,Z5091,Z1267,Z1267⟩,⟨Z2343,Z5706,Z2343,Z2343⟩,⟨(R u92 Z3107 92),Z6616,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4352,Z7766,(R u92 (R u76 Z594 76) 92)⟩,⟨(R u30 Z1506 30),Z5189,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2541,(R (R Z5841 u42 42) u106 106),Z2541,Z2541⟩,⟨(R u127 Z3258 127),Z6769,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4588 u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1820,Z5411,Z1820,Z1820⟩,⟨Z2750,Z6038,Z2750,Z2750⟩,⟨Z3512,Z6917,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z141,Z3808,(R Z7196 u82 82),Z141⟩,⟨Z1095,(R (R Z4842 u42 42) u106 106),Z1095,Z1095⟩,⟨Z2191,Z5574,Z2191,Z2191⟩,⟨Z2976,Z6282,Z2976,Z2976⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4128,Z7395,(R (R Z377 u24 24) u40 40)⟩,⟨(R u30 Z1306 30),Z5112,(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨(R u102 Z2389 102),(R (R Z5733 u42 42) u106 106),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3140 63),Z6680,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4424,Z7843,(R u15 Z622 15)⟩,⟨(R u30 Z1524 30),Z5334,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u113 Z2575 113),Z5863,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3291 127),Z6815,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4664 u42 42) u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1886,Z5450,Z1886,Z1886⟩,⟨Z2794,Z6090,Z2794,Z2794⟩,⟨Z3572,Z6997,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R Z7050 u82 82),(R u65 Z23 65)⟩,⟨(R u20 Z926 20),Z4755,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5503,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z2846 127),Z6156,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z247,Z3858,(R Z7260 u82 82),Z247⟩,⟨Z1171,(R (R Z4883 u42 42) u106 106),Z1171,Z1171⟩,⟨Z2247,Z5638,Z2247,Z2247⟩,⟨Z3018,Z6444,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),Z4180,Z7600,(R u65 Z447 65)⟩,⟨(R u92 (R u76 Z1423 76) 92),Z5144,(R u92 (R u76 Z1423 76) 92),(R u92 (R u76 Z1423 76) 92)⟩,⟨(R u104 Z2491 104),(R (R (R Z5769 u42 42) u100 100) u106 106),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3209,Z6726,Z3209,Z3209⟩⟩,⟨⟨Z706,Z4500,Z706,Z706⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5369,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u20 Z2662 20),Z5966,(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨Z3372,Z6869,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3701,Z7134,(R u1 Z40 1)⟩,⟨(R (R (R u20 Z995 20) u24 24) u28 28),(R Z4789 u100 100),(R (R (R u20 Z995 20) u24 24) u28 28),(R (R (R u20 Z995 20) u24 24) u28 28)⟩,⟨(R u104 Z2007 104),Z5529,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6200 u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u102 Z288 102),Z3978,(R Z7291 u82 82),(R u102 Z288 102)⟩,⟨(R u88 (R Z1234 u84 84) 88),Z5075,(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2316,(R Z5670 u100 100),Z2316,Z2316⟩,⟨Z3082,Z6568,Z3082,Z3082⟩⟩,⟨⟨(R u76 Z497 76),Z4296,Z7743,(R u76 Z497 76)⟩,⟨Z1492,(R (R Z5173 u42 42) u106 106),Z1492,Z1492⟩,⟨(R u113 Z2529 113),(R (R Z5817 u42 42) u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3241 63),(R Z6751 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4542,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1783,(R (R Z5397 u42 42) u106 106),Z1783,Z1783⟩,⟨(R u49 Z2707 49),Z6014,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3458,Z6900,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,(R Z7173 u82 82),(R u1 Z103 1)⟩,⟨Z1072,Z4818,Z1072,Z1072⟩,⟨Z2096,(R Z5550 u100 100),Z2096,Z2096⟩,⟨(R u113 Z2943 113),Z6242,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4024 u42 42) u106 106),Z7331,(R u79 Z328 79)⟩,⟨Z1283,Z5098,Z1283,Z1283⟩,⟨Z2348,(R Z5711 u100 100),Z2348,Z2348⟩,⟨Z3111,Z6628,Z3111,Z3111⟩⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z4370,Z7788,(R u92 (R u76 Z601 76) 92)⟩,⟨(R u30 Z1510 30),Z5313,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u49 Z2545 49),(R (R Z5846 u42 42) u106 106),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3263 127),Z6776,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z758,Z4638,Z758,Z758⟩,⟨Z1827,Z5415,Z1827,Z1827⟩,⟨(R Z2776 u38 38),Z6050,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3521,Z6928,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3816,(R Z7200 u82 82),(R (R Z190 u84 84) u100 100)⟩,⟨Z1112,(R Z4849 u100 100),Z1112,Z1112⟩,⟨Z2210,Z5583,Z2210,Z2210⟩,⟨(R Z2989 u42 42),Z6310,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u88 Z391 88),Z4138,Z7444,(R u88 Z391 88)⟩,⟨(R u92 Z1318 92),(R Z5117 u100 100),(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨Z2401,(R (R Z5737 u42 42) u106 106),Z2401,Z2401⟩,⟨(R u127 Z3154 127),Z6688,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4450,Z7847,(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5340,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2596 49),Z5867,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3295 127),Z6843,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4670 u42 42) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1899 102),Z5461,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2798 102),Z6100,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3589,Z7006,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,Z7034,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4706,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5482,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z2811 63),Z6110,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3828,(R Z7224 u82 82),(R u1 Z213 1)⟩,⟨(R Z1151 u24 24),Z4856,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2219,Z5600,Z2219,Z2219⟩,⟨Z2998,Z6338,Z2998,Z2998⟩⟩,⟨⟨Z406,Z4147,Z7465,Z406⟩,⟨Z1356,Z5130,Z1356,Z1356⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5748,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3166 127),Z6702,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4474 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5352,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2622 113),Z5872,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3317,Z6848,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3656,Z7065,(R u65 Z28 65)⟩,⟨Z962,(R (R Z4761 u42 42) u106 106),Z962,Z962⟩,⟨(R u102 Z1968 102),Z5510,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2855,Z6166,Z2855,Z2855⟩⟩,⟨⟨Z268,Z3864,(R Z7269 u82 82),Z268⟩,⟨(R u88 Z1216 88),(R (R Z4888 u42 42) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R Z2268 u12 12) u42 42),Z5648,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨(R u127 Z3049 127),Z6540,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z459,Z4262,Z7624,Z459⟩,⟨(R u92 (R u76 Z1432 76) 92),(R (R (R Z5150 u42 42) u100 100) u106 106),(R u92 (R u76 Z1432 76) 92),(R u92 (R u76 Z1432 76) 92)⟩,⟨(R u49 Z2511 49),(R Z5774 u100 100),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3220,Z6732,Z3220,Z3220⟩⟩,⟨⟨(R Z718 u94 94),(R Z4514 u100 100),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1712,(R (R (R Z5375 u42 42) u100 100) u106 106),Z1712,Z1712⟩,⟨Z2668,Z5980,Z2668,Z2668⟩,⟨Z3392,Z6877,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3721,Z7149,(R u1 Z45 1)⟩,⟨Z1045,Z4797,Z1045,Z1045⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5536,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u104 Z2902 104),(R Z6214 u82 82),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u102 Z293 102),Z3996,Z7301,(R u102 Z293 102)⟩,⟨Z1247,Z5083,Z1247,Z1247⟩,⟨Z2328,(R (R Z5689 u42 42) u106 106),Z2328,Z2328⟩,⟨(R Z3095 u28 28),Z6590,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4306,Z7756,(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1497 u94 94),Z5179,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2534 113),Z5823,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3251 127),(R Z6759 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4566 u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1808,(R (R Z5402 u42 42) u106 106),Z1808,Z1808⟩,⟨(R u113 Z2731 113),Z6024,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3488,(R Z6908 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,(R Z7184 u82 82),(R u65 Z118 65)⟩,⟨Z1082,Z4823,Z1082,Z1082⟩,⟨Z2125,(R (R Z5566 u42 42) u106 106),Z2125,Z2125⟩,⟨(R u113 Z2955 113),Z6262,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4038,Z7361,(R u79 Z343 79)⟩,⟨(R u30 Z1293 30),Z5103,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z5725 u42 42) u106 106),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u92 Z3116 92),Z6664,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4406,Z7795,(R u92 (R u76 Z607 76) 92)⟩,⟨(R u30 Z1515 30),Z5321,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u49 Z2550 49),(R (R Z5851 u42 42) u106 106),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3268 63),Z6784,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4650 u42 42) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1838,(R Z5421 u100 100),Z1838,Z1838⟩,⟨(R u102 Z2782 102),Z6070,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3540,Z6941,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R Z7038 u82 82),(R u1 Z12 1)⟩,⟨(R u20 Z877 20),Z4716,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u102 Z1956 102),(R (R Z5488 u42 42) u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2821 63),Z6130,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3832,(R Z7251 u82 82),(R u65 Z227 65)⟩,⟨(R u88 Z1156 88),(R Z4862 u100 100),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2230,(R (R (R Z5610 u42 42) u100 100) u106 106),Z2230,Z2230⟩,⟨Z3009,Z6416,Z3009,Z3009⟩⟩,⟨⟨(R u1 Z424 1),Z4160,Z7484,(R u1 Z424 1)⟩,⟨(R u92 Z1369 92),Z5136,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2454,Z5752,Z2454,Z2454⟩,⟨(R u30 Z3192 30),Z6710,(R u30 Z3192 30),(R u30 Z3192 30)⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z4486 u42 42) u106 106),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R (R Z1631 u24 24) u28 28),Z5360,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u113 Z2633 113),Z5942,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3323,Z6853,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3666,Z7098,(R u65 Z32 65)⟩,⟨(R Z967 u84 84),Z4765,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1977,Z5517,Z1977,Z1977⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6174 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z273 u38 38),Z3875,(R Z7284 u82 82),(R Z273 u38 38)⟩,⟨(R u88 Z1224 88),Z4898,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R u76 Z2287 76),Z5659,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3057 127),Z6554,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z4274 u100 100),Z7631,(R (R Z483 u12 12) u42 42)⟩,⟨(R u92 (R Z1442 u84 84) 92),(R Z5154 u100 100),(R u92 (R Z1442 u84 84) 92),(R u92 (R Z1442 u84 84) 92)⟩,⟨(R u49 Z2518 49),(R Z5779 u100 100),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3227 u94 94),Z6740,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4526 u42 42) u106 106),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1736 u42 42),(R Z5380 u100 100),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2695 u84 84),Z5996,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3399,Z6882,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,Z7164,(R u65 Z66 65)⟩,⟨Z1052,Z4807,Z1052,Z1052⟩,⟨(R u104 Z2065 104),Z5541,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2912,(R Z6222 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z305 15),Z4004,Z7306,(R u15 Z305 15)⟩,⟨Z1257,Z5087,Z1257,Z1257⟩,⟨Z2340,Z5698,Z2340,Z2340⟩,⟨(R u92 Z3101 92),Z6608,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u79 Z551 79),Z4324,Z7762,(R u79 Z551 79)⟩,⟨(R u30 Z1503 30),Z5185,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u113 Z2538 113),(R (R Z5838 u42 42) u106 106),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3255 127),(R Z6763 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4578 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1814 u100 100),Z5406,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2743 113),Z6032,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3496,(R Z6914 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,(R Z7192 u82 82),(R u65 Z129 65)⟩,⟨Z1086,Z4837,Z1086,Z1086⟩,⟨(R Z2134 u106 106),(R (R Z5570 u42 42) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2965,Z6276,Z2965,Z2965⟩⟩,⟨⟨Z353,Z4046,Z7392,Z353⟩,⟨Z1297,(R (R Z5108 u42 42) u106 106),Z1297,Z1297⟩,⟨(R u102 Z2383 102),Z5730,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3127 63),Z6674,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4418,Z7834,(R u92 (R u76 Z611 76) 92)⟩,⟨(R u30 Z1519 30),(R Z5330 u100 100),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u113 Z2570 113),Z5858,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3272 63),Z6808,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4657 u42 42) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1844 u40 40),Z5443,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2790,Z6082,Z2790,Z2790⟩,⟨Z3557,Z6970,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R Z7045 u82 82),(R u65 Z20 65)⟩,⟨Z917,Z4726,Z917,Z917⟩,⟨(R u102 Z1960 102),(R (R Z5493 u42 42) u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2837 127),Z6148,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3848,(R Z7255 u82 82),(R u65 Z238 65)⟩,⟨(R u88 Z1162 88),(R (R Z4876 u42 42) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2240,(R (R Z5632 u42 42) u106 106),Z2240,Z2240⟩,⟨(R Z3015 u106 106),Z6432,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z440 65),Z4174,Z7592,(R u65 Z440 65)⟩,⟨(R u92 Z1376 92),(R (R Z5141 u42 42) u106 106),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2477,(R Z5764 u100 100),Z2477,Z2477⟩,⟨(R u30 Z3197 30),Z6716,(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨Z693,Z4494,Z693,Z693⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5365,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2645,Z5960,Z2645,Z2645⟩,⟨Z3327,Z6860,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,Z7128,(R u1 Z37 1)⟩,⟨(R u20 Z980 20),Z4786,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z2002 u40 40),(R Z5522 u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2886,(R Z6194 u82 82),Z2886,Z2886⟩⟩,⟨⟨(R u102 Z283 102),Z3886,(R Z7288 u82 82),(R u102 Z283 102)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z4903,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2301,(R Z5664 u100 100),Z2301,Z2301⟩,⟨Z3068,Z6562,Z3068,Z3068⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4288 u42 42) u106 106),Z7738,(R u76 Z488 76)⟩,⟨Z1473,Z5166,Z1473,Z1473⟩,⟨(R u113 Z2526 113),(R Z5784 u100 100),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3233 63),Z6747,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4537,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,Z5393,Z1765,Z1765⟩,⟨(R (R Z2699 u84 84) u100 100),Z6008,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3418,Z6891,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z88,Z3745,Z7170,Z88⟩,⟨Z1064,Z4813,Z1064,Z1064⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5546 u100 100),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u49 Z2930 49),(R Z6230 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4012 u100 100),Z7328,(R u15 Z315 15)⟩,⟨Z1268,Z5094,Z1268,Z1268⟩,⟨Z2344,Z5707,Z2344,Z2344⟩,⟨Z3108,Z6618,Z3108,Z3108⟩⟩,⟨⟨(R u76 Z595 76),Z4356,Z7767,(R u76 Z595 76)⟩,⟨(R u30 Z1507 30),Z5190,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u49 Z2542 49),(R (R Z5842 u42 42) u106 106),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3259 127),Z6771,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4624 u42 42) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1821,Z5412,Z1821,Z1821⟩,⟨Z2753,Z6040,Z2753,Z2753⟩,⟨Z3514,Z6919,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3810,(R Z7197 u82 82),(R u20 Z147 20)⟩,⟨(R u30 Z1096 30),Z4844,(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨Z2192,Z5576,Z2192,Z2192⟩,⟨Z2978,Z6286,Z2978,Z2978⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4132,Z7396,(R (R Z378 u24 24) u40 40)⟩,⟨(R u30 Z1307 30),Z5114,(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2390,(R (R Z5734 u42 42) u106 106),Z2390,Z2390⟩,⟨(R u127 Z3151 127),Z6682,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4426,Z7844,(R u79 Z645 79)⟩,⟨(R u30 Z1525 30),Z5336,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R Z2593 u82 82),Z5864,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3292 127),Z6817,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4665 u42 42) u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1894 u38 38),(R Z5454 u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2795 102),Z6092,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3575,Z6998,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R Z7051 u82 82),(R u65 Z24 65)⟩,⟨Z934,Z4756,Z934,Z934⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5504,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u127 Z2847 127),Z6158,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z249,Z3860,(R Z7262 u82 82),Z249⟩,⟨Z1181,(R (R Z4884 u42 42) u106 106),Z1181,Z1181⟩,⟨Z2248,Z5639,Z2248,Z2248⟩,⟨(R u63 Z3024 63),Z6446,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4182,Z7602,(R u65 Z449 65)⟩,⟨(R u92 Z1424 92),Z5145,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R u104 Z2497 104),(R (R (R Z5770 u42 42) u100 100) u106 106),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3211,Z6727,Z3211,Z3211⟩⟩,⟨⟨Z708,Z4502,Z708,Z708⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5370,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2664,Z5968,Z2664,Z2664⟩,⟨Z3375,Z6871,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3703,Z7136,(R u1 Z41 1)⟩,⟨(R (R (R u20 Z996 20) u24 24) u28 28),(R (R Z4792 u42 42) u106 106),(R (R (R u20 Z996 20) u24 24) u28 28),(R (R (R u20 Z996 20) u24 24) u28 28)⟩,⟨(R u104 Z2009 104),Z5531,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 Z2897 104),(R Z6202 u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u102 Z289 102),Z3980,(R Z7292 u82 82),(R u102 Z289 102)⟩,⟨Z1235,Z5076,Z1235,Z1235⟩,⟨Z2318,(R Z5671 u100 100),Z2318,Z2318⟩,⟨Z3085,Z6572,Z3085,Z3085⟩⟩,⟨⟨(R u76 Z499 76),Z4298,Z7745,(R u76 Z499 76)⟩,⟨Z1493,(R (R Z5174 u42 42) u106 106),Z1493,Z1493⟩,⟨(R u113 Z2530 113),(R (R Z5819 u42 42) u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3247 63),(R Z6754 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4546,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1787,(R (R Z5398 u42 42) u106 106),Z1787,Z1787⟩,⟨(R u49 Z2712 49),Z6016,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3462,(R Z6901 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,(R Z7175 u82 82),(R u1 Z104 1)⟩,⟨Z1074,(R (R Z4819 u42 42) u106 106),Z1074,Z1074⟩,⟨Z2102,(R (R Z5559 u42 42) u106 106),Z2102,Z2102⟩,⟨(R u113 Z2946 113),Z6244,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4026,Z7357,(R u79 Z331 79)⟩,⟨Z1285,Z5099,Z1285,Z1285⟩,⟨Z2351,(R Z5713 u100 100),Z2351,Z2351⟩,⟨(R u92 Z3112 92),Z6654,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4374,Z7789,(R u92 (R u76 Z603 76) 92)⟩,⟨(R u30 Z1511 30),Z5314,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u49 Z2546 49),(R (R Z5847 u42 42) u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3264,Z6777,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z760 15),Z4640,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1828,Z5417,Z1828,Z1828⟩,⟨(R Z2777 u38 38),Z6052,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3522,Z6929,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z194,Z3817,(R Z7217 u82 82),Z194⟩,⟨(R u88 Z1118 88),Z4851,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2212,Z5587,Z2212,Z2212⟩,⟨(R Z2990 u42 42),Z6316,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u104 Z392 104),Z4140,Z7448,(R u104 Z392 104)⟩,⟨Z1324,(R (R Z5120 u42 42) u106 106),Z1324,Z1324⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5739,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3162 127),Z6690,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4456,Z7850,(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5341,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),Z5868,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3296 127),Z6844,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4672 u42 42) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1905 102),Z5463,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2799 102),(R Z6102 u82 82),(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3601,Z7024,Z3601,Z3601⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3616,Z7035,(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4712,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5484,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u63 Z2814 63),Z6112,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3829,(R Z7226 u82 82),(R u65 Z221 65)⟩,⟨(R Z1153 u24 24),Z4857,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2223,(R (R Z5601 u42 42) u106 106),Z2223,Z2223⟩,⟨Z3002,Z6342,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z414 1),(R Z4150 u100 100),Z7479,(R u1 Z414 1)⟩,⟨(R Z1363 u28 28),(R (R Z5131 u42 42) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5749,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3175,Z6704,Z3175,Z3175⟩⟩,⟨⟨Z669,(R Z4476 u100 100),Z669,Z669⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5353 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2623 113),Z5882,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3318,Z6850,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3658,Z7067,(R u65 Z29 65)⟩,⟨(R Z964 u84 84),Z4762,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1969 102),(R Z5511 u100 100),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2859,Z6168,Z2859,Z2859⟩⟩,⟨⟨(R Z270 u38 38),Z3866,(R Z7278 u82 82),(R Z270 u38 38)⟩,⟨(R u88 Z1217 88),Z4890,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2274,Z5650,Z2274,Z2274⟩,⟨(R u127 Z3050 127),Z6546,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z480 u12 12),Z4266,Z7626,(R Z480 u12 12)⟩,⟨(R u92 Z1433 92),(R Z5151 u100 100),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R u49 Z2512 49),(R Z5775 u100 100),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3224,Z6735,Z3224,Z3224⟩⟩,⟨⟨Z719,(R Z4516 u100 100),Z719,Z719⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5376 u100 100),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2678,Z5990,Z2678,Z2678⟩,⟨Z3394,Z6878,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,Z7151,(R u65 Z62 65)⟩,⟨Z1046,Z4798,Z1046,Z1046⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5537,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u88 Z2903 88),(R Z6216 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z294,Z3998,Z7303,Z294⟩,⟨Z1248,Z5084,Z1248,Z1248⟩,⟨Z2329,(R (R Z5690 u42 42) u106 106),Z2329,Z2329⟩,⟨(R Z3096 u28 28),Z6592,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4308,Z7759,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1499,Z5181,Z1499,Z1499⟩,⟨(R u113 Z2535 113),Z5824,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3252 127),(R Z6760 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4568 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1809,Z5403,Z1809,Z1809⟩,⟨(R u113 Z2732 113),Z6026,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3491,(R Z6911 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,(R Z7186 u82 82),(R u65 Z126 65)⟩,⟨Z1083,Z4825,Z1083,Z1083⟩,⟨(R Z2130 u106 106),(R (R Z5567 u42 42) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2956 113),Z6264,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4040,Z7375,(R u79 Z344 79)⟩,⟨(R u30 Z1294 30),Z5104,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u102 Z2376 102),Z5726,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u92 Z3117 92),Z6668,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z4408,Z7809,(R u92 (R u76 Z608 76) 92)⟩,⟨(R u30 Z1516 30),Z5327,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u49 Z2551 49),(R (R Z5852 u42 42) u106 106),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3269 63),Z6785,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4652 u42 42) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1839 u40 40),(R (R Z5424 u42 42) u106 106),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u102 Z2787 102),Z6072,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3542,Z6943,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R Z7040 u82 82),(R u1 Z15 1)⟩,⟨(R u20 Z878 20),Z4718,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u102 Z1957 102),(R (R Z5490 u42 42) u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2823 63),Z6132,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3842,(R Z7252 u82 82),(R u65 Z232 65)⟩,⟨(R u88 Z1158 88),(R Z4864 u100 100),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2236,(R Z5611 u100 100),Z2236,Z2236⟩,⟨(R Z3012 u106 106),Z6420,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4162 u42 42) u106 106),Z7486,(R u1 Z426 1)⟩,⟨(R u92 Z1370 92),Z5137,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2467,(R (R (R Z5761 u42 42) u100 100) u106 106),Z2467,Z2467⟩,⟨Z3194,Z6713,Z3194,Z3194⟩⟩,⟨⟨Z689,(R (R Z4488 u42 42) u106 106),Z689,Z689⟩,⟨(R u92 (R u88 Z1649 88) 92),Z5361,(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R u113 Z2634 113),Z5954,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3324,Z6854,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3668,Z7102,(R u65 Z34 65)⟩,⟨Z969,Z4766,Z969,Z969⟩,⟨Z1989,Z5518,Z1989,Z1989⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6176 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z275,Z3880,(R Z7285 u82 82),Z275⟩,⟨(R u88 Z1228 88),Z4899,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z2289 u100 100) u106 106),Z5660,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u127 Z3061 127),Z6556,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4276 u100 100),Z7632,(R Z484 u42 42)⟩,⟨Z1447,(R Z5155 u100 100),Z1447,Z1447⟩,⟨(R u49 Z2522 49),(R Z5780 u100 100),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R Z3228 u94 94),Z6744,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4528 u42 42) u106 106),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5381 u100 100),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R (R Z2696 u84 84) u100 100),Z5998,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3412,Z6883,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,Z7165,(R u65 Z68 65)⟩,⟨Z1053,Z4809,Z1053,Z1053⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5543 u100 100),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u49 Z2920 49),(R Z6224 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4006,Z7322,(R u15 Z308 15)⟩,⟨Z1259,Z5088,Z1259,Z1259⟩,⟨Z2341,Z5703,Z2341,Z2341⟩,⟨Z3105,Z6610,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4342 u42 42) u106 106),Z7763,(R u79 Z556 79)⟩,⟨(R u30 Z1504 30),Z5187,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u113 Z2539 113),(R (R Z5839 u42 42) u106 106),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3256 127),Z6764,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4582 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1815 u100 100),Z5408,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2744 113),(R Z6034 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3508,(R Z6915 u82 82),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,(R Z7193 u82 82),(R u65 Z130 65)⟩,⟨(R u30 Z1093 30),Z4838,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2135,(R (R Z5571 u42 42) u106 106),Z2135,Z2135⟩,⟨Z2966,Z6278,Z2966,Z2966⟩⟩,⟨⟨(R Z374 u24 24),Z4048,Z7393,(R Z374 u24 24)⟩,⟨Z1298,Z5110,Z1298,Z1298⟩,⟨Z2384,Z5731,Z2384,Z2384⟩,⟨(R u63 Z3128 63),Z6676,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z613 76),Z4420,Z7835,(R u76 Z613 76)⟩,⟨(R u30 Z1520 30),Z5332,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u113 Z2572 113),Z5859,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3273 63),Z6809,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4658 u42 42) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1871,(R Z5444 u100 100),Z1871,Z1871⟩,⟨(R u102 Z2791 102),Z6084,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3559,Z6992,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R Z7047 u82 82),(R u65 Z21 65)⟩,⟨(R u20 Z922 20),Z4753,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5495,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z2840 127),Z6150,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3849,(R Z7256 u82 82),(R u65 Z239 65)⟩,⟨Z1167,Z4877,Z1167,Z1167⟩,⟨Z2241,(R (R Z5634 u42 42) u106 106),Z2241,Z2241⟩,⟨(R Z3016 u106 106),Z6436,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z441 65),Z4176,Z7594,(R u65 Z441 65)⟩,⟨Z1393,Z5142,Z1393,Z1393⟩,⟨(R Z2478 u40 40),(R Z5766 u100 100),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3198,Z6721,Z3198,Z3198⟩⟩,⟨⟨Z702,Z4496,Z702,Z702⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5366 u42 42) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,(R Z5962 u82 82),Z2647,Z2647⟩,⟨Z3352,Z6861,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3686,Z7132,(R u1 Z38 1)⟩,⟨(R u20 Z986 20),Z4787,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u104 Z2004 104),(R (R Z5525 u42 42) u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u88 Z2889 88),(R Z6196 u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z284,(R Z3934 u100 100),(R Z7289 u82 82),Z284⟩,⟨(R u88 Z1232 88),Z5073,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2303,(R Z5668 u100 100),Z2303,Z2303⟩,⟨Z3071,Z6564,Z3071,Z3071⟩⟩,⟨⟨Z491,Z4290,Z7739,Z491⟩,⟨Z1490,Z5171,Z1490,Z1490⟩,⟨(R u113 Z2527 113),(R Z5785 u100 100),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3234 63),(R Z6748 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4538,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1770,Z5395,Z1770,Z1770⟩,⟨Z2700,Z6010,Z2700,Z2700⟩,⟨Z3420,Z6896,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,Z7171,(R u1 Z91 1)⟩,⟨Z1070,Z4815,Z1070,Z1070⟩,⟨Z2083,(R Z5547 u100 100),Z2083,Z2083⟩,⟨(R u49 Z2932 49),(R Z6232 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z318 15),Z4018,Z7329,(R u15 Z318 15)⟩,⟨Z1273,(R (R Z5095 u42 42) u106 106),Z1273,Z1273⟩,⟨Z2345,(R Z5709 u100 100),Z2345,Z2345⟩,⟨Z3109,Z6620,Z3109,Z3109⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4360,Z7768,(R u92 (R u76 Z599 76) 92)⟩,⟨(R u30 Z1508 30),Z5191,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u49 Z2543 49),(R (R Z5843 u42 42) u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3260 127),Z6774,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4632,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1822,Z5413,Z1822,Z1822⟩,⟨Z2768,Z6042,Z2768,Z2768⟩,⟨Z3515,Z6922,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3813,(R Z7198 u82 82),(R u20 Z160 20)⟩,⟨(R u88 Z1105 88),Z4845,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2193,Z5577,Z2193,Z2193⟩,⟨(R Z2986 u42 42),Z6290,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4134,Z7420,(R (R Z379 u24 24) u40 40)⟩,⟨Z1308,Z5115,Z1308,Z1308⟩,⟨(R u102 Z2394 102),(R (R Z5735 u42 42) u106 106),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3152 127),Z6684,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4432 u100 100),Z7845,(R u79 Z646 79)⟩,⟨(R u30 Z1526 30),Z5337,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2594,Z5865,Z2594,Z2594⟩,⟨(R u127 Z3293 127),Z6839,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4666 u42 42) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1896 u38 38),(R (R Z5457 u42 42) u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2796 102),Z6094,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3578,Z6999,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3647,(R Z7052 u82 82),(R u65 Z25 65)⟩,⟨Z935,Z4757,Z935,Z935⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5505,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z2849 127),Z6160,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z258,Z3861,(R Z7263 u82 82),Z258⟩,⟨(R u88 Z1210 88),(R (R Z4885 u42 42) u106 106),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2250,Z5640,Z2250,Z2250⟩,⟨(R u63 Z3025 63),Z6448,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4184,Z7604,(R u65 Z450 65)⟩,⟨(R u92 (R u76 Z1426 76) 92),Z5146,(R u92 (R u76 Z1426 76) 92),(R u92 (R u76 Z1426 76) 92)⟩,⟨(R u104 Z2498 104),(R (R (R Z5771 u42 42) u100 100) u106 106),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3214,Z6728,Z3214,Z3214⟩⟩,⟨⟨Z710,Z4504,Z710,Z710⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5371,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u20 Z2665 20),Z5970,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3376,Z6874,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3704,Z7140,(R u1 Z42 1)⟩,⟨Z1023,Z4793,Z1023,Z1023⟩,⟨(R u104 Z2010 104),(R Z5532 u100 100),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u88 Z2898 88),(R Z6204 u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z290,Z3986,Z7294,Z290⟩,⟨Z1236,Z5077,Z1236,Z1236⟩,⟨Z2319,Z5686,Z2319,Z2319⟩,⟨Z3092,Z6580,Z3092,Z3092⟩⟩,⟨⟨(R Z510 u106 106),Z4300,Z7746,(R Z510 u106 106)⟩,⟨(R Z1494 u94 94),(R (R Z5175 u42 42) u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2531 113),(R (R Z5820 u42 42) u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3248 127),(R Z6755 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4550,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1788,(R (R Z5399 u42 42) u106 106),Z1788,Z1788⟩,⟨(R u49 Z2719 49),Z6018,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3463,(R Z6902 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3761,(R Z7178 u82 82),(R u65 Z115 65)⟩,⟨Z1075,Z4820,Z1075,Z1075⟩,⟨(R Z2104 u42 42),Z5562,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2947 113),Z6254,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4028,Z7358,(R u79 Z334 79)⟩,⟨Z1286,Z5100,Z1286,Z1286⟩,⟨Z2352,(R Z5714 u100 100),Z2352,Z2352⟩,⟨(R u92 Z3113 92),Z6656,(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u76 Z604 76),Z4378,Z7790,(R u76 Z604 76)⟩,⟨(R u30 Z1512 30),Z5315,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u49 Z2547 49),(R (R Z5848 u42 42) u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3265 63),Z6778,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4642,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1832,Z5418,Z1832,Z1832⟩,⟨(R Z2778 u38 38),Z6062,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3524,Z6930,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3823,(R Z7218 u82 82),(R u1 Z199 1)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z4852 u42 42) u106 106),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2214,(R Z5588 u100 100),Z2214,Z2214⟩,⟨(R Z2991 u42 42),Z6318,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4142,Z7450,(R u104 (R u88 Z395 88) 104)⟩,⟨(R u92 Z1330 92),Z5123,(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5742,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3163 127),Z6692,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4460,Z7852,(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5345 u42 42) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),Z5869,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3299 127),Z6845,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4680,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1906 102),(R (R (R Z5466 u42 42) u100 100) u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2801,(R Z6104 u82 82),Z2801,Z2801⟩,⟨Z3602,Z7027,Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3617,Z7036,(R u1 Z7 1)⟩,⟨(R u20 Z875 20),Z4713,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5486,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u63 Z2815 63),Z6118,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3830,(R Z7248 u82 82),(R u65 Z225 65)⟩,⟨(R Z1154 u24 24),Z4858,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2224,Z5604,Z2224,Z2224⟩,⟨Z3004,Z6344,Z3004,Z3004⟩⟩,⟨⟨(R u1 Z415 1),(R Z4152 u100 100),Z7480,(R u1 Z415 1)⟩,⟨(R Z1364 u28 28),Z5134,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5750,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3177,Z6706,Z3177,Z3177⟩⟩,⟨⟨Z671,Z4482,Z671,Z671⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5356 u42 42) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2624 113),(R Z5886 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3320,Z6851,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,Z7081,(R u65 Z30 65)⟩,⟨(R Z965 u84 84),Z4763,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u102 Z1970 102),(R (R Z5514 u42 42) u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2880 u40 40),(R Z6170 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z271 u38 38),Z3868,(R Z7280 u82 82),(R Z271 u38 38)⟩,⟨(R u88 Z1222 88),Z4894,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u76 Z2275 76),(R Z5653 u100 100),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3051 127),Z6548,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4267,Z7629,(R (R Z481 u12 12) u42 42)⟩,⟨(R u92 (R u76 Z1436 76) 92),(R Z5152 u100 100),(R u92 (R u76 Z1436 76) 92),(R u92 (R u76 Z1436 76) 92)⟩,⟨(R u49 Z2514 49),(R Z5777 u100 100),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3225 u94 94),Z6738,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z720 u94 94),Z4522,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5378 u100 100),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2684,Z5992,Z2684,Z2684⟩,⟨Z3395,Z6880,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3726,Z7162,(R u65 Z63 65)⟩,⟨Z1048,Z4802,Z1048,Z1048⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5538,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6218 u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z300,Z4000,Z7304,Z300⟩,⟨Z1254,Z5085,Z1254,Z1254⟩,⟨Z2331,(R (R Z5691 u42 42) u106 106),Z2331,Z2331⟩,⟨(R Z3097 u28 28),Z6596,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4310,Z7760,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u30 Z1501 30),Z5182,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u113 Z2536 113),Z5827,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3253 127),(R Z6761 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4572 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1812 u100 100),Z5404,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2733 113),Z6028,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3493,(R Z6912 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3769,(R Z7187 u82 82),(R u65 Z127 65)⟩,⟨(R u30 Z1084 30),Z4827,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R Z2131 u106 106),(R (R Z5568 u42 42) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2958 113),Z6270,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4042,Z7388,(R u79 Z346 79)⟩,⟨(R u30 Z1295 30),(R Z5105 u100 100),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2377,Z5728,Z2377,Z2377⟩,⟨Z3118,Z6670,Z3118,Z3118⟩⟩,⟨⟨(R u76 Z609 76),Z4410,Z7813,(R u76 Z609 76)⟩,⟨(R u30 Z1517 30),Z5328,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u113 Z2568 113),Z5853,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3270 63),Z6790,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4654 u42 42) u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1841 u40 40),Z5427,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨Z2788,Z6078,Z2788,Z2788⟩,⟨Z3543,Z6944,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R Z7043 u82 82),(R u1 Z18 1)⟩,⟨(R u20 Z879 20),Z4722,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u102 Z1958 102),(R (R Z5491 u42 42) u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2826 63),Z6136,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3845,(R Z7253 u82 82),(R u65 Z233 65)⟩,⟨(R u88 Z1159 88),(R Z4866 u100 100),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2237,(R Z5613 u100 100),Z2237,Z2237⟩,⟨Z3013,Z6428,Z3013,Z3013⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4164 u42 42) u106 106),Z7487,(R u65 Z434 65)⟩,⟨(R u92 Z1371 92),(R Z5138 u100 100),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R Z2475 u40 40),(R Z5762 u100 100),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u30 Z3195 30),(R Z6714 u82 82),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u30 Z690 30),Z4490,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u92 (R u88 Z1650 88) 92),Z5362,(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨(R u113 Z2635 113),Z5956,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3325,Z6855,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3680,Z7104,Z35⟩,⟨(R u20 Z973 20),Z4767,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1999 u40 40),Z5520,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6182 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z281,Z3881,(R Z7286 u82 82),Z281⟩,⟨(R u88 (R Z1229 u84 84) 88),Z4900,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2295,Z5661,Z2295,Z2295⟩,⟨(R u127 Z3062 127),Z6558,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4282,Z7736,(R (R Z485 u12 12) u42 42)⟩,⟨(R u30 Z1452 30),(R Z5156 u100 100),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u49 Z2524 49),(R Z5781 u100 100),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3229 u94 94),Z6745,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z726 15),Z4530,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1757 102),(R (R Z5390 u42 42) u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6000,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3415,(R Z6884 u82 82),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,Z7166,(R u65 Z70 65)⟩,⟨Z1057,Z4811,Z1057,Z1057⟩,⟨(R u104 (R u102 Z2071 102) 104),(R (R (R Z5544 u42 42) u100 100) u106 106),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u49 Z2921 49),(R Z6226 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z309 15),Z4007,Z7324,(R u15 Z309 15)⟩,⟨Z1260,Z5090,Z1260,Z1260⟩,⟨Z2342,Z5704,Z2342,Z2342⟩,⟨(R u92 Z3106 92),Z6612,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4344 u42 42) u106 106),Z7764,(R u79 Z557 79)⟩,⟨(R u30 Z1505 30),Z5188,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u113 Z2540 113),(R (R Z5840 u42 42) u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3257 127),Z6766,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4586 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1817,Z5410,Z1817,Z1817⟩,⟨(R u113 Z2745 113),(R Z6036 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3510,(R Z6916 u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z139,Z3794,(R Z7194 u82 82),Z139⟩,⟨(R u30 Z1094 30),(R Z4839 u100 100),(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨Z2189,Z5573,Z2189,Z2189⟩,⟨Z2969,Z6280,Z2969,Z2969⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4126,Z7394,(R (R Z376 u24 24) u40 40)⟩,⟨(R u30 Z1305 30),Z5111,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u102 Z2388 102),(R (R Z5732 u42 42) u106 106),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3137 63),Z6678,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z618,Z4422,Z7840,Z618⟩,⟨(R u30 Z1522 30),(R (R Z5333 u42 42) u106 106),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u113 Z2573 113),Z5862,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3274 63),Z6813,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z4660 u42 42) u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1885,(R (R Z5447 u42 42) u106 106),Z1885,Z1885⟩,⟨(R u102 Z2793 102),Z6088,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3560,Z6996,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R Z7048 u82 82),(R u65 Z22 65)⟩,⟨(R u20 Z923 20),Z4754,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5501,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z2841 127),Z6152,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z244,Z3854,(R Z7257 u82 82),Z244⟩,⟨Z1168,Z4882,Z1168,Z1168⟩,⟨Z2242,(R (R Z5635 u42 42) u106 106),Z2242,Z2242⟩,⟨(R Z3017 u106 106),Z6438,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u65 Z446 65),Z4178,Z7596,(R u65 Z446 65)⟩,⟨(R u92 Z1421 92),Z5143,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R Z2479 u40 40),(R (R (R Z5768 u42 42) u100 100) u106 106),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3208,Z6722,Z3208,Z3208⟩⟩,⟨⟨Z704,Z4498,Z704,Z704⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5367,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u20 Z2654 20),(R Z5964 u82 82),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3359,Z6862,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3697,Z7133,(R u1 Z39 1)⟩,⟨(R (R (R u20 Z992 20) u24 24) u28 28),Z4788,(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨(R u104 Z2006 104),Z5528,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u88 Z2892 88),(R Z6198 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z287,(R (R Z3946 u42 42) u106 106),(R Z7290 u82 82),Z287⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5074,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2313,(R Z5669 u100 100),Z2313,Z2313⟩,⟨Z3073,Z6566,Z3073,Z3073⟩⟩,⟨⟨(R u76 Z496 76),Z4294,Z7740,(R u76 Z496 76)⟩,⟨Z1491,(R (R Z5172 u42 42) u106 106),Z1491,Z1491⟩,⟨(R u113 Z2528 113),(R Z5788 u100 100),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3238 63),(R Z6749 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4539,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1782,Z5396,Z1782,Z1782⟩,⟨(R u49 Z2706 49),Z6012,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3452,Z6898,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,Z7172,(R u1 Z92 1)⟩,⟨Z1071,(R Z4816 u100 100),Z1071,Z1071⟩,⟨Z2095,(R Z5548 u100 100),Z2095,Z2095⟩,⟨(R u113 Z2940 113),Z6234,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4020,Z7330,(R u15 Z320 15)⟩,⟨Z1282,Z5096,Z1282,Z1282⟩,⟨Z2347,(R (R (R Z5710 u42 42) u100 100) u106 106),Z2347,Z2347⟩,⟨(R u92 Z3110 92),Z6624,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u76 Z600 76),Z4364,Z7784,(R u76 Z600 76)⟩,⟨(R u30 Z1509 30),Z5192,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u49 Z2544 49),(R (R Z5845 u42 42) u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3261 127),Z6775,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4636,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1826,Z5414,Z1826,Z1826⟩,⟨Z2775,Z6044,Z2775,Z2775⟩,⟨Z3517,Z6924,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3814,(R Z7199 u82 82),(R Z163 u12 12)⟩,⟨(R u88 Z1106 88),Z4848,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2199,Z5581,Z2199,Z2199⟩,⟨(R Z2988 u42 42),Z6292,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4136,Z7422,(R u104 (R u88 Z389 88) 104)⟩,⟨(R u92 Z1317 92),Z5116,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R Z2397 u106 106),(R (R Z5736 u42 42) u106 106),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3153 127),Z6686,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4444 u42 42) u106 106),Z7846,(R u79 Z647 79)⟩,⟨Z1553,Z5339,Z1553,Z1553⟩,⟨(R u49 Z2595 49),Z5866,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3294 127),Z6840,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4668 u42 42) u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1897,Z5460,Z1897,Z1897⟩,⟨Z2797,Z6098,Z2797,Z2797⟩,⟨Z3579,Z7004,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3652,Z7055,(R u65 Z26 65)⟩,⟨Z937,(R Z4758 u100 100),Z937,Z937⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5506,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u127 Z2850 127),Z6162,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z259,Z3862,(R Z7264 u82 82),Z259⟩,⟨(R u88 Z1211 88),(R (R Z4886 u42 42) u106 106),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2259,Z5642,Z2259,Z2259⟩,⟨(R u63 Z3037 63),Z6536,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4186,Z7611,(R u65 Z452 65)⟩,⟨(R u92 Z1427 92),Z5147,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2503,(R (R (R Z5772 u42 42) u100 100) u106 106),Z2503,Z2503⟩,⟨Z3215,Z6729,Z3215,Z3215⟩⟩,⟨⟨Z712,Z4506,Z712,Z712⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5372,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u20 Z2666 20),Z5972,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3378,Z6875,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,Z7142,(R u1 Z43 1)⟩,⟨Z1025,Z4794,Z1025,Z1025⟩,⟨(R u104 Z2013 104),Z5534,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u88 Z2900 88),(R Z6210 u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u102 Z291 102),Z3988,Z7297,(R u102 Z291 102)⟩,⟨Z1238,(R Z5078 u100 100),Z1238,Z1238⟩,⟨Z2326,(R (R Z5687 u42 42) u106 106),Z2326,Z2326⟩,⟨(R Z3093 u28 28),Z6584,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u15 Z524 15),Z4302,Z7747,(R u15 Z524 15)⟩,⟨(R Z1495 u94 94),(R (R Z5176 u42 42) u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2532 113),(R (R Z5821 u42 42) u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3249 127),(R Z6756 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4558 u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1789,(R (R Z5400 u42 42) u106 106),Z1789,Z1789⟩,⟨Z2724,Z6020,Z2724,Z2724⟩,⟨Z3464,(R Z6904 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,(R Z7180 u82 82),(R u65 Z116 65)⟩,⟨Z1076,Z4821,Z1076,Z1076⟩,⟨(R Z2107 u42 42),Z5563,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2952 113),Z6256,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4032,Z7359,(R u79 Z340 79)⟩,⟨Z1287,Z5101,Z1287,Z1287⟩,⟨Z2358,(R Z5715 u100 100),Z2358,Z2358⟩,⟨Z3114,Z6660,Z3114,Z3114⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R Z4384 u100 100),Z7791,(R u92 (R u76 Z605 76) 92)⟩,⟨(R u30 Z1513 30),Z5316,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u49 Z2548 49),(R (R Z5849 u42 42) u106 106),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3266 63),Z6780,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4646,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1833,Z5419,Z1833,Z1833⟩,⟨(R Z2779 u38 38),Z6064,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3525,Z6931,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3826,(R Z7222 u82 82),(R u1 Z200 1)⟩,⟨Z1129,Z4853,Z1129,Z1129⟩,⟨Z2217,Z5594,Z2217,Z2217⟩,⟨Z2992,Z6330,Z2992,Z2992⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4144,Z7451,(R u104 (R u88 Z398 88) 104)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5127,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5743,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3164 127),Z6696,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4466,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5346,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),Z5870,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3300 127),Z6846,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4684,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1923,(R Z5469 u100 100),Z1923,Z1923⟩,⟨Z2806,Z6106,Z2806,Z2806⟩,⟨Z3604,Z7028,Z3604,Z3604⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35431 ok35431)
