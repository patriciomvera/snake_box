import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s31677 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3391789) (lf 9003002003250161090620) (lf 90119)) (node (lf 2214830097) (lf 9297915703657241051164) (lf 2214830097) (lf 2214830097)) (node (lf 15369674885) (lf 105015977410608) (lf 15369674885) (lf 15369674885)) (node (lf 1908965) (lf 8117369114535909539860) (lf 1908965) (lf 1908965))) (node (node (lf 92368641532038) (lf 3162467) (lf 92368641532038) (lf 92368641532038)) (node (lf 101716168335497) (lf 954855485617012776) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405532717255) (lf 6567707497755597504520) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449976937) (lf 936838887815643172) (lf 7449976937) (lf 7449976937))) (node (node (lf 114908697059469) (lf 954842291477086224) (lf 114908697059469) (lf 114908697059469)) (node (lf 11142328842871013425166) (lf 9150548925446248644652) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1745107) (lf 8560226073697495678984) (lf 1745107) (lf 1745107)) (node (lf 16577781943) (lf 9002920926362240368678) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361555) (lf 9150593946049359642640) (lf 10537361555) (lf 10537361555)) (node (lf 136901614297257) (lf 860268902083624972) (lf 136901614297257) (lf 136901614297257)) (node (lf 8389402717) (lf 101164465881100) (lf 8389402717) (lf 8389402717)) (node (lf 1007735) (lf 127550597431344) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1409359877) (lf 3506497) (lf 1098987168515063878) (lf 1409359877)) (node (lf 417827) (lf 9297942725255005323292) (lf 417827) (lf 417827)) (node (lf 117661570228358) (lf 134153237889140) (lf 117661570228358) (lf 117661570228358)) (node (lf 16040911015) (lf 8560136008302017871892) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624369291) (lf 3277173) (lf 13624369291) (lf 13624369291)) (node (lf 90068884532266470469812234) (lf 8265105207707556298792) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5436465169) (lf 7305649318299359805448) (lf 5436465169) (lf 5436465169)) (node (lf 8255332435) (lf 846777896021753892) (lf 8255332435) (lf 8255332435))) (node (node (lf 5570453523) (lf 6715371526736136437776) (lf 5570453523) (lf 5570453523)) (node (lf 3288702993) (lf 1135002771931070510) (lf 3288702993) (lf 3288702993)) (node (lf 12618104422856248672278) (lf 828743704692031500) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956283577) (lf 1044936280029069354) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 85837127537679366701088780) (lf 981877083783626776) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 138001394393267) (lf 105015709696020) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103322218653) (lf 8560226075896518934540) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050873) (lf 8560199075189475590194) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1006706695) (lf 3490125) (lf 9002956978249003581520) (lf 1006706695)) (node (lf 56627600613383) (lf 9150539909450900865052) (lf 56627600613383) (lf 56627600613383)) (node (lf 50033081278475) (lf 114356457824336) (lf 50033081278475) (lf 50033081278475)) (node (lf 128108541542568) (lf 936830093601931284) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 95118293082253) (lf 3506557) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 9150368781461153497132) (lf 26941055131661) (lf 26941055131661)) (node (lf 15034097808) (lf 765686710691774472) (lf 15034097808) (lf 15034097808)) (node (lf 68727597867093) (lf 9002902910864219226148) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5704491029) (lf 7895981161854204739600) (lf 5704491029) (lf 5704491029)) (node (lf 4094058533) (lf 954876376337989704) (lf 4094058533) (lf 4094058533)) (node (lf 16644833494) (lf 7453223273088327909388) (lf 16644833494) (lf 16644833494)) (node (lf 16980599003) (lf 1044932977064558640) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572181645) (lf 95662343831576) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094124061) (lf 860278799299035172) (lf 4094124061) (lf 4094124061)) (node (lf 12986944728738600452128) (lf 6936714443421567451156) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326217) (lf 103366441926716) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13745036271623) (lf 3424599) (lf 13745036271623) (lf 13745036271623)) (node (lf 1384489) (lf 8264916056523206393896) (lf 1384489) (lf 1384489)) (node (lf 7315529741) (lf 1099005867393450088) (lf 7315529741) (lf 7315529741)) (node (lf 893035) (lf 8117315080136474017828) (lf 893035) (lf 893035))) (node (node (lf 13892722831) (lf 1116987276527599660) (lf 13892722831) (lf 13892722831)) (node (lf 59926403915789) (lf 963864884029227052) (lf 59926403915789) (lf 59926403915789)) (node (lf 133605361377491) (lf 936849886690279432) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135041812513980628) (lf 1044925280752042020) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12282159239) (lf 837748700360425488) (lf 12282159239) (lf 12282159239)) (node (lf 1396146124410372118) (lf 9298140915524447191126) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 9224371956933029675162) (lf 101164465389580) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020088513050675216444) (lf 1098981670956531760) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1319067) (lf 1135023662652096536) (lf 1319067) (lf 1319067)) (node (lf 103916332482716) (lf 1044925280483532836) (lf 103916332482716) (lf 103916332482716)) (node (lf 1892581) (lf 765693307761541140) (lf 1892581) (lf 1892581)) (node (lf 3408159) (lf 120958627971164) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1106053) (lf 3424565) (lf 7674755370644922777670) (lf 1106053)) (node (lf 270361) (lf 774704902646890524) (lf 270361) (lf 270361)) (node (lf 15302557828) (lf 12818677808) (lf 15302557828) (lf 15302557828)) (node (lf 1876133) (lf 846777894948012052) (lf 1876133) (lf 1876133))) (node (node (lf 2885787659) (lf 3342691) (lf 2885787659) (lf 2885787659)) (node (lf 128105521160357) (lf 1116985074618269736) (lf 128105521160357) (lf 128105521160357)) (node (lf 8781650092566125297806) (lf 7453151213295266594824) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315529777) (lf 90167201628196) (lf 7315529777) (lf 7315529777))) (node (node (lf 114909770817677) (lf 1116971880478343184) (lf 114909770817677) (lf 114909770817677)) (node (lf 131403384938639) (lf 9298140892434703007788) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443416787) (lf 8560235080896750436360) (lf 16443416787) (lf 16443416787)) (node (lf 1693419988264583272) (lf 8560280133385698639910) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12550627475) (lf 783712100156669976) (lf 12550627475) (lf 12550627475)) (node (lf 136351858475176) (lf 738667311078342668) (lf 136351858475176) (lf 136351858475176)) (node (lf 6241820701) (lf 846753703007846412) (lf 6241820701) (lf 6241820701)) (node (lf 2105595) (lf 990893085037396018) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 8117513259410799607882) (lf 2483200005)) (node (lf 1466531) (lf 9297996768450533867548) (lf 1466531) (lf 1466531)) (node (lf 57729796874311) (lf 1004423676470984774) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 7674737328758622568468) (lf 1908841) (lf 1908841))) (node (node (lf 15944059559947) (lf 3424633) (lf 15944059559947) (lf 15944059559947)) (node (lf 102815948431499) (lf 9150566937645734903848) (lf 102815948431499) (lf 102815948431499)) (node (lf 794705) (lf 8560027915313891016712) (lf 794705) (lf 794705)) (node (lf 16846332147) (lf 990893084097871908) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161191059) (lf 7822176171160722800656) (lf 14161191059) (lf 14161191059)) (node (lf 401425) (lf 8265096203806836424750) (lf 401425) (lf 401425)) (node (lf 16577650887) (lf 7674512144379207122956) (lf 16577650887) (lf 16577650887)) (node (lf 17249018089) (lf 9002902914162754109482) (lf 17249018089) (lf 17249018089))) (node (node (lf 85837127663781805736230924) (lf 783720896249823256) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 102816351084699) (lf 909808494965243924) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135030266232520860) (lf 8560235083095773691916) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3162371) (lf 936846586276347954) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4765048839) (lf 3162451) (lf 9003056057440805912656) (lf 4765048839)) (node (lf 100617059377319) (lf 9150566931048665137180) (lf 100617059377319) (lf 100617059377319)) (node (lf 119860593516682) (lf 990907373118521426) (lf 119860593516682) (lf 119860593516682)) (node (lf 1925227) (lf 8560280123490093989908) (lf 1925227) (lf 1925227))) (node (node (lf 774698310208405636) (lf 3506559) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926403964965) (lf 7600878308063751618604) (lf 59926403964965) (lf 59926403964965)) (node (lf 50033483997203) (lf 909801896485978120) (lf 50033483997203) (lf 50033483997203)) (node (lf 8389566549) (lf 8560199067492894195748) (lf 8389566549) (lf 8389566549))) (node (node (lf 116558702747794) (lf 9297933711458680799248) (lf 116558702747794) (lf 116558702747794)) (node (lf 7852154917) (lf 1135020364117164104) (lf 7852154917) (lf 7852154917)) (node (lf 67626072694859) (lf 8560027917512914272268) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250203) (lf 108863999754288) (lf 16846250203) (lf 16846250203))) (node (node (lf 8117288054694580748428) (lf 1135002771930857496) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723570860061) (lf 105015709827108) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101305041) (lf 8117306064141126238228) (lf 15101305041) (lf 15101305041)) (node (lf 3490065) (lf 108864000065606) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40133852274697) (lf 3359067) (lf 40133852274697) (lf 40133852274697)) (node (lf 26940786663433) (lf 783718698971414568) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249124504285802479628) (lf 5460866824533992112136) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 892973) (lf 828755800930730020) (lf 892973) (lf 892973))) (node (node (lf 13892706439) (lf 123156241842248) (lf 13892706439) (lf 13892706439)) (node (lf 95119232770189) (lf 1135001672419442732) (lf 95119232770189) (lf 95119232770189)) (node (lf 1089990970819895442) (lf 7305757404690416893960) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 8121147495) (lf 101166210220070) (lf 8121147495) (lf 8121147495))) (node (node (lf 13745439023113) (lf 963849490866438160) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957927) (lf 666607518017028104) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555817045) (lf 990868890009862156) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067245757) (lf 936859778536783920) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1826977) (lf 1135030259721961496) (lf 1826977) (lf 1826977)) (node (lf 138551150084252) (lf 105014500917286) (lf 138551150084252) (lf 138551150084252)) (node (lf 1925351) (lf 891794094777827348) (lf 1925351) (lf 1925351)) (node (lf 3309861) (lf 134152767570028) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3522871) (lf 8560226107782356140102) (lf 1138823)) (node (lf 794657) (lf 8043555121041219354652) (lf 794657) (lf 794657)) (node (lf 56630151028807) (lf 891817741525762098) (lf 56630151028807) (lf 56630151028807)) (node (lf 7047274567) (lf 990893083024130068) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033385995) (lf 3285391) (lf 5033385995) (lf 5033385995)) (node (lf 1044936279962468516) (lf 8265069178910537269288) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6510223439) (lf 666607518889443336) (lf 6510223439) (lf 6510223439)) (node (lf 1657385143260282928) (lf 7305712384087305895972) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 936828446616682632) (lf 6420169578360718196752) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1071961176664227982) (lf 819750794525327406) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 2007253) (lf 9003001974662858768392) (lf 2007253) (lf 2007253)) (node (lf 136905775554793) (lf 101166478655530) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698373275) (lf 963856087935844376) (lf 14698373275) (lf 14698373275)) (node (lf 67624059232299) (lf 990868890211549196) (lf 67624059232299) (lf 67624059232299)) (node (lf 123709890978005) (lf 9002902897670079692812) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056439) (lf 7674692309255023198258) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1122437) (lf 3375433) (lf 990902975944425546) (lf 1122437)) (node (lf 95119098552453) (lf 981870486714122268) (lf 95119098552453) (lf 95119098552453)) (node (lf 1477237857751474246) (lf 1004417079669555274) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 8121032777) (lf 7674755343157132083220) (lf 8121032777) (lf 8121032777))) (node (node (lf 3020038157) (lf 3539321) (lf 3020038157) (lf 3020038157)) (node (lf 6862972516324592599178) (lf 9298275998224501112872) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436416017) (lf 828753600028393480) (lf 5436416017) (lf 5436416017)) (node (lf 16577880243) (lf 7674692301558441803812) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161240211) (lf 9150341744470226436112) (lf 14161240211) (lf 14161240211)) (node (lf 133603213631667) (lf 9150593962542034059310) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798001593970114710) (lf 9002677717688710758412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812360888) (lf 936842188229836842) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121506572230797) (lf 927836086473162776) (lf 121506572230797) (lf 121506572230797)) (node (lf 7010609527555859234970) (lf 945837291984273428) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778331) (lf 990868891083964428) (lf 778331) (lf 778331)) (node (lf 3227907) (lf 8560280139982768406578) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355786375) (lf 3293523) (lf 1044956067077619804) (lf 13355786375)) (node (lf 127004935774343) (lf 6420241649148895789096) (lf 127004935774343) (lf 127004935774343)) (node (lf 6241787979) (lf 1098993765584724050) (lf 6241787979) (lf 6241787979)) (node (lf 8255266859) (lf 9003056024455457079316) (lf 8255266859) (lf 8255266859))) (node (node (lf 1171471) (lf 94568939094040) (lf 1171471) (lf 1171471)) (node (lf 33538393350181) (lf 9150404810258172526636) (lf 33538393350181) (lf 33538393350181)) (node (lf 102157552558725185994768402) (lf 1044909887320358920) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104664576213) (lf 8117504231320823922724) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237015) (lf 7822203192758487072784) (lf 1237015) (lf 1237015)) (node (lf 7852236821) (lf 1135024762163740744) (lf 7852236821) (lf 7852236821)) (node (lf 104576584825608357357895706) (lf 9002758782482003574796) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 127555697705008) (lf 2072701) (lf 2072701))) (node (node (lf 8117414157133615890572) (lf 116553870278680) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4094009373) (lf 909817291058266148) (lf 4094009373) (lf 4094009373)) (node (lf 17248821457) (lf 747678905225494548) (lf 17248821457) (lf 17248821457)) (node (lf 3490073) (lf 111063023321162) (lf 3490073) (lf 3490073)))) (node (node (node (lf 79791760605864921497911300) (lf 3318163) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128485) (lf 9150368779262130241576) (lf 57727649128485) (lf 57727649128485)) (node (lf 100949364644900102929465414) (lf 7674476113383164837896) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449960495) (lf 8117333094534983532580) (lf 7449960495) (lf 7449960495))) (node (node (lf 26939175837705) (lf 702640708586242064) (lf 26939175837705) (lf 26939175837705)) (node (lf 103365704237220) (lf 9150512896649229615148) (lf 103365704237220) (lf 103365704237220)) (node (lf 51132995624981) (lf 7748524298456525225992) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986667575) (lf 91266713255974) (lf 7986667575) (lf 7986667575))) (node (node (lf 1261021641035644936) (lf 1134986279256653840) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 135802102669479) (lf 1004392885984198664) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869909) (lf 7674647252368028483596) (lf 6241869909) (lf 6241869909)) (node (lf 141304224522429) (lf 990906273405468720) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1826971) (lf 6862945485923151052828) (lf 1826971) (lf 1826971)) (node (lf 175925887369248) (lf 1044940128051331110) (lf 175925887369248) (lf 175925887369248)) (node (lf 1089999768121016482) (lf 1044916484390125588) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3309863) (lf 8117477222917199183932) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335443) (lf 3375425) (lf 8560280150977884684358) (lf 1335443)) (node (lf 123156108116112) (lf 783712101901647900) (lf 123156108116112) (lf 123156108116112)) (node (lf 98531217785703672605851654) (lf 1044940128856637490) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577798375) (lf 7453331363877431509012) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476770955) (lf 3457393) (lf 11476770955) (lf 11476770955)) (node (lf 1400875) (lf 8265096200508301541416) (lf 1400875) (lf 1400875)) (node (lf 5436465225) (lf 738665108900970504) (lf 5436465225) (lf 5436465225)) (node (lf 8255348851) (lf 8117369123332002562084) (lf 8255348851) (lf 8255348851))) (node (node (lf 1204243) (lf 8264843985735028801552) (lf 1204243) (lf 1204243)) (node (lf 3288719377) (lf 954858784151896110) (lf 3288719377) (lf 3288719377)) (node (lf 14832803989) (lf 6051198665889813790732) (lf 14832803989) (lf 14832803989)) (node (lf 136905775456441) (lf 936842186350526506) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 51129237020685) (lf 1134992876326060056) (lf 51129237020685) (lf 51129237020685)) (node (lf 11585104750433446281242) (lf 860278798225293332) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 121510733455517) (lf 8560199054298754662412) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023615) (lf 8117459203021131530290) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11074183301) (lf 3539273) (lf 1098989367538319434) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 7822347314543632957468) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6107553867) (lf 1098989367538212938) (lf 6107553867) (lf 6107553867)) (node (lf 136904835915945) (lf 9002920916466635718676) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 95117487743115) (lf 3391869) (lf 95117487743115) (lf 95117487743115)) (node (lf 8633913991695749628042) (lf 7600842279266732589100) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 123159329751184) (lf 747672312182259720) (lf 123159329751184) (lf 123159329751184)) (node (lf 9224480056519836713138) (lf 7453376408669798318116) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944596496389) (lf 6862963493724590800912) (lf 15944596496389) (lf 15944596496389)) (node (lf 1089973376620322978) (lf 1135007169977581622) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16711950549) (lf 6567779557548658819084) (lf 16711950549) (lf 16711950549)) (node (lf 8255266907) (lf 1098971775352274986) (lf 8255266907) (lf 8255266907))) (node (node (lf 103914654638221) (lf 1008900880973791256) (lf 103914654638221) (lf 103914654638221)) (node (lf 9224227823600260169882) (lf 1044916484390510612) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827035) (lf 1098955282677858316) (lf 1827035) (lf 1827035)) (node (lf 3350935) (lf 1098976173398786098) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 3473749) (lf 13355901063) (lf 13355901063)) (node (lf 8486322024707362447522) (lf 7600833269868454576168) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 6241738765) (lf 1099000919389798492) (lf 6241738765) (lf 6241738765)) (node (lf 16846250187) (lf 828753601907441700) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301985295) (lf 1116985077504344104) (lf 5301985295) (lf 5301985295)) (node (lf 59927477755949) (lf 9150422824656682041388) (lf 59927477755949) (lf 59927477755949)) (node (lf 120410953392339) (lf 7748434226463977652232) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664461525) (lf 945846088949710884) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5838675991) (lf 9150368766067990708240) (lf 5838675991) (lf 5838675991)) (node (lf 1387172460931465236) (lf 1135043453861691464) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 121510733373595) (lf 8560054939110678544396) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329235005) (lf 936852081955274800) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 221207) (lf 1008919572671741976) (lf 221207) (lf 221207)) (node (lf 103916399599773) (lf 990896932388569124) (lf 103916399599773) (lf 103916399599773)) (node (lf 942183) (lf 9002758786880050085908) (lf 942183) (lf 942183)) (node (lf 3473693) (lf 114361558204496) (lf 3473693) (lf 3473693)))) (node (node (node (lf 92918464454789) (lf 3473761) (lf 92918464454789) (lf 92918464454789)) (node (lf 10920940892388331913224) (lf 8043618178033072422952) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 131405666967755) (lf 6051198663690790535176) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040911055) (lf 101166076002340) (lf 16040911055) (lf 16040911055))) (node (node (lf 82209907429036952849072140) (lf 819734300642705424) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 103365704188044) (lf 8265096202707324796972) (lf 103365704188044) (lf 103365704188044)) (node (lf 1531274456545771540) (lf 909801898767892488) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 16712130743) (lf 9002902911963730853926) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959660571) (lf 9150539902853831098384) (lf 3959660571) (lf 3959660571)) (node (lf 9076653869361651925158) (lf 1004423672310235144) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605853) (lf 909828289194442764) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345000124) (lf 115455969345584) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1826959) (lf 7895963154052764991516) (lf 1826959) (lf 1826959)) (node (lf 21475229728) (lf 860290894329774122) (lf 21475229728) (lf 21475229728)) (node (lf 7047258149) (lf 6936777493816350752788) (lf 7047258149) (lf 7047258149)) (node (lf 3195179) (lf 9002947960054632546364) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 155655) (lf 3359023) (lf 1044938474891575356) (lf 155655)) (node (lf 270365) (lf 6420241642551826022428) (lf 270365) (lf 270365)) (node (lf 1867988) (lf 120959097602096) (lf 1867988) (lf 1867988)) (node (lf 15638241445) (lf 8560090972305744085012) (lf 15638241445) (lf 15638241445))) (node (node (lf 92368641532036) (lf 3195235) (lf 92368641532036) (lf 92368641532036)) (node (lf 128105521160359) (lf 963862685005971496) (lf 128105521160359) (lf 128105521160359)) (node (lf 113813078204559) (lf 828743704423596040) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449976881) (lf 945846087204601892) (lf 7449976881) (lf 7449976881))) (node (node (lf 114908697059465) (lf 963849490866044944) (lf 114908697059465) (lf 114908697059465)) (node (lf 96218744414351) (lf 9298122878036193493036) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443416787) (lf 936823496532164616) (lf 16443416787) (lf 16443416787)) (node (lf 16577650871) (lf 8117504232420335550502) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361547) (lf 9298275985030361579536) (lf 10537361547) (lf 10537361547)) (node (lf 12416630952) (lf 666609717040283660) (lf 12416630952) (lf 12416630952)) (node (lf 6510321693) (lf 1098979473544347660) (lf 6510321693) (lf 6510321693)) (node (lf 1007727) (lf 1099005860212703280) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2483101701) (lf 3522881) (lf 7748569370736682729546) (lf 2483101701)) (node (lf 1351843) (lf 819740898920677404) (lf 1351843) (lf 1351843)) (node (lf 126457663250566) (lf 909835989198389318) (lf 126457663250566) (lf 126457663250566)) (node (lf 16577781927) (lf 846758101054357524) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624500363) (lf 3252619) (lf 13624500363) (lf 13624500363)) (node (lf 102816082665643) (lf 9150548923247225389096) (lf 102816082665643) (lf 102816082665643)) (node (lf 6510223433) (lf 7453223270889304653832) (lf 6510223433) (lf 6510223433)) (node (lf 8255332403) (lf 891813892295540772) (lf 8255332403) (lf 8255332403))) (node (node (lf 10134659219) (lf 6862945479326081286160) (lf 10134659219) (lf 10134659219)) (node (lf 401453) (lf 7822347324439237607470) (lf 401453) (lf 401453)) (node (lf 12618104422856248573974) (lf 6936642381429482881036) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114409) (lf 101166479147050) (lf 16712114409) (lf 16712114409))) (node (node (lf 85837127663781805736280084) (lf 1008898681950502936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916399583387) (lf 891817739512496148) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053717661) (lf 936825695555420172) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249050849) (lf 9002920932959310135346) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1543577607) (lf 3359055) (lf 8560280156475442823248) (lf 1543577607)) (node (lf 88858040197222780681601030) (lf 9298113862040845713436) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233317385788735498) (lf 122609506025552) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117020816129425576) (lf 9002947938064399990804) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 95118293049477) (lf 3359103) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926672416811) (lf 9297942734051098345516) (lf 59926672416811) (lf 59926672416811)) (node (lf 1728595) (lf 9002776794681489833992) (lf 1728595) (lf 1728595)) (node (lf 8389599349) (lf 7674755351953225105444) (lf 8389599349) (lf 8389599349))) (node (node (lf 117108525670547) (lf 8043555114444149587984) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094058517) (lf 963883575726948424) (lf 4094058517) (lf 4094058517)) (node (lf 16644833492) (lf 7674584201973245181964) (lf 16644833492) (lf 16644833492)) (node (lf 16980598971) (lf 97863783039024) (lf 16980598971) (lf 16980598971))) (node (node (lf 121508719730837) (lf 954858784151683096) (lf 121508719730837) (lf 121508719730837)) (node (lf 8389107771) (lf 860280998322323492) (lf 8389107771) (lf 8389107771)) (node (lf 1585320401457348640) (lf 7305649324896429572116) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3293453) (lf 1098981675520393276) (lf 3293453) (lf 3293453)))) (node (node (node (lf 40133315338247) (lf 3473751) (lf 40133315338247) (lf 40133315338247)) (node (lf 26940786663461) (lf 9150359772062875484200) (lf 26940786663461) (lf 26940786663461)) (node (lf 7315628045) (lf 134153237332076) (lf 7315628045) (lf 7315628045)) (node (lf 8389501035) (lf 8560036937906308562980) (lf 8389501035) (lf 8389501035))) (node (node (lf 11745222795) (lf 116553870278691) (lf 11745222795) (lf 11745222795)) (node (lf 59927477723149) (lf 981879282807144492) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605092909203) (lf 990893082218823688) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135043461982748884) (lf 9003056033251550101540) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14429642887) (lf 9297996761853464100880) (lf 14429642887) (lf 14429642887)) (node (lf 1396180759362289702) (lf 9150593986731289870426) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 9224371956933029609626) (lf 846753699786522636) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020088513050138345532) (lf 990900775847247920) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1319063) (lf 1008926169741606936) (lf 1319063) (lf 1319063)) (node (lf 138551150198956) (lf 90167202013220) (lf 138551150198956) (lf 138551150198956)) (node (lf 1925349) (lf 801722100888240148) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 1098999267706437724) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 909835983628353606) (lf 1138821)) (node (lf 6509830169) (lf 7600833263271384809500) (lf 6509830169) (lf 6509830169)) (node (lf 15302557828) (lf 7248535600) (lf 15302557828) (lf 15302557828)) (node (lf 1892455) (lf 891813891221798932) (lf 1892455) (lf 1892455))) (node (node (lf 5033271307) (lf 3178857) (lf 5033271307) (lf 5033271307)) (node (lf 128104447385737) (lf 1134999473396187176) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125265038) (lf 7674512142180183867400) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7047094321) (lf 1098968476816900132) (lf 7047094321) (lf 7047094321))) (node (node (lf 114909770817673) (lf 1134986279256260624) (lf 114909770817673) (lf 114909770817673)) (node (lf 855780147877691534) (lf 9150593961442522431532) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1810645) (lf 9002956938666584981512) (lf 1810645) (lf 1810645)) (node (lf 206716307161204) (lf 1044926380263669798) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14698111123) (lf 819740897712504856) (lf 14698111123) (lf 14698111123)) (node (lf 136351858475176) (lf 105012756086796) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725718556701) (lf 9002857861673805905932) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105591) (lf 1044936280565940274) (lf 2105591) (lf 2105591)))) (node (node (node (lf 9463472261) (lf 3260743) (lf 945866979670638666) (lf 9463472261)) (node (lf 1351717) (lf 927827290380369948) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 108864469827654) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121032807) (lf 8117459186528457113620) (lf 8121032807) (lf 8121032807))) (node (node (lf 1140957195) (lf 3449251) (lf 1140957195) (lf 1140957195)) (node (lf 129205167038635) (lf 9298140890235679752232) (lf 129205167038635) (lf 129205167038635)) (node (lf 663569) (lf 738665112927502344) (lf 663569) (lf 663569)) (node (lf 16443662547) (lf 1044936279626416164) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 7895963147455695224848) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 9150539919346505515054) (lf 1466419) (lf 1466419)) (node (lf 14430036119) (lf 8117234002149041668108) (lf 14430036119) (lf 14430036119)) (node (lf 141303956185273) (lf 8560199070791429079082) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 86322065875085) (lf 819749693805658136) (lf 86322065875085) (lf 86322065875085)) (node (lf 138001260109995) (lf 1004413777510744084) (lf 138001260109995) (lf 138001260109995)) (node (lf 1135028616763703452) (lf 945832894810177548) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3187075) (lf 9002947954557074407474) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597689991) (lf 3195219) (lf 1098992666073202768) (lf 9597689991)) (node (lf 96218610196615) (lf 9298140883638609985564) (lf 96218610196615) (lf 96218610196615)) (node (lf 128656686538890) (lf 1004423677276291154) (lf 128656686538890) (lf 128656686538890)) (node (lf 7315742795) (lf 990873289130475540) (lf 7315742795) (lf 7315742795))) (node (node (lf 774704907479523466) (lf 774708755769425936) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 33538124898317) (lf 7822239236948668891180) (lf 33538124898317) (lf 33538124898317)) (node (lf 50033618214931) (lf 936823494652854280) (lf 50033618214931) (lf 50033618214931)) (node (lf 112434676557187077582389332) (lf 909817291930681380) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 116558232961156) (lf 6715398548333900709904) (lf 116558232961156) (lf 116558232961156)) (node (lf 7852154901) (lf 1008922871206674504) (lf 7852154901) (lf 7852154901)) (node (lf 50033349713947) (lf 738667311950757900) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846250171) (lf 111063023042608) (lf 16846250171) (lf 16846250171))) (node (node (lf 8117414157133615939732) (lf 100060390408216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 499757) (lf 891817740586237988) (lf 499757) (lf 499757)) (node (lf 17248821469) (lf 8560027921910960783380) (lf 17248821469) (lf 17248821469)) (node (lf 3522833) (lf 1098987173078532166) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40134926016521) (lf 3391835) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727649128487) (lf 7822203205952626606120) (lf 57727649128487) (lf 57727649128487)) (node (lf 1495254456089575436) (lf 6051162634893771505672) (lf 1495254456089575436) (lf 1495254456089575436)) (node (lf 1957999) (lf 6936741473815424745508) (lf 1957999) (lf 1957999))) (node (node (lf 13892968591) (lf 136350381572168) (lf 13892968591) (lf 13892968591)) (node (lf 103915460059277) (lf 7822347323339725979692) (lf 103915460059277) (lf 103915460059277)) (node (lf 1089990970954113170) (lf 7674692286165279014920) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 8121147479) (lf 936839987327270950) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619751945) (lf 981863889644355600) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107957911) (lf 1004384089891045384) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321755) (lf 1044912086343614476) (lf 6510321755) (lf 6510321755)) (node (lf 139105067049149) (lf 990902974870536240) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1269911) (lf 6346436651858344083484) (lf 1269911) (lf 1269911)) (node (lf 1564859) (lf 860285396503117862) (lf 1564859) (lf 1564859)) (node (lf 1990887) (lf 909808493555744788) (lf 1990887) (lf 1990887)) (node (lf 3326245) (lf 7674737350748855124028) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 936857581392625734) (lf 1204359)) (node (lf 10805813393) (lf 8264916049926136627228) (lf 10805813393) (lf 10805813393)) (node (lf 43435608825863) (lf 909832140035276850) (lf 43435608825863) (lf 43435608825863)) (node (lf 7047274535) (lf 1044936278552674324) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033517067) (lf 3375473) (lf 5033517067) (lf 5033517067)) (node (lf 1044928033423917192) (lf 9150512894450206359592) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 663631) (lf 9002677715489687502856) (lf 663631) (lf 663631)) (node (lf 1657385142991847472) (lf 7453286336677250744356) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 936836693155233932) (lf 6862891436130552741904) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 8781505959233624260750) (lf 8264961095818015064110) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1745045) (lf 1044909887589253128) (lf 1745045) (lf 1745045)) (node (lf 16712130805) (lf 846770192460939306) (lf 16712130805) (lf 16712130805))) (node (node (lf 8043618171440365453450) (lf 981870486713761816) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 67623924883483) (lf 1004423672578670604) (lf 67623924883483) (lf 67623924883483)) (node (lf 139103322218715) (lf 7674755338759085572108) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056431) (lf 9002857882564526833714) (lf 2056431) (lf 2056431)))) (node (node (node (lf 10000375941) (lf 3424585) (lf 9003002010946742485066) (lf 10000375941)) (node (lf 125905692598437) (lf 1008892084880998428) (lf 125905692598437) (lf 125905692598437)) (node (lf 12101532530700077023240) (lf 990902975072010314) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 8121032745) (lf 8117477200926966628372) (lf 8121032745) (lf 8121032745))) (node (node (lf 3020136461) (lf 3187075) (lf 3020136461) (lf 3020136461)) (node (lf 8633913991695816810658) (lf 6715398563727063498796) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 6510223377) (lf 7674593206973476683784) (lf 6510223377) (lf 6510223377)) (node (lf 16846315731) (lf 8560136017098110894116) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161436819) (lf 9297915697060171284496) (lf 14161436819) (lf 14161436819)) (node (lf 133602945163411) (lf 9298167915131978907694) (lf 133602945163411) (lf 133602945163411)) (node (lf 15101255893) (lf 6125057699778824273932) (lf 15101255893) (lf 15101255893)) (node (lf 2056315) (lf 8560280135584721895466) (lf 2056315) (lf 2056315))) (node (node (lf 121508719730843) (lf 954857684640038936) (lf 121508719730843) (lf 121508719730843)) (node (lf 9224227824150620029098) (lf 990873288258060308) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778327) (lf 9003001976861882023948) (lf 778327) (lf 778327)) (node (lf 3285391) (lf 990889781804892210) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 3342675) (lf 9003056064037875679324) (lf 11208351879)) (node (lf 100617059360903) (lf 6715389554328785485864) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315529803) (lf 1044956072647655516) (lf 7315529803) (lf 7315529803)) (node (lf 7181262891) (lf 1098959680724369428) (lf 7181262891) (lf 7181262891))) (node (node (lf 1140973579) (lf 774708756574732316) (lf 1140973579) (lf 1140973579)) (node (lf 26941055082509) (lf 9297978762848117375020) (lf 26941055082509) (lf 26941055082509)) (node (lf 102158438002440724053245970) (lf 74774038839304) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028069) (lf 8560226089090658467876) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1677910035) (lf 7895990169053459496976) (lf 1677910035) (lf 1677910035)) (node (lf 7852040213) (lf 1135026961187029064) (lf 7852040213) (lf 7852040213)) (node (lf 121510733439179) (lf 765688905688498188) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732019261) (lf 12348915760) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 270363) (lf 123151745351704) (lf 270363) (lf 270363)) (node (lf 8389107757) (lf 936853736860024868) (lf 8389107757) (lf 8389107757)) (node (lf 15101206689) (lf 6567788569145960087572) (lf 15101206689) (lf 15101206689)) (node (lf 3522841) (lf 1098989372101787722) (lf 3522841) (lf 3522841)))) (node (node (node (lf 79791760605869319544422404) (lf 3375457) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112224777) (lf 9297942731852075089960) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929465358) (lf 8559919828922833928200) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 8560054952304818077732) (lf 7449731119) (lf 7449731119))) (node (node (lf 44531361882121) (lf 756683904919994384) (lf 44531361882121) (lf 44531361882121)) (node (lf 95119165653132) (lf 9298086849239174463532) (lf 95119165653132) (lf 95119165653132)) (node (lf 64327135158293) (lf 891787500258377736) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130803) (lf 1098969576328527910) (lf 16712130803) (lf 16712130803))) (node (node (lf 1261025489527685128) (lf 7896134284241535614992) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 135802102669463) (lf 105012487651336) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725718605909) (lf 8117369110137863028748) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664395965) (lf 1044949469739221040) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1237135) (lf 756690504137375772) (lf 1237135) (lf 1237135)) (node (lf 21475328048) (lf 105014501408806) (lf 21475328048) (lf 21475328048)) (node (lf 1876069) (lf 81371108605972) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 9002920938456868274236) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 729663413244969092) (lf 3408193) (lf 990900776921169990) (lf 729663413244969092)) (node (lf 303139) (lf 7822203199355556839452) (lf 303139) (lf 303139)) (node (lf 98531217821732469624815622) (lf 1098983324385181746) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 7674692292762348781588) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624254603) (lf 3482023) (lf 13624254603) (lf 13624254603)) (node (lf 32438747504683) (lf 9150539916047970631720) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535523123217) (lf 6567779555349635563528) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852679251) (lf 8560090981101837107236) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422724115) (lf 9297861653864642740240) (lf 3422724115) (lf 3422724115)) (node (lf 401455) (lf 963865983540854830) (lf 401455) (lf 401455)) (node (lf 16443416725) (lf 6272559594774731063308) (lf 16443416725) (lf 16443416725)) (node (lf 16712130745) (lf 1044928579018031146) (lf 16712130745) (lf 16712130745))) (node (node (lf 51131384569877) (lf 774711497837576216) (lf 51131384569877) (lf 51131384569877)) (node (lf 11585104750433446215706) (lf 860280997248581652) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 139103053766813) (lf 909804097791148044) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958111) (lf 9002902918560800620594) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1220741) (lf 3162443) (lf 8117513262709334491216) (lf 1220741)) (node (lf 1026913085091496068) (lf 8265069172313467502620) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7181295691) (lf 945870277333106768) (lf 7181295691) (lf 7181295691)) (node (lf 136904835899561) (lf 7748569341049868779540) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 95118293049483) (lf 3416479) (lf 95118293049483) (lf 95118293049483)) (node (lf 1417261) (lf 7822203208151649861676) (lf 1417261) (lf 1417261)) (node (lf 14027440272) (lf 9002758780282980319240) (lf 14027440272) (lf 14027440272)) (node (lf 2007157) (lf 8117459195324550135844) (lf 2007157) (lf 2007157))) (node (node (lf 1946361877) (lf 774698305577123856) (lf 1946361877) (lf 1946361877)) (node (lf 1089971177395601554) (lf 8265096208204882935862) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 136354475983060) (lf 828752500785184780) (lf 136354475983060) (lf 136354475983060)) (node (lf 8255135803) (lf 846774590507466800) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506840682637) (lf 1116987273641295896) (lf 121506840682637) (lf 121506840682637)) (node (lf 1548349) (lf 81371108990996) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 738671705970737172) (lf 1827031) (lf 1827031)) (node (lf 3178761) (lf 936852088934760508) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13356032135) (lf 3490133) (lf 13356032135) (lf 13356032135)) (node (lf 8486285992611741450374) (lf 7822194198753371848744) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7315480589) (lf 127550597431391) (lf 7315480589) (lf 7315480589)) (node (lf 16846250155) (lf 6936723459416915230756) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956875) (lf 94568939323436) (lf 9731956875) (lf 9731956875)) (node (lf 59926672416781) (lf 9297996777246626889772) (lf 59926672416781) (lf 59926672416781)) (node (lf 133605092925651) (lf 8117369107938839773192) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135043461982863588) (lf 8560280132286187012132) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838921751) (lf 9297942718657935556624) (lf 5838921751) (lf 5838921751)) (node (lf 1387172460260261908) (lf 9298113889528636407886) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 138003407790235) (lf 765688909715030028) (lf 138003407790235) (lf 138003407790235)) (node (lf 68726792364093) (lf 990895278289027120) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 221199) (lf 981901273039798296) (lf 221199) (lf 221199)) (node (lf 139100906021037) (lf 990882084351082532) (lf 139100906021037) (lf 139100906021037)) (node (lf 942187) (lf 765693303735009300) (lf 942187) (lf 942187)) (node (lf 3490077) (lf 1098992670636671056) (lf 3490077) (lf 3490077)))) (node (node (node (lf 756683911430455428) (lf 3490145) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 101716168335525) (lf 8264979106917989695528) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912858300559) (lf 6124985639985762959368) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911023) (lf 846766893926055972) (lf 16040911023) (lf 16040911023))) (node (node (lf 82209907429036952849072136) (lf 837748699420622864) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1433647) (lf 9150539918246993887276) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509879316) (lf 9002920909869565952008) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880279) (lf 7674755353052736733222) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107144219) (lf 9298113855443775946768) (lf 6107144219) (lf 6107144219)) (node (lf 9076653869361651925142) (lf 1098983321566609416) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321749) (lf 936849886958714892) (lf 6510321749) (lf 6510321749)) (node (lf 1153060609606779068) (lf 1044956066809086000) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 8191210140627507527822) (lf 8043537106642709839900) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 581699) (lf 1098983323848310826) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 7305712375291212873748) (lf 7315693605) (lf 7315693605)) (node (lf 3244331) (lf 8560235109484052758588) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155659) (lf 3408175) (lf 9003056046445689634876) (lf 155659)) (node (lf 6509830173) (lf 6715389547731715719196) (lf 6509830173) (lf 6509830173)) (node (lf 1736836) (lf 122610311200816) (lf 1736836) (lf 1736836)) (node (lf 2007269) (lf 801722104780570644) (lf 2007269) (lf 2007269))) (node (node (lf 1138699) (lf 3228003) (lf 1138699) (lf 1138699)) (node (lf 128104447402121) (lf 981877083783888936) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092566125297862) (lf 6936642379230459625480) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315726417) (lf 990882084149395492) (lf 7315726417) (lf 7315726417))) (node (node (lf 88520417976457) (lf 981863889643962384) (lf 88520417976457) (lf 88520417976457)) (node (lf 131403384971431) (lf 8265123224305089069100) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295916693) (lf 9002947931467330224136) (lf 14295916693) (lf 14295916693)) (node (lf 2039929) (lf 8560226090190170095654) (lf 2039929) (lf 2039929))) (node (node (lf 12550643867) (lf 756690501989793816) (lf 12550643867) (lf 12550643867)) (node (lf 136351858475176) (lf 1004384090159480844) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725987057693) (lf 8117414146134136815628) (lf 68725987057693) (lf 68725987057693)) (node (lf 974959) (lf 134148204101680) (lf 974959) (lf 974959)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 8560226109981379395658) (lf 1409392645)) (node (lf 1368227) (lf 7822239228152575868956) (lf 1368227) (lf 1368227)) (node (lf 126458200121478) (lf 945864779774967878) (lf 126458200121478) (lf 126458200121478)) (node (lf 15503777959) (lf 9002857866071852417044) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 3375481) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218878664843) (lf 9298122875837170237480) (lf 96218878664843) (lf 96218878664843)) (node (lf 663625) (lf 7674584199774221926408) (lf 663625) (lf 663625)) (node (lf 7718199347) (lf 909828290805055524) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403094675) (lf 756683907067609104) (lf 10403094675) (lf 10403094675)) (node (lf 3288670225) (lf 7896161322331974303790) (lf 3288670225) (lf 3288670225)) (node (lf 14430134471) (lf 7305577262904345001996) (lf 14430134471) (lf 14430134471)) (node (lf 136905641238713) (lf 846770195682263082) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85837127663781805736280076) (lf 1116985074618007576) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001394393259) (lf 891794096455729172) (lf 138001394393259) (lf 138001394393259)) (node (lf 1135030266232520916) (lf 9002947933666353479692) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17249018081) (lf 7748569357542543196210) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2617319431) (lf 3457359) (lf 9003002014245277368400) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 8265105201110486532124) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314800843) (lf 1098992671106433104) (lf 129207314800843) (lf 129207314800843)) (node (lf 136355080093864) (lf 8560235087493820203028) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 6346382602072256233604) (lf 3383707) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 33538124898341) (lf 6863008545114027376684) (lf 33538124898341) (lf 33538124898341)) (node (lf 50033618231379) (lf 801715503818473480) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121131109) (lf 7748542328248197529636) (lf 8121131109) (lf 8121131109))) (node (node (lf 117108525670533) (lf 8264916043329066860560) (lf 117108525670533) (lf 117108525670533)) (node (lf 7852236851) (lf 1008919572671742024) (lf 7852236851) (lf 7852236851)) (node (lf 1794139) (lf 7748371178268217606156) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 1098976173398310960) (lf 16846315739) (lf 16846315739))) (node (node (lf 121508719730829) (lf 1008901980485435416) (lf 121508719730829) (lf 121508719730829)) (node (lf 4094124061) (lf 105014366699556) (lf 4094124061) (lf 4094124061)) (node (lf 12986944728738600452128) (lf 7453223277486374420500) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3375377) (lf 936857586492899398) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13745036271621) (lf 3490135) (lf 13745036271621) (lf 13745036271621)) (node (lf 22542605918217) (lf 9297933724652820332584) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495254456089575498) (lf 134148204101727) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 1024109) (lf 747687705345048612) (lf 1024109) (lf 1024109))) (node (node (lf 13892706443) (lf 117658683621448) (lf 13892706443) (lf 13892706443)) (node (lf 90673421238059478307651596) (lf 1008900880974020652) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 981902380739747986) (lf 1044936277747367944) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2023543) (lf 1098968476817391652) (lf 2023543) (lf 2023543))) (node (node (lf 14429905047) (lf 927820693310603280) (lf 14429905047) (lf 14429905047)) (node (lf 1396180759362289686) (lf 9298167939321234718810) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 9224371956382669815962) (lf 909804095509233676) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020088509751603462204) (lf 108858899480624) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1319055) (lf 1135026961187029016) (lf 1319055) (lf 1319055)) (node (lf 138551150198940) (lf 1098983323445657636) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990885) (lf 101165002260500) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 127555697737832) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 7748569368537659473990) (lf 1204357)) (node (lf 270353) (lf 7822194192156302082076) (lf 270353) (lf 270353)) (node (lf 1630279) (lf 134153237332016) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 909828289731313684) (lf 7449944167) (lf 7449944167))) (node (node (lf 5033287691) (lf 3211625) (lf 5033287691) (lf 5033287691)) (node (lf 128105521160329) (lf 7822347321140702724136) (lf 128105521160329) (lf 128105521160329)) (node (lf 8781650092016033906830) (lf 8117233999950018412552) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657385143260479568) (lf 828760198977306660) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 720655664502898824) (lf 6198808649475800924176) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1071961176664260774) (lf 9298167914032467279916) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443482325) (lf 8560280116893024223240) (lf 16443482325) (lf 16443482325)) (node (lf 206716307161192) (lf 9003056034351061729318) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12550627467) (lf 85766739034136) (lf 12550627467) (lf 12550627467)) (node (lf 16644513960) (lf 860285394758287372) (lf 16644513960) (lf 16644513960)) (node (lf 8389369885) (lf 7674737324360576057356) (lf 8389369885) (lf 8389369885)) (node (lf 2105583) (lf 101167016017970) (lf 2105583) (lf 2105583)))) (node (node (node (lf 10000343173) (lf 3293511) (lf 9002956974950468698186) (lf 10000343173)) (node (lf 3020234789) (lf 954848888547246108) (lf 3020234789) (lf 3020234789)) (node (lf 57729259986953) (lf 1098987168514957382) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274569) (lf 891794097328144404) (lf 7047274569) (lf 7047274569))) (node (node (lf 1946263563) (lf 3473785) (lf 1946263563) (lf 1946263563)) (node (lf 102816082649227) (lf 9150593959243499175976) (lf 102816082649227) (lf 102816082649227)) (node (lf 6510223433) (lf 9002749773083725561864) (lf 6510223433) (lf 6510223433)) (node (lf 16443662515) (lf 101166076493860) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 8043537100045640073232) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 9298113871936450363438) (lf 3959873587) (lf 3959873587)) (node (lf 118211661586583) (lf 8559955859918876213260) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249018041) (lf 9002920928561263624234) (lf 17249018041) (lf 17249018041))) (node (node (lf 103914386186389) (lf 837764092583575576) (lf 103914386186389) (lf 103914386186389)) (node (lf 138001260109979) (lf 936853735786283028) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135030266232471708) (lf 9002956940865608237068) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3195139) (lf 8117513246216660074546) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134560903) (lf 3227987) (lf 990907373990936658) (lf 10134560903)) (node (lf 127005338443943) (lf 9150593952646429409308) (lf 127005338443943) (lf 127005338443943)) (node (lf 128657491845258) (lf 1044950569250971730) (lf 128657491845258) (lf 128657491845258)) (node (lf 7315742763) (lf 9003001981259928535060) (lf 7315742763) (lf 7315742763))) (node (node (lf 774704907278172292) (lf 774698305241579536) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 59927477723179) (lf 7896026213243641315372) (lf 59927477723179) (lf 59927477723179)) (node (lf 63227757748243) (lf 945830694041813000) (lf 63227757748243) (lf 63227757748243)) (node (lf 139104933028083) (lf 9002920925262728740900) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 954848892909928580) (lf 6862972500923845558288) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4093943829) (lf 1117009263874179144) (lf 4093943829) (lf 4093943829)) (node (lf 67626072694811) (lf 9002749775282748817420) (lf 67626072694811) (lf 67626072694811)) (node (lf 16846119099) (lf 114361557975088) (lf 16846119099) (lf 16846119099))) (node (node (lf 8117414157133615939724) (lf 102259413696536) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 499741) (lf 891802892548751396) (lf 499741) (lf 499741)) (node (lf 15101304993) (lf 738671709997269012) (lf 15101304993) (lf 15101304993)) (node (lf 3375385) (lf 936859785516154954) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40134926082057) (lf 3490139) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112241161) (lf 8043564134837543878696) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 6124949611188743929864) (lf 1695823) (lf 1695823)) (node (lf 909391) (lf 7305676355290286866468) (lf 909391) (lf 909391))) (node (node (lf 7600842263877932630150) (lf 138546787188771) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103915460010125) (lf 7896134299634698403884) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 8560136001704948105224) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 990883183661023270) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330320810210796666888) (lf 1008885487811231760) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 135802102669491) (lf 860277697908342792) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057755) (lf 76973062094860) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719069) (lf 111057922768944) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1269903) (lf 6420223628153316507676) (lf 1269903) (lf 1269903)) (node (lf 1564855) (lf 105015709843494) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 936830091722620948) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 8560181066288524214332) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 9002947965552190685254) (lf 1335431)) (node (lf 15100813469) (lf 9150359765465805717532) (lf 15100813469) (lf 15100813469)) (node (lf 47834057990151) (lf 945860937054306354) (lf 47834057990151) (lf 47834057990151)) (node (lf 6912794663) (lf 101165002752020) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722763) (lf 3408241) (lf 9597722763) (lf 9597722763)) (node (lf 1044936279962468488) (lf 7896161319033439420456) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5436465169) (lf 6125057697579801018376) (lf 5436465169) (lf 5436465169)) (node (lf 1657384043480219696) (lf 7674647265562168016932) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 936836693155233928) (lf 702640711539064848) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 3288719405) (lf 837765193034842158) (lf 3288719405) (lf 3288719405)) (node (lf 16443416725) (lf 9003056017858387312648) (lf 16443416725) (lf 16443416725)) (node (lf 136905775554745) (lf 891806189405732906) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1286173) (lf 1008892084880637976) (lf 1286173) (lf 1286173)) (node (lf 11584825526706189451290) (lf 1098955282677751820) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123709890977949) (lf 7748542315054057996300) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056383) (lf 7453376416366379712562) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11074117765) (lf 3457353) (lf 1044946171472969802) (lf 11074117765)) (node (lf 774711505958748292) (lf 1116978477548503068) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1477237857751474184) (lf 1004423676739420234) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 7047028777) (lf 8560199058696801173524) (lf 7047028777) (lf 7047028777))) (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633859947400709554314) (lf 6862972516317008347180) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123709085573265) (lf 8117315064743311228936) (lf 123709085573265) (lf 123709085573265)) (node (lf 16846315699) (lf 846766897147379748) (lf 16846315699) (lf 16846315699))) (node (node (lf 7748434236364146507923) (lf 6420241635954756255760) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133603213598867) (lf 963870381587365942) (lf 133603213598867) (lf 133603213598867)) (node (lf 16711868629) (lf 6272631652368769122316) (lf 16711868629) (lf 16711868629)) (node (lf 8389615707) (lf 1044928579286925354) (lf 8389615707) (lf 8389615707))) (node (node (lf 88521223348365) (lf 963864884028997656) (lf 88521223348365) (lf 88521223348365)) (node (lf 9224227824150620029082) (lf 1004423673115541524) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778319) (lf 1044912086612508684) (lf 778319) (lf 778319)) (node (lf 3293443) (lf 9003001997752602951730) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3391829) (lf 1098999263142969436) (lf 13355835527)) (node (lf 127005875364007) (lf 6862963506918730334248) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436432397) (lf 122610311331932) (lf 5436432397) (lf 5436432397)) (node (lf 16040943819) (lf 6272640672762163413028) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154255887) (lf 774711505823563816) (lf 3154255887) (lf 3154255887)) (node (lf 59926672416805) (lf 837764093523214380) (lf 59926672416805) (lf 59926672416805)) (node (lf 102158438020455122562727954) (lf 1098953083654111240) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028053) (lf 936838889694953508) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1677910023) (lf 8043564121643404345360) (lf 1677910023) (lf 1677910023)) (node (lf 1387141673934684180) (lf 1117015860944044104) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 121510733439131) (lf 6936741460621285212172) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366109) (lf 134152767569968) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270359) (lf 138546787188760) (lf 270359) (lf 270359)) (node (lf 8389107741) (lf 936838888822538276) (lf 8389107741) (lf 8389107741)) (node (lf 17248821409) (lf 8560036929110215540756) (lf 17248821409) (lf 17248821409)) (node (lf 3244315) (lf 990906279579582544) (lf 3244315) (lf 3244315)))) (node (node (node (lf 79791760605869320014209028) (lf 3408225) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727649128457) (lf 837761894499958824) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929432590) (lf 630578721870413832) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943823) (lf 765702103854563364) (lf 16040943823) (lf 16040943823))) (node (node (lf 82208726765350394861289480) (lf 774698303697911824) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 103365704237196) (lf 7896161321232462676012) (lf 103365704237196) (lf 103365704237196)) (node (lf 64327672045589) (lf 7748542312855034740744) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130791) (lf 990893084232089638) (lf 16712130791) (lf 16712130791))) (node (node (lf 1261025489527668744) (lf 9150512881256066826256) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 100617327796375) (lf 860285394489851912) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369947) (lf 9002812825677532119052) (lf 8389369947) (lf 8389369947)) (node (lf 1153060609606975708) (lf 114356457701424) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1564823) (lf 7600815248872875294748) (lf 1564823) (lf 1564823)) (node (lf 21475328032) (lf 1098983323579875366) (lf 21475328032) (lf 21475328032)) (node (lf 7315726437) (lf 1098959680723877908) (lf 7315726437) (lf 7315726437)) (node (lf 3424553) (lf 8560226102284798001212) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1089541) (lf 3440961) (lf 9003002008747719229510) (lf 1089541)) (node (lf 319523) (lf 8264925057125391384604) (lf 319523) (lf 319523)) (node (lf 118211393151111) (lf 114362028589136) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257831) (lf 7748479269057321205780) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 3506545) (lf 11476787339) (lf 11476787339)) (node (lf 58827026554891) (lf 9298113868637915480104) (lf 58827026554891) (lf 58827026554891)) (node (lf 6510223439) (lf 828752500516749320) (lf 6510223439) (lf 6510223439)) (node (lf 7852679219) (lf 801730900873592868) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570207763) (lf 6346436645261274316816) (lf 5570207763) (lf 5570207763)) (node (lf 3288719377) (lf 1008901980485648430) (lf 3288719377) (lf 3288719377)) (node (lf 1761367) (lf 666609713886167052) (lf 1761367) (lf 1761367)) (node (lf 141303956283625) (lf 93465736511530) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51131384569869) (lf 92363808899096) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399648939) (lf 105013292957716) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218709) (lf 9002920912068589207564) (lf 139103322218709) (lf 139103322218709)) (node (lf 1958079) (lf 7748542335944778924082) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1351813) (lf 3391821) (lf 8560235120479169036368) (lf 1351813)) (node (lf 1026915284114751620) (lf 8043735265026314502172) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7181393995) (lf 990906273606893648) (lf 7181393995) (lf 7181393995)) (node (lf 136355080093924) (lf 8117504222524730900500) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 86321394720901) (lf 3441021) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941055131685) (lf 7895990184446622285868) (lf 26941055131685) (lf 26941055131685)) (node (lf 123159329751184) (lf 765686706665242632) (lf 123159329751184) (lf 123159329751184)) (node (lf 66528306159701) (lf 8560181053094384680996) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 46731190542357) (lf 7600833256674315042832) (lf 46731190542357) (lf 46731190542357)) (node (lf 1089973376418857106) (lf 1135009369000837178) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 15034138836) (lf 6936714439023520940044) (lf 15034138836) (lf 15034138836)) (node (lf 16980599027) (lf 936846584397054000) (lf 16980599027) (lf 16980599027))) (node (node (lf 121508719763613) (lf 1135001672419213336) (lf 121508719763613) (lf 121508719763613)) (node (lf 499771) (lf 122605479493652) (lf 499771) (lf 499771)) (node (lf 1827023) (lf 6567779561946705330196) (lf 1827023) (lf 1827023)) (node (lf 3211529) (lf 990895284463304764) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7305658333200028598407) (lf 3539285) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8486322021408760414342) (lf 7895981175048344272936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7315628113) (lf 1099005865245966440) (lf 7315628113) (lf 7315628113)) (node (lf 15772246187) (lf 7453232293481722200100) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956871) (lf 94562832375852) (lf 9731956871) (lf 9731956871)) (node (lf 33538124849165) (lf 927836086473392172) (lf 33538124849165) (lf 33538124849165)) (node (lf 118211795902611) (lf 9002812823478508863496) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135043461982863572) (lf 990882085223497764) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12282159251) (lf 819734301850910736) (lf 12282159251) (lf 12282159251)) (node (lf 1387172460931350548) (lf 8265123246295321624660) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 9224371956933029675210) (lf 9002776796880513089548) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020088513050675347548) (lf 1044938474622779440) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 188431) (lf 1008922871206674456) (lf 188431) (lf 188431)) (node (lf 139100906021021) (lf 1004423674189283364) (lf 139100906021021) (lf 139100906021021)) (node (lf 942115) (lf 6567806583544469602324) (lf 942115) (lf 942115)) (node (lf 3522845) (lf 1098993770148298834) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79174032212100) (lf 3514795) (lf 79174032212100) (lf 79174032212100)) (node (lf 92919941079177) (lf 9150422822457658785832) (lf 92919941079177) (lf 92919941079177)) (node (lf 131405666967751) (lf 6272559592575707807752) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040714415) (lf 891802890870849572) (lf 16040714415) (lf 16040714415))) (node (node (lf 82209907429036952849055752) (lf 79169669234704) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 26941189349415) (lf 9298113870836938735660) (lf 26941189349415) (lf 26941189349415)) (node (lf 1531287651155091476) (lf 7748569334452799012872) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 16577880247) (lf 7748542329347709157414) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107389979) (lf 9298122862643030704144) (lf 6107389979) (lf 6107389979)) (node (lf 9076653869361651826838) (lf 1098953083654496264) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057749) (lf 990893082487259148) (lf 68725987057749) (lf 68725987057749)) (node (lf 1139548161054572732) (lf 120953527566384) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1318945) (lf 8264898035527627112476) (lf 1318945) (lf 1318945)) (node (lf 614467) (lf 105015306240048) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 7453286327881157722132) (lf 7852564517) (lf 7852564517)) (node (lf 3309867) (lf 8560280145480326545468) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506479) (lf 1098981670956924988) (lf 77978150488493595035746308)) (node (lf 2214797329) (lf 6862963500321660567580) (lf 2214797329) (lf 2214797329)) (node (lf 1867908) (lf 127550328922160) (lf 1867908) (lf 1867908)) (node (lf 16443547813) (lf 9002812830075578630164) (lf 16443547813) (lf 16443547813))) (node (node (lf 1812045835) (lf 3309923) (lf 1812045835) (lf 1812045835)) (node (lf 101716168319113) (lf 1008898681950765096) (lf 101716168319113) (lf 101716168319113)) (node (lf 8191291231262545068174) (lf 7305577260705321746440) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315726385) (lf 1044925280483147812) (lf 7315726385) (lf 7315726385))) (node (node (lf 114908697043081) (lf 1008885487810838544) (lf 114908697043081) (lf 114908697043081)) (node (lf 131403384971407) (lf 9150566939844758159404) (lf 131403384971407) (lf 131403384971407)) (node (lf 14832804051) (lf 8117513223126915891208) (lf 14832804051) (lf 14832804051)) (node (lf 1693419988264583272) (lf 936839989206581286) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14698127515) (lf 774704900767711256) (lf 14698127515) (lf 14698127515)) (node (lf 16644513974) (lf 860277698176778252) (lf 16644513974) (lf 16644513974)) (node (lf 8389369941) (lf 8560136003903971360780) (lf 8389369941) (lf 8389369941)) (node (lf 1720442135784570974) (lf 846777896961278002) (lf 1720442135784570974) (lf 1720442135784570974)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 9002947967751213940810) (lf 2483134469)) (node (lf 1400995) (lf 837755297430192156) (lf 1400995) (lf 1400995)) (node (lf 1035945575865442438) (lf 990900782491205702) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9076870068535266164902) (lf 7453376399873705295892) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155085) (lf 3408249) (lf 1155085) (lf 1155085)) (node (lf 129204361732267) (lf 8265123222106065813544) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436416017) (lf 8117306057544056471560) (lf 5436416017) (lf 5436416017)) (node (lf 16577896691) (lf 936849888569327652) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 7600815242275805528080) (lf 12013707411) (lf 12013707411)) (node (lf 401449) (lf 8043735274921919152174) (lf 401449) (lf 401449)) (node (lf 14430134423) (lf 7453151215494289850380) (lf 14430134423) (lf 14430134423)) (node (lf 16712114361) (lf 891806191956049962) (lf 16712114361) (lf 16712114361))) (node (node (lf 85837127663780156267462668) (lf 1134999473395925016) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 138001394393243) (lf 909832138022010900) (lf 138001394393243) (lf 138001394393243)) (node (lf 1008927827197329564) (lf 8117513225325939146764) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304157634784) (lf 8117504239017405317170) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 4764803079) (lf 3490127) (lf 1044949470007853136) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 8265123215508996046876) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128657491869899) (lf 1098992666073096272) (lf 128657491869899) (lf 128657491869899)) (node (lf 136355080077480) (lf 945837292856688660) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 702640716170477700) (lf 3441023) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 24741897609229) (lf 819749695013699628) (lf 24741897609229) (lf 24741897609229)) (node (lf 63228026200147) (lf 101164196954120) (lf 63228026200147) (lf 63228026200147)) (node (lf 8121131093) (lf 8117477209723059650596) (lf 8121131093) (lf 8121131093))) (node (node (lf 85771907383428) (lf 9150359758868735950864) (lf 85771907383428) (lf 85771907383428)) (node (lf 3422855189) (lf 1117005965339246664) (lf 3422855189) (lf 3422855189)) (node (lf 51133398278219) (lf 8117306059743079727116) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 103366441533488) (lf 16846315707) (lf 16846315707))) (node (node (lf 6936696433977169445004) (lf 1116988373152940056) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8389107771) (lf 860285396368900132) (lf 8389107771) (lf 8389107771)) (node (lf 1585320401457250336) (lf 7674584206371291693076) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3457297) (lf 990900782021443654) (lf 3457297) (lf 3457297)))) (node (node (node (lf 22541666230281) (lf 3539287) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112241189) (lf 6862972514117985091624) (lf 57727112241189) (lf 57727112241189)) (node (lf 1495245659191197708) (lf 134155384815724) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 8389500973) (lf 765702099828031524) (lf 8389500973) (lf 8389500973))) (node (node (lf 11745222791) (lf 117653516124227) (lf 11745222791) (lf 11745222791)) (node (lf 103915460059301) (lf 1116987273641525292) (lf 103915460059301) (lf 103915460059301)) (node (lf 1089988771796639890) (lf 1098979473275912200) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 8121147507) (lf 765703199339659302) (lf 8121147507) (lf 8121147507))) (node (node (lf 963870385950048390) (lf 954842291477479440) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1396180759362191382) (lf 860268901815189512) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1810525) (lf 936825693676109836) (lf 1810525) (lf 1810525)) (node (lf 139105067245789) (lf 1098987168514752560) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1564833) (lf 1117015860944044056) (lf 1564833) (lf 1564833)) (node (lf 1135011022429847708) (lf 1098968476817285156) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1876131) (lf 846758097833033748) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 1099005864776204392) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 8117504250012521594950) (lf 1335429)) (node (lf 6509830161) (lf 7895981168451274506268) (lf 6509830161) (lf 6509830161)) (node (lf 47834058006599) (lf 134148203995184) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986815079) (lf 936849887495585812) (lf 7986815079) (lf 7986815079))) (node (node (lf 2885902347) (lf 3342697) (lf 2885902347) (lf 2885902347)) (node (lf 828755251310133384) (lf 8043708250025619996712) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1712209) (lf 8559955857719852957704) (lf 1712209) (lf 1712209)) (node (lf 1657385143260479536) (lf 6936777502612443775012) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 7674566190327676371080) (lf 6346382602065745772560) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1071961176664260750) (lf 9298276000423524368428) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14832803989) (lf 990866692060708872) (lf 14832803989) (lf 14832803989)) (node (lf 206716307144808) (lf 1098969576329019430) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 14698111115) (lf 954848888546885656) (lf 14698111115) (lf 14698111115)) (node (lf 1531963) (lf 936825694683004940) (lf 1531963) (lf 1531963)) (node (lf 105181121531399715726983196) (lf 891789699281633292) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2105535) (lf 1098979476094484530) (lf 2105535) (lf 2105535)))) (node (node (node (lf 11074084997) (lf 3342663) (lf 8560280153176907939914) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 963856087936204828) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874249) (lf 936859779543466058) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121032805) (lf 9002902902068126203924) (lf 8121032805) (lf 8121032805))) (node (node (lf 1946296333) (lf 3506553) (lf 1946296333) (lf 1946296333)) (node (lf 129205167022219) (lf 9298167911833444024360) (lf 129205167022219) (lf 129205167022219)) (node (lf 53331750363153) (lf 747672308155727880) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880275) (lf 1098979475154960420) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013756563) (lf 8264898028930557345808) (lf 12013756563) (lf 12013756563)) (node (lf 102816619585683) (lf 9150548926545760272430) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116066455) (lf 666609717912698892) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712016057) (lf 8560226092389193351210) (lf 16712016057) (lf 16712016057))) (node (node (lf 103914386186381) (lf 94562832187416) (lf 103914386186381) (lf 103914386186381)) (node (lf 138001260044443) (lf 936830092729516052) (lf 138001260044443) (lf 138001260044443)) (node (lf 794719) (lf 8560280119092047478796) (lf 794719) (lf 794719)) (node (lf 3219847) (lf 8560235103986494619698) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208302727) (lf 3277139) (lf 1098993765584830546) (lf 11208302727)) (node (lf 100616656707719) (lf 9298167905236374257692) (lf 100616656707719) (lf 100616656707719)) (node (lf 1053962173398212746) (lf 1098993770618060882) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 8255266891) (lf 1044916484659019796) (lf 8255266891) (lf 8255266891))) (node (node (lf 774704907479523460) (lf 783715955024183312) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 59926403964941) (lf 8264961094718503436332) (lf 59926403964941) (lf 59926403964941)) (node (lf 102158438020456222141603906) (lf 990866690986606600) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905641320661) (lf 7748569349845961801764) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 116558702747780) (lf 783705504831881232) (lf 116558702747780) (lf 116558702747780)) (node (lf 7852236837) (lf 1135023662652096584) (lf 7852236837) (lf 7852236837)) (node (lf 104576584825608357357961242) (lf 8560036924712169029644) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9298289549712696230074) (lf 120958627840048) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8117414155484147122316) (lf 113254932742168) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1024061) (lf 909832139095752740) (lf 1024061) (lf 1024061)) (node (lf 141302345474257) (lf 9002749779680795328532) (lf 141302345474257) (lf 141302345474257)) (node (lf 3424537) (lf 1044946176573243466) (lf 3424537) (lf 3424537)))) (node (node (node (lf 79790579942186610048679940) (lf 3244381) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786647049) (lf 8264925063722461151272) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535523139655) (lf 6272523563778688778248) (lf 44535523139655) (lf 44535523139655)) (node (lf 909359) (lf 7674611236765148987428) (lf 909359) (lf 909359))) (node (node (lf 1187857) (lf 138546787188803) (lf 1187857) (lf 1187857)) (node (lf 846771849111306380) (lf 8265069181109560524844) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327672045651) (lf 9002857859474782650376) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986896951) (lf 1044926379994775590) (lf 7986896951) (lf 7986896951))) (node (node (lf 1261025489527685140) (lf 1116971880478736400) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 101717107859607) (lf 738665112055087112) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555816989) (lf 1098955282677366796) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719037) (lf 1098989367538040880) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1564827) (lf 6715371533333206204444) (lf 1564827) (lf 1564827)) (node (lf 1564847) (lf 1004423674323501094) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 990873288056373268) (lf 1990819) (lf 1990819)) (node (lf 3211559) (lf 9002902924058358759484) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 8560235114981610897478) (lf 1204363)) (node (lf 15100813457) (lf 9297933718055750565916) (lf 15100813457) (lf 15100813457)) (node (lf 56630687883271) (lf 1004423675128807474) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040927463) (lf 1098979474081218580) (lf 16040927463) (lf 16040927463))) (node (node (lf 10403029131) (lf 3441009) (lf 10403029131) (lf 10403029131)) (node (lf 1044936279962452104) (lf 8043735271623384268840) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 53331750412361) (lf 6272631650169745866760) (lf 53331750412361) (lf 53331750412361)) (node (lf 1990771) (lf 7748434241857140441124) (lf 1990771) (lf 1990771))) (node (node (lf 936836693155217544) (lf 7822122127965194256400) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 3288719401) (lf 7822257252446690033710) (lf 3288719401) (lf 3288719401)) (node (lf 16443482325) (lf 1098953083654602760) (lf 16443482325) (lf 16443482325)) (node (lf 16712130793) (lf 909820588183650346) (lf 16712130793) (lf 16712130793))) (node (node (lf 33537050976269) (lf 1116978477548142616) (lf 33537050976269) (lf 33537050976269)) (node (lf 11585104750433446281258) (lf 860277698713649172) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 139103053766869) (lf 8117477196528920117260) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023663) (lf 7748524321546269409330) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1155205) (lf 3490121) (lf 9003056054142271029322) (lf 1155205)) (node (lf 1026915284316102818) (lf 1134992876326420508) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1663051) (lf 122609103372362) (lf 1663051) (lf 1663051)) (node (lf 108807751456828358694338600) (lf 909808495837659156) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 86321394720907) (lf 3375485) (lf 86321394720907) (lf 86321394720907)) (node (lf 8633913990596238000266) (lf 783720897994670124) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15034097870) (lf 8560036922513145774088) (lf 15034097870) (lf 15034097870)) (node (lf 16309182643) (lf 9002857874867945439268) (lf 16309182643) (lf 16309182643))) (node (node (lf 1220629) (lf 6715389541134645952528) (lf 1220629) (lf 1220629)) (node (lf 837769598262853778) (lf 1008906378532159542) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16711950551) (lf 738667307924226060) (lf 16711950551) (lf 16711950551)) (node (lf 8389615675) (lf 9003056036550084984874) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914654638229) (lf 981879282806915096) (lf 103914654638229) (lf 103914654638229)) (node (lf 9224227824150619963546) (lf 1044940126843371540) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843423) (lf 9003056020057410568204) (lf 1843423) (lf 1843423)) (node (lf 3326211) (lf 9003056040948131495986) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208417415) (lf 3424597) (lf 1099005860212736104) (lf 11208417415)) (node (lf 6715398561535624495238) (lf 774711499716657192) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7315628107) (lf 1098999263142862940) (lf 7315628107) (lf 7315628107)) (node (lf 16040943787) (lf 747687701318516772) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301739535) (lf 1008898686447255592) (lf 5301739535) (lf 5301739535)) (node (lf 33538393350157) (lf 7822257251347178405932) (lf 33538393350157) (lf 33538393350157)) (node (lf 102158438020456222074355730) (lf 7453286321284087955464) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905641205973) (lf 9002947946860493013028) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3691192343) (lf 8264925050528321617936) (lf 3691192343) (lf 3691192343)) (node (lf 1387172460931465252) (lf 1135030259721961544) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 138003542139083) (lf 7305676342096147333132) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366077) (lf 909830483788398640) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270351) (lf 954876376337989656) (lf 270351) (lf 270351)) (node (lf 8389107741) (lf 945846088077295652) (lf 8389107741) (lf 8389107741)) (node (lf 9445746397716005126304) (lf 747678909252026388) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3391773) (lf 1044949475108126800) (lf 3391773) (lf 3391773)))) (node (node (node (lf 92918464454791) (lf 3440993) (lf 92918464454791) (lf 92918464454791)) (node (lf 10920940892388331929608) (lf 7822257249148155150376) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 114912858300615) (lf 9002641686692668473352) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943791) (lf 801730896981262372) (lf 16040943791) (lf 16040943791))) (node (node (lf 82209907429028706310520840) (lf 783705503086870544) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 846771849111306380) (lf 8043735273822407524396) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1531287651155091538) (lf 8560199052099731406856) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16712130775) (lf 1044936279760633894) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269787) (lf 9298086833846011674640) (lf 1269787) (lf 1269787)) (node (lf 7010591510958326464662) (lf 945830694914506760) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869853) (lf 846777894411141132) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609606975676) (lf 1098992666072973360) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1564815) (lf 7822176177757792567324) (lf 1564815) (lf 1564815)) (node (lf 175925887369248) (lf 860285396771553322) (lf 175925887369248) (lf 175925887369248)) (node (lf 7852597349) (lf 828760197903564820) (lf 7852597349) (lf 7852597349)) (node (lf 3162411) (lf 936852083834486844) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 872488965) (lf 3473729) (lf 1044943972449714246) (lf 872488965)) (node (lf 352291) (lf 9150368772665060474908) (lf 352291) (lf 352291)) (node (lf 126458200178887) (lf 12348915807) (lf 126458200178887) (lf 126458200178887)) (node (lf 16040911047) (lf 8117414150532183326740) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476885643) (lf 3539313) (lf 11476885643) (lf 11476885643)) (node (lf 90068884478223274941366282) (lf 8043744278822639026216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750412305) (lf 6936714436824497684488) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986896979) (lf 9002812838871671652388) (lf 7986896979) (lf 7986896979))) (node (node (lf 5570256915) (lf 6420223621556246741008) (lf 5570256915) (lf 5570256915)) (node (lf 3288703017) (lf 1116988373153153070) (lf 3288703017) (lf 3288703017)) (node (lf 65426781003847) (lf 6567707499954620760076) (lf 65426781003847) (lf 65426781003847)) (node (lf 17249018101) (lf 990893084500525098) (lf 17249018101) (lf 17249018101))) (node (node (lf 85835946946058649289785356) (lf 954855485616750616) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 103916399648923) (lf 860285395295158292) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709890928797) (lf 7748569336651822268428) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445859000902036996286) (lf 8117477217419641045042) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1105927) (lf 3457357) (lf 945870278205522000) (lf 1105927)) (node (lf 1368103) (lf 8265096193911231774748) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 1004423677142073424) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117020816129425576) (lf 8560226080294565445652) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 95117487743109) (lf 3473789) (lf 95117487743109) (lf 95117487743109)) (node (lf 33538393350187) (lf 8264925065921484406828) (lf 33538393350187) (lf 33538393350187)) (node (lf 123159329751184) (lf 8560054936911655288840) (lf 123159329751184) (lf 123159329751184)) (node (lf 8121131123) (lf 891802893421166628) (lf 8121131123) (lf 8121131123))) (node (node (lf 5704458261) (lf 7822194185559232315408) (lf 5704458261) (lf 5704458261)) (node (lf 8929061901273685835922) (lf 8265096210403906191418) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16644751572) (lf 7305649320498383061004) (lf 16644751572) (lf 16644751572)) (node (lf 16980599019) (lf 990889780730806320) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914386137229) (lf 837765192095219736) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094124077) (lf 1098983322371915796) (lf 4094124077) (lf 4094124077)) (node (lf 1843297) (lf 828752501322055700) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 1044938479991849020) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3359063) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 8043555127638289121320) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241787917) (lf 1099005860212703327) (lf 6241787917) (lf 6241787917)) (node (lf 1126030764498567338) (lf 7674593222366639472676) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11745239183) (lf 1008900885470511148) (lf 11745239183) (lf 11745239183)) (node (lf 59927477723173) (lf 954857684640268332) (lf 59927477723173) (lf 59927477723173)) (node (lf 133605361361107) (lf 846777894142705672) (lf 133605361361107) (lf 133605361361107)) (node (lf 1117027414004498644) (lf 9003001990056021557284) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14429642899) (lf 9297978747454954586128) (lf 14429642899) (lf 14429642899)) (node (lf 1499191) (lf 9298167936022699835476) (lf 1499191) (lf 1499191)) (node (lf 8191345281055680184474) (lf 801717702841729036) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020088513050675347516) (lf 103361341259824) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10551960966120767406094) (lf 1117009263874179096) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 139100905906333) (lf 1044940127917113380) (lf 139100905906333) (lf 139100905906333)) (node (lf 106994141370981130044981282) (lf 8560054943508725055508) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 1044956072177893468) (lf 3359007) (lf 3359007)))) (node (node (node (lf 92368171745412) (lf 3539297) (lf 92368171745412) (lf 92368171745412)) (node (lf 128104447402149) (lf 927833887450136616) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912858267791) (lf 666607514862911496) (lf 114912858267791) (lf 114912858267791)) (node (lf 1076488969238724782) (lf 909817289648767012) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 79724190736521) (lf 927820693310210064) (lf 79724190736521) (lf 79724190736521)) (node (lf 11142328842871013457934) (lf 8265105209906579554348) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14832804051) (lf 8117504215927661133832) (lf 14832804051) (lf 14832804051)) (node (lf 16577781975) (lf 8560199068592405823526) (lf 16577781975) (lf 16577781975))) (node (node (lf 85232590957988797898440714) (lf 9298140877041540218896) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9076653868811560468630) (lf 1099000913752653832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555767837) (lf 1044936278015803404) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609204125884) (lf 1098999263142838320) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 2214830105) (lf 9150341751067296202780) (lf 2214830105) (lf 2214830105)) (node (lf 680003) (lf 12819300400) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 7674647256766074994708) (lf 16443580645) (lf 16443580645)) (node (lf 3326251) (lf 990895279363031100) (lf 3326251) (lf 3326251)))))))
set_option maxRecDepth 524288 in
private def p31677 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16bc2e0516f8422170a87fc27f21fd053e2dc814ea2831e4c8a0513987d644e287dc62521f5445e1119116a233088c88c510b841e442a890c6532241440635b9100a2db0144863414984460522867c3fb219d43862dc90e0a2d700dc203509d8c024272427c609109d42362cd908ca14b00ec852430d87de0c32189c3ef062508ee111823a846b088c11a448d8b7a1232158c22705610ad611382b48567089c159455d8b721572843c229210d121e2de8486890b16f4242448b8b7a122a1bcc3ed06f10df61f6837c86ff0fb41bf43b987d60ee21d9c3eb07650ec61f583b084bb089412e4259844a096212fc22504bd0ade11382b6866f08a419b433b84520cea12bc22504ad14c62dd853086ef0fb41bb437b87da0dea19fc229067d0ce61148338867b08a419e42b9844e0ae22b2c5b90ac915862dc85608abf16e42af45638b72158a2ebc5b70bad44be113912ea23b088c88e50d18452434285fc3ed217d45a601b90a0a13f00ec84f5167822a014c12d516582de458e43b87cf91561f3a03dc30b01ce037c03d47e18fc2077a8b0c5eb0db51fd645587f490cb21f4432480d915620328afc05303f545760c281c68c47188c30e8730a2b71e7c18481faa2b3016c3128426a2af039c071801aa1df43bc8a545c38b5e170a8aacdef1eb6065c6b450ff8446187487f800904b9454e10183c102f2068a8a8c0db03f51f76102887f034620943ee45c78b5e171a8a7c0310811453643b88a9915622a28a5c5af040a15fc2e151498c3a18fa8a3c78b0f221dd28a1c6b7228545160c180bb038d450e09984e6876b0fac1da47ff902e1ffa8a0c78d0ef544fe31186210f3d44f615183b2a2770b641718d36a2731d0c1da47bf90e21efa89bc61b08450c0606a8300a26b177c12387b911110ede1f583b6a2670fac3a183b6a26306140e6512f8cba028c15b512d8b421302895c6c30ec144a610980c102250c461f78310847b088c303823c9ab744a415f8d550586362215fd05d057e356a894cd531ac60b346b65127861a449633d86770be10a8610f80890541448e1f586a90d5a0ee2890c21f01260a8288fc22305da445a88ec609007a08ea88dc6070db5446601a8234a22f00d411e4d0b8e4e0e32067c03d019d341e68384f509e2342a683cd0709e6344288ac5e90bd61d3a889c5e30bca1d3a845c625211544460a081a2a21f19bc18e80d505fd443639a86650aea1d8c3488895917222ec44a510b8b5e12cc2e2477f818202ec3bf8053003544263fb87e4a1d343ac3d0879e8e57085c87447198e321cac3cf510781260a7a882c2a5054e113208bc6690cca2c32088c11703ca0442881c0e1021d440609984eaa1ff180c06750fd80aa03ac21350fb86d2422a199c01b211e0ccc1bd50f98136112287bc1870306112287ac5bb2122006c0c081fa9007231440150f383ce07dc08750f18b5e17140d090ef90ea43b645d87d6a1d71cfc39e85f0a1d3037c08a42399d023bac1328cca819f088c11c40cb8196002c067425b844a096a873c09b0895422e112908aa1cb076c07c44898b7a03ac24450e381361132870c74509be158286fc5af0422436c2e290dd904221ee43e887aa1b708441fc50d98066429c00d50d78e7605f41cc50d58b720fac3a6879ea1a700ec20350d18d6e04cc19d41d18d4e17c437a86de839f073c0f081d0a19f1854024841aa19b08bc45ac0710fce1ef645a87bc8f9b217c46287cca197178c22650c984e608ba863c5e10845431606281ab036a07ea861c3a303f543060dc8105018942fe381816506f542f60058406a1771c4438e879ea173056437590b782e61c3485ac7d110fa22ba859c515010542c60f281e306221e5c1be423782ae1bb41b3870d10162314452414f8e8215820a4c603046d020e0a7800d029102060418009010142be38b87290f3d42b68538146a1571974051844aa15317c433f86a90f3d429e092812303f5213e3008ee08fdb18dc42787ec891319f4244430f87de0c3a833c5bd0cfa12323bfc1ab036a02ec0fd812320cd1df63be87890efd419e11280c7003606ac0da90668fe716f424447b98f721fca41dc7f1105b21c44164827916620ea3d5c7ab104d213e459888a907f226c41f47f791661fda3d9c7b3109d223630884188f5f1ebc44648298f5e20a2852c5130809428e30484068fdf22d43f7509f8c0a427a850c601080d427e28d840886170fbc185509d8a26102284dc6090c02352284cc8b30fd91fee45187faa12f088c11e5095825214140a6509390f21f1e44d87c6a123057c0b1801aa11f05840ae801aa11b1d040c38560a117016c12e50899026231445b5087824e0cea371c07700f2006a36ec6e30bca1b72842d0831aa60b8478e508385aa0b4c15e8d5aa10334dc74482cf1ccd41fe7728e8b05b6353283ec2e105aa35ba83dc68b0d123f9283cc183030e113283bc1e503da073283ac369070d08be10d822ea0e708942f5833104bd41c6093801aa0df0c6c194894ca0db39e41a78f54a0d741ac34486851eb941ae7af868b20052d1625284a909262d12834c05320cf015c0fd506586360ca44ac506384f60be2205c03708154186019814ca0bf417c830801f00463462830d05f18f2009c634505f804200940148c6aa0bb0b8c16c82cd1aa5416e16682d905be399a82cc21107e9) (ReplayFast.packedGroup 6 0x25d425884a1168d25d64ba849912dd48860349222a0e741cc91052a58cfa03ac245526782b6499a951c1b7214d4a861fb839b253f205440d529d891e46cc25484a516a94a6e10883f6a533204c1cd5297830a44e294ac6ad0dbd4a4e2d0821522614a46106910f100620641fc50e59102487a322c6450bc2191a849c2010f921f6c87240f9a12603e2882c67d22e603ac188910504960934212848ca51f039c1298310a51b00ac0625279a4f2062c19b528b808a091a944c7930ac149a633e9268a50f01a40b95279a1a249e419c52858cb60ada941c4bb0bad4a060ec816ca4ff04ec0ff81a2a4fb1cd43b1527b8692335293cc6b50ac149de016807c86ef05741bb5275a16201f2939c18102860722938c32d21ad49be19683988afb15f41059126a4db049c19b51278b86449c3b0526ba2ae0c42934c0eb0621499e3788364a4cb12248979172a4c7062c0fd5261828206a2838c0450c2641c22e2c5850b89497e152830ea4bb07b42b1525b8f5e1f8a92bc249061a0c2c3cb9256a4b30924188925783e60df292ac2a322e703ac8b9525380d618d413c52518f6a1ff2927c05f047e18a414a524d81460ad28eed1dd07f1492e853814aa49300b4858801aa48f07b408a524580621012921c7cf103a0fe290cc205027a48648a55241830e16540e651938422464a91fc127029548f62ce8082a477178c2f686dea4570aa491547c58f8a11ca91cc3f7034a48de3ed8820a46b19a47ba52339eea0b7c74051b38f4646ca918c793238948be1198231080d48b6129922b865e006a914c18103061b8a913c0bd21e947fe0bc91fea44b06040c1801aa3ff0f248ff522382ae05ca910c3750675487e4498690a43b06040a181caa437171c90cd16302e9485e3c587910ef548563d192148a0b04a4282814aa42b1d0c3bd52138df61e7a358c6b10f3d484601c9096a41f1ebc3f3520d80a201f2905c7410b261dea904c2490619481e1ea83f68f8b1f1407c47c78f8e207c1fc52058b0a1702901c2a30f121e341db81ed238948063c983b6a3ff1cdc1cd51fda2f6171a8fdc605081147e610885c6a3ef0fdc3b191f5910e206a8f9c4b51ee947c603480faa3df171c8b18172a3db00dc20251eb86160c4433b82b6a3d3076c8cc51e7834a43b443a85c0a3cb10148f1c079017e04428f0d0ed10360fd28efc3f523bb45fc0b951dba11e0df28ecc0d908e9475e3a68564a3ab02fc05c801aa3a7103c378815b0a45474625983292325473e2f2833aa3330fdc8cc80f8866b1d1c19a51cd81ba045219ac189066a0ee28e5c66d23854726337831b2385471e06f91c585460c3a8e1d1a1234b460434845518cca16340bd873508721d8c8d285508fc343b43f051c182fa1cec1cd51bf8b8221fc41183f4a37b0ae417951bb81be44a28dcc04f04b544ee89d85c0a1cb43940d251b78c3a096a8dac15902e546ce10a85a10bad46c630d8484a35f061c2b151ad8cda11ca8d5c6250849043e0f6810ea35305ec2bc91a78e6a15428d2c8371181468e10285c0a343080c1fb519f87ee4676410887b0b8d466e1028583232546663e48820a32f037c18751958db21dd28c9c3f7232343742e0518f8c0245228c6c5ff0c85462e4448692a313026c06651878e82158a8c2c66d081e11d28c1c45b03494606411889e805f00bc11d517f8fa220828bec40f086545ee43f9179904641628bbc03100fd45d643d889c8f8b210c3e251738cfa0c3a8b8c5330849456e1769118a27b1804201513b8ec6449e4438874a20f09b474350f1904221ec8b750c58ffe1f5a860c0390477180c11d50b1809601340fd50718f6a1f52464c1df0f0d231e0178234918b31e42798cac918704cc35b833c9177221c3b248b98f9e05ca459c0a702211dfe019877e91570fbc8ad48a380664312199c3ed066522861f791269137081487842bf85ae0afa44cc22920e1224616f913a911b0fbc89e487d8ca6441a438c1e7216121b61fd888c904b00ac860429f843e0a7a221c3fd0885106e1fd841a848f08741234245843a0912121c21d0485134e1ff84d288330fec20c44cf87fe133a26bc3ff09ad13461ff84d08aa316c42a844738b6a11ca411c8251045204641288108fa720943e947cb904a1f2a0efc87d03bd216e43e885a8fb721f43ed484190fa2102423c87d108d20de43e886c8f9321f43e4481790fa20da3e8c87d0fa1001e40b80068fd7205c3f547c1902e1f023dac8710f691f0e43887c290a321c4428488991362262422c89b108920d644d883490af22ac42b480991562022430c8ab10c120ce4558832910f22ec45c486b917621aa42ac8bb10a920f645d883c902b22ec40a480191762002440c8c511011ede46287b690d32314434485f918a217a421c8c51085204e4628812901723144054885912222820bfc8a302fd21be451886e8fbf22cc3ef47a991661ea2424c8b310911e1e46487869107231c3c3488191861e1a2efc8850bbd1f8e44185de8fbf22042ef47d79112177a3eac8870bbd077e3f181de8f6f1f7c0ef417f8faa05fa003c7b7000d1ed63da80068f631ec400347ad8f5a001a3d4c7a9000d171610285af0b8a21d445d87d702f2068c45c87370ec221cc462881306960e622a7c5b10a9d14862d985208a4716cc29144718b6a11c223ac5b508e913561ff84d48b83)) (q (ReplayFast.packedGroup 6 0x4d3c6614ef986760da467345d988c204742f285e30be6178400585d91dae116c2318ecd1dbe113422593470b9215142368ec10c2210b4023841910561ecc268851d0a79176608e801d001a002c004821b05c209cc11787e50fd221243df8347069a176402280471df2109428e84d10a8a113422d8f289df33f2c7cd8f0d1df13ca67e98fa31e023c361b4833a8bb3212484c87ab003a0034005800907fe1ea4044808b1e1a0cec19e835f1e6e10b479484250a3a134c26885d90a8a091c2268f0106d23f4a794cf29073a3fba79bc0ab00e13c3600580091f461134225854508da134428e84251f36377e216886c979f17942f9801d001a0ffc6ea811d1bbe415c7718db71a2a0b8410d801d001a0d1c1a6934b1f6e40147f38369067a3c341ce8265008a3cdc5e7822ea6a3116c81b534d88c241226efc01d001a377c1a98ee09bbf17946ef83532135377e08e83ff06a632a41a583511d363acc755833b067a0da41c7839d1cc639cc10e80450c9a0b3c0449251054137567278e511b96323c69682e106920d3c9a68e031c42384c19e8369071e0e746ea8ddf04ca4d3e326822f22120a829a6c3490676380a9a5c34706763eda9a4c0a101460eda960c70325814d1e2f185e108ee108c008844aa5270f749495345806605349a1c01701994d063f787e6a67f0fd499ed32d0e154cee452870ca673005c0645337840648e299ac1210d4a1352999c7270dbd4cc639386dca65f1c2c1fc932d904622c2995d09904894ca600880c8a63700ac98d5327801a005c06353218b92044a5fac3eb07da2fd298ec017066d4b4601581072419496e2f68338a2430b841174c53885e1844023807109421062615c0471855313e2168bde985711bc20c4c278bda0ae2611c7230c791f5641687d49837194c862912098330fac1f683ef05664c741584c1586322942609c84510c530460ac92bd17f742d40b74bf787da0e0a5f2c3ed070d2f7e023807297b317b436d4bcf81124ca25e5c0090026052a5cccb9908952f1e33087de97870ce419b85eb0026097a5cfc09905712e662368418972f172426047c5885a011c3f287e90f561efc436807300e2081c06b86870d021f125bac65d01460ae25b3cb9926422d9c2f986090c0218141f783ed0bc20964130825f009e0fac2f180110bca004c19f8b75001210145cf8b971856142c9918c27089a115c6114b9f97be31741a48c18972f0fac1f782b9172e2f0c5fd834917ed2e5e5cf8be5178e144c1a58b96973f087c30883fb00462e7c60d8c630a0219341648c4f045e1a949684b9f8692144c1a98b9e96eb2dec5b6834916e92ede92d8636974f00342044b8d8bd2112a5b3cb99171a100c5b384069737134c5c3c7b310552e0641487ac96cf4c841f583ed07de0024005800d003a00ec018803d006e095c12f82610bd217ac305861d067e2e045b38ba317960d1c6084b6787d60fbc15c8b87176e2eb45b38b97173617e42168047058e08bc3f287e90f561efc20c807108da03bc25d4b8787d60fb419f8b8716da0d1c5ba4b8787d60fb419f9323089a2e1c22c808b179e2e9c216850b18a52e9e10d804707f60fac1f6833f174e1eac3d4841b023a046c28e84eb18292f3e2858bd8974f1eec3f28071016208bc1a385f918312e369938402970f2e9c5e7834718252e065c08b8d068e2e1a994c7b50fd14c9e24781f70f3a4c84245878f03ce2d14992c50b0bad4c8e3ca81ef0a02142c2b0532187da0fbc98fc62500b6097a98ec5e90022097a98dc07d2633004406353178076146420253158a4a1092989c2f101994c460798070a61f0144212530b8c0a100a97bc5c90a792fce3028bf2a13b145c2014bf38a2e102a5f8c60125f12fb601d909c97d30fac1f79306978300f4304840897332fb45f48bf317322f0497b82890d0e2fc25fac6ad06712fae00b814a97332e645f58bed06924c2c5fa530d8bfe1b7a985c3ed26131c9c1c3530781320ac2982c705070d4c0e21686112603011c20d514f8c0a453a97fc52525fb186c21241298252052a97dc6050a22453a5ccc3eb07da0ce493686ad17320d4c5fa52f98062101a97bc3ed07062fb297ac7371101466610683292331138e2f5842309c54bce11382250619138e27185308d631ad435852f18e6e1d8a707ce0f1fb60d4c75352ef8b9212e292fc01b22ae497a976c60522d54bae36886d922494ba61878311054e09342f847078dd61c1a973d14d0e1d4b9637592e382b2148a970c1910e9a158296fc0db01ba006a96ec73707314b6e1ed9132a5b31c041bf52d78de2056c1b352d58b0a0692969c1590dd61482968c7eb0fad4b3e7c08d1304de3b82672cce5259e3aac1378f50a59f09d41398e7899cb331c672827119394b3638687850d194b2e2e392c7102221fa86cc099044e4362964c09901994b1e0ab86ed06cd4b169628d6105aa34ea962c2e105b639e2584cd8105a63ab2508ca11161215bc50b4a118ada161450852c38c622ac2960c1650a614afe2b68998a57b1bac38552bb82ae0564566413182ae47ba096c131025a07ea95cc6690cca2c3a95bc4d90a81292e2c085830ad6292a95ac66513794ace24684b6a56316042c1857b14854abe005801100fd47be10591eea55b002400880cca5570824954c3cf07e94a9e1f5818503f5488e0c283b692eb) (ReplayFast.packedGroup 6 0xb84225822f08da1f943d58e5b1c5e11dc2308e428007178c2f985e10006371422585cd09de37242a5853a8b9b09d46dd454b88da222c3d58e5b1b8611dc2308dc68a7717cc2308dc7268e17246e186631f45000e00186871bd510f62a2874109ae1e7c002843c899310b40238e5b00e211b407792ee800709cc170822f0fd21f0c3f288490f5613bc34d844d089615142dc846d1cb613240008003008a118426b8b670a3a10947158e290aae11e42e4853b0a9616b40ca80b50ab303bc260454b8f421e7c38d8e0a899309cc170822f0fca1eac2368e5b0a8a1fa43df884909de1a6c26484d70a3a109471592f71c5210bc98844c984e60b8411787e50f5611b472d85b90fd21f0c277800508c213247158ba31c52155c23c85c9193e10f43cf85498a861bdc29e44c984e60b8411787e90f8611842dc842508ee120c2408bad1c7a15642ab852b0a5207ec3cf85cd087a03c46f6443d816a06542d687a10a8504867298dcd1c6e1a6c13986cb089a112c3f287e90a8a11b43d588490f7e396c716842508ee147472084d7085e03cc001807080870ffc045845b1ca6373434d821b0d961f9442480430992381409087a9008e38b4212851d087a135a264ce531b9a1b2c3f2909904e620a489a835f0675010e36587e90f861f9441384ef1c96086c34d8bbb01160ffc3ef860f0c1a1844716842308da110c2a284c90a96152422a87a91c82010c02085c90b4e06541a48e051bd2388c16e80b5041a2322365c2730fc617661a48e04887717942f985e107fe34bc68c8d31043609cc34d843b09de1f943f48d2b0f561efc2ec8d250c22314c3ef864b0f89176621184250a3a14ac2ec8d2708ee1a1469446638e0a150a2ecc46d1092209c34d864b08a634a42ec85450886001426b45d9970a11fc2e485a70982084c1a492a7067a347a058c5e50bc617cc2f0801d001a002c00483ff179e17643ff80b11a5e3464698821b0d3610ec3f287ab10920d3c69186631a4e192c3ef86111a4a109428e8349099e347c2a285471a5637a422985c91a51198e226844b0a8a11b42678e5b0a3a1094692443b84e617942f9834f069208bc6918d1f05921b2c68d40b18bca178c2f985e107fe198c7298dcd0d36086c139884b1c5a10b4023843b0f761f9403880b1045d10ee30887ab0fbe396c21d846d089638da425c2730d36109428e83491c0a1f8c42587e51c6e2124634844c909709cc10d869b07fe1f8c3f28849099e10f43ef86131053375c19d83691c291f8e11782dd058e388c6f086cb873a0cf2331c5e50bc617cc2f084611096377c6e78dc70cc6370c9a3845b1b89198e34d83ff0c2210b4471845b08c637146e4844d089615142368e5b105620a444287b30fc6133c331851d0d962d3c38285930a75377e230827305c208bc3f287ab1bbe390c22d8e39089611dc2368e5b1c5d377e13982e1045e1f9410d83ff0d36377c22d8e550d3609cc170822f069e1f9442484611c32389c71884250a3a133c2a284631c6617246f4c5a50b4e0f7419e4ddf8d3609cc170822f0fca21243d58461089a112c2a2846d09aa133c001851d084a377c714853d0b92118c7154c9f81e237a2425c5e30be6327c3f2884b04e64482425c4611b8e36f422d8dc5089a112c23b854508da370c99a8611085a011c42588290831327e2f185e107fe212464f8dcf1b7a1a6c1108121266a134c2a2851d089a10946e28dc30116011c3d44c9f9092178c64f8e07266a116c2a2844d1c71327e2f9821b08c20ffc34d83491bfe327c6fd8e558c222f1a64fd34708b637f2634c545099d1ffe1ff8661992231e46498c690d36086c2f285f306920d3c6408c8519060cec19e8369071e0e7463d8c7d0c26193486290048bb317942f1800d0016002408e85d90d3619841a98cab18d60d4464f8e5510a61ffc1a58c9b067a0e3c1ce9005192d395626a8545089a116c65146618bca17cc79b866106a61a6c08e87d7069611842f18e951caa212c414845b1d26112c23b846d1d22396e308842d008e106272ac4d50a8a113422d8e929857202c40c83f48faf0d2c74e47b98c2210b461546618bc20d4c330826104da1ee4756928b1cc91ee634d811d0bca178c2f08351239e0cf413687b90fae1ff442884d309aa14742a28425089a396a3ebce5506d233923dcc42d008e116c3dc844d0896151423684d5170e21b23dccea506d23972330c5e10be60d4c34d811d0bca178c1ff835106760cf43dc882f10a6134c26a851d0a8a10942268e5b0c2210b4023841911c610e43eb86611d95396e75f845b1d711ee61c7835f0ffe1ee489a8e5506d23ab47509005073a39a272ac38f1cca401472d839d1ca9401632682cf05413cde34d83ff200a3cda945c36904b944d6309928aa00b0d4c1a8833b067a352c69e8d3b06be0da41ce8d331a6a0874309826d008a193489a4f3786960d4c69c45d98bca17cc00e800d0bb2353463b8f371fdf0d1c6ba4fa38c2210b431b4f379a9a360c6dc8d5184e60d3419d833d1b160d7c1b4839d1aa2357430980450592091c9a0822e8bb304742f2801d001a0ffc2ec8ee51a2e086c1398fe9068e3ee41a6833b067a401c1af8369073a3c3c79c8613008a022412387ef8fde1eb22ecc5e50be6007400685d9195a3ca61708347069a33746778ef9067a32ec1c7839d04ce))) (q (q (ReplayFast.packedGroup 6 0xda419c4b7f86760ee25bdc16f0cc745fc1fa44cb89962dec285866296f72dfc5bd846317692dee5bd84ca96ff132c5de8b7b8a26198a5b8c127028d278e01385f905a609c411744cb8996278c28787c488df11bc3fe4b6b8c260114136824493d317e486449e5842243c41fc49e39756116c5de48518a16169a265c8510a261f1220ac4cb082a1ea2471c2811193013c03f48c597de45646144885a2ea1a42428cbb508b22eaa425c127067920a62dc85bd21f11ffe45488828ffb012430a84188fc716dc2dd850b0a791f162db85bb0a791f0e39885408f6b4534386478785da191a365c5e5174d139600684e48d4b142c20146a186362cb234fc6ad06791a5e28886628d0300f485146638b7216f422484470016178c204466191521c32323c607222d190e2dd85b92201183e1bf83868c1b00ec289814a821f043c30689e30b0a2792306c56f0af227a22e6c039047916968b5810c8ab30f7c3bd454b87f2151e8c5881e8a77108420f80090bc2101a100c58d095602bc10083d5065247a491c44f18dd605641fc881d0f9e218445481730a4610b438644d38e9a06441db44c98e6a47da21ec5810e1645342e1443b844a088c148441780b646aa120c4ad093a28aa087c993257e2652046c1e1021d0076018803d0076003400584c301220234120801d16e22db42638c9d0a16329c21d8337067a105c651844b087a11dc23c92c10d621cb42e88540887b117c652443b994e130c970844d08b2328a20bc03d0062132200ec08d06a6007205ac049048900760468031007a00ec26380310076320c005803b0062090405a843d011a17f434d809109da00740068009082e08bc3f2884909aa15142268c890a8e10ea20bc26109a64a2c20b44d38bd60cec1b48417882e31ea21ec03b006204740488c91006200ec2858463191902d615d82dd058e321405a8c7c848302340488031007610f4120811d1912116421dc50b1919105e1318c7e84830244046843d0bda192434d84ed006200f401d801d001a00241ff84f118f2322410d85fd0116105c3f284c7069e0cf419d8c8519060e3c1ce836918fa31ec16382a1045e306c3fe82410f69105e2f4864907fe21243ef87a909a6147420b843a89e302340488353007a00c421e8ca309931164264443d89da0024006801d007600f401880030879135e1638cc08993142c653443d887a131e2638349069631e2263cc8106a6326a21ec65d0bda17a434d83ff067a0cec1c783eb087a31e46558c97023a087c0449005193a1ff41b488510f6a325426980490a3a1094650443d8cba196432a85e90c92086c1a985fd16d6324463e8c8305c240141b487f70ff631ec3f285df045e184c13084d7191d02360018031007a00ec00e800d0012324c6568b7f16f6345c17085fb069a33bc21e87e5045e02341a382611a2a33742638ce6887b00c401d8c93023a00f4656809109da345c1a68cef099233ec006800b0fee21241a38cdd09e211342a284d50d2e10f2278c5ed0cba0cf4661838f20091326018809108b2132226bc7190c8513262858d10898f190432385eb0c2e0cf41d08718887b0cf41c7839d200a330a21dc425190d10065c384ce816b0e7415b40918006100a046c5f9045e0d1c130826719ba339c65d83691df217ac12e406f856a17a412d40438cba1132001c037006200f401d801d001a002c00485f30bca181420086010162000c27884f30086018c68b88c51e5231da031c0090016003400e800309e213cc021811d0bc617cc2f080631b7235346d98273016a08bc3f287e90f5621243df843d1b22108c212846d0a3a132403784d70a8a11346ce84531b4a17242d285a707be0be2037c4f30be613c46d98273045e1f943d587e90f7e10f46c88827172a176c34f84c70d421a146d293470b9236742218001011a0244037816902d6077c21d406f8ab201ba264c4f30be613c46a685e30bc2179426486a51aea35446c144c99b6609cc05a822f0fca1eac3f487bf087a3644212851d1092086c08e83ff09ae15142268d9d0c96114c3ef8da50b921a1c31690df15c910f662984c91b4902d615d82c905be35746c582b7073a3fba031c0090016003400e800309e213cc02180631dca3b7c2f1845b1d9a112c23680b5024309d474540b5816a4d1c2e48ec1085a011c72d882f0f82156403840b588c23b5a03ac5c9096d018e004800b001a007400184f109e6010c2f185f30bc209cc09080632072112c23680b5045e1f943f487ab0f7e1f0c72d902108ee412c21780f300ea01c4000853a816b002c15d82dd058e401c79c82b7073a0d1c7dc406389e6018c1698f8480c7022c27984f120aa09cc10d811d003a00241ff822f0fca1fa441388490f521efc3e180472042108c212851d0a5214ec031807501e23e12031c46d008e40840458c6318ce10bc031904b016a172423e81950b4e16b42a2843d0bb6110a29dc13d00c202d2090c0090016003400e800309e213cc02182730be60b8411787e50f56048221dc6810f0d048627985e30242112c2368e5b08c210ec3438f7688774d1c3438f668243116c3438f6e8087414c82b8db700864d442e48c5d18c2178c005844d0896155c23c85430a923f9c396879e808736dc9a69056800717942f98dd507fe19842f285e30be6178421d80430242000c6e78e3904e6) (ReplayFast.packedGroup 6 0x4d041468f8b0cfa4e8c9d08f8b0cfa4d04146939d1dc21a2c3188ed516fe4bbc393853918ce3b944278adaa74b18047c593410526092c33e8d5d27424e249d1c6890d0e12ec76953899dc24e2465553a1865224ea9cecb45097e4e749cfc6871da549060059240a73b2d1425f8ed4a7370c6c4d44c2b98564b1a9ccc50125814e5e18d8ac0a72b3ab43438eaaa7170c9c52c938b14ad4d9610b85e30bc21cac9b25393914a22c4405882306ce07541fa48358e1a20d445653918746027c8f5407b80fe01ec00890b1271f0e8c15b538d82d60c9c1fa91fd14ae296440e8a61106614dc218938b881e29729c4c42d1d7d19861fa866110394e1e10491fca70b0c9c4cd5383864e294a9c0c79d0f360cec19c839f26ff04ac0fd48b984120fd48fe881d11724df60ac8157159a14dc567537ba6f614e429b8acb24ce2bd29bdcacf15f2499c29a8afea6f3084c10b8a12a6ef45942e35375881e148a9b9c32911e94dc61948937041247f41fa8157128a207429c87cf127e04fc0b7536f8b8e04fc8b24a5186360c9c528536d82de07640cf536b842247f299ad33511594da6194893ea6ab4d549b3c1f302194d9608a80e10cfd45ee8bd916ea6c716743ba536186362ada843c32714c53efe33e84bc96ff0ca44a348ab8f261e347c58249060a22ac3ba81c5018a0f8400b809716fd22ae18287930f361e343cb83e307d206140dc88ab24360ee27c5c31b065224d256dc3291291213e19486c9127d0b66843884f15b63e2c16c8ea105b23efa7c5d087109e2b6c7c5860126c11ed63da85c6a6c32b6c7554f8b8f1a1e4c30387770c0e180c3c98fbf0cca4d6418d8329257e3f9c5618949079a0d441a28a171c263e2c9118127060a0ab43718de89f7f180c7df535f827e283256dc60515b54d562f185e10f3a48840868c9f01be19fa286c50d0a853ace393854295b71e4c3c687770c123acc9aa935f0eae180456d53498dda1c3256dc2d90f261e343bb831b158619f419489490d123b4c56d8281020e4d246a490ab240f116c7644adb85b20c6c56183291292037c3c98293060a481c086922104260edc50b83c115b5481e16c8037240d4d7e3008ee2a6ab0b649aa4eb38c121804759535d80a244da9adc67d00e94d661938a64a6830ca4193891ca40f481c18d8329079a4d044a4922d142d481e95f831b06520f349a08949142e037c109920702194d5e0c283b4a6ab0c9c9a9c66514c9213e843884ea6a31bb49a7c68d0e1a4d2e4548896a6934d2c911934914060f54561534ba6964d3456183c315694d3606f830aa69725241e18938a6930edc0f6830aa6830f3c561487990f24cd6444868ca6671cbc32250878d0e421a988c6c31f85421e84386091d594ba6531863114ad4b56182867ea57f0f3c1de8adaa52329941e18a54a10f1a1c843522d81be084c08a50878c0a421a902c099019147a62f285e30bc21e4c89a83690676004c0c4825f060a0eda843d1e90c1218a42f285e31dca421c1498031245a1a2c76a9245240e48146a5925f9d96116492f52638636280a92fc50b1db94906008807ca10f18247728eb50bca178c916913506d2421c91cc3511b9948b675a834506a23a744258dcca44307840f6810ca40f17942f187930f36481c04c82b5019a0324183818502120ed4953836b243704ac19d5207876e488c0c680cca3d31a1c19383230f261e348f486050eed48163c984792692112a8f4c60923563ad28e8c213038d473e23c90e6a3570f3c532518b80a2108a8c4c6d30eed0b5e8c482d905ae352a8c4cd3d05b63ad28b6c47d22d9461601c8234a2eb084c086515994ca0f544f551358f260ecc1da8305013e0ad2890c5e50bc20da49458013067d1dfe112877e98370ff460d510ba5e6497a880d12525d143e6105921aa1e308a4916507380ae41ca864c20525a9428e10392208b8b0f1c2e24cbb825e32ea07cc20f01f142360139120a08b0ca494850218932461271ec20f23a134961678e3c82c305846924c7987a231e24f4c02313d13fbe13691349f37080c9034f67842a490279bc205240921f610f887c9e5316e48464ef983c207b40894eb987c60fa40c283b89cd300dc8c44e558c12447a71ec0890c9a0a7a715c55308990536853814c9c4f00b40a54e0b8c2e18643cf4e058dda0d926f4c28f0c060a526efc3d909a70a8c2694dd5813202541874d91830e1582684c03100f933c6684842f085233c2684d017085634226c5c1eb03c60722271c01302be138a6aec61f0845354602a81fa9a4b093c1be4d1b8296072267dc613048933be677834706a63eaa677ce43069237fa661ccc306920d1c7174cc39bf60d4c7cd428b85163edc1a98e0285170d241a38e50805f0a2c0174b7396ce09941318b72997707c40f78ca18d620cf264fc5bd01c207ea64dc20902dd3236101820d041223c2643c997027e2902642c65d0146166c2264c819c7a3b441a9904498fb19d42f840f9863a035425980f9221531ee333869098f30c8c8d04c7781ae1284336847498d3026415b4c678f1a1e4c3ba4c638b72498a630c205034531761918329128930a68b7832710fe208c86d4bef90be22925e7c2a325b52ef62498a90976b181c99947c58a221f125d5c12702990e161b4838491c700c44714ba784f644725d1c09905692e1e3e0882e970b)) (q (ReplayFast.packedGroup 6 0x222c8b6805f14a219f452c85e310d633742138ec18412124c7604cdd8412222c02f8a510cfa29642498cdd07763b061fa881d106610d266eca510cfa29643c9878d1ece111c52f843919ba19949ac85a10ef533768059035271614dc322486b8c62421c29c92448fb316fc528867d14b2037c44584b70226084c4cd84272479131e435881a884f0f344f542d9864629420eacf27085a3cd20b1c32302c505b609d816c834f08ac2638c93068e33720b1c327014e4d049e08a510cfa29640d38163092607544f5820305b2109c1dd8ec10ee6164c9308a5f0fb210e441f84669d8327ac16c87930f1a1dd436c8a5b268a0504708442793d61e4c3c687770db20f3452d9345028238220eac21701be1e743c9879b0f1a02dc05e85a10ef61dd40d786d90da607ec848853e82c74d049e081a7042e294433e8a5901be17942f185e10f3a1e4c3cd8a6503aa27ac8ac842707ce439c332855114be06442b2856303f604b42c88a5b09ce058c0b2938504ba04f49a690d91c29109e528867d14b2109c24c888a884f16343328fff0b923fda0eaca65042e294433e80df0bc21e743cd80b7017a075433292911f8206bc0fd8ec12122109c79b5291842e294406f85e125224a9c848841f1e6f4e2c7e441a794a219f452c80a714c2084424e93c9279627ac9e38f3710ea21fc8768823034e0eec82c41a78f261e343bb86d9079a296c0a081a6a797294406f85e10f3a1e6c10980b7017a07549e581af07ba07ec76091eaa7974e0c3c9878d0eee1b4c84390fd27094f265308a6514a219f452c849d0422029c33285810b8221d441e846a85b31e4c3c685670b120b620d3c1a703a606a29e3c7930f1a159c2bf82d8a78b00a411753c1814e4d04528867d14b24f141dd93c107d227ac10183f5104221ec3ed8f3714c24984369838ca4c3319c9b192609e6f12742e08f370afe1b6452d53c594a2029c9a0807b0f261e349e089eb04060f341fa882110361f6c44393c526b21ddc3bd86d924c3159c9308a5aa78b19942c6876506a606a29e1c5670ef54f0606f8213016e02f40ea83829e6f12742e08f370ace319c53241d58f3a1e6c84792a703f647ac0c08253003505d638788af0fa205c60ba81d502e14b9e97385c6a77f07640d153bda1ae297a9a0c32326814eee21180e706154ee69d8805b0cfa35729dbc5430a8213fc29853af83121b8a93ad09919f5249e49391df893a24ba7ebd07b1fb21a1c7eb4ec180ae0972160d3af05813a4610491de9b87142c20248259d82370c1a58e90818b490401580c524821e743cd802b104a49d216dced505b6350a463c287118d4ed60c883b8a76700dc9c453b180b6096a64acc9504d632a275ec0571d790b0673a82c11a954ebe16d82c31a694eb62638cac985708246154e6f9daa0b0c7375391841219829b1c7930f1a4d8a3d8c1ed27220c2a0bfc17f0f614ea602c852b08490e7e1cf833ca1fb082c37681570b8e21dc416c7cf101a22a49d444278cfa1e743cd842721fa004441653a99c0a05bc1a5870aa74f4ea49d353ab896a4d9203dc32300f54ea634586891c9d4e9e72086871c7d4e8e10984b702294e7e09f86c706b94e5610b84b6a19f1e343cb863b219d4e063008296a6fb1b0c385525f8a72101291ec209092e47f2903c04f009a0dfa8cac20b0b8d01ee304807b0c024e52867c6050e6103160d780c4a1870a34999482d80b247ac861830a8fe31fc441690ce9d7b0dbc12e4e9d8cca2ba2427c84f0d124e7a427cee10d163b5203dc60100f5106e2e4877485b3465452d407b85b2182442783bb0bc6178420d805f00f60a0474e8ee11cc61a2476981071a923af421a923d0cfe11e4903523d8cd619f441888391086208c1fa81d7041226c422d84729d7b1a24769916d1d7a1854024826100be26bc18d8209247a091274ec2d90c12106c427807b05020eec2f185e10d0e1a2c7328ed522da041c75f8d4b26fa18c474e867f08f2497c9224e9d9daa45b475f86051dca0a040858103077619f49a68e9d13762bc4104840f23fa2c04585937b8a66491274ec3bb0bca1e743cd838126f64e044d58e9d065a0d2c4d68dcd055a0e8c8539248a6fb0124130805f135e0c6c1048cfb247b0fd43f8881d105a1f3c8da90ce80f7294433e807b0d121a1c769916d02163af49c588e3269a238c3ce879b0f2e0e0c8bb8165258242c41bf83a3118501ee2f1879d0f363b843458ed5021600c4471807a8837178c2f0841b0d121a1c769923d05264e3475e93a30c0a3b8c9be867f08f23b2422b845b1db6426c9d2c50b23d94df633e82490d120eec1c3937b1362103c4da853726d626e29bdc20907ea47f440e937d0f9e20340b7834b027e4dea9d1c23f0d0e0eec18d8ab7049218147718ac7135e08240ab83f5103a1f3c406816f06960d829c6c47d00b6108a91ed23d07194e2604b81af019948f620d8687195218141dd93850f1a1a1c4458a510cfa1a243c9820900da4e348fe93531b9629843ba85a12479222e1938a5688373b84655868b04ea3b549d1841b0cfa11f49c4936088370a4c11f8cab1dc20eec2f185f30bc219fc124824b1aba3afc9c48047158e0e1c30887050c6e26bc44582090f560fd420d881d101a4b5a9d1cee1195609d42f08a5114ae19f49c48631083e108c8438535273b0024202484fa74a) (q (ReplayFast.packedGroup 6 0xd3c1a68c108867178433e918b0f2e26bc02f91ef02620564563883915c10e460ea85e702c60a84062807900f60e44252925f086518b645d881a8867179c062816303aa0a8414085e10c5a4e6c4dd84330cfa4d348c5863100be1e5c1c38839136a1bac41a917c8c5b179c062807b02c60754150886b070e178433e918b05024d341c8805f0f2e20e433e862d0d0e18c45788b0102b2103c7489013079e0f341de85c9161e28543ff8ad88c5b19f410488a315e22c040ac917d0c5a05ca451c8a3069e0d340ba48a38cfa082485c8ec115d921ae2f380c500f6058c0ea82a10722085c03c85e30bc21e3433f84b50ca3370c2eb439180be21ac1c086510cfa220c1c889b926d61e4c3c683bb079e46244de4391872222e43c9878d07760f3c8c48b0c90d717843cb86510cfa462c4358883893212b4577486b850219449a6886b137626e431882110f6a1bb437589ab107226d2435c05f04120e44585863121722bfc41c8acf0dda055c85b48398502179c960816506fe04cc46182ad0dc5194618d805f27362afc2568391a6d60d3487c42a18bce058c86785e7018a058c0ea826100f608ac3358601052208fc43589af15ce3f5c104831b020e2adc41c830504921a1c56388a3183e360479186ed101620344f1881911061f941fa865107221fdc150486b8bce058c03d822b0c020a4406281d504c2178c2f08fd7020e45b443584b50cfe0bec41c86870c623f24578840f26f62c02435d07b04560a4402f8261063620e43188ac113762c2c12491ef02ae2b4241cc5e30be63f946bf908d0fca1fdc692845b1e423f3c182924c8ff3025c04d8c9f2752121a3adc49d02611afe3ad87571fc5177e3328b0288674e6c33e89b083ab179c0628433091e07542ef935503ca0c6c3fc8ab683ab10cc24785e7018a075433e80df0bbe109a209d2b70a8507562f3807b02c608ac86c85e7018a178c2f0867f275601ec0b188390866123c3c9828303aa4d5491082130d7e0e0412f8011056a104a35fc4330bce03142f185e10cfe01ec0b1848f03aa4d540f1847908fa4eac3cb93970c62181435f8db5206a11649db90508d7f179c06285e30bc219fc9d586be9073179c0b1807b04564e023fcc67d084d1afe18d86be8867179c062816300f604449b284330ff212642568aef0cfa1fee18d8abe8ff32b9424e8add0cfa4d8235fc7930f1a2afc332936b15860eec3bb462d8fa620e22efc07b02c60314219c60103a9104e18d8413157d075618d81d48487142c80c41d584560a4c07782610bc617cc2f08243271a473c2198ba3156e177c0ea44338bc6473c2f0938d047e17cc18284330bbf1a1c2ef8023045e1f943fb862d1e5600dc202850b08ae3cca316c87d0c0a429481b83531c69177e65f8cf710fa1fdc3f2822f0052429464744338bc6473c10d85f30c5a237421988ab19e6344c67c86530c2221f43fc87fb0f5e177c30286370d7e345a316c5e3239e07562f981d50c0a429421acd1706a632420eac023045e1f943fb843510fa075221ad035085a402a219c023045e1f943f487f70f7e01c40238f2710fa402a121c0ef0bc617843c99365048619fc5d18abf01c204540f082130827280c10891fd07760f041db8ab4848708ac14982610bc617cc33e824b060a357412190471a06404c208c02313d210b402388b4850b05941be40c580f6058c0628284851b4b1c56442858646180414286870bc240947c5867d231621ac9d08cc105f609842f98413051a42343f2909909763c142089010851b1a1c7c5867d10d60a32209c6871f1619f443582fb04c20c14797428d89763682142d0251f1619f443593a100be09842f9866b082618a414682850d1a225c4198433086a42643f2822f004e360221acf8b0cfa21ac9d08cc105f6104425d8f06882717848128f8b0cfa462c43593a119820bec02f82610c0a10d414084bb1b46411c783901313c618b42099159a6561f92884c01300f910d67c5867d10d64e843c6866b0f2e1cc45bf86310d1a10d440bc8171139104620984110489409619186011f1619f443593a105f6098411585f305260c1481286871e5f12ec6d08f2f211a442469250258cfa08ac149824b1aba12ec66ecd03208e10b48094cc1865224f2455ccc1060a32e2451c9af258e2b1a435ccdd15ba128449d47ff8f261e343a9c3dd0ef5090e3438d011e5e008c11787e50fee21f48739024818b0c8c3a9816300f63e2c12180c4816b185405a40c5805617943c98797018a01f492080130096092c0b0928d23d6061419d83b484873e2c33e84bb05020a349d08f8b0cfa337417d802b04c217942f9879d0f261e6c062807d248200fc009804b009a4a348f588a3030a0ed49d38029045e1f9484c833b06be0e041218b7f0c623c123a9cf8b0cfa12ec9d08f8b0cfa33740b1807b045617943ff8297051e18a42ff863b04922dfc52886ed1c1e1d4c01988aa8fff058c03d886b22b11d4e3c9878d0cd61ddc56d86c31ff2311c82587090ea61ffa8acc22b21b31804149486b845621ac7c58f3784920e1a66ec4b1093224f2528c329126d21ae2f287930f1a18ec1c0829326e6181401b88ab0eee47a495f906b26e10e7e097839e82c70c8c0b147d984060f541fa4163864e058a213c10d272a04420b1d34102c61f645308a5101be085c0899355270a) (ReplayFast.packedGroup 6 0x8442e387970cf605f425f807b0cee15a414688cd14a221fc4118cc102ae48f49bb83bb06521e4c3c692a9027e0f3456d93690c56243a466ccc10702232c20f8941081e3f12146c2fb00822e8c10885c710ee22a433e817d0cee19ec03d879716fe18c49a48a51049215040b2828d06fd232e1248381050901060208ae4914704ec439c3cd16f5218e06f82490526445c84b810d0016078c8f5833106fd1d6e3bb8ad28d330ca44a04041808226ba327c3bb026e21e4451813f2556084c0c281cb1596168c56945698652232a020c0410ad201ec9d084a9251a082c2e3887f104619dc33d8ac702ae4ddc9b585f107761e4c3c692ab027604fc5748a0915be18ae36688628ad305f433b867b00f61e5c124838106f208a425485f1066246e456a4041841619f446d862b25760104247868b093a2bb46608af11592017c06f9349022a22bc458821310f61f444118a0b22de05bc0cd9058808318ac46d92bb04164ddc0208b7f0c5e4daa020c62b0416171c43b88a911b64aec8f7817d04c219f417d866b0c9e03bc02087bb26d642642b488bb16d64d222b4c20b0ad22b32327d0fd14a118be09b83bb079e0ef486c813f161e2b6410981850396168c57d462b8a3a236c105817d04c219f417d866b0c5603bc56384a915ce055c45d81310dda171c9bb804510ee008445480710e1a49d43dd462b841616bc5bf8cc114a21bb43ad849d02ae171c45d937710ee21cc10e80b5008a00844548843110231dc238807126921c2c34c864f119a1eec317862b0fbd236e105817d0cee19ec03d87970492236c2548ae7270e17c495b856915c14ade0b2837f06620ef456a524fa22e0432926c86b141d47f611486b70be10a36660849d0652232c9b58331077a24e2020c20b257647bc9bb802100e201040238045051945961248870a26b22ec098924f2691234646885f091c323842f8512791be17c252fc1b1019922e645c81a691ab1ab4398473b805601fa0bec32702fa1cec434c53909c11cee0be9385111619f4843863109c214cc89344e180f6100a0bec32705f6222c5d1938500f619f43c9878d14c2296446a873b14c605f4367923d07760f341e789eb10c629920bed38505f62e8c53082090b8e21cc434807b11aa4d0452d84e1270614f433b816514be05f41dd91fc94bf19dc33d867d0f2e4ee4211934d06fe004419882b68e7708242e3887711521e4c3c6866b0c6210cc9c3870f0eae1cea0adc6f102b61e4c3cb8861101a493239dc3bb0d761ddc53245698b8e21dc4548159257a0d449bb454f841604f48b2914a89c319f452c849d0412055c9b7417d8f2e059496084c30d6e13841bf8a5f226a15a452a873b02fa153a893ca5d224e4a46375885f2675136e26d8542a4c304fc930528d844e08949a64aed84161a2c24e8af121722bb2930c6c702e94936290926709860cac35c46ab8d561b7a465c8cb0be1235646a91249e471bac3864e6f9e46251215ec2bd1cdd47a6207901ea39f03b40fd51b9877a4daa8c8c581127b0f3c8df4497927a125c49d5189827e13f28bcc3dd0eed45b604e82b4a2cf2d643638b4ea24f29645318ac514b9436609d8a1521fa2812867c13f13ed0af616a82bc9e631b0c3648b2a857b3cc415e8ed49e433c843874b1382ae2c4a85bc737072d420e1e983f49b4322a44438da090b7161c09f86c9204a13f442d88c0a04b161c36487649b431b0c6d04f058d863c12808c87f079e45e265bc27104c632da805c05f23dd220e95583cf0d8618b2248c88309213f3e280853089232b942488adc9f171e5c9c6825f00ae14c2769cf8b1da53c162c0820b087b449c3c0843c9da73b4c1318f049f9346e48b34f8b84e209ac72f4e6384ea09a41378e629e674aac364813f0b0e207442b84fc8583420c1604f2f8b0e11aa795c2090b02464495549a9863226a2791c319157d3c8646e8764982b24f42488944864b2fec3854321a2ca170218bc321064a0c7c18b8934864b0c8448e8315123d0c86192832118293c1e0b2837e9d830a2c412842d034d3a6e0ad85209d2b04ec9af47dd8fba170267cc249052122e613a826f1171289651f90fd14490a2e14588b9917233e47714dcb99de3b5c6e3834b1d292e1e5c38070834f069c9d64da18ebe1e043854d7f8c624d4268dc68d26961c3a681c051090d33e61a583531d351fc65658533159910ce2568432816b1fc405a4cf78276321a661c18926fe0ed265fc213193d1f363e68172991f16141ea917a90c7168c3bc484582ae103c378852310c6219c42287d32042075c0b94c1f802e060c68d4ba389522afc572867d09322bba562c15913c5226e0ec889a95832b0413a827119491eb63de87ac95833b4c1378d00854318c410882a093c7103c375852291bb221c45348bb84164b2a45cc28b1b952096661882491570a4c1248387052d228e1de8ac490f30f34502486b879a4daa41cc1dd08e920d65678ac9093a4daa3fcc631046d198e1918f8a886718c4150407b864601ea1c8d0a702cd0a8643c85c6851b171c43b8873101a210c23a828d15e10756104813b079a198c0b84163825e07ea062c0e10ff101ee0ea85e7018a058c03d82a105020e4418d8ab70cfa4d3456e883515ca1274219483585024d3403c925f0cfa17848c5879715ce0e1c4d7820900be20e457081591d22))))) (q (q (q (ReplayFast.packedGroup 6 0xc82503c65705650a360ac86eb051926c6375815917f61c324a0c6c31a35136e26d853091c3056474848df8646010246dd2c5161120b60ab86ed1059219e2bf886691ab211c41048d1996609bc72f48cd8c3e4e3224bc4af092d22d66e581a7085620922b4c2030ad1228e1128223051d21ce2f585ed0cfd10f610492a90b0e0f3c21e881b0f02221c895486982760f34422c1ff1089218e09e820907aa162c422c3f5103a20843e787db10c50c960ab86ed064920d66478b0a8e170f341de8a068db71bb421e45df879e3c122a7c1f3022913860f98112887b4aac361933c80f7082c2e3914d22690106020807b273503163618665266a1c2203dc0c510d201ec06287930f1a138421e85a30daa1dd227dc823255510f602087fb041612a42e3887f10464aac41a407b80821fec03d804124c6082c062813b0952171c43b87cf0a6a21140ac816e80f7010493187fb00f618aa0d0c179078a444203dd14b10ea43b443b88570afe04f4105804105b203142ef807b0f3a1e4c3cd878d0f2e48642a7886700be07640ab8159077606844398845014e0e0485f82852442044489f938d2582130c8fe84fb0cae1aec1db870b07922042219d1630b8503162ef80410f3a1e3436d85eb0bda17bc33f80e105b210cc10b84b50bae0454089807700f20314066859f21ea14fa219c041272e1fec105843d0db619ac2a188a3106a199421948a38f261e342d186d10ee910f6020843d272d21ce18d8ab28fe300cc0a346db8bbe01043c687f1272e1b6c10988730a66167c2eb9361096a18c4422862f06362ae2439c0410ff6082c02093970db61fc443985a30416228c633487380824e5c41a86c310e51b6e03d87f1116a010493181ff272e04ec36d93630d7614cc60888448db7498c9cb83e90db620d436183d70cca401a45ac041272e10f43fd48af844a08a41bc443d8082498c0ff843d11471aec439c04126c212a431892e6886710cc9b0443d8082498c0ff843d106a04ec43883bb0b06219a438c7930f1a1dda21ec3d70879219e0ff85c310ee21d43e790ed10c74efc0b7443d8b0a1b0c21e484586362af241ac31b1585204618d8ab48fe30104315807b0dbe429402093970d8e04fc03d93610c6239443abc6170c791c2e020831b0f1a1e4c3bb8ac28d330554318864f804622d44f4462b86362aea2efc0410cc5137e33c8c7c82fb1b04385415b903a20241ac4041808221a433d807b02fa0104315863d251a19f427084df02b626bc31889b10eae26f42998665083e47a44da44df8cee19ec33e879315ce2bc44708757161e4ae42ef85330b3e107c580840f203615d458384df1b21177e5878a1507aa15442c687f1160d056e276867b0c7a4a340ad88110a66167c3ab867d0c62085c3c685d7094a19ac32786990cfa09249a690ab251a1e5c2ef9125206a41444318459020e36d2408c67d0cd614cc3ab84a50c621a6450785df1606411c2c685c920a1056e33d863d251a1e5c10491250eae2ba42998ae102b22044563815b103a4aa2408c86300be0f3c74847f18b2243847ff819107cd1d6e85a8c9a8eaf4bac9b1464f894a18c432786998dd618bc9a7866515e5193e3f885df1afd18ae9b98b7f274218c433e8cc1008218ac9b4862f0a661a62317d291158918ae31887930f1a1b1c930870f00d222c4411820925560fd456d83bb079a1dec2d0890e85430824451415b9152056c35d92bc851b04fc3638324808305f403d8041051a31744dc82a10cf619dc893867d15de1e5c3158aff083e0564207862f00be01e43278845159d193e124838106f2425c3568ea31d220d3c7e5462f82b2082433e8aef0c9e2b3c378937510ce204441187d324ce0fd41a18c9a8c57237c33e8797119614d42718acf02ae18ac02f80790dc63a441dd814b03aa284c9bc88348c572be410480df0cfa4e8c509813d10e515a61e683f4854326e458586310cf618f433e8677224e1e5c10482a10ad2218c57f805f21710a861048acf02ae1d5c45788a511621f444058823193638141a183f4851b0a3494682fb00822e8c0be86770cf619f403d8797054218ac10885c710ee2184317875b00f226c446891d3136a14d427186e3029621ac9b589870776084c41ac0b70306071a3adc67d01be4e8c43589868c5f08442e38877106619dc33d867d0f1a1e5c468862f0eb6017c4d889ab136a09241c0917d06f218a446a475b9356193e06f824907020a3c438924e8c5f232c4d5462b85420a3494680df05f62e8c0be86770cf619f403d820b0b8e21dc3e7862b02ae17c48f78c9b00be4e8c3178e95249a1b3c0ad462f8cfa037c9d185351d2918ae10585c710fe208c94680df0cfa4494315864f0c5e4e8a327c87926d518be02f936b0c9e43e2315c0df0cee1e5c1248381269a0df4438837902a20cc4634900b02190a8614682fb00822e8c0be86770cf619f403d87970422171c43b883311520a843158757137518ae31e88d11356218c2b489b11376017c4da863122f90a8617d8041174608442e3887711520a3433e862b05424dac0ab93770c5e1d5e31893488c5701ec33e867b0cee0a3494685f10c7a05f43cb85690a810a8610885c710ee22a43c9878d0cd62b4441a863105420eec38786bb0eae1d6a2b4c24910c605948c5837f23fa4b02146d3730cfa0ca402082fb1746) (ReplayFast.packedGroup 6 0xa5c1b7829286670f0c1ea891282eb0ca495f878d005e0ccc5818175091e08542eb8567236632cc83291e90d12220a8f5c6c3041a4aa499692bca2df10349604175866600bc46f92bf160605d4194802f20ca47a433584db115945461a68e42915b1b0c38788ad111219943464e5f8526397c8af511181320bc283dc8a526f9233e18d895089b718c47e243338652449c467843b005e32cc95d88df0f2e454406180bb0bbe0f7c83d81610666423c1bd911105e208cc26d507b805e4aec893894b20f601ea467c32911be4afc0178cb32576449c1c387930bbe0f7c3c688cf077a4f0c8bd48cf87be02ec061879d0f261e6c3c6831b20de233c0c2922322de47ac915877b037642c22efc5df23d14afe1949151805e029c659831b22a146461089190a2bf1e743cd916322be097a95dc02f20c94ade99387f0a52315a4946c31b122149d609984e8a4c3164c3ba524f805601f2926c3cf079a246a923c1e10bad48f62d585d692970c6c4a5521983fe04ec9b651e98636256a8a8c91102760a840ec8bfaa29b24448058952a16b0ca418d895296070ca45814fc58636253a659c329063623da581c31b12ad2ace34582369283002498c450f839a143c0e3460f80f2370a2acc79d0f3604ac0b1450d9c923b6c1a38fb089b71e4c3c683df0ef61ddc2d186de805f183c26d802f1626323c97c41758f261e342d08558805f143426d88df0c1e05d41098941156612dc01749418c1e143425b84e08a1b237c0ba80e12252123c4a090b50a1a0c6c9b583cf1391250646f84db0c1e05d4659815101c244a4247805f0cd62c0c8f7850d128132ce1098fc50f3a32ca4a0cb010c622502286c8df07be14324a0d1e9229a2502581c8df02ea0384894848f0426183c7e284db00be1e7458191ef02a232ce9148c9e956701e417982f9156632ca7c5c2a9014932ce3ce879b229628648a8417582ea183c5898c8f25f2136a5d1c18d275d2ace7e2879705e6195c154839d156632ca589c21701c212d40894ab385020e1c50fd08f06fd05d650f8175216a27041088631095a171c43f8823162614341dd8ab2962708445d183f482eb136c50f805f02ea14341dd8b1303aa2872661c37b05020dfa589d3870d162aca50cc09f229514363c9878d0eee14343bd417589b6287c46f860f00be2c4c0ba802f05f20eec50c402f805e0a1c7eb4175960247a431886c302ea04ec50e4a19a70e0c6c8bd84ad1642161450c4b1389b6183c02f88df0f2e123c081810b19860a1c13e8541050a2e8c748938706362c4a661c79d0f360bcc17c83bb07ca0e8c6614a1f89b6017c7c581d5143d330e0fd81511d2132ce659867f0c420a42307c4db11be183c11992f88c1f136c46f80b900ee486466181eb0452183c3cb837b15920a42307c4db11be02e4661822903d61e5c140860e845308a409786e29987237c26d80b9020a03fc0838cc305d6486406080790f3a1e4c3cd878d03f6491c91e85d7070e05941b5853f077216741f2523d89b601e446f80b924321e7407f879b020a07ec91e924788760a448479162a47b1e7426d80ff0f3604140fd92378a8205941c34cc385e2330c11386e2a4332fc426d4cc38f3a1e4c3cd82f11986452a68dc6311a350d860ab8360a3fb0c6c5944ff79fee1a1c7fa51eb85d245bc1b48292a3d30c6c599513b8cca44ea8dccee50faf1f5c6e65111a45644448a5517d8d5a0cea643c0e1090d277e4ef8c86a2df1e4c17583b52295433601190cca2c7015c564514d86361994599514b8cae0ae289ad075052544ae2ff8756a24f18043ab511b842603040865111802e0cf287ec61f083d42260f19366991f17846474cf7a6d62c02328c01500220024127908f00b9136e46f878d09b6085c67b91e30ca13e3e1a18f8e9aff3f0c704834b1f0d33de26d84b511be33dc6bf85e30cae45ac1794f8b8636271a4e0c31b138133de91788de93bf33dc0a089de89b7237c3cb85410a86136c05c90fd0cea03848888f8b0a9e121c29884d908993e2e88890fd0cf242242a185410a024b041c38f8b051d444687e86792112237c26d80b9017e150c2a0847d275210742928ab522d20a4c14b82251592006c1b48513026943f684484db1afe43662f1916aa113237c84484db8a86150446f87970222136c17986571afe038423e810d03c63f3a85cc2a907c9136e46f8fc50222150411984b702221e5c070847d021a078c26d84dea16b0c6c4e24b3582b2055c59a433382c20cca514c3bd079a0f3c514454f83c6153a844c23322d540d617982f907b20ae2805c15905413f16113822305e535fe33f8cb31afd3c1618d8a189d470c6c58c41a9879a15a491b81a89cbf185c6bfc6210525330618d8b1e943f0c6c50f4cb38f3a1e4c3cd878d1c161d5c647c5e30cfd287618d8a1c956745ec82c8567103a319c4548ab298fb1b646334c11879e4c425fdc203079a15a491b819e97470c6c598c3cd079e2882564c79d0f261e6c3c68ac8961319542254b0781c212da581c31b16612c0618d8b1c95e71ab488d4af1812e02540fd4aed80aa108a41cc6eb081e20e42914a5f812e297a570c4c30a412b6632b82b495ab0cb49334ad1821a037c16c4acd813e07ea564d13f04bd2af619e837e957305044ca4ab583c2491a559c6bb0e1d13860f184e094a3422497843218afe)) (q (ReplayFast.packedGroup 6 0x1b3436984dea7a30fb437c879ea79f1b943cb8367047e0c42021c0a300854f3602d93cca673003499c5069a0d2097a6b9cd47069235ca9e6c62508454f2e57486c315cd4f261d292848d531aa418653c78d620ce28b3d1670d921b0c5a64d6985d6032a359cf7d1ed6116c6b446af8d661abc3cf53c381c60c3a354c0e3056d1a9e35486a70f3d4f061419148a77f1d0c1dc475d8e6a15cc3ae53b9828605148ab4397a53e0e5a9dbd1890f0a1c3286dc211095a436a37ac6f50de617c29d8c3f903ba20743e79286a75f159c2eb53ad898249923e3c66d09421a4207dc20d0f8e03ea9d5c32907f14a1e1039286a7431e843ba46938f0a1a4a69cc20f0966171a68ccd19069634e29cfc52d00b21092467c329119d4da69b48a80a72b382c31e538da70219127e2c3291f89247e194831b123d4e2e20b83110cfa43f29c3d2f30036455c0278310a3d70ca44984ef784c63bda44ec2250625225e8f58a8a80ab015421048398cda18c43498897113a218441c48dd91ba1d7a41cc84710714e06147861d0c794de61949378a6ff0c8c9d0537b87960ef456b5379864624fa9b8c6310e194dbe1e583cf15d14db62f58aeca10b3d448428e78a3d72a0c54491eb12494da63188a9aa54300ec20248158cb2111a402c3270cda1264349439b8b461df218acb9f05e10bfe8358f588537084486d41d3862a0efc14d866f03a60bfc0eb81db2541074e4028803102a20641cd81d307ed46968d283f2a6cf186c320536585064cca9afc26f21194d660ed847293db0c6c4f652d58c2e308a95ec199033a379a73ece871d0210a473e51d9864e4af2839c6350d2939ae095907285830b047354f358cae4b52465c7a31e691bee37c88ca8ce719cc8ec44e38df6138a846c5fb21190a163818284a6ab18949d8529787ba4a5a031c4ed00c510561fd8414a6a318849dc510788fa3572842c2671dd135e623084531af1420610b85d69e4b0034009807e859b0b347924e6ba102441c84282c71ad936d630b8d558c02190269ec0311b8534d608382f884ef09dc3fa881c859b0b3469e4c758caa111a171cee118ea36d2166c2e3059a0b7c69a4d3d9cd634f41648d549cd70b84735534389522a1a775ced31dd50056007801500fd4c8630b867e995f08246574a69864e29a298cc21726413d8e7bd84291ec545fe0b99103a2fe0fc25aec5770b062d72515c4a514552ef62548bbc9dd73a047b982671dd533c6678903d201a10b467e4a2b892628aa862c217096a440a784c0df021932de98c8cb704e6099478442598c420962657d34307f121f632990c510f9325664a8caea69f46941fc534b8a02102296ac62125a94d1630b86030c81441e84082c921093c2e0ab8321840a04f41904e6b859e0b8c7354c9799a609cc7444c6f98de0b3c1708c96997332e47858ee104ca344a65cd1071956099c65c510784e6441a30fc61f08fa19fa9a1d1810d1d4cf64fe83d114c14cee52b83d113e54cd68d283f6a65b01b40b9532ba6d62982278c20909e14c6665a8ca704ce3432639cd4904ca353a636cc6d04ce31ca731cd4904da34ca65bcedb04da398264ace63196e3252988c31b14d54b9e2858778a5973b241368e5ca20f39941368ee09ddf17e482b4cd18c42096a657ceef19a232bc64c4eef9dde441c72b4eef84e6099477752bf801a4d0a657c27304ce32ba65eccd319320b2465e4f199eea0b2478c51e78b0608148f352bd863629ba95dc5310a7929a618d8a68a52327f41e08a7a91d3129425488e8a4eb19d48718c869e6b16742eb4c6f98de0b246354c75858e3cd226bcc7509ae32aa56cc30515b1368e35b927485b70b6c16a8da305a60b6a911ce8105c2359a82dd05b24453c6e7438f1b05923e02020c2c100813c5673e82c91e29416e82d8f1d058a3a22789cf13059e3d7a82ec2cb20ba3c72911cf131ebe0b2473d45478a8e46828cecd8108aa3f427e7c5431f9e1502192c13d03fe0c92792cd891e4a0b1c75a417582ea0fe28c4c6310d254536108820913a544c610482031319436e8ce90da910b22142e04f218422467a50cc2a501720bca4cbc2110412080c4ca44dd8a8613742a048ad854606141ec83b68f370a8c1ed82f08db71e4c0c4855907711a661048203132d091e1e782470ad118b632a8479088d177e3ce879b0cae0ae450c809d03f5165e70281d90731136e2cb877485df1b0c0ba92aa848f16343164175a65a1c3a024c049048d00be194878d11be1a640ba802f0f26136c1ef85df1606085494985a1039a073c3bc8515030228640a5823105dd177e01788df0d32419426d878d19660f7c3c984a90ef6082c2e3887710ae159c2d188cf0d8e462226dc02f11be1a6426d83bb07b241948f486c30cd641bc39b85df0ebe1a1c34488ac8bbf1b0c45e88a92445136e0ba8699005e41942ef8b031ece47a436d906f078e47a48a686c30cca15d426d8f208db705d434c802f20ca177c581821519661b6c4a58793030a44c41da81c70b3e0cbc915c03b0295177e2ef8cb2a29b0c6c4aa46db8db647a234cc329005e237c130922b251a32cc83282bb25220c6c95d881d101222a48a6853312a21b1c9cf82a103aa1a6438752bb960612a49b5522b879a4a32911c4db0e1d46be33292f094a329448ff494b8652252a489c595235d06a609d81a89107) (ReplayFast.packedGroup 6 0xd24742529f83d6078c0e5506781d6419a94cd29f21ad484e8f692a1039122162548665110947ae8459268a1bb437418743978e6e0e5a8e7c4a526853a7e7118eb506a6401a6decdbd069e381a6dece9f1b9e0d146de4e9f86860d4474f511187ca0be2528c3c914a141ae40c87812531417635784e89f170f648ae4a75831a3e2a2e2c9f30b8a29d27fbc49d14fd3ebe1e192f0947b15ac2c1857b1479389632d83a50571353e957844a9a6734cc1318e249a67353c1388d329f5b16042bd8a9c9f5718049b34fa780a245da34fc69f06fd3e9657891ce9f43237c16b4f93864e3e4a7ced225042607ec08980b7211d3e569348b091f292f662f18bd89f2b42ac1864f93865223ca783c6cd0da617c277bc21702253aae19391ea96ff0c8c5bf4e97a4d242aa67dd06b1fed0ed63c9830c85870ad4158829f8cb60ed2000c2c305fa193467d8001053d397672e827104c63bfa72ecec904d63972266c5ed099938961358d489c07038406d844a9123224472c826b1d5522461388ef68f9b444417c447382b21f3497242d781be0c42048c0910809035e3758159094219b406b84731826148215fc3bb1ab60afc82e42d18776224416882d69123224474482dd1ad924767018e25123a01b447a4e2580d601a44cd4e0394ae24ec03389ae9bfb1c0c7834dfb9e8a0d1c6fa4cd785561d2c1dc44cd854e22821ffc04707fe1eac3d484cd26051006200930296d7396c41d8b6a8aaf19642ab844c88ef11dc9e647eb808645cc22445198bd6179431e406388c61fac03185192541018e23180630fd6380c7cb8e008a33434c28c86011f611fae031845b08c61fac66b90a50a1638023f5c46300c61a046fd8461214a37fc7008dbd05c210443f580ef1cb611b49774dfb80c6118422d84631bfa37ec5c68fa7262e37fa6fdcdfb262e3e626fecf9f262e37f25c6d34708ee101c004800b171a108a031c0631d2e14443408e249d2f142c0314e2588c63a641a98fb480c7018c058c00d0809018e9f88e2500be2f0409b846108b6118c05380631f2a3e5c7c98403261610140588fa51d2e3e727cac06327e2389409b845b08c6029c02f8bc11f2a3e4c3148403261610140588fac80c74fc4712805f178204dc22d8463014e3e4c7d08fad1f2a18a40314fa19c4a04dc230845b014e3e5c7d084030c0a3a5c7d584f31f493a5e2f18bc1268e1014005800308963ebc2368e969f43017c5e08f9d00c7100c985806308093e4e5e084e70a4a3e4c7ca8cd91f423e5e30086a49f2b44f47d84f9389ce14747c98cd91f2e3a627c9ce931f263e527cbcf991f271fac9814e979d2e3e5c3f58e5a9c4b116c2318cd699b3154c2744cd78806491420285e319b6335c00580031c5633626fcc349069e0d4c6fc4e079c0e0d1c1a68f929c0f38941a08e06a31b092418850bf8dd64dc285ec2b101ca4f527c3c5e30bda1b82208c2730821389e19383291265349617e8d2498b30cb47c34c55a53e0e523e2c7c50d4d16ee2dd921298971ac419f4c3f8652128499a4c3581664cda386c17907291bf637e85f083af059438190bf06fe09241c640fd8426072a07bc0f703ae03f2349c81d103e22a444486930e192766254849313b12db65b38b6d04d22f1242ac5c309fa215443a4c1782f615e499b43998f020e62602c34b1d152f762f085eb0dc1165e1e38596959b0ac404e8acc972709946634b7982e2082492148c58c7218ec2f84391872207ea31fc5e90bc618fa44ec5e1084920a62f485e30c791fbe113889c82c70fb40ae81630eb71be41bd469782b21d6c79142458fde0912321c723231916e68538e2689970824106890689734af468e819b1ac507a60f4868117b907a60f48829186a16dc2de8c5508a612dc61f41e9972607a45bc84cb25f60d4c62c41e983d230d40fcc5b90b7a111c22485e3217907a60f48c590bfa2e4c0fc826f180907e604583fd118a009c60b821b045e1f943d48643099507a602f8b9303f216dc0f485bd021a1a5c61a8455097230fa462c5bb0b7a011402388c4982f315416a8c048c87047408d8c170c86312a6d0c3f5103a368440d520f823a13cc34d84d4a2b317e413989e9241e3e8a83dd159045d165e19686ed0e6e41ec40588130b2d43769aa80eb279934e669c90dd27551b5e0c382150b2a072a0b7c13f041605ba367c6d70d9e17c29f9c3ef0cf61e7a0c7c213018207320c5c18f03152e465c893f2a7ff14442a153fd8bfe18f29fdc00f0bce101a222c7450be211142b14b918a222e429fac19123ae450c9fa53f987ca16b497053f783224fd63a683b4a7e74c2c5c853f18bca100a9f7c665169d062e0c5801aa4bb1214243879324b9475e0c891d68e8b1d143a485f0a7cb0384245520d80761022050c0a10899302e07091289723302c5c84c07806248325c8d3e5180e11742308407006e2e429f6c0370136031a9f5c35317b54f9660393e5080e434c01e93e99776316e1a98be298171a94603cc070d0a1a2c605448389062bb2603c60118b61a2460344cf8b6216cc34d84cea7cf041464f53e598ca118422e8b95274a315a9f1c09501361fca9f0c53522794f7e2d885b3023a13429eec013049e0cda9edc01f00e11fae41787eb0cd227a284bc03d0c12425a9ecc58507aa38f243ec21f10f94f5e10891bea7ab281c5ba87f2a7a7))) (q (q (ReplayFast.packedGroup 6 0x2bbe0c58560893f04ac0b3449b85e60e8c17c4497892e127c56e4497892e126c5774dfb86a637ea46dcf151ec9176e46d85da893f127c57245dba58a3d4a26ac5db0c9213542a2844e9e4f4b845ba4f199b6a0c4215ec2bd1e31363e1a98e1a9aaf508c6dc4d3f8d620cea51dc49914750b1e69f8d571b1e0b1c7934d5785920b846ab4ebf8e8a158a69acd3505e60f941d28ebea86f0d341a78df49d7f1e7c3ba83eb07c939b669d8ea9033236fa69fcd3f1d7e0b3c736543597e20442a19c15d026950ae337831d2311480625691f89d1f12bc14d4df98702495a6e0c213254d34369228d0c9a0f37e47478dc09a0b130c2798d070b9234127fbd201124a2a1c9f28ff6a40312b424c892f27ca2a42433c13f079a219a87bc2ad031a48041874d15845650ac13782711a2941e61ce88c280af015c02981fa8d6f07b487b90790cea122a099c1330d6e3c3286ed35121ba4d52a18c02d215950be52589e4a85b027c0fd416d840605b274ec6691d3950ae7458f8304e63352224c44b089219642b05429860a452a3f1c1fb244a42b20f4c10501fe1f8c0fd405983d20162353c1e90d4d50460f494108e3f07a438f53c783d24f1a7d2c1e91f4941760f4905c9f3b07a47ce439183d20e42925c1e9249542be0f490ae959b07a45664c4b83d2312a9f9c1e927e516e60f485b882c707a40b14ca183d232829cac1e927292bc60f48af08d5f07a4357506983d241a29e8c1e927a105360f4814c9c1707a470546b183d21ac2951c1e925454a9e0f492a6825b07a4096524983d24922858c1e9216144fe0f4913e8eff07a43bf471983d21c62874c1e921d142a60f490a8a15b07a485650a783d2429a3cfc1e90f3d07ee0f481faa2a7080c1e091e122a51f8e0f481ab215907e60f48059084507a60fc87e303d1509e2598a908fbf17ac2f286408c2b18543ef541b8bd61b7a220c3810a8110563d5821d0ffa110420a4d258a160242044c089043e01146925359802e0ada928ccb3027e233a692d2511a49381e30e8e06a6530be417982ab07c9310e30e8640986318c431a89fe944b289452045bd8412506a2dbc15926b107e60fc85b70b7a12dc6184c3780124ca2618cc3708ba115c6184c37986e114462150c7880a100c00490c6a84b15ac2e147d78b2642022ecc7d706a61762a11cd2f06a6352a123c6c30cca091aa10c58127ad507e280913c9dcf3b9c72b82c91de150761a98df6a60b27a43f287e721321ebc7f7835f2609506e0ac8b7a9b2705ec6c954199e7a3ddc1a48e809abf34dc6af83491add49ee69b8e8508c63a22662c5110dbd326664c927b198903e62c180f8a6fb1bac9be5305a60a18daa0bcdf51bc60d246dd4d518bfe1b8202cc0591aa1424e0579092a3eb1b0c3af91f507e550561919334a82716042e15411a49207229ead22503914f0e051865d05694eae0c283dd01f93ade336832327a93a3e75b834b1d1d477e074801a8fab12a443544a18942477a20cc7d508310e9e1d383e4a7271d043bb527da6921bb49c950bba1ce475a21cc5750cda10e283fc66524f935363cb878d0e6122162c0888498eb0f7c0e7450580761412353c61d044a17fc38e90bb0d4e196c2f847078c621c1a1ccc81d10322034409839885a70b4c83f47eba1561fac63a93c29a3334646a642d5860a0106179804085a70b4c16a8db8980b301473b52d5829e0f928bfc20922fd07c60f781f098db117463641a1840a068218fc3d3063d36f61dd8dbc982f0f5460b4b9384c62e4a26dc74109b52dce2ff92d496db2dcc5b652758a224c2a265c21109953ba610693aa975f02647744b9197222eba61ecb9118792f565c88bd4971f2e445c74c4197223102617cb91185d30ee5c88c3a988f2e446235157a7f6455a3eec2050fb9457e93a93e4835308240d4464f84e6193a60dc21f18352d762c48b5c8c4318848af42238446089c78ccf191d01503e07087f29aa7166c0c742c59aa60b1469b520b8f46482a8c0c82107e1364e2bc927e98b30ef462c4c73a77e0f82636c45708c6364a347c68f23020fca635cc7318da31aaa06c539071930fe1068c3e8fdf03ac33e87eea5071e34941540b8bce1022a04c211233f12a48cf47798e821de2a03c4a923350e661cc8364845303841f681650e06330c64f8229012e044a42fc2150b3e072218fc31f07e5210e207884310be11d43c29374a80b3a5c9a654038cfa2c22a00c525082d2fbe7918bef25c91c7e389871f0f3d45568268da708b640a225cc4b922a9247e193891e94870f3c1e68a4292530ca41938928a7e312ac24988fe993708249218c9aa7ab19a499a4d398cd24692107c20f1a714dde109850e9dd30bac9e44e9b8de23a6a0d0c57f034131be5c98ee889af31bc26b53718df20df261ac17b0aee0f4461a47ad8c661982039c7ad00e54d9e10493aa9d37131474d535984164dda9a3c21301823c2299bcf111cf20b247a95059879e4162978c0df231910e64238837092610e49ac91a6987f19b461f52ef896e130495ec0e1091919ce2078672a10b475c2d440f9815e03e2731c20302f6068a3b0c7350ec107c60f8879e86f31be41bc4e0784fe0972024c6150091224644890848a9314f42a485309bf337e470347e182ae1f8493f4c739cc609cc6394fb59dbe0d1c7da4d739ae636ca79fcf3f1efe) (ReplayFast.packedGroup 6 0x123402193f716e928ee3d390d4924f0c6c5394241848228ec51944eb8bd613aa250c9270942509a7a5d1250621306e6b08f4b08b23d3a37ec6fd23b51a7634e8c1a982b37c474383471e810abe11382ae85a70b4c60a48db8646236a75bc4931d6d3c6e1918f1a8e170f2c3854a178796285a7fac2eb1fe930661818c18a4d712c4a15507f8aea41fa111c323044530d61918c34a2034bcc93544cd8bc6133241cc4991071416e191905a98f70c8c63d50f7a7f64402450d3fb11410b9619182e48d6b1ad4a5e40e381c643da3ebc7a30fad44fe2a985070bc6113400b85e509d11f8611f913e8bbb07fc3f04245843a09121ffc5dd07fd2dee1048b7a90fb0ff443e48058c6a20126e8c3531ba237c25afcb5f0b0e293aa72d2b116be28faa71c34d069e385a076c0ed03f55386903949c915f0dec457908ea9bf0bcca6d82b8a9bb0ea41784ce199c209bc75354db85e60e7417c44dd89ba475272cd0751cb113762a084dd2581476e45791daa9b315942838ebea9af45a4a6154d587b60ae266fcea11e8e09bc66f54d3825e07eaa68c18928cd533e4f9886b150d2d7e2c4858d16bd533634082f8a99714d420254c9866e138c19c4863955e268c54c886313f9531e5d18eeca7271df49c985a6a98b1b0c3844eed813e0ae265accb5199e3bb41328e84a6bb09bc76d51cd9c4a0bca89bd13726ba4732a61c681052d5306085810303f552fea5a94a68b7716ec3cf54b1847e2d9c0278ab500ad301609b8c049cb31a041494da1937252bca584cb1841231be1e78da08ab3156419b4b93972639e464e82691cb12e4e6378b9304de32c2a5ec3a10671297e004805714be4e243be4dd184ce3742730c0b7017a006a65ace61196a098c65354bb87423282a5cc0bd244937061f48dc107c552de1ea936aa96326bca5884a327ad52d61e68a08a9670a6c58554b18b0226f28eec15923b952be4de83d5130d52b657483d51411285e1e783cd142d279601b8a5e8adb2b945748ae30ada2792639cc7307d152ae2a087031f9d52a66c184631fc544fe5b3913ea94f4dac57249e593ca2b927becf7d07c55296367930a9dff09cc1328efea947062c2af54a18ad6160c4fd54798b0251e2a4fc3b7031234fc1d9549d87da423c00d81fb025e0dfaa4dcfeb03f502860c580a0a933338c7ef82731d51525e858943ca92b160c2bd89f6a9272a9c2bb89fca8f316344fe52cb87d607ea80fc36b02cd356616482e11ab1344e28886dc99e7423c1c54ca3a596328a66eccdd1a26407c2178cf29a2710a42158d12883f44dc20f80090a6a10228cec65b0f3d35e66bc919ca8eb0a6c5434f619e8e39e416f8f529e270fac1d494789ce7181420342cf9a920b3c7394e678022095a6adcf21155d32f61918b8b18120b845e243a3a72616b21b9d3b510290ace15983ed28e60e8ca3a42b387da0acc566865b06e50afe15f83231e26356a59ec32319790efe1c5933685bb0e342ed42cd87a60efc59e42cb9cf63d841a98de6858b0c8c16682c505ba0b2c73342c586460b12a48c32305a239ec6b182e11ebd4cde19193369e233c447a982cf1ac14e3e04f938ea91f24c40348a88a91b03ac9c584c12549522e30e94898c0218f2a43c703070d520ea41828e9aab18746aa4e6184de09a47304989827e05044c454858bfe1da49ca545587721d1ca2a54838c3a41a2a40c305051d1d2e3a3874b118951fe63390e88cbf1e4432f4ced99da2b32a3ec02b2482032259acb351d21188e31187310df2097a913c0b7244d51ee84b85daa8e7196ca39465f8cbe1bf2a3cc1fb025634fa9dac74d27694ce60dc9338a8ef2bc40664feb80223faaa3ac1fb06e70dcc3cf5473874a0acaa38c1e703ee0432a37c059084951b610981c8a8d7178c2035469a27e41a2a32c50117811c063b58700983330640f29464a8cf042408081faa8cb45b42f490688dff004437f4e8d9d5e3a341a58dbea89302f4a2454638bc245aaa30c6691f1b3ab47c68e14a8bf0264a23545d8ba21e7aa2dc7a127a15116181837e84bb44fc12e46ff801251122ddc5bb0dfe17c2a2cc5ed056d515e1d28ceaa8ab1d2c2f84ff59fea447a9f9c12d09cd1c063b8879e8dfb1c0437e45638316158a38ac7a127f61c549f98f06a6734ce4064816715e1514e32c879e9f1b0d1c7c6545189ba04d27fac5e318d13fb67838c670a16102a390c7150e421e7a7f5c01702cd33b61d181fa95672acc45d4ceb8e361cb43cf474f8d6a1d3a052c6e325be0292674cfeb19da33a46754feb9fd63fb42158ff49fd73fac674c429085e33a27f5c42d1fd5189e31390eaa89f48848e8544d847e2d9c0fd908f20d1512e3d08776a8930974912908f03f5511e01b80cca88b004c9c354438a6a105aa20c1ed03ca072aa1fc7910f121cc20ddc3d307a228da0d8c1bb036207ea878c0df07de02f40c29297254e43c402b9091093d50f60b381fa9ff33f0c1a98e088deb0fbc182861d0de9363e6c78ff8a8774a945de46f58c7a1bd48745439806e0322902c0372409508e858807ca58b097c83481852559488e2f0825ea0fb0da498f4dfba27e097a602cdfb1809340e0258d02922f245c09f814111e1245e480813b122d3df6109818503910abe19782af00353056745907d1f09125e24b8c149e2b3df47b684591ad90b6e16d92231ee9)) (q (ReplayFast.packedGroup 6 0xa4c1c09068875b2b047408f7304e6332a12cce851ef609cc667425797d6052c847812706fd07c61b5836d075a07c40fd4053a6aa095c12c80530919477ea3c8d5a9dfb3bf43cf40e581ca477aa49d4a12925540e33791a497d7002c5f54efd8fc219fa67accf504ca3bf283dc61320f50eb60fd83ad1a0d540619c82cca9ff1a4c76152478f12491aa7ec4ab12e14a2e009928aa9bb16242c38a008e7728f439d54d3894a1a52a56c5710b12291aa4fc1870abd3d8e254829a81ef02bc07b4f159e2a0ce443993c69e2b0edca4f81ed10e63d8a41dc83b009116ee3c887970f3216ea464cf150675224644888c91dae0d446e3542d81460eac15c46598cb2439aa13c0810b594b2e04a848c83f311fc0fc4643a596190aa0bc09d285933b68b68cec93330f444cc41bb837652b29dcc7690e3d4ce61e78aaea3570f2c8d5520d8196032400893388d7f1afc7f487591fc126661e98998a40f0a6c53051b7a8a6438a4a3d36b125d01ee47a8947128a01ec49b519d97d24674634515183ca4ee40e451259fc638441a98ea89bef1d0c1f04b7b82a22dea1a2c1cf0b9a1df20d5c34506a237da02cc1430356016400d509d9e422982836c6d10db217c2818caf1018d320e673835319053fe601a823a9fef4ed42d44fd5801210927ddc601241935ee7ec8fd508c635ea7c8ca8b0aa22a127b1c12b067531665298c5914a93d8630d848c9e4b4a241f04eeb8cfa03ac18941938022064c02b433f82560cfa234c43708d13b0e10483f89aa30d3c7dd471d80ae46da388c71d0e2243a43e28d509d43181484e4e1b8646199c34a4dbd81be45b26c7cff91d41341e095833c983b0c8c7b04bffa0da3d1a5fbcaad096624c259fca3f07822cfa5aec631155927961e783cd146d27667c883471c3523261a791509123363c758462798ce189a39dcb5d147d07a633481e88adb115481842e59d86116c76a42cd9b7a341a0f4c0b305c902060de81b303f5005600a8081020e07a41f7856d14d20b342528c1c8adb07a45ff82cd97ee07a600a873b009a020401581e90d020054040810729ba2fc401582cd0ada4bb46a694ff284d15b6166801501020414a6e873b2162005439d8f25282e45ac2f2871b0706534c90342cd802a0204083810529ba15b439d805117e203bc01588c9059a224497d8d4d1fed0b3600a8081020e0414a6e82cd0adb1e949d285d6859b005439d805117e2020408382cd1cfa4e9497d94ed002a1cec028912508ba3d8a166c0150e762fc4a6e8081020a42c497d871b059a03048b585e529fa0054040802b11921cec7928383020e3bac028920713b20cf40c8915e859b4bec00a873b00a22fc404081052162013407f8107005623241668e69090e15b45438a7f093a51d22b6c9d91dd50b364f281af254e061c97682cb0efa0b342b654ff894a383aa7ed34328e95376a6e838d002a020432281071fad537600a868125da0e34a7b4ff79fee3d32a69c33d073e53722b2c18b0ac94b2e3b48e0a9f433e8416c51778e8a15828b0c6851be53e360dc81af03f50dde1f6812b06ed197e3cb865e9c5717848b04d339a6636ea3f1c01b025704aca694389844a0dbc3f140159c560e245f8911d25f2179400a9177282e18147928ef305161a1c7c6407f8bca4be200ac07f22ee0e24a0b804d1e4a4abc00a8081006223241c692cb070553ee09f85bca9c3061ca7054f9a9d61b3aa70c59928d93a4e52b863315cd39761798e5d05f137166e28ecd06963a4a1c4d2af071150bea29844687130e24715cf250c190e2688e838925f653da1c4c389248a142c29c871b0e5a0e0c03f9177009a0e2497c86050bca3c9400a803111924474040810b02060fb490392cb21620cf41cf9289254e0eb40c88777097250bc5094cd99c5617b466c52cb8216040c1f686f929c253041cf833d07520bd21c4d24525f60e227d3d17d0d5a3c56097812b25960ce21c4d11d1e2a0e24a7b4f1580fe45dc0268fa70102142ca5592f9096a178c2258f14a9ef39e46f283531ea953d6a29844c9e770d3479d528985820e74a484f3b868e3cea6a7c7a10e611b8635686e09a07274409d8a2c80ff340c7d3803125f210146e1850100fe020495785e30096353c944844ca9e721cc3e254538caa514a769c8df232e0b626e8c4051b861134280856093b327641208ed3027637446dd54f1827605c2745ce7f06a637aa699c3511d15340e5f88f691a06447401892fb00fe3c9420394170c1a17947798dca9a073da488e803100fe2324040804b1a063bdc6998bbca82f237c37f82d89f17084c7c5443382e2082c2194ed3a82e3a1a72ec2a307c934ce7698e5d08aa34ca2eec17b0bb953be2438485254a07940f985de9de7536c19e4dd184ce374477954ed9bda0d4c7bb54eb8cb6195c39054179be20d4c7c14c05980a505a6cbc46108a6365a944cef925113c563598f151acb118c22b8d64a5134a242454f699ed253b4a758d6ca9db11842298d649ed3359c7b4845b1ee953ae22a8f6c94cf0c6c53351f78f0647da209c413029d47ae8f592a493db0c9c4f654e98aae1e7a85ed0bd05813f366bd8fd908b63f32613c3a9184e0cfaa73d173225e419a320c5e90bc61902a5ed2a521554c461939310a857123c7fb5427a55e3c949c38a68a5e7061477651259f0210a47b24a73896e) (q (ReplayFast.packedGroup 6 0x3564a95c3db074a54aa6acc2f3077648841f28b750e02461c6ac917b842e1e8c08691cd0f3d356639d917b1a5638cc22d8e4a8b9f0bcc84492210526084c8ba946d07be4d1c7c580db239a177c6ac85e920d22fac1b885cf0f3d551e1e692638646498a9f9c52727e54e6e191939aaa4b4f5c4dc46278eea451c313462b864618aa8fec32311be0b5c31545a78b920e8e1d185a6a2f745ec8fe51bd86461244448516d864612446e54d599f1646f267dcab52a492d766ac8b5d28e923461ce891a84c7098c46847098f021c2214fd16d053e2b3217fccfb05fd55063d18776a39b036c8e6530d8a324c32a41d54113fd47f650e814123f92d766ac8b5ca6d330c44f986331469488e89e840324460a4a286cfb30d0e143299dc6310e1d2d369b4863516992fa6a41829694ff27cc53f933b2a8e295a1d7cbe90e361cb467583af233917662ec8fb91dca0d1c7295557844a016c00d5555992209cc6e64df78eea37dc3be55538cd22b7aaa8cec114ad506e2f0941aaa9f1d04226554d9e422be2aa5c57f0fb955263188b0a8753027c1d494591a0d16ee2dd8530a96b010c17952e98842545a96acf350f3d44be2548a3291170f2ca5a47a78646222a2e7c5cf0f4d151e8c985469d274ba431a8e92a1fb09a47b84313882e0c4c77590fc960f2c1c088501d8c124be27d8d2e125a93e6616784d7085a0b1a74ccfdf19c610b47e34e7193da160c8ec4cdb8bf217dc2fa8ee48d3b1a747d84749a5c244bc15b87490ab91a7666d8f990c22104474c8e711dbe1a747634fb19db6414c1a48fb08a8f27f42a38a6e9f333e6475d83492039356614d8d58a4b7536c92d94de8d2718c43494b07960e04326acc6332a912d7614d8b5c85c7199454542cf85c60b3c6ac82e2984f07ec0958c269f2329fc7c889f2aa7f2844a9f45478cde151aaa4c63516a93ece76e8e4b068e3ecaaa3c2031d6d55163328aaeaa871994499550185560bc28a1c1bf256d32f665e8acc81eb077407a4cc3a286139c0ae8cc286830d046f1549b84f6526a8c6c8df231a198aa77c24924d1526e83a8c04a8f30f8ca8053f79a86369479dc3531a5139ee6f38f3b1cf534fea778d3ea60b11242af4ff7835a051a688cff707c9336e6538d110692336a670cce11e99448e89183e4949714445e04a47a8f24c14500426984d2292c5278575148d4ac615c8eed013a526a5afd4e525622d7a982c583155d04a60a5812927ed09ae2fc9304800309ac00042698b0609a2613c09f184d354e0c38d529b2f11746cb4f4ba7f63d2aa5dc789297550b632e942c9f1703047c54c1983da3062266d3fb099936fe32b8dbe9a6b041c69a530584da4c127f6c5eb1fd9512610994488deb089437a50f1816e43c2962c3eb2589029603c80a488330fec20c4f9d87da3e72a6cc74529b1107e30d841ea90b1dbca42544d844a5132044c01f011147d61e791f4a9771e4ca5d5541955215bc556553f961a2c142bc8a12aa7b35dc0ce819b1a412afe14d8abe828b05140a1801a9aef38247de81991aed538e1e683cb14254fde0918530a293284c107890e9fb7545c9fb94e69e8f0a6c4dc4eff85362b3a3bcc7a30b261de26dfc30722d9363e25484ab1289094e94782530f2e476a5b1c50b03951dfe11f8b670efd1e2e6c794e31d5e0d446df45bb8f1616ea526ca4d0aee2d8a753d4dd29c935466729149172533d67ed8d511d4d29262c1856b1491053625e8b451c1d00e601c814c99473d1c7aa83511bc9246e0958336803b00c46518cf51dfe0072134c58d04d10cce19989630782246a638cc71003a33f28d2c783234906d624284870f1a06d2a9dc42d201d54e63f984870cf210927dacfb51c99421684283e4aa6f0e0414983051591014e845906700a554d61cf81c8aa670a2c6e5842f034d25ce255849312e554862529520999b371c76784f31dad13be66a8ccf09de333219ac33507c9456667e8ecf201a456481e55318496442aa97c539098154b60db81ad216154ae3cf95298ba21e9aa93c5df0919442600691088117022c12254ef87d60cdaa68c2a522ad0e9e1f283eb074d2d363198b4c8b7316e40e353bb87d653429c5c29307194db63d19080a56745cc21351e996ca4c7a1d3c1fb074e1e7a771c32923d12d968b98b6488434e2c07380eb08413296450833522ad2d969b693cd0bc24eea0dac1e50bad01660da805884d315dc5b2426384d2098c6524e9796ea53ba6ffc101256534567ac8f77069e3a02656ce9716e927664ec834d068237fa2accc9506d222e2090cd151dc60484656430997864f1c18485588b8b2a2c2e28a86aa4b41a414948b991723012a91c199033a38828abd157061516165588aad0b0a27fa13ac27504e2329aa90c4ab095225b207cc0f914e1547e18d8b20aa3b32341fa49838652260aa8dc2171e1153a62e594e8aa3349a416b84baa95b0c9ca565517a2e6010c833551585260e0498f47e3847e2d9c113830304960a943f1551386de097a05dc0bb299f030c00d54ad865224929a1c369178539de1a18f3b1ced049695b8123024a519a51ed343299d1cee51e94ad0e7554461de8b1693e30ef44f840ed80ae0dbc076536da2e64f34450936d0615543e01c923eaa1b1cb43d3550b84920a4aa84c5a318e9541e12f838104b554160f681e5038d3dce11f8b6697d7) (ReplayFast.packedGroup 6 0x4cc18483e10e86064455a93bf01321a041498ad919d50c56340829303222ad4184838706d2517c639430986121a04099819107561e8418a877d0a160e8a18ac7a107022ad414982170e562334a3485e90e860c521d5c293044a153c55a91e3070e41d4127824922724754a1994510b9e4db2184c6810526089409982eb07b60c2483a8b85268617b42f28fed232d0c2609982eb0d020a4c0c891e306120e0438d83ab22d64e948f4840518fa4f941dccb451b950eae55a821726da1cac310870086131a0414982250322153c55a813323c60e1c127837123aa50cca2882930492153c55a821726da327c3808c8f269504ce09987e30772064434092ad257e0c241c0872d06760cdc69f8747156a54dc1db43099cb20ee2099c681077206443f1829320ea1cb42d5907d06d22f0c184871b02660bc4a8083ab1dfa457c970850b0b5916ae178829304960da4a9b82a3278d0c2655a82170a721cac2eb83090b561d34a3447e387d20ee4340829306d21ad40998191156a41d43968ceb0fc223343f183e501720bac8b98677280642ec8428269168a32023f1d07d1592004c786887322be3ec428593f88b9f1f8c2f1831487731a0416681910d0203bc52f83e907ca0aec55a82eb071e335c14993b50772438c112824f0f124754a1994010a0216ac84085ce94bf0fa40c8868105762ad417580b905260e1c1f2872d0e360e3c9da83b929ea297c98f8a73042e14e491e4a7381de34442e7c2690b9d29262548ae4919b085c3958cfa902f00dc8b591ed27121784299946e8b4f0c8c2d347e38a0e102234ec40d091e2afca59866f0a86142c34e81cf297d1a763189189102e10c21d4d0c70a6614ea1b5c36b075105966fe816507530ea40fd46258bc24ecc83442d595ce2b1c61589ae83273b6c2168eba83230b540c8819309bb14e48f643afa8c6097a0c9c19305aa04243408293044a0e1c441824f28ce2bc4a5c94468327064416a8193017e497a19ac2eb0669064e15d868103220a4c25a93cd052641d40778d59293506460c982d50d020a4c34e8381032218949d491e9119a0ebca3341918d3a1cb41c0819303220b5408481010d020a4c3f184b709ba45cca73867d1491137605b810909ba45ac2f085e5258a51e226ec10909b91f8e34e872d0702064c0c882d5021204043408293096e1f8c8b994e7060a29267898fda8fc74ab45648e691bfd1a760c8861f8d02187a0c9c2d5017e0644340829303260e0438d872d0d3a532c20b469d85e202fc08482930d3a1f8c166469d85e20424080869d22c6309c166469d82021e7c539942d1bfd064e340819105e20b541498225070e220ca85824f28ce47549dd90d91dd9064616a810902021a0414982250322064c02d8417244e14ac01b94768327064416a81010d020a4c0c983810e361cb434e8a5f19d6292433e93a307d1297e3c98baf232d2926675935b27411a7608481010d3a0f8c6e092c522c617a46ff90d521c51a760848ab3016e137652f8b0483270e1c44194aa83230eec16a810902021a04149848f018202fc05c82eb096e45cc0c891e9119a555ca8a907d11060dc463193bb07ca1c04a4d8cf705162924286419185aa0bac25b917301820aec0848681052603bc26e819307ca06441c791ed22d614042f085f30bc617949708beb21c60e7c134869c83271cb41c082eb096e45cc05c80bf018204241ed8b050026064c26d8404960b097c5648dfb0bd2553c6ff44dd844a0e1c12784dc95670f8495683e90e8637ea2e7c28b19b61a720c8c0c107ca0bac2d48d11032239aca3345a7958e2b9c5728ab3135d0b5634082d5052648842d382171e12015c2e783810a72488a2d3c68105aa0a4c831922123a2187c39685a6949b2c142bc8b0c8b4f123c2d3877d142e1df49b581171d3d169e28585a68c3f0a4c2e7d07505990b561dd90890d020a4c11f848f0c3e0cac83a83690d6a173c52680df1e1245d46e081fd042e0f849d09289073a159c8cb952505aa3bfc1b0880b10320fc2526c61f0d020a4c1b486b520ea488452682170f4a51a2526c6810526187c83a836902661ad42e7951521124884526872d28d207946e0850b2741293638d92ba8b9f0a4c83a82f30b9e536c1f293dd170a1e84a9b86b08c3f488434082930c3e29346b980df22ea0f8463983a5060a33aa6b9ca4d0d0254546b98c04949b1a0452682929ae703bc1918d58949b526c51dc28b0d0e176230fc61f147614e430f8a3b0d02173c6b98a4d180935ce17980df05460f943d084db0a6a4ba42134a4daa2a29326acc1a70516209420886872371293624783bb1d8233da51dc68105e60a4c1c3950b06e235643408293070e0dc430f85cf2936542c1799221005e123c51d83bb0a1614047d88cf7051635cc524c631149229326b9cfb31f6a35cc22d8dc506923e7a51dcb7500860f6c51d4d59842e12d40868f35239a517230fc6810b9e0bcc149861f22f63564a8d82a307ca461c3d08b8d0122108437b879f0e0250043a0873b22a9461e25b95170e8233aa8bdd39d2a6d3566340861f2a2a0e0491082931ab2085c02b92229ab30bcca2b8b75257a12da30fc68105e6422414983872a160dc46ac8f350cae187c25a8fce9ab31a04149838706e2542c2e78d5905e654ac179922107ca2dd4380918722f61cec3594d5985e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e8418b4a0b91864b04a6442cb859650dc6994a09a9ea005c82e41d18f3e1c7c91d81d0835706ac7c78e1693d709f417c49e3968a302ca90439b8736278c302851113d5278e50483df2a12278a504d09f07370f7c1cd8bc105f20f7c1cd91ec940b00ac2a14a038d9a23124f5c0c30811278e5e082f88ea744f42d183df0efa17fc86992ed18e9168648e8cc6862b1d0c3a94183aa6a073a015d0a52366174c3d185a1005612d418a81cf03924a4c63a81830d0249d4633877519764f248b9890f8cc6301240bc403080a17847ea43938626419a18ac02b236612d43d185a113c649d48f6803707be319c8a387750a66136c0648c370f2a0c548db92ca805742948d985d30f4616844f183df07ba425c93a8c670eea1e5439f873d121e27ac8f6916b22d200dc0d78817097614e42f394670056040405b830f1a0e423c1c98be90b6e4cdcaa849eb8b4246cc85285d3039212ec91092f90bce0d0a4f1d0a50b42073c976877c921f42948d985d30b420f7c634890e8ca30e1c328838c8057174c01581072845261e3ba86f10e7e1cf4462490fa71e0722469d3f303f51cc614880148de350fc3ba4673a79236fc3cf45b784c20054672454d8e4e4a52162c2c50972047a278c69d1ee60a4a1c9c1070d3a33cca334343a45200520f8c1f111910c662f285e125163c32131d0d125c249e211cc263047108de19480fb896203ea0b7c3290d263ba208fc987023e284c0b784a9142e4daa0b7c16f13d6047c50984a90416171c43f882302fd05be11b816f142a047c509820b23f20a6c43b8319105a281218ccbc322924bc4931416f82de1e8436a83190a6a283c11b8343140a1be41c087308687047c50991f926d616dc43b880d0686499a18cc7a1023e284c5e188d30c7618e450484a921d645248ca90db27a221dc9318a05101a0fbc06f8157279e43a20b7c11f02de452211bc11f163505be5068a09023e284c254811f1426465443f882310ee1f3c105817f13d6436c08f8a131786498c16b8249140a055c0b7417f864e0fe20b9c159250d047e3789263046e283c08f8159184d047e504811f02e6243c3788a03063208dc2788a0e82e71bc45018237141e05645e18539142a18c40b98a0b096a4f942068bee82e7278c24c8c130ce5047e29c8a1481ab12d49f240618dd619bc06a820702b216cc9b39045103a208440c87cf10c2077c440817325a6023c2a6811f07260184032817e8de308dc5078a090de2243c0ac92870f9e207477446f1841208dc50786f113d60c9c761881d0f9e2824432c15926591bc61048237141e05645e182d70492282411f8a050de24b5c40788650fa24dd40b98a0b00be0c2211bc2370a6e285211bca0918562f0c318926306520c9c48789eb05ae08fc1248237140930ae252863129fd03ee1038069276203ea5e1cbc3142a28243188c7311be19ac615898698e712945044c2b8412152a5e1c9871786284c29b8a0f02b214e446f8c279d2a326a5e1c4a911be0a6a58dc4a9142510ce14088df05ae0c8c02f8da108360e8c2194b11a1e61a72582c01502212b6600a81148297003c00c814a959b0b049449359066d2b2619b8339002e516255fd0a71fee0e4219ac33507d12ace17990b90f9929ce46f83e919450db63cf836d278d009e013822e94bf197c51b4a498a720e2a518d5171cce1132466d089021a037c566489d8cd24d4a1b8c37125a904a6094853c8ff72c545888ad516351f8e10b88ca856b0ad4158865b26ad1d3632d82b48e8f16743be469da14a04ca32fc58d0aea28c2312c63115f5187e32f837e8bbf129452445cf8a26020a1d1d26302764e6a099c1330e5e0e8a2d5c61b1f9d0e8e09983a30222123c84483ab289e0a2414182f90b560e1c2e782cd06da524417c84b724d21a747e745cf91be0b5c20d886b24c516ae099828907560e8c17c811121124884a27821703f63c244148e030b56173c2e4877c8b9f285c6b18f5f08b63d5a2d5c2f92736498caa3813b1d3e348c22d8e1888370c8c3fd43ab8b560eac09983a308361cbc1c390890c0218f430d94aa8837488408882170f46173c1f087430835173e2d081c88b570eac1ed813307460444844828905060bcc65685ab096e1cbc93482f30a3220a41c382b90022005c7798dfd06fe4bf43cb92bc8b570bcc1ed9089042e546c3d1810d0bbe036c8e682b90e32178c9ca43ab874604448449221075637041f481e50392172458343ab82660e8c844828905e60eac1099175268e3e2c06d91cd0572177c38c8828875704cc1d1828921120a0c1f294db07560e1c96c948887571cbc09943a3a2d204ca184c21701c212d408a41918952274a099c19102220644099830923660304109868105262ad42a7922d193e0e8c1d5946317d50eae8de949b05250e8e8d983dd268645b46024315913a101a184c13304260644340922d0612518c67d430986121a04149836905990c260c88133042648b4340829301820c241c0862522d50c2609981c5017a1a0414982250322084c08a92df156a48b42a780c1193e0e1c83a9433061245b4a4d43098bae4d2c3c485e319da3ae2099c1910d0204cc1d18381062a0c2495f8ab5006e033404c9133066e0b321d1c61f062b0c541d1868102660c241f0874319d60a4c3d0822507024afc5598f0d0cee17947f643a3862a) (ReplayFast.packedGroup 6 0x292c3ca83eb0f1e30045b192e714512d8e0f381ef0a262d8a525ca4b173b42945ce8bc5176a30345fa834717f92ed65e290a506a62e720cbc197023d2e6e5cd93008d572fc406d801508761b8a284c50919861b445e045098a222ed2243c0e5090d067628486aa832f065c7118d2f033a392a661c7271a25024e1fe809320e1330601a82e92591318618480c6832f31840cd81971b6131866c481991ffd28269618a8a8c5b409c825845b1b49154e2a9862d14112fe66968df11c920c8ca91811e97d7038410b8ad88c2b0fec30a449d893a465259ac17922a6118c5fd4b0187021ad4675477ba1d61dea121c8e708c2118c41d8b0104862cd45c69043207a44fc2014b35a03229a480b4b0188c2118c41d809104872c045c682429603142c82148e791ce1a046a44a69a27e141c204800b001a3362473cb3524ea29a241dc83b08b627ac4e088e716022cd68528d2c96033a84534c3531b6d049609290608f9b031c3e680ca93d74e944e0c8e71076116c22b8daf23da42942888e4906a6414a473c83b08ae239c3408eda91cf20ec22d93a521361a9241dd0a50d0238d44738d9908c640bc7648ea11075239e47390a51c6926661cd909691cf239c3408ec891cf4bb441dc353206d1ff633492b486bb084c1ae47fb98ea3f22339c1f70ce505fe104817e872703ac1c9441f8c02107a278c7a309e11c4e1c080148e230f7c6a946c58f2a52ea01ecbeb052d007601e801c87130fb41c44225844a5122076c3ed01d9190e2ff871084af09846a84059806601620a5c14b04ad188e3b78642874f084c913435d844a43c21aac227298d09be1dd8e7684432664a57416390761ff20aacf07274102b636a93a0803f270400f951f02c633041048c6f0d0e0bba00fc3a71f8a29a4191936107363c144e081631982098407786231d460d74389881d10421f3c404887b0fb604ec1e685bd05420754362921902aa054c02f826f014e007c9ed835502221eec110848f23f22c0429980ad11ce1ea2389c32326c20e6c2b48f0486bb0c8c9b0839b1e0a0d7440e856886bb3f14191936107363c144e08163198203bc40488a90e1e04ec1e682a103aa0d740aa864e8c470c8c9b0839b0b123c121d3c32326c20e6c3118f0482c7058c1d38b0100563c1429c8ea30b12188e43489c089e31d0493043a782c60c8c9b0839b1e0a160c7e289c104120f3409d81a907ea4f5c053881d1042123c3e787db0222318402f9280850f48a4910416382c62c04a8f89c109523caa0b1c16304bf14e489e41638f4a3f1410b951f13820c8c9b08a6902c60e041e792ab103a2034393853704be283c143879903ee1e741f581f516ce51c488d87fb074e0bf41748bf884bf3f1453481632a3e27041e7838109e214dc02f8b3482c70c8c7e2936114d24fec91785370f4a085c14b829100ee01e411f862316ce14e43898f8717ba097c0b18b1313d60bcca798efd21520e94661911307ca16543de4163a3aa03fc0b14cf3870e542c1c64c938d3a0e0a508cb5d1ea110ce191811f142210ca5dfc3cf079a28025ccd381052d274ea9e8d771afa065c70847bd844e4b845ba94a28c17548414d455b81be43da0b6c15704120f34881816c88f7274c25988fc888b0be4a6a82f284ff32541498a568267180c13f40f3888a11ec0798d1117e245a434086010806142c7268bbf1bea04cc2528e428267130425b9221211232fc9348e7102660a3a222c47b01e634443008407001e002c00491691a62100c5f88c93177e187431e850b0e5214d438b8e4d25fa38bc2158e43098212dc910844529ea33ca222d0e1088903ce6888bf119261a046e7855b0c02100c203800901e6011c717861b084a14d431e455b9a222fc4649860104c209946218dd881e734445f88c9322d234c407986811b9e417c03887bd0fce423472940f381de03cc2608e4288f734443008407001600243408dcf22d234c42018bf1192611ec729855b04c242343f287ab0a6614e497e863d1052116c717860b1c72011c5cc455b9a22180420185390c8911ee7298d110c02101c004840308f638bc30d917088f71a046e78d110c02101c006800b001245a4698840317e2324c5df842b1c8614cc2e885d30a724e54322863d1052098430e908d08b637643f28e39213211342ad844b009211ec1af943c9a2337d472886871ca533ee130801499ef09f400a4cf388b238e25c0c04717024c0a676d24f2636012c02681b0858b073c1624a4d839e047a189c5151d66020c015933080ab105c7758055062528465088a4c99b71d5c7b0863c838307043be403980720ec265dc1270c191afe35f8fc31f7a1d547e04ca397e253047b987308fdb144c922426d84da1fb47f74185854a0c143cb94810462476a01cc3eb03c207b40c28038991f493c63ec04f0e6131d606f8ad88ce70274339456b8ad615d45574c73813a36fc3a68718985710849524c279c5213cc80a4c238d3a0e32609c69d052d07c635881f0981735e47e64bef8276433a0d0d0ef03412f7e26c859125c12236918888c84ef01b4104863504ee05fa5e1c4b50a8509fe13f8c4284df0c8c13790cc963717fc61140d79f46396c98180d717bd284e5098fb71e8a1a1c7dc4a13a2d2284a50ac2892239284e7dc80631ae9283e143869c83f306e40fc8f8c941b396c23684ba862f)) (q (ReplayFast.packedGroup 6 0x2e4a134b6381724ee2311c0b90c4506c605c81b08c8702e43214b3d8172341a584c0b929e904ae05c812a810302e404043a781720e9a578c0b929d52bb605c8f8c956f02e4a294a67817250ba52cc0b929e5293605c94c0949702e4a4b470181721c02524c0b9290927b605c9476844b02e411249a98172519a12ec0b904b91c8605c872080af02e402b494b817250c2493c0b928211c7e05c871e91b702e49e348d381723e92459c0b920b90e4605c8390911f02e4925488d8172312a421c0b927cd20e605c8ca0906f02e49ca47d181722bc23e2c0b90f891f0605c90688f7302e464f479f8172318a3cec0b91c151ac605c86b08f3302e4951412d817204b23cac0b924911e3e05c90b08e3302e438c475b817243a23a6c0b921e91cd605c90ac8e3b02e43cf41fb817207ea384c0b911a51a9e05c83050d4d1abe52e8a591072298a354c4e7017221cc35746598d8e03ca329c631137518963128ade8c7f0c8c03489a8863b0c8c55b831d127518de3368843243d17e610391f08bbb1aa47a545ab885a46d22d2c327124d156e05c90ae824b02e409243ed80160fb228dc5f920f513d61ec82a305620bc2277c3d904d907d633e8f3503ea520225cc5b10bb911be71593fc856309ec1198231056110ce1c3842f817233aa1bbc6d30d9a156a1b1c2990f024d3411f8362817f0a949fd86e31e12520405f83ea830b037c9fd925704920ddc15282d70dc606121f7c2150b3e451490e94cf039d0fb600b94d087d754c488043bf8f2619dc0aa43258d8e0c921dbc13b079a0a840ea936b03b2017c24788b317f50ece2478d1b003d0ec6a4884b914990dc62b38cd509de13d42828c7e80df0a4c14a872700dd0c5e5ba952685bf098400a8261223a3252164cde71c461a1c71091691f2e348c2318e1e8587237c9bf9197003d0ae601d8b7085630a8c65240f580d21f443e480f5250d05ee2bc873502f6080c410881b0fb620dc44381a5234e116c3b142af8e121d7a144c20724864a1a136c2a3076207b4446418d8c2609b20c4c0b9006e40c2066c0cd14520eec50b826505e903365148a1707760a2413280cd006a0bc2066c0b90f2609941db818d031207841d9878d0f2e4fec00d82ab1e2a03340b042ab8496455a144ca290776285c1328ff905e1099615182ab264107de8b494cc83cf1c9489540cd8c2e0a241789501054619fa01ec2bb212e00f2037c0b9141e0a5201ec0b9057603fc06f80db03ce36fc6de874d007a01bc066828f18e620a2066c0df0576079c6df8dbd01b61d3401e806f03e6306414180cd0eb620a2066c0df0576079c6de80db18320ac406e8037055d01be05c81f6807b0aec0f380df27860c8c080803d07d63a0201ec2bb03ce36f42f185e901be036c158822701fe038408081f303da00f42058aed006e337496f85130a020b7c09a839d19d100f619180df01fe0aec0f393c3020200f46698ccb08a6332201ec0b90576079c6de85e9064603fc06f810101b607940f68265059201bc0228ef10ff60ae414b803d20ea0b0a037c1010646079c13282c91eea008c06d80df01fe037415d806f01de01c406687ba8593037c15d80db05620c8c08082df0d0a3d641ce8f3d068e50646f681bf21650ae605c8dbd0bd2037c06d874d01c207940f687fb18320a5c609803d0571099606d80df0576079c15883231f020b7c7ae839d04c90ae61b8876f17b101be130806f192909967a08c15069206fc041851b1f0503363d582bb03ce36f42f480df27860c8c0708037019a3db43dc8aed1ec9033615d80df27860c8c06d82df08ba114c0668f6b038a3d5a0f3c32301fe038406f810103ca03bc15e8b3d03ce099478d842f05721fec9aa85e911b6011c164802304e601c434287bb0f561ee48738f6c8593079c15c810103ca1fec2f482bd0646038406d8e8908a6112c73f42b981fe2cf408082bd04ca3c6c21781e70646325418b82b90d0a3a2215cc0450c2603bc01185f900e21eec3e09099111e3fbc31b835f0e0a0efa132c0b903ce03fc59e8101057a0c8c07080df01b607940f680ef0e3a0c5c022913711b610ac15c83eb0046099403887bb0f5611bc78b82c91ed90fae74484531cfd0c5e1918ee6857302e432c844b161207de857863e83cf45a405c80ff25da304a049c653012502e63408b67047e02e40f3828f03eb2fc414841e783ce0ae45b183ed2a5e0e1a0f7c72f0525079e0fb81ef0572079c0838b630a16144ca3685110f1e1e543ba932303ea1a0465180b914961e743cc85391a6a10ca0fbc1e7057207d434081ef17ca328a0f3c0b90d022d9c11f81f703ce0a4c30085a4857307dc0f38b63062e0ae408990a50f3a4c8c1f58b450fe64f8c865916a87d72d8c288868117a631141a98bac862f1e3c0f393248573292c1f7879d017232cc1f6894b02ae1a045b3823f03ee2c0c15c829300be301c2458b4523dd0ae605c868116ce08fc0fa87990c022fc4147872f0b5618f205cc0b914960fbc48f40b98d0200545b683ef16ce08fc525831716c60fac0fb81e707da2b6488d94710b4a299c24789ed014e429401b80b90bc618140bc82b926260eec8f391d914922f245d0835318412d8e52583ef16c6247c00a91ed28e12d8e89e868116ce08fc922829294972e745e08b9d0c12292c88f8c091716142c2318c029497) (ReplayFast.packedGroup 6 0x446c11689f7133e08242548583237d08b61e689f6817f01bc157822d066a0f2c54c899f041202fc8cf433580de08b44cf8209055e085c54083351036207c443888906ee2a741e984e3094a199c70d8c7b169a1e0c3d293af0ec516ee33684992385138e24784b518f619b45464377933e082401589f7186a0f4454b8eb70fae12d45464335a10631e454e802b13ed0c7e088803d022908b618f822d042208244ee422d863e0abc03780bf07f2207c444822d13ba2744256866920e508b6037831f045a2d2c05f8f62845b01bc05f83f9103a1fd4157806d0c6a08b413c431f855e01bc05f831f13862c64104801507f20c2440f8b231112201218fc33506ee082410184e3131e227c0158823063e27821bbc0bf07f2207c444837707f2207c44486350e49138e4e8880513ad0dde5a0866d2aa6124c3484335896a085c63a42af80de02fc52d89b302fe082440e88210f9e21ec56f863510ca480457a8af90a6e2bec25294fe817f0c8c1938a5a80df0abc05f806e852b0e9c8ba40bfa29e02fc14a824d16362f0414b429585ae2dcc14a40bf9d66085c03ad1ed1e1101be03782af27f601d405f833523da0ddc2719269168a3d34aa68a0f05b5138ea1a811111c60efe7a68f510d0a3d4a1bbc32315f22b7c1aec4ad26d50cd605f80df050f47b477b41e9931e472c4eb40bf850e01d405f81e9248a1a720f4c4b5091e0cd42e48f4f06ba0fcc40d88011a7219ac336919714720a640f4435d823e15dc2c68af709e22bf219ac32323fa047c1018adf15d608fc12483f50c4a2b2c40e886123a614dc57a428780ea02fc247936b147e27742a1853d0df62cec0ab82a083eb00ac29e40e3842648a408385b8817f037c05f91750d3a535a05fc079080901d61dd80bf00ea0a1a05fd37b017e0eec07181f5050f0f2c1e78afc84fb04ac00d41f58426037c1ae929722ea04ac37140bf879a0f2c08f407590e20b5a037c2af01be4fec037807504264d1c06082872252312c03c827d28da07ec50c80b1a1224bda03ad245055e01bc1258249049a02c406f93fb017e381c31d90f70bda01d4a8d908924420be40fa83e5238a0a8ca2a867d1aba43442dd853c83eb037c37a92b280eb07d406f863b21ee1bcc2f6828304960924703824d23aa0cd437a875b077e45cc27180750e5614f219ac083066a1e2a0fac0df0c7643dc12582491c0e0ddc35381f523aa0cd417841f5a442448c17c40bf81620abc5e08be506ee4cc414b406f81620abc92280df06160b5c934806f017e07d41c081e717e902fe174842681634fec1578543017e02c20fac0df05ae07d418540bf842e037c0c2824905ae0fb43cb867b017e1a84a8593fd0d391a8603b8079293902fe1198231141e4a5450f40b197820e1c05891ed05e502c610b80b1017d0abe15786a116522aec4e18759143604ec29b87108eb30abc3ac862b0d422ca455d89c304120fd440d888727f600ac0608287165a41fc593859528da14dc09b87118b7a2c92350cabb0eb218ac4e1820907ea208443d84a910d6504ca128a1b0e221a8255dc759077618aca8883cd079e286c35082130182457494b950f05f11d6658b875915762f0c50d839b079e2cb25e1c3cd162f1d6455d89c304120fdc410887b162e2ca4a039413284a286c59687118e222c9a58bc9c304120fdc40f88890eb22aec58c84a5162e1a4433691f316452c5e4e18665165a0e6c50d808302760b2459a83db162d1d6615783cb28122ca458c89c304120fdc40f8889103a21843348eb7094a1a4459187850cd6038425a848b0a6e10349718b2487674b940108b86855f2f0c5958b190c62270c63194ff005e18ac8f28b190c62270ca7f82af096e01d42e883b30cca20ec35087590dca485c533c3bb27211d6638e874114cd0ece03a89c3163218c4591866d29fe082434683b3113e1aec41183f5077641443be875916592f0e5958b190c62270c63194ff0c562f0c8f24c63894a2c62392c66929a50abe4e182af0e4a318c5948b19095a0a6c1db862b0ea6286a631c9c317e218a4104830900562c8c50d80830cda0f3409d85691c123adc249881f157622241ed868d166a2c5a392cbf10d3a1c9498642af93862cb4955881f11122084423887b17e20abc58c920116520c2429b8b23164a19b424c8159204231ec15080d11576446c50d42af93862cb4955881b110e207445483cf0c522cac7988665055d312e447802d00660432622cbf10d3a19125c3ce5b008e2e1a611cfe11b0211647e84c21849a1772313d3fb0526301c3134c19809e3422609ce8d182603cc60ac3471425304e1a4941c981b331c7a8842d1e9130267088d2108b23832459c8b30a611896565862524fa2bea601cbc527911ad61b486b49803007c1458bfd904a10a46e5437186e2333a2a9c069150d02e605c855297eb02e46494b0181722c0219fc0b9067d2fa605c8cbe97cb02e46094bd98172308a5e9c0b919d92f2605c952c83f302e40fc4bc58172505a0e8c0b903a1283e05c8a0e957f02e455f43ab81720eaa34ec0b90d390db605c836c86d702e41b541f1817207c20b2c0b902c9233605c88cc853f02e414f48d1817223425dac0b928fd2eb605c8be8974302e4a7c491b8172246a5cec0b924192e2e05c92b096eb02e481845b9817216e202cc0b900b12db605c94e896cf))) (q (q (ReplayFast.packedGroup 6 0x2fd484785e722d5051600c803d020202c43be8aed07ba03f405b80bd042605142f7908f1236304a0a2c0b10efa0f7400c80fd007a04041098129967a304a06ec0dd007a006405b80bd020202c43be8aed281642440fa40dd803202f48fd40b1807a00642d180bd27f602dc08080b103610066109802b0032168c9228b06803307041ee83bb073600f4109802b068645d491088cd01be037406d81c90032051484f909705823eec01d9097091e451c5f28ad1213a0b7c9aa812880330d0c1099221039200643064343a7f600f4081801500ee01e40e0821327aa09fe3cc860c8383084c9fd81c10b464914852944e838341dc0e6834322e9044e3f7909125d100f6109803d0226036c582811100f23be43c781c128da4a849fd81448383168c20240fd837e070201ec0fd018200f486c8dbc807b02f4850803c822b18ec38b875a807b03f406e85b3007a518c211403d81fa03fc05e85b101824fec96f821325da47b48b586810286178401e8be50ff63b4c13f94ed1cf903f69fd80b7017a084c0158ad9022a01dc85292290e9a03f405b821315b204542d893fb0dc604ac85292ed1caa372a07ec0fd0b4614f22d9c21301c22b6408a93fb0b6516c6109802b0b5e16c40708ad9022a23a42d9c5b5035e071403b80e1016e02f410986e30e9a04b4a9c814f0b6516d603b80e1016e02f410993fb214a48a43a680fd2a72166c2d9d0e322be17a498745b180562d122d7c11301c22d122c7d4191d02212ca7643259fc63aa41a48f888643281436e41a38646163c0ff813d064a2514190857f0b82076443a90ed079a068a192c58f064a237c2d792f110ce106a2d7c58f10ce1556191832714c10eae19188df27360c9c978899a864b0c8c19283270aa90c962c78867064625145678323027a13b40ca88df01060c94585841b29c60b5c16488e307d20f841d587430e41163e19189b90afe468c43f88230ad115564cd8a611e16294a283c89b064107e60d781f889a3041c64744cf8056020a200c595030e08540e44005a4ea134420090a5170600143408353171110062aa9169000a4e948f686810a02133c2c7864b000a141c20093ea8a0f316c0024401800a1a6c28385b10b660d4c22b8be117a210045c68bcc8b1f133c28391ed0a024e948529169000a16c42d98bbb17722ec45d9869b08ae10045d48b8d1749133e28391ed0a024e9485280050b6216bc2da8b6917762ec45d98107099e1d5422b884d0b1e2ea22dac5070d0216d4083862523da140434093a5000a16c42d78bd717c62f6c267875508ae21345e8858f90de4fb40ca858e8c4b0d4c00245b5800a0d4c5b7455589da47b2283c00509a22e3c2838b9122d618241a98bd48a0f144c0488505187513462688c410a0e118c61e450789a231042838c3b08b629a4617450788c6349461e44d18aaa189428380050c6e141426884631765134600286250d02155426185b506a6134231bc6810986159c98b8a6909a20d4c5d445558c4a141c002855508c630cc98b868117520d4c5e845558c4a15542838005171a19ec31b868108c6142c28986668c6f16cc89e92450122313431b8b768cf71a0441587b3099e118c2688c4906a64c5c5d8462588b6141a2aac4ed178216d40028507214a18942aa866797b60d4c5d9455589862f048528a690cce0d4c2aa466788b61342312c00509da2f04852862509e6192e1a98bd68c6f4c0c612462581222ec22dac4630a0d155622d8ba88a0f0014852868127d113465e88bdb14d22f5a221c2e113d109ce2aa8708800b3194002868117cd001631280230bf6199c5ca916918be09cc00287e50c6e08ba002cc4722d2317c2da85b10b661eac41388491cb630b45c68c3923da192c22184ed08ae001462b84d10a0e3142333c66718be44f45f684ed01e619ec3f2884927be1404628467b8c4a4d7c607466785c2189462385b513d21f943d58e5b08b630b45c68c388c4b2df43128b9508c634f462b46378646303a312d16918be1a1c60744e59e42045a18fc01504260c7a271c3370d960ce21e9c83b208d0dde34082f2866b13942024317812233c2158cee911aa31da153d067062d09e6158879a84ef4c4449482fb017d08b60ac863683d307742fc415580de254458c823713850496257936a80df01bc09280bf13864c441048ec3103a20843e787f5115221ec58c863500da4804432827916522c9429b8b7916560d4c99d40bf82fe02fc06f806f002a446c09293fb03d219f4184926922e608fc19a822d02aa2d2c193827682ab037c00a911b045a0a9c1bb85670e761d041e984e30f421f840aa44e3876e28921e9d45b0a850dde19390de866b037c33e91c522e60054184911b091e2c1424491eb05d60ba4021874128b60e3466f84a9167d07a6037801503d108b64ee886b131d07a606f91ed084d05fe05f80df00de005488d8125045a1cac184951b091e029c521832702fe278433281e882ff290c0bf881f11120cd40d483770b1a2d6a1bbc3270cda20149f791c2866b28b44028a38845b02fc06f806f002a446c04181250b5a5394193822d1bde0abe4ee813b147d08b6a728c29024b02fc0378a6b133e037c00a911b13ee0abc54c951b014e049454e858d0351049600a872b01be446ca8d8125014e08b44fb899f17de0b245fd83db02f229da157c0df002a) (ReplayFast.packedGroup 6 0xb49fd80b10bfe4f4c3ab40b1805a00649fd80b10cf219d4836839b0056425c75980bc816302c400c8999017b0a4460c829681631e5c1cd802d016203b43ff80fd0daa0e1c05e85cd04f608f46c5800d0d3d02f607687ff073600b400c93fb01fa4bac50380b111be00ac1608497097602f207ed30b005903b6750802c816300b45f98793005a00648a08787035e06e405886770e2a03b445540b1a28206e40d7802d0f0e006407e82930162188207ec019228206bc0dc80ed8f1e493a058c29311061f44076407b9cf609bc1a08dba805b0e6c0169317005a168c00c807b0cc602c45e094f6805b266401680b1003201ec33194f6805b00b407e801900f6198c01584bd168a02f67ba8f7108c6359a016c77d017a00b40db81ad00324fec0a1910901c9050e0a181fa817b02f405881451332002c8508296828b1df41ee914700f602c405e803b036e06b40ae9211028a05245d6415d8bc217946f4884b115e1f020a4c899115d05160db81ad179205845d6407b828a319c03d8145016202f48a3925880f702c41cd80bd003200ac0a483dd02ba4eb425f8b451e9a0c8c194807a82bb02c40a280bd27f605363d0898682931df40a2c149029a12240a285a3016200ac5a28bc119e905362cd8c8522e61faa0a4c0192259051600c802b028a3efc380876b0ee2166c01584b722e649a4a8b92e90a5e07d20a2c3dd07be168c9328bc1003200ac0e1814d016300ac852868102920f7c1ee8181016249940a287710ed62d140d988df06da372a0a2c18102920f741ef80b124ca05743408145214a02f400c802b18ce06f40e481ed0f620c3c12488d1168a06c20dec1e51e6e0c420d9c681007b429401e4181803205241ef866307ba057434090a5005602c401e8d8f217a2d12058c0190161052600c815d214a1a0417c9505028a02f40a482ca82bb060404a815d07be0064a1c418182ba0514015923715d905763be815d0d02051485280bd003248143a982cd20ea2f4c149415d90e21a040a290a5017a00641788387059648243314149a31a0e1a0a2c72f0f42051405e838100321c6c1cd909702ba06cc0a485a309c606f40c088df0e0106f63d08145017a0e0400c871b0736425c0ae81b30292168c27190a5180905263d093fb0292189a0d9c0bd07021e840a285e5067205741cd9097214a00640158c05212e0c8c0d8848f24ca125a0d8c4c11b9506061cd9097214a0b320aec39b017a425c1c0815d017a21c463381bd036634f472f415d80320e6c05e90970f4205141c090a511b6243a0a4c24d176905163a191788287013493b40bd873602f48c280fd028a05240db81c318ce050c1608383071a516c3d08c0306de06c20a1c0bd0292070c6338145002a0e6c8c2801902ba050c1c1838d28b61b1448e9341193105761cd8019268202f40a483bb002a0e6c8c280190056057452d8af9127e4a6c40c88130382326403389b282bb02f400a814903860e6c1b88019123905263be839b017a461407e9491003200ac9a08d8f225a34520a2c0bd073600640a2918526822ffa0a2c0bd01fa0e6c00c81c32682033e7a98f4f08c6358205ec39b028a02f4067814922d2176a067d333017b051419180bd07ba0e6c0ae87a1019e30141cd80bd07ba05140ae87a1019e0c8ca7b80bd028a05743c687a107360f7406781810646071478d802b26860b7c8e78b5c838b0c341c2832329ed060605e81c503720e6c1ee814502ba1e840678323003200ac9838c690bda301459e830301d60b7c2508180838b02f40ae814507360f743d082dd019f0c8c8ad8235019e002c2f182b7071a3c420aec39b212e05720c0c4bf007905760ae824f0302051419180bd0736319c3ba81f10361057612781d3038a06040a280bd07ba0e6c00c802b037a095c65e8a0703e6057415988391825095e19191cf05b612f40f89268849f0714160814483eb0c0c040877483a705140c082df064607c20e2c02b0032051419180bd038a06041cd911907ba06e40e981f1980a0da4a7b41d3a232029c19183bb05be319c3ba87330e822ebc1868c0529ee0cac0f880d106460fcc40c881303a629ec49184b32331074e0e990d714d906060c08145017a0e6c63381c5212e0c8c60282c10cae2b320d8c79128e619cc1884181873602f41ee81450646236c0fa41458736051400c9340828b0e6c0fa802b00320e6c05e83bb07ba0cac4618f29049e060410683f11032204c0d881450e5e0e0c67d90970ab1093e4a2893912864a6494d41f5a12e30120e0c3dd15ae0eec19588c321ae3ca457b41b1a77a29520c0c39b071a051684b94f681bb425ca4840bd873600649a09097059502c601584c0807b53b4740401981ba051428a80dd028a1b4436a80b1007a006408080b7017a084c9d58b3d03620e1c1c681c103f62bb40c093fb242e39841278a1e838303740a286d503620e341c380190182191c058803d020e4a7c5248882836300f400c8101042603740a286d101624eac59e86d90daa03043238107091e00ac12b81b103824a7c1dd94612655070606e81450daa1b6401e8019020e030432382570202084c3688b3d01622bb490b8c1d06f631620d8c0c10c8e041c5cc4145816200f400c8101016e02f408380c104261df463383dd035e2bb40d881451fea445c8ad91970bc251346f441b1820e)) (q (ReplayFast.packedGroup 6 0x1fca1a1d3a9091e0144987918b0a66548442180a1281d0d06300861b214218f4004853525f90cee8f68403080a024489e85e100121094292868508c236a218ad27520960c54289833186a6390218ac403080a02442f08009262a40fa189c0370f990c3e9528e9685bb0d4c75a42d98c02449c8d8863c858b1d2c2ad42b783da454215ac665134d095612a92fb04ad095669e86bb04a90a267568ea508b634ea137c3531d5909962318d3a84ab00c45f886810e62013c03e81030216005497c85e704aa095c132812b18250996398804f27aa01f42ed86e304ca0bcc0518c1b18461a1c41d426584a2047c1a98e6c84ab45a412a425784ca339c7f48257203a2fc426894a884cb09943408eae84cb095c1328fe71fc645a46c184631fd1099612b8fe304de3f2c13289e908221f9407787ab141909be5c68fd308ae3fa2132c3231ea9095e12b8d3d19cd095e7f48f971fce1a0475793a50a16370c3528d83012200342f284431fba139c3f2851d0a4a1eac9818fca84a3095c7cb825084af095c6908e1108c6385212bd16904a3384c1288e1484ab041c80e8c8e84a31a1c6f2424f87da3e52112c3cd1c1107de36480f280df4d040fb825505b20bec1918327049e01bc29a8a5d044a402c08f4225a68208942aa81f705b20bec127806f0f4e480443a883d11be03bc1938535084250ac7d08ed3060600541918019245a45d444e8a65014e37fc2c08468849f4d04112855504aa005416c83230f4e12b412b80a7049e48b41284257a68208942aa82551f420b647698303002a0c8c8ba8867023d093e11285550f4e480443a883d10ee20cc256824e84a3094408f424f814e4d043d382250aaa237c2bd846b08ce1a1c21b8431081a37fa112c1f72682005429c821723da2b420fbc1f70aaa12a412a824f268207dc2aa8323044a084c1db811e84ab0c8c9c2424fa68207dc2aa8fa1047e0c8c12788bb2705093e1919086844b4d0416c88df002a2b446ea8fa11da60c0c94783ab04aa08941274251827a15fc283424f8646047c9a081f7076e15520fbc323268200547698217061219147498ad1215627ac1c68fe4838b320c64e4181827e05044c640539462014a08cc6451f01043e1948976819b020c1098c4a81132dcc5f89169244218043cb8db50d3a1a944518251049e2fb4a36908918ce02241be837b0266033479a84df04de0cc488888de819b51b417983e9030102266da826f11be03340fb86010f2e2fc434e86a518ce095c0f2916917da4884a3688a30f260f9453a80890cea137c340941f03890226300912717e236d434e86a518ce45a45f6922128da09bc46f80cd03ee0f941dd82510c2e228c75f848f083e19fc43982652652335c099833b02322fc46048089021e04ec9b58a1c81133f1c6718fe11afa3c7c77a83fb0111033613788df0c022fc46da869d0d4a319c30b91692442228c75f825703ca2fb4a368251091e19f414481330616033417382c91f7a043c09d936b0d7e293a159cfff1b0a116c7f8428998ce4884a36869d29020bcc539426f97e236d434e8bed0d0253da12bd16917e22c1c128c25f224d093e23c84b6847b083499f42358b022a9a0e1c941009a070a05dd3fb0176059c10c8b7483eb0f3c54541f1899a1bf20f4cab307d20ec20efc3e529b60fa20e9c71d0e8a2c220cbc32305f2073c0cb41d19be63e141a98e8883933b2c1a98e36838b537c35c41c380962bb2093d2c1070d00ce01981270efe2eaa0e0c329251906f61dd81bd064e06ca0ded341123e0a8c17841b3879a27c20d8d0752715060617c88df058905d62e9821882c31814662415d87020a3a03dc3cb06b100b60058c1e803301ec1cd802d00324fec0158d0b02ba4d040b08175091e12fc50893d316c505d66859341077d0586016807b0c46057603d839b00324d04016807b1a1600544cc839b003230742d041458dee1d6a0a1cf431d120d1c6f94005800a439207ac00525e903b600281de816300143db4099800a220203dc07b02860064015860a80f7050c016807b0daa03b405880190056132c1cd86bb07f220843e480990b9a191c0e781490dca4cbc5aa929d1302279c0f48288813300b403d86d50056050c00c84cb07f220840a280b10d760574053809901ea2d1425f932f01fa1b940a48f5882bb52442ed8541290e052204cc02d00f61b5401581430032132c1fc8821028a02c41cd86bb014e03d40ba932f0c521b940a4905b183a02642818541070e4b04a77841d056a493c89a40f596aa260407a89e682931dbc3b4871c828b050c016807b0daa006401584cb07360fe4410887b1b1e47e4a59869315c9050e1cd801926fe00ac1918d8f005a01ec36a8b7f0d7631748fc887711524cea03dca05028a050c07680b1073600b400c93fb0f421b4c366831502921da439f90eb039e3084331815d0702236c03d415da7f61cfc50186d321d60a4414b8251249d052601680b10e3d051607680b1073600b49fd86470c0e0d143b7876903a1050e0a183130059050e1cd802d0b9a02c400c8bcb27f649dc14b828f0c3a190c9fe40fd864648ca076c0b1005a1d9c38f80b1005a1db42d187c50c0a1b7a058c019005603b425e80fd01620e6c0168617227a237c9fd906d0caa3da207ec0b1005a17fc3c9878d01fa1b5441b40fd805a02c42ff840a81db) (q (ReplayFast.packedGroup 6 0x45a400081cb00ae4c9c0638941012e02548a191ed0a6604d41e5888302cd04d667981b118023012072c8cf20ca494432c4057839647b48b481f90d020a4c0dc81af00ae06fc9fd80370a0245ac2f0821f1106542c1b48aed026a0394469421f837206bc14988ab0f81072e3408313042a4fec01b8001214a51040e58651244907e68f6940d22d617948f68501274a429488e93fb006e39cc8b4800103f2087c6b493ed264e031c0658941012e528c1dd93fb0982548424383ad04864b6c51e833d1d81090e11a8f9119fe54ec821421fa2d617942f1911d00321304a9083ad043e320411ac56b046a2aaa10fd2e1293e026c22592a5123e163a0fcd0a5223a00dc73981c989825484448418990764142074d2ad203e27b2049cfad155e161c54c40519c2a09bc7f44023804615dc52f40238cbe2d4a000c0e9039245ac2f093a90bce178c8f693a5006e49d4000805106de301c082918b01fe0e9c29a87b906a2062c1a1833b18ce09a2000c02306820004340809303124b3c1388c96831349d43408001068203a40118093062a54845f291ce8127213c744402386b207248b585e1275217cc01b8341214a00043409275171a4b441be847f03f20b741ef81e12712062415d82eb17ca43741a2869b00463b846e68cab1d9639d4732811d0042087c0494023a4ea1a04000834103924294968803722d617849d481f905ba0df423f83df27120aec17581e103122f9486e8345197210d41a980231c9e37cc6f082431bad0d1665c8d171dca415c7c28f391e1e008c12141f983f20b761a282dd069e48e21a2cee501e60d3480340e9839245ac2f093a90bc647b43408533075210940748345096a174c4a08c37254e07e41788421173d0b7616e82c8868b0ea40e4916b0bc247b4299842501d200441b793a90bc64e9401b90a518c22bb410a86d70bae438c1a24359a14a0d64000868124ea0dea0e4d2750d0200041ac81c90a160244852837b9c8e413c1a98ed88487011417e851a83930d64000824303920dea1a0c34122790dee6d5845f207e2e3422c902a8393024428980010d0249d46ab92750d02000412180910a260dec22c81c920710dee00082430d020dec5c6845f06290dee6a584591d962e3422f8ed484870d64000868124ea3b7482a904d0122144c12143598a4a140440b433b800249d482a86811dba1fb4121c3531c95000693a840d0676000497c92451a7a01445f8836f180e17842f185e7084614ac299853506a20d64343824286b300049228c0706b22e3493a833b1a7a0dbc97c85e30bce178402884230a5614cc29a83511aca1aca1acc0010fda34f49228c0700a24be42f3927506760dbc2f185e1084614ac299853506a21a04640846327ed0d46070801500a200c49688843074e02840c58489281e319c01790fc80030cec93a8001080610142f08009084a14941bd8681254247b40488351076e0d621bdc33b000247b404890c7080617842028009084a149429493a900160efc6cf845b2046120c240837b16da0e6a1dfc33b000247b404890c7080617842028009084a149429493a908fe11f41bd85c907371c045b34359a08236b45c6845b20590d466a28ecf171a116c762400186761a0493a850b00020d4476b8edf171a115c76643518d02142c000835106823b6c3438e8486a314042858359000245ac2f093a90bc60d04289833b0d0249d43aa83bf171a120c87190e71b8e0e6c576835127da3a0455a830917ca2b040a7936b155d0efe00083410d02115c76486871cfd0e6e6e383511d6100061df8359006e0d048b585e124ea0cec28085130a164ea41cd837d08fe0f7c9c482eb03f207840c4868117ca437416f82bb171a17cc1ee83ed01e64f143f287f72132115c81b8f6f1e5a000478043ed87ba0efc1ac8037068245ac2f0927506761404289850b27520e6c1be847f07be4e2417581f903c206243408be521ba0aec5c685e506a6115c71a8c8913d21f941a487f721320e7c6e98ddd0002378a1eed27506761404289850b06820d648b585e127520e6c1df837d08fe07e434085e507ba0d4c72486871bdd0f7e9d481f907950f767da839f079726a40ba81fa877f49d419d85010a26142c1ac916b0bc24ea41cd83cb077e2e340798457069a3fca1e5c3bf01e60d3480043bf869e0d4c16443b786a60d3c70e439b8d0232041db916b0bca1a044488cef073e0e6c22b9026873745ac2f185e107350ede340916b190217942f185e106a62244677839f08ae38c41cdc48321c62bb47d84385843a41c21bec3a9096d0dee1bd845708c636545c68d9e86f7369c81d845b171a40a21acd2750d02144c285833b06fa0dec22d8359070a2e3464043859c660d4c819437d88ae118c1be838506a635045c68d42870b36945c68d9c86fb34a45c68d2686b33b445c68ec686770d6419d850b0a261a0493a846108ba0dee6a38d2b06a636ca1b8c21327a90dbe97c85e1261d0d6619d83410a16144c247868124ea45ac2f0845d06b214cc1d48417261e30ac1498309123e0db67428f7f06a637ba1acc33b068211748b585e10bce178c01b850b0a261404340927506da114c1ac436daa42123c3408015239e2ad465a82592932016c9aa908b26a201bc87d943322150d66a908b4527522f94028930f0686210c05085350cfa00bc7b543458f1a) (ReplayFast.packedGroup 6 0x18f204dd2750c02101c00584030d0245a407480c90c7a4f042f481010bd6026a080d5190889026e07486010806101c005800f019218f430c8c452782040426087a30e3a1d0c00687470d8a0eec2ce85e9089a006434092f921a645a49e485dd0582047c25d8cdb01a207cc30f809b063a069c31f894311ea24dc2bb84b88137180434090d322d2026c08281991e7d04166f98deb08b63472080c4f1098103263d087190192136c39f844c81d31804201808926c61302064c53925dd031e340860125f24e3205dc35304ad026e04d85112279026e6b78bed1a3a0d4c3408d36812f35bc6af8d3719760d4c68e408d88c2239a02bcd8306a634ea011c02300ae5482011c057168a00049f28797006e025c01b85010a16000402b8b45190e4f943cb878d0f26026c33c8675254a1a0401185130a22353405d808d162215848e7844d0022096c65c845d196d02ee340803700624be400a87750bce3be403b837103d2374204dcbf12142023400585611611025e2708fce80af008c28580010a6614e402b809721021f8c3c693e5145603bc252849316922d0c4e78b470b1a3e6c1ea81590dd607fc40e8e91272221143d688610765025e02b85390a66008c646809708da1294255891512de23f44b4815907f2326c40e81390f9e218445491b525ca3c8c3198b86812f1294255849312c9015e28980370002217c35b8f690047142c2898511006e000401180570d02217c35b8d97012e114422f8d9a812f365c2b68d5680af008c19189e30bbd008e01190a1001600dca1a86810c52142c28985010002548429985391052015c22682d91b2e25d49f88973032e1bac5334057a5c2025a011c50b0a0200dc000802325c2015c3408097812e026c9528b13061e0bcc331409b894a42ac17982c2812f157c923855c80af140428592e1064600dc00086810bbe2d1418782f28047008c191803700021a042ef8b452a4252d464340238a16144c288803700021a0401187a30fc6232c0f28c670eea122c40a8a2b27e2365c6ab813b08be392a011c4a5006e000400f80232a2e1fac6cb805708aa1a2c81740579b6200de00b916b0bce491428080370002015c04d85e5203a45a404b8017006e026c083901d0fda39cc8b48dcb180a1a2c145409b80ae4c6c00b4097802a041407f8077119204ac96086e323aa1f4407483750e61015e00b901d006e39cc3f68057020a03fc8b585e7016e0054371812b1826000400b8057020e34f4922850122d6179c00a92290176457c08280ff016e1b8c0958037203a1fb473983b9002e015c07f916b0bce0054083803700ee3e7426e838680af005c8b585e3203a34f43f680371ce60004920947d1a124424025804d03860bc40e482150dae1e3c95390e325e60a9c9419386802f429400b9169012e1a0414b809b09ba00646728057006e39cc8f6853300a2225c15a954300d2071204dc05727da4e9400b91690d0200dc73991ed0a2601444e0868729ed025e02b8017006e39cc34090a52a4213047074057802e00dc73991690002015c34090a5274a535c6728051012e030404d94931e9e1a1c7ef409b800245a400b805729ae1a0467280371ce642949d291ed0a02014404b80c1239e4b8404d954514524daa04dd147029e353c0f58fce812f473c0378c0d28e9015e02b801722d21a0467280371ce62f9426e8309214a45ac2f190e700a2199450489ea80af00dc73987a3002e1a0410b8057214a45ac9d281010bca1dd43a1812880af085c46591ec802f005c02b84dd006e39cc5ec4057a74a015a02ec06f240d015e02b8017006e39cc02e874127422f6202ec057006e39cc00b869d223a45a40008097018e123c852916b23da04042f085e50bce1404970809b03d6062c02e91211172032204dd2e10202042401b848f0d3a44744d4855f1d7a026c16f908f067e032676085c4818f025c02b80371ce6005c34e911d22d2029c000854f156a02ec2809095018e2d7c12c827526ba3432063cea7018e2ef464040c79d4e49743dc843703fa218c2e18875107a12a423340bb8ac2157c3c9809b27ca112204bc057006e39cc00b869d223a45a406080b7030e01bc04b854f063e2fa42489305075a3dc42808092812f005c01b8e7301821a740378057030e44748b490a522d626a42f08ebd05be22740e84057806e39cc00b869d00ae13741c64095816e423c5764057806e39cc00b869d223a45a40008057214a45ac9d285e321c637fc633809506da03bc19181890d0e3b7480d84111a1d025611a82df063222e202bc0371ce6005c34e911d22d2000404a80190b9e2fd442880570ab2524a04ac001002e457c01b8e730d3a025c5de8095018201bc44e8f74812b000400b915f006e39cc34e916b22d2178404a8097177a44742d485cf1901025e01b8e73002e1a7488e9169168a0eb204ac23504d20b7c10987fa80af457c34e8c810ab22ef200bc68123da144c01b80170192031c8b481f90526015c739916b0bca07241ec8b85098254846e54017824e45a40fc829300ae00dc7398011002e025404b8b9d017604d685282ca8177004446f8dd5075d025e01b80ba812b45a40fc8127012a025c0f180170526015c01b8e7306d208643068aed0599049e00091ed0a0214d40934057806e13746e18056812f1f444418fea80af1a040fc80371ce6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5c8ce419d80de06666608296819b033446f82d711c62fc47eb40cd91be0b5c47190a504a902fe06f80cd012a0bec05f807500de237c16b824b01be4fec0cc82950a79066619185df01de047c09e81a304a101d610b924500e9005e04a88df00de4bc419189ab041206740cc83f5104221ec9008acf042e005c784419d8646237c03792f1158d066603788df25e20c8c43c832300320f3c569419186462b6a0c2c631031106062998aa4818b19943618185018a1a343c08180830b1b0c3c2878311ba53120c0c8950ebd05b60bc926e82cf123c0114165806e059469e8681214a0be41d88687032d059669e8bf1200600dc0b1cffd08c6361a0a3c2f9076104c614b87230bfe4e32091c6050339045e1d682390246338201ec03d022e14447bb41178d023a0435d8130807b045c5e0803c82634294a7641238e5e463a08bc117213e37b208bc60517823a041a38f4d0a9a3cf207fc61b0c7903f6041825101c7060468140db865225ba04ac01500f20254052c48f026102560528323012a3d34083947a814b025405285df01b6037400a8bf10876017c0ea91ef0536047c0a89229149a3f5a06ed1f910fe208c09190591379036e04a80a51372177c00a8bf10876017c0ea811f003248a45868117079e3f6474881511499025607e80a501b602542ef80dd11c62fc41c3814701fe5524071940507a5051e1d58f4681ff036c04a80a50bbe4fec00a838701fa01dc03c805f23de43e40a881370276047c00c82131f3a48a407f92df038e0f8c197945081fb029406d80950bbe03744718015096e49a49fd80e301fa4e6c7a340fd80be47bc87c815102762934914811e81c755244dc841b29fe2c2a04ac0db070e231c00a8079012a03f407181318046101207ec0db11c6231c05281070206042c07e409581b6238c46380a504260254083810301fb04c416040958646005403c8147168a0b6c07e822301fe02547ac414784260054114854081bb036c47180a5002a098403b807900be03742478b450bbe064423680e10646059474e8ef1070e051c1af914d04263e740b1822911d611cc47241658032051e05280dd032244bc0ff85df0646017c1fc881d0f9e53c206ec0a501ba529ca5f801926dd037606d88e3118e029406e81070206042c1608387026305942a040dd864648d206dc0db01ba0c8c91a813101ba0c8c06d8713118e029402f8b450322051c0ab917f002a0eec9b7888b0b6a0b420a3c4a9166d04c606e832301b6231c0528131028e006410981171eea00dc2d74147802a01e425280e28263037406d88c7014a04c41918019094603f42728f748263005403c84a301c70b6c96482bc81bb036c38988e3014a177c07188df05ae106c06e8123803221ac08f40e3814a177c02f8f7501c6006408f8123159e05b44dc41238bbe21aa071c5df0536045a06ec05f08364e6c8ca813110fe13ec56940db802a040c08588e3014a12dc93480db0e4e037438988c700ee2fc403c93fb2452293407192450a6a2afc24f810194763012071d2290206041c9bb80e281bb231c4a58a1707d20b241d182ca81b7005403c80190f421c9c6e18df6814b491406d801500f202943d1859d1ce637da052c0db042e0374081894b020e0294463801500f2285c1f482c92922061408f40dd81b62fc43f18a1707d20bfa06dc0370032036c77b80dd019a172408040dd8032167c852810081b7006410b801500ee01e40f680db020649142cf850f0316249c1138198814b00dc00a8bf1087602949148079080a429442f40a5814a005403c92c902ce0fa450b801500f2085c05281230592069c06e412396e21cd40a3812303da037c14f40dd81ba047a0d3c13702ce0fa450b801500f2061609d87fd212e101c3028e9e814b059c05283e917e206b40d38103030906b6052803702ce0fa415f811f142e085c5f882ff0206252c4e941a7806e4c62052c037002a2fc421d807700f2069c08180a5019a17241b840a582ce085c01b801517e210ec91481a7020606b41f18b1300ee01e42cf885f031602940d783a10362141457741b1802a01e4a358446835f0f8c1b98eb8835b16e42cf81cc834f00dc10b8ef70d56062c9224199842e175ca36878911323ae20c5c59f24e5061650b82fe82cf00643d192751bee16749224145a4ea13c209cc6dd03ed04a61948916824f06b40db81fa820b45940c240e98416171c43b886125ca1f3c37591b5085a1ed2063d1150f3902262ad8836801f180420180c70a72031c0748601080e002c8b48629098212dc04480e1001e3eac3208c43257a11340828f1924ea434c20184c129c204ac203800b0d02434c2478127177e151c03794df1825049e2478127025104ae3d084da82532efc8ef4127aa3239c2082c60101d2003c621868125f22e4a007c0c70c72130404484b70c02101c007800b0012041421292bd0e521c5c0e94105a7c2031a080cf7d039d031e06380e98c02101c005868122d21cbc31e93c10c2e546493a8c45098203a404d82f31c4a174441b409b8e5e180431e86172782546493a8c450cc645a430090d30806026c397863d0bd649d462284c101d204043408c0482030e7c42f83e881d31cbc30091690c7a185c9e0951924ea311434090d305f2198c16540c985f201bc1d8409b8c02101c00780090136186c88392fd028a) (ReplayFast.packedGroup 6 0x2fbc59a8a7684171e8c84084b50a6608a4105899c845314e402c85330c6205144d08a8f0c5e2a7a06cc0d9045908963d1856702de420425a80e90b1201bc53f82250a6614e435780590c8a19a43188f80844b296c546820307a23ada0b7c0e90ace16242bb814502dd082e8058a8282df2a5c542892d134201a42998a9f11c20eec1e0921514f103a605689fd01d227dc2b8814513f503a605689fd130a03a402c89f302de1f8c2999369096a27e431789f482df01644f9816f121903a6056853913f902b62b38583294252543a08985041602b402c84a90b8e21dc41988a913e630c4074934913f227bc21884d922dd088e26391a8844312dc5f485ac843f293429392f684333c9c02142058c2609aa0dfc2f1037e0bca0e4cb9321820b7a03ac1c900e905b61e2816c84030f5c6c941e98012094a0ecc0090555074e10e8614831708540c5412b8daa04aa0bfc17f02a9073610483f4839300d49cd41c794b217c20e2c55919c904f61fd8b8081f70c6ca8140f984ce146a06ac4a529f902de34e838a80b303e4556805900de3aac18d81cd042e29c44ff81c7002a3c2405380b707b629f40e2817917f502de02c806f039a27fc1c681c5214a089202cc0f9155a016401589ff040602dc1fb88210fb6076406a8a9b0ace164c5548e63027a269206ac0b700b2074c0ec930b0ef902de07c8aad00b200ac1e689fe80b32ac41e789a504122ac40e480590cca07e202cc0f9155a071c4d2820907ee207c444881b110e2ac40e98a8903922364332858720fe4cd434a8a9b155219ac33680fb1ece1b5c5498931016e016406a41d383920eec0e98a9b03d22ac44d2820903fb19942c381f9a3ee4cd20f4c0f9155a00ac4ff858910d226920e9c3bb03a6076607c8aad005627fc8d088210f92269454481c903d207643f141e99262523c07b41d981f22ab401589ff2342208442387db0d32072425a853315262a8c3369021081e16ec0ed847108ae460a0e9c3bb1512072407c8aad1562269410483f7103e22240e98665266a1a5433680fb152612d449841d3877603e455681c70b3e085455885d70a661e2455189a502b208241fb881b110e207443081c90cca41fc99a8aa90f0a2b846c841c981f22ab42478a89096212644988beb152504be72386851c8903e607c81c9038d03e60e489ff0b7e074c0ec8a6307b604bc5fb8eab01f2134ca4183cd232503e60978931039203e44ff412f83a6076453183db039227fc0f4831b002a29c41368bcf038a0e340979221079a1fc470441e9839227fc10283f9104221ec9008a8883b307244ff8583039227fc10281d910fe170a0ecc82318f1074e53e81c913fe05e41e084a90b0607143ee41d18b0244ea0e6ceab063629c40e5c015268d07262548019156250841e78ab0838f26944ff81c70b0a21a20e3cab1040224c454483d5042e129433291c914e2071c25a8c74838f08044988a89094a0f5433291c914e2037c2c68015084e029c0d440fb8c62070c0778eab01f507164d2813b13fd070e4d28631133906ee957879482df12c40b74023801e44f4011803c8373103c80741b79b3e3b3c8ac82e1207d06c61f1801907c106be2fe85fb209506b6302854c834f130401e41a58652248a0d1c1f32889067677985ed29bd066662188a0822b49d434e40bf817e198a089cc7d1a11043650b83e902c904260ac8c9a802f005c31882ee802f04243a8832316fe005c9cb41098226042429c810d0b0e4de2086c113021214e49bc86c9027e0432089c1090a721d4400b8f330c55043627e84fb10b904260848323079e177c9b541098ea201bc19192ab103a1f3c08489451cde05cc8518aff0df62b3a084c01708350376455801e819b04ec08f40bf806a0c8c6c78035064602fc1e683cf023e00640c840bf806a4dac62e407586464dca01ac01700de237c16b824d232e4fec04a8035050609ec34e88ab15e23c1a01ac01700de237c16b824d27f600d408a806f11be4bc416b8095006a43fc300938c806b02540d64017806a01bc46f92f1070e025401a807511be01bc00b82d7049608fc06f93fb017e033410b94d71e1103361918541052a047c3fc8835161d02fe46f806f25e20b5c11f80350b4e025403a8035002e01bc46f82d7047e4bc4191830915ce2ba416a90a515ba4b1c1dd81bb101e1b5c21c8ae280eb00d446f82d7064601d45f888e3135e194c3fe8fe480eb00d419189bd00ea029c00b89bb0dda237c8cb829900de0b5c125823f01be4fec05f83a7136a4b5c40588a5217e26ba05fc9bd023e088410187d9103a208440c880d0fb6204c96b836723fe26d40ec89ad034a43242c58579137226cc5ef89b680eb037c191810d22ea044410b811f091e52dc4dc4035806a01d419189b90952037203ac53900e900d605f8539017e01bc46f82d7049a465c9fd80cd006a2e8434e4035819a02fc03788df05ae092c8cb93fb02123c246ea81a3052e00d40cc80df27f6006c096922503f64e8c08985990e91066608493fb11be03340378f09232e068c0cc4109833a003c9fd806f11be0b5c12680bf232e069c10982ad14520f9c051819d021207840668323052e1824a6c850b2a7e0aca0d3c0cd11be465c9fd81a7035b530c03741a780de237c16292850ab50676066821300de237c8cb93fb022206740d1c729058a)) (q (ReplayFast.packedGroup 6 0x1e940518037096a006c2e485370a721c9c39786810806024420285e10bc60024005800d2a0e112c354801d01264552080c40107c9028e01b821700363c22050c093030a016204fc06f14ae19a47a940778d02098467d8116808700ec44c402f879e269a016c5691319006e04a801b020e0dda00dd0a5002a01e4202801b0b92005403c822700ee041c1b88539203a00b40808227002a01e40838095070e04e408c402d802a01e420385e30bc20404083810302162fc408682911cba2acc1aa944c8037089c00a807700f200b405180430cba02846e18103044e005403c80770036042c3cf815f025a1ef42b08789029100b625b8227002a040c085802d03d62e8c00082a6805b027c25b8101044e4bec00a807700f2041c081810b17e22934000906725de1e4c2b28165005a15046a68095141e110417c8391093e0534134850d0d6500b60b2800125de2934080822725f6005403c81070206042c5f89091005e14d46a6802d012a283c17c8a7507c900be00a8077096e0004977906702ca089c03c809f0f26159408081070a8600bc0b782690d6505be113801500ee01e4083810b0a264f520b2c60f0029053625b867525f600540858bf10a82353404a844107b22e2a04fc22725f6005403b80790206042c5f8812d0dc6027c5e2814d0a4e292c2a084411a9a50fc977856302c904060b781030216005403c8407203a179459e8103021600644a592fb17e204020b7c095044e005403b80790206042c5d1816f055209f20b2d39f0a5a13aa0a6c4ff043d052697d810317e21e443c9831111c61f0a09ccab31746423c526411987ca0592072c13f09da247c33181391dc600640e08c8d0232419401780e50d8e09441c3814920de066c0a64149803232340e0813f078a0b240a48703051a42d20a6cb030afe215208cc4ed123e05343938bc10231053609c8ee3003207042c4813f09da247c9fd8bc11b9203cc633814d0efa0d245808e00827313b43a8813f0d9203cc5ee813927f63e1ca5242258e860f6ca25422386522452045c3fd01150866824903d09e638fa105c297012507fe613900c83ef04fc0fb41f185464ed20e5cd8d2026116c80441c3a97a08620ddc13f157106ae8499180833f02fc01e419b87b648520c7c17904060f340ab832d07320fd20c4d109115505965148164830f15040009398803b32dc6358459003906063858743142d04e63a8813881ff180407f417f8e7e1cf4462943e8173123405c853082ef020c48b825080c3402c030416f87b644e204ec09d014612320a7cd7100c63ea2098c6c90e6e0f1c2be412b84463e6a08cd2fb026103e625884ad120d013e92b82a503e100a65f8803720ae00a408c904a805300a401880150456370c02790a501e6491428080bb05023424a02809504320bca027d0391b7200c46e1845920a900a601b8fe90fda03cc6dc812b0ace00a40278f0f007e08ac86190571f0a0b4c07c82fb05fa3ce492284590a02086481c412b9a7a415208cc68b1f0903ee2fd8eee81b31a0401b80010576036489e8403080a49142f1800b218a04442db844b0b9203ea06cc5390c8a1a042db8015012600dca8d85390c8a142c00080d881f7024c07781891f8e0a242088ce281b33a6400f8f4e818306ac6bf40b393120552049c0b3003202cc2b380c1012603640c382152425036606080d9153a15c455540d98b0e15d454b40c181b203ec0608581125e08348e7954506524ce461f933515221e0c33791f514de016429a948c81f70364060853900b204ac33288f31f2603a610684ab23ea1e0c9a740d9818224cc4d3823715150306059856701b208d40c380c1155e12a40a7816f1ab5030606c8235012602cc2b3858101f60304037801501d103ee0c3814e8183473caa288d7030e084c08c8a610182538493981bb01f64d1c5374119a39e2a1c4d19545030e046402c8209282a420c75b8785103a207c54887cf10c222245f4869502a214d455085ab0a45046654395450e0a18c408c40e9a68e476206cc0e902ee036450485871699036607485670166084c06c8a9d0ae22aac0c3921281b302cc10985670f4a175c25a848f0a6e03a42c3817f133e09dc5408a95151a199406c417781d205dc2c3817f133e09dc3378665195d05de074856701662a742b88aab030e084c90940e9816614e402c80e9134e2a2c50484a529fe05be03781cb0b4903a6059853900b2159c2ba80e9038618c41718cb081d314e402c80e905de2682074c53900b214cc0c3814f01d22674062c4a5018903a60e680e9103a207c54188a91112129433292cc829f0eec0c791aa81d31bac10486970cc204dc1dd86d6816702b452380b301d216344c2812b8a7219941048c6f00b103a60568a47016628044d381ff030214e402c86eb141219840cd89b0816702b4a6e89f70b1a2a72056c567015a03a42c4816f29262a641e689a3016624bc8e78329234220843e4855301ed02ce4d181ff025601bc530933d234202cc33488210fb6053c0bb813b033d053e03791a1103a21844d1814f098613645508159239e14843c291c2825704ac02c89a303fe2a1c8e7863129fe476400a820b096e45cc14c82a314f64a440bc83f520d61982105cab5082505be07485770b12159c3d1816f210212d4112820b152e2a0413b8a8d133e482c1dd83db0b76) (q (ReplayFast.packedGroup 6 0x8b601488ce845300a4659422780522c0a111c0290cc508860149240843f00a4832421780522402109c029129901f6014807c841700a44954201805224820f6c029121907ae014894883cf00a447a41e38052258a0edc02911f507569fd85f0839b00a44aa41c3805224420e0c029126906ee014895a835b00a44ab41a7805223fa0cdc0291215063e0148966831300a44b84187805224920c2c02911f905ee014893a82df00a44b2416d8052253a0b2c02912f5058e014897882bf00a4497415b805223ca0a8c029128505360148952829700a447b41498052256209dc029120d04e60148902825b00a447c412b8052242208cc0291265045e014895e822b00a4478411180522462086c0291229042e01484ba820f00a44be4105805225fa081c029120903ee37c814a811b1a1404640f986ba2462077c0292635006e00d8b9681c302bc51640df83ba45fa06ec0292a42069a06dc01b098103462bc8203182e04ac1ea845b0991032e01482ed019503266f9834b1e8502660ab86ef01321a8c1b240bd89662452001d003006e058c6e186a500063fec534883a816b14440d640a5a4ea02943408d42814b36948528f3a812b14cc5a8407981f211ea02fc0bb04a1015e2fe80fa806b301445a801e805b496c17982a9263900a600d8037160a00b4014811100f20292016c03700360254088401f864e02d400d802d003e00d406f803702220be477b8cf724d20322016c0b50036007c01a805f005a238c088872b05d6015a02fc0df003649a418580c905d63bda02bd173019100b605a83bb003e00d405e93fb00ae006c8dd805f139a267408289cb005a0cb440e8819101a204c386836302d9017e05a801f006a006c8dd93fb00ae0f9406f805f0fc60a1a02fc0b5003e00d400d83bb017a03248b982eb0222017c0ea40c9968a00a202bc02901be471c02b82a3269a2d1400d82171dee1b6ca5891d4817b00a400d91bb13e644c408283f51446207440680bd144e015c51540bd931a055c1968ad506c23814517823f146a14dc9348240816f0a8c1da88ac816b02dc19480db295a4dfc05e801f01920a8c6fc80e112e24aa441088470fb62074406895d24aa098405a832b09de07c4111820112d502d64b2866d05f6499c1b08969047e02d418580d108ea14dc5a240c98652036c05e94ad04c2007c17d8961077a03248b98df912ca2574336832d07ea2074410880d108e2b5405b815706c20e6405a81db01dd036e10480b681930ca414c80db016e25744b0820901ba032408340db803e4dfc1948961077a02f4a5693fb04920e049b8804f016e0544147805f1d21032619683bd072e4aa205ec32926fe007c05e80c901c225c41e780db09de07c4111896b02f615a206dc0db003e52b49bf80bd019203844b8810309ea042a081c0db017a007ca56937f019203844b8810318220f64085c2470445040e2378af3031245f2070cbcf07b61d0c0f081ed04da480c7d38776819302f4064801901c102f6a56937f003e4fec12480bd009e0a3c5f88cf8817b0c8c49d801f295a09241c080bd01b602dc4b0827909ea25c492682232a3a1b0c081813b02b5041e4b88019122902f6191801f06360ef4a56824929de0e044b280db016e19b40e6881d1042206440d880910f6211c4098887093a25b408180bd03b605e448a801912e21b0c39b90b701ea0d5c3af86e90dce17ec344887d2359040e104832b1bfa25a437585bd06964cfa05ec39521ae4b7414c896b12e20c3405e81e709e10386070822281df124c23a40e1816e0ca406ec95d031e258205ec681017a4dfc00f8279003e0e1c0c480dd0492342497c804d0dfe17943cb8abc817b1a0405e404f846208cc124804e81b32f049228296819325744b789610b2e25c205bc32911f900a601b80b7248a140400d92f90c0a1a048528d3d000202e406483310051032600d90a50d02320400d8c6d03860bca05ccd431daa118c76840b7806e006c08840a18106094404fc1bb055d01768fa83cf2349015e33e91c6803b5554727401b80ae007400d927500ba150c0c380b680bb036402b871b0e5a006c93a869d214a000401b801d096e0384340800f091e0e0c0508dc30d4a142c04f80090016178c29e81e103c6084c05c8221272619f4668844506fe3c9402e40a18036007425b80e108da0284583801b0d3a0e0c00e84b701c2084c06482f3147a3b041b494db03be32b4633848c8143006c34e838320be007424780ef00ba01bc05094751d820dac10980c91bee077a04fcdc30d4a142c00685e50a7a027c96040d980ae006c93a869d07064294340800f0389027e13984e880af1a0400785b7003a12dc000800f24ea015c6a692bd214a1a0404f86a50a1629a42f2853d0a924b0490d8c12813f006c340800f052e024c00e84b7000200dc852905f08da03bc04f40578d0200dc00d90a520be007425b92750002003c23680ef0a86142c06c8057013d036634085b681433e6416384d7170e0b3a04fcfdf1f8e3a645c38ce2803b006c25a801d013e003c08185370d0203642e48533080a100c00585e308960a5c0504103896a14ec2e4809f00360074007868101b2082c74c40d9801e00742db405784a2015c2318050814718c431a8058813f003c340801d014603642db809e81471a0400d800f052e007600d8115071a) (ReplayFast.packedGroup 6 0x8ac08980b50456339414b80c5000a001c01b8d6a800f001c00d80931ef50316064803d006e006c06740b5818a00f405a80c98d0a0012062c681006e006c93d40b58d023a1a058cd6f08c63dfa04fd49105f2027c08f83d701620b2c0428082816302fc0c881812a81027e1e7801905f2064409a4085810a023e19186690009021e31880c4810b021c0428005011e027c29c92b8813f0214002866503d612ac74e809f1379023e05f80dc810f021400bc017003d021604280dd017e021600c87a30b3a37da011c023010a00f401b8d6f00363dfc2318004810b00143428f8280e70ca40f1407186520592022c04517e23b743438eda808b329c00f804500e23b442158ebb01fe1cbc7544071994e007c00780458002064a010c3251976449200bc191002e01d2003c4610079001685280b5000a51947bc40058196334c7a980b5142a3e040008f65085a0fec5d38ef10c26011410e85091f0a17dc88e82611be6008408e869b09e62e6c28f8071070a1ea400382450ce21eec417885318a6483c39c800480e33d4c05a85091f0a1a6c0658cd31be601cc0b58169142a3e040008f65085a2e9c77880450bee447413090970042021406487bb00e202c4043808f1ada0ba478e40b181a610b43098045043a02c40768893100e1f1c5b58419053a443a064c69b0bee1eac42481d310da483c324843f08da15142278f6c80e7032c6698f53016a28547c080011eca10b41fd8ba71de2011410e85091f0a17dc88e82611be6008462787bb0f564264424886d26063fbc236835f01be01cc04280c91ef21a6c279920f03a6105426a8f6c8193032c66980011eca3d4c05a8a151f0244741308ba71de237cc0108c4f0f7642647f7835f0a123e1486880c881bf047408d80de816b3a247a98df306a6050c05a8f8481bf3d0c8688f78819740747448df325f60d4c7c240bd894a05ec24a8adc8143059c89e404f870209240a6804f0e61027e318809f113e22c49db409f8f961f4c2fc81dd250d00a6014809f0032043493a80a109e214e429b83bb04f60ca425383f1103a21843fa8857017a26444c78993098a3a6c2b884f909ee262c1a9838124a6261205ec1ab0b1215dc4ed40a186520372014c029227a129c01480a1003202f42e480fa817b1e8493a86f0814300a400c810d07764dac05040298a7200a400c810d24ea129c05780db014a09640658e0e813f0ca4104809f091e01a408683bb07e220843e480df0bf1027e19484a7007900a604f8019021a0eec01481111e4212bc05e4111821a0eec092801e805304341dd8028813f00644cb810d077628cc088899500d20ca44ca917f07e20564522881d0a6a1f3c04f817081f7020c01e812901f5043693a877d1a7a49d43be80190f4204342859392821b49d43a3853724ea1de43828bc10806180420291ed0002024419a944b0efa21c400585c90aae06dc242813081cb039411440298b7e0064014810c802300440f44013802607620d0c0ad0485035e21680d68333073c5fc4053a116014a0bac4a903a105be2168b868073543c01c415d864620420a6c24902ba0e040274131894a05ba090c17503f503ee9d382911be103060aa8533029902b611980c1223a06cc3898121026203040d982410df2447403780ad04ea066429c821504ee1c9c0fb803b197603ec5e581bf03460e220ccc0ad223a01bc01b8e5c815b090488e806f00321e6c0de827b03da06940bc80ad23c249fa098d11d038a095c0988199034200640de936a83430714098819904de095c2e3887f1046090495582748263071412b824100de10845b28535054609dc0d281a1026207b400c8274838b03040d98713223a04860e48727038a048428985cf04ee0064364827483934ccc06041b3870603020ccc48f2875030688e80c10b6e082a060c06f1aaa13340e481990c2e030411c8083025209420ccc1c91aaa01bc186831105320a8c0f99371040606cc0d28329040103065f680151aaa01bc0608b93041503063ef823b0c0600340cc82a305ce0cf406041c99aaa07240f282a7062107260378d55016e07241bc937103e61f7c59e41c99aaa072418682a7841600549a28b9283931ca40378d55016e0a7c0e4820a853f246c18388da853700dc17941998fbe066212bc32902bd07b619481ec84170904194829b003209d41e78257065214dc29c820b29f609da14dc17703da14e41e68257a39e095a101c06f04660a8c16f801503922e4c11d800d0fbe0cf20e4c06f002a2e4c0e482e724ea0302100c1ed040205e410183f5065a315214ac9d51516019c0c44291a2c200f2097c12f1c7505be255849302dd03e6255818e805300a407c40bd805202f2089c029022501e60148078809f4fec027428da7f645da0cfc029033d039601480e4817f00a405f4177805205da0bfd3fb02fd071e9fd81c6834b00a40d2419180520642144d3fb058904a60148128850f4fec15b410f8052043a0dec029037905d60148174850700a49f8427da7f60fba13dc029191909e69fd877a84eb00a4713427380523422138c029180d09be01484ca84d700a4884426980523b8a06ac02901a9099e014898284b300a495b42578052251a12ac0292499094e0148332849b4fec9ea424b8052245a121c0291d5509060148f9284734fec3674235a7f61d12119c029123d)))) (q (q (ReplayFast.packedGroup 6 0x2410b86650a7204ac1e787830d1e18c40c2402782560f3c04381848043199436481390042011c00481db0e6e0f3c3af88bd117e21844448185004e069c33691d3100a31ec348868d025a056c0f38629009e08a2010c00903b61cdc1e7812b0d821d7c45e88a900410026004802b811e079a004c009079e052c114866f0056161c0248103008e4432024c3d90b2a3d6a023c4a5030900ae0a5866f045204ec1378884804f06142c384ed094a1994013885910ae20fc45e84650eca1d747d784370776040c9fa81da804f04e42c3866509ee13f426184c5026e040c013883f117e1d941dd83d50dae0452013c1850b0e129433287511e5e119405384370802475c08a825303b629448e482990726052a010c6eb02f900261ec82a30011007639b80f50d061d7a000c01d0b920002004c03705e90006000810d00421e8c3be941b0c0a09e2000c02700560084023853f004200743d18403080a00040a280670216178400495172a25011e013802b24ea14dc20b93a10e7e13c4633801d174e00dc085809725d2011c111402b8042133c00e810b24d2025c072822c804f009c010801d00560eec0bb832904f60fc440f88890106094408580fd24d200a4059926b13bd009e0388049004e1da401087a304ba00248fd40278f461dd439f84f10092014c0134049809249d43d1802109e200740388403021610142f080090016096c584800120cd01c6010913d01b1012637c87030a7e008693a80850b3a00743d180270a7214cc34090a5006e01241c68251017600841328eac8093000401b86810eea1cfc63384db220a011e179809d0889009e085801d803a232c0f2859d0a721e8c015868102ce144401b800100ee02e427893630eea37dc05281af09160aec40a80271af618b40e587e5070e42641af80490692053c1b48efb08b23c0a00ec0710056011c5e08037000244f4041905f092612ac046824b192238b4727801d02dd011e015808300f62f0404c80471b46048c6e54047806e0294015808300e22f0482f913d0002025404880a90c0a333410c81ff0186011c6828c8a808f0fec02380b7088602c417087e507fe02ac32740c387f602940db903f19fa410435e80b0815300dc052802b010601c45e0905f00ee44f40008095012210240548ccd043207fc638805707f6011c05b845b088602c417087e50fd21f9c32787ab0f7e1ebc05583ff01ad02de7208353209502a6204800b00f6026401b80a5227a00045e0802b010648eca0d8161089a1ab417280a90ee62762054c0710f4606d40e38cf3181502663d1859309e2175ca0d860502460784146409580e2100c202913d000217940068317028a13a2048c07b00e200ac01b8091094a020c04a8163049618c489e8e3e812b129405280af131e29040348631227a3402048c0f9006e00ac05280e1031d01ee015808324ea13c429b807104be02440008335062e038c09740719a7a0884015901d01de1e8c2eb81e500e2238c93a8df70efa1dd463382f306223892038c7a30bae0794110802b01de49d4278914718ce2c243f981311af5019e98584050002451c633800d116501960a0954a80c30924127403393aa0624103808116ae007c0198b7923ba2d4429980708067007c019866f03123ba440c880306022074406904500ce081c47788ed01aa152c9a785f50c2619340308705031a02645db4061831200cc0408b5711de23b45ac806500c20252032c189040e3ba440e8b59105a2ce400f80330cde20644018301047e23bc476806116a237f41958285115220245a79167027e1c3c1ad807b040900ce06a8b21052a01945ac808116ae007c0198b3902ae326c09f8539169d00ce0408b57003e1bec5a8853900662d3a032c08116ae007ca7f8065002628da032c19503123ba441087db103a1f3c5908065052a081c47689e505424864416900b02a602a459c813d056253bc5a440818b7e007c06e407380260372038c13f169d00ce09f81088027025c00c819104ea09a406582090066167c299801f00720eec1ec83f500e6207440c8861102601c401b82870026049c09b8b7a802714e4133859f04d209d40c882150802062c12683eb002619f414c810f23822b145b040718032032c1048033032209d4134803907760fd440c881307b201cc01d823101860bcc200829923820ca408240398b3e085490e803907d6002401d827c80731e3433e80ce806701c400c82690a6e108400f87a504ea064410a80d3006600e406f803717820bcc05b80310101032e194819a810309ac17982a50f4a085403e938701ce013433e8081019502de0a6829f016e0a5c3938ec0816f49d43978c12807301c400c826904ea064410a803b2456223c1358bc1037e0c0c0f7828e80670064069826903220f6405b82a304da037c019803905ed01c600c807104d2064413380ed00760c8491f86c709de284c039832d077a03ec3758329022e075c08340fb847a4cfc104819a81db006436e801904ce01c4069865881bf09a413a819105920ef412884f500e5034e194819b027e0592067c59f042a032e08585d68193129401e40c5a4ea53da04bc097000902c610d86110bea110c5e387e4812f025c05880370036023401e40b19f2e025e01b927501621a0404b40b18d02118c742927501620d4c8528dee816b0d4c0114007816a) (ReplayFast.packedGroup 6 0x3a1a014c0031b7500860018e788033000c6544013800634da008c0031cad0026151800c800f000c7414005808e0022001d0a5006e49d4115800300421764079834900c6347a001c03724ea000c005822b000a001c037823305e6536c152803324da004402140058006002c0098382800700dc002800b0456023c17c80030c0a427c0178517028e00a40e780cd00e9000e005822b000a0be404f8003003200ec042923e80330b2c3438e9e800b429493a8037011e002c1158019052e098482f80530fca1fdc1498369005a06c401a838f000a237c5809074800b001405a8ddb200a3472016c3690d6a00b41798305086500d61ce8ac8806708ac028805f04a2383c1a984611b0500be94a810d0dc1004e1b480128003007c06e800500020122013c027034100a617c8147032e1a1c0cc4017817e000400b4019a14a4bec11580190bb200840798349005200dc68f40298692018a010c3531829006601b80310456101497c80850bca536c135833c80270b7c004c00f0012004c02c80190232061c01382ee8033002411b801315160ca410482e3012612ac0fa81f88027002400091cf0032024c00981a90faa02bc0af401393fa07b486f40098482002400989a30966024c86f4013800209040178009041a269c15a8093095607e2006c029002600840068227000209a410f92ab103a22a49be8329087a0302014c01300423b0c014814902da12943494029805200040108033006a00a400980211d8620743e78209095619940fe805d02aa2c7c2998173165d00d6014800100420f3c0278033846e2c82014c021001a06b411b8b1c8043004c0048229138e00344e280011392199407440138026084401984ad004224f40098581004300840098019006606ec1348e8e8043004c0108029006a00e401e8581144100f600985830073004c0108029006a00cc25682110b8221fc411803903764aac00440398052004c0108035166238f2014c0330026023c0e0811f00524f645614035a4ea0892010c013006612b40108035021a1e8493a80290776070c0bc806502aa136c0e6856f27ad00ce0408013802600cc0d686650a72055400483cf10b500ce19480dd002612ac194820d0a7205541e781fc802700f401c81bb04d22ccc019820d07ee12c441089c90f9201a407b8013144100f600081ad00522c7201cc3bb021a2ccc00983bb021a2cc201ac021006a09a401c8073144100e60dd84b30782466a01ac0210e6e08441e18174804326fc109823716290036107800d0faa070a006c00d003206ea006c2112022504a005c68117e20034300938d00160a3c007c0ad012d0036006803724ea2fb43008bf1142a4ccc39782f305f203fca448519006a003c41b83a5018e040401040358e5e146407f8a15001a00dc17c82f3266649d45f68bf100020f6c010c0db006a0c3c50584410671003ea8695290b96175401a818303bd003693a800d011e1cbc04d800f0002005c01180c92795003e04785df033d0036340800b0c022fc4047938d051e2e4c0568a57001e0322005cbed0c022fc4314808f0c3a4d94099948b1886003420693cd082e016c93a92ff0e5200dca21800f0a6e304c3c5840906560eec00580c50bbe007c46f8431014a31c41448089106203c4932815d046a204c86b815080171804006948b28861024005936502662fb493a8c13006e310c30e829b29b60084a14855a801b003c3008c43291604cc9b2808f17da49d43948c130f16015401c829b017a00f446f8289080e00344468249044500e630093652916310c5f6813324ea304c3c58055006e1c5c394861d014200f402086b10072121202ad2750c3a0e7418780211e6a156a029c057045d013e1e781ba80931994019404780d601b40044039956e0752015c28b04fe173a00ec01d1985009e38280a2804305fc32d82350e9d007600093fe8013002409d84a9004d0026000819b0cca00ac00e8103001204541ea80d10aa201d41148021034d00ae00e8103001204542b78579027600040cd401d8056011c0248009022a00e40cd83d7003a013c10b82291f36199440d88872049013e00481150072066c29c824702550126254813a808f002408a803903360f5c00e814b0cca472200ec01d033600e6000813b0952000409d8027801221ac08a401d801204543a8801d0276009c332858d0072076c0f882a304aa09ec12381f9025609048b982b91bf2042c72082630b22092a01cc185001204542c68665004e007409d8a51053200e42998591027201548b981a7021606e201cc009022a0f242c691af118221043328a510532085c79780a706ed009e0048115050619942c680218cfa03ac004811522e6471414c8a5103b500762548009296e0452004c009027601e400c91910335002602380010336002401382170a7204ac33291f4801300040cd83cf00ea08a412080490206007410b8009004215cc36481db0ec222dc409927121ae04b419586fb03ad0076000819b0a7204ac36180390a660f640c2813903b61c1c37588a5114e221c00e4049848208a403a8001033608542ca8ddf03b6009c10b8539009204ac3c487930b2e175c09682492a31009e000819b004214dc01340499226377c0ed8001033614e4095859700c204b2023c00103361ccc39b81db008e01d44568228808f00040cd873703b6)) (q (ReplayFast.packedGroup 3 0xb4149400780420984140802f0022184c01880290596301401b82f320f2001c08e8013004a008c110826b00fa010401f800d011642ac7454009801e0004022838126121cbc01b80090d0200ce85282f9052600b4a998ec10bb200e423b845b0075002601b80450e5e42941c09309203a0a04135822104e209cc17c82f300960134019800d00120cdc01588250852042c6e54033806e0bcc17c872f214a010401a802b104a10bc21486570066372c01e849b0241011600586810087044c14b400380060112020c2fb033900f617d90348077000c6e240398006346201ac2fb1c490036934800c80670bec8a5402f8006) (q (ReplayFast.packedGroup 2 0xe8528681001600dc93a8043000e007c01982f90006001c00f827304e2012c0068bfd00550036135800c800700dc001400d80fe3bca001c043000e007c00192750065000e003801b00064bec00685d908c600e2006c04304d608841408041001a042a003c0070042002400e4007980a0b2c0108037000e) (ReplayFast.packedGroup 1 0x400b80968003001c0018001003e00243228015000a447400c40078002007c00180268003000c88e80010012000c32280a3005d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31677 : (runProg 6 (evenMask 217) (s31677,get4 s31677 0) p31677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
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
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h28 h32 h38 h56 h76 h88 h90 h96 h98 h100 h102 h108 h118 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u34 := (R u98 Z1712 98)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s31677 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3528,Z7729,(R u1 Z8 1)⟩,⟨(R u15 Z760 15),Z5072,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u98 Z1758 98),(R Z6358 u88 88),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u113 (R u98 Z2570 98) 113),Z7103,(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3765,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1004,(R Z5270 u100 100),Z1004,Z1004⟩,⟨Z2015,Z6735,Z2015,Z2015⟩,⟨(R u56 Z2860 56),(R Z7208 u88 88),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z383,(R Z4744 u76 76),Z383,Z383⟩,⟨(R Z1154 u31 31),Z5406,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u108 (R u98 Z2164 98) 108),Z6866,(R u108 (R u98 Z2164 98) 108),(R u108 (R u98 Z2164 98) 108)⟩,⟨(R u127 Z3062 127),Z7376,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4899,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1429,Z6030,Z1429,Z1429⟩,⟨(R u38 Z2362 38),(R (R Z6980 u28 28) u118 118),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3237 63),(R (R Z7564 u88 88) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,(R Z7796 u118 118),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5101,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z6490 u28 28),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u113 Z2633 113),Z7125,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3847,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1048,Z5299,Z1048,Z1048⟩,⟨(R u56 Z2040 56),Z6755,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u49 Z2929 49),(R Z7227 u28 28),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z426 1),Z4771,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1196 32),(R Z5472 u100 100),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2212 u44 44),(R Z6889 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3110,(R Z7431 u28 28),Z3110,Z3110⟩⟩,⟨⟨Z693,(R Z4932 u76 76),Z693,Z693⟩,⟨Z1480,(R Z6122 u28 28),Z1480,Z1480⟩,⟨Z2390,Z7019,Z2390,Z2390⟩,⟨(R u127 Z3291 127),Z7609,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3677,Z7822,(R u1 Z89 1)⟩,⟨Z927,Z5176,Z927,Z927⟩,⟨Z1886,(R Z6647 u118 118),Z1886,Z1886⟩,⟨(R (R Z2696 u100 100) u120 120),(R Z7156 u118 118),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨Z287,Z3878,Z287,Z287⟩,⟨Z1079,Z5325,Z1079,Z1079⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R Z6791 u118 118),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨Z2977,Z7264,Z2977,Z2977⟩⟩,⟨⟨(R u26 Z478 26),Z4793,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1293 26),(R Z5761 u100 100),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6909,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u127 Z3153 127),(R Z7498 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z715,(R (R Z4956 u76 76) u100 100),Z715,Z715⟩,⟨(R u32 Z1503 32),Z6170,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2476 u44 44),Z7042,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3359,(R (R Z7641 u28 28) u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z146,Z3719,Z146,Z146⟩,⟨Z970,Z5204,Z970,Z970⟩,⟨(R u38 Z1940 38),Z6708,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u56 (R u38 Z2756 38) 56),Z7184,(R u56 (R u38 Z2756 38) 56),(R u56 (R u38 Z2756 38) 56)⟩⟩,⟨⟨(R u79 Z335 79),Z4306,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1095,(R Z5376 u100 100),Z1095,Z1095⟩,⟨Z2121,(R Z6822 u28 28),Z2121,Z2121⟩,⟨(R Z3016 u90 90),(R Z7290 u118 118),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4839 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5856,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2344,(R (R Z6947 u28 28) u88 88),Z2344,Z2344⟩,⟨(R Z3200 u64 64),(R Z7521 u88 88),(R Z3200 u64 64),(R Z3200 u64 64)⟩⟩,⟨⟨(R u79 Z742 79),(R Z5041 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1547 u90 90) u96 96),Z6223,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2525 113),(R Z7080 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3462,(R (R Z7683 u28 28) u118 118),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3566,Z7769,(R u65 Z19 65)⟩,⟨(R u32 (R u15 Z764 15) 32),(R Z5078 u100 100),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R Z6394 u88 88) u118 118),(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨(R u113 (R u98 Z2577 98) 113),(R Z7107 u28 28),(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3774,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1011,(R Z5275 u100 100),Z1011,Z1011⟩,⟨Z2027,Z6740,Z2027,Z2027⟩,⟨(R u56 Z2875 56),(R (R Z7213 u88 88) u118 118),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z394,(R Z4749 u76 76),Z394,Z394⟩,⟨Z1174,Z5411,Z1174,Z1174⟩,⟨(R u98 Z2170 98),Z6871,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7392,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4906 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6035,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u38 Z2366 38),(R Z6990 u118 118),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3248 127),(R Z7574 u28 28),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,Z7804,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5137,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1824,Z6588,Z1824,Z1824⟩,⟨Z2647,Z7138,Z2647,Z2647⟩⟩,⟨⟨Z249,Z3860,Z249,Z249⟩,⟨Z1057,Z5305,Z1057,Z1057⟩,⟨(R u56 (R u38 Z2044 38) 56),Z6761,(R u56 (R u38 Z2044 38) 56),(R u56 (R u38 Z2044 38) 56)⟩,⟨(R u113 Z2943 113),(R Z7234 u28 28),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4777,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u56 (R u32 Z1202 32) 56),Z5490,(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨(R u108 Z2223 108),Z6894,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3114 108),Z7460,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z697,(R Z4937 u76 76),Z697,Z697⟩,⟨Z1490,Z6139,Z1490,Z1490⟩,⟨(R Z2398 u102 102),Z7024,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3317,(R Z7616 u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3697,Z7831,(R u1 Z104 1)⟩,⟨Z948,Z5185,Z948,Z948⟩,⟨(R (R Z1919 u97 97) u102 102),Z6659,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨Z2700,Z7167,Z2700,Z2700⟩⟩,⟨⟨(R Z296 u102 102),Z3885,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1083,Z5344,Z1083,Z1083⟩,⟨Z2090,(R Z6798 u88 88),Z2090,Z2090⟩,⟨(R u26 Z2984 26),Z7269,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4798,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1297 26),(R Z5767 u100 100),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2312,Z6914,Z2312,Z2312⟩,⟨(R u127 Z3164 127),(R (R Z7503 u28 28) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z719,(R Z4965 u76 76),Z719,Z719⟩,⟨Z1510,(R Z6186 u28 28),Z1510,Z1510⟩,⟨(R u108 Z2491 108),Z7049,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3397,(R (R Z7658 u28 28) u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z159,Z3733,Z159,Z159⟩,⟨Z976,(R Z5212 u100 100),Z976,Z976⟩,⟨(R u38 Z1948 38),Z6713,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u56 (R u38 Z2769 38) 56),(R Z7190 u28 28),(R u56 (R u38 Z2769 38) 56),(R u56 (R u38 Z2769 38) 56)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4574 u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1108,(R Z5381 u100 100),Z1108,Z1108⟩,⟨(R Z2134 u97 97),Z6830,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u63 Z3023 63),(R (R Z7308 u28 28) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z567,(R Z4862 u100 100),Z567,Z567⟩,⟨Z1369,Z5959,Z1369,Z1369⟩,⟨Z2349,(R Z6955 u88 88),Z2349,Z2349⟩,⟨Z3210,(R Z7539 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z746 79),(R Z5053 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z6238 u88 88),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2530 113),(R Z7086 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3495,(R (R Z7687 u28 28) u118 118),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3579,Z7779,(R u65 Z24 65)⟩,⟨(R u32 (R u15 Z768 15) 32),Z5083,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1771,Z6414,Z1771,Z1771⟩,⟨(R u49 Z2597 49),(R Z7114 u28 28),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3823,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1018 u88 88),Z5288,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u38 Z2032 38),(R Z6746 u118 118),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R (R u56 Z2883 56) u64 64),Z7218,(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨(R Z402 u88 88),Z4753,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1180 u88 88),(R Z5433 u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 (R u98 Z2176 98) 108),Z6880,(R u108 (R u98 Z2176 98) 108),(R u108 (R u98 Z2176 98) 108)⟩,⟨Z3099,(R (R Z7399 u28 28) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z660 79),(R Z4915 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1456,Z6087,Z1456,Z1456⟩,⟨Z2375,Z7008,Z2375,Z2375⟩,⟨(R u127 Z3253 127),Z7581,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3652,(R Z7813 u118 118),(R u98 (R u65 Z65 65) 98)⟩,⟨Z902,(R Z5152 u100 100),Z902,Z902⟩,⟨(R (R Z1839 u34 34) u44 44),Z6604,(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨(R u56 Z2664 56),Z7145,(R u56 Z2664 56),(R u56 Z2664 56)⟩⟩,⟨⟨(R u38 Z263 38),Z3864,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1070,Z5312,Z1070,Z1070⟩,⟨(R u56 Z2049 56),(R Z6767 u28 28),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u113 Z2953 113),Z7241,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4782,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1274,Z5504,Z1274,Z1274⟩,⟨Z2241,Z6900,Z2241,Z2241⟩,⟨Z3119,(R Z7472 u118 118),Z3119,Z3119⟩⟩,⟨⟨Z706,(R Z4944 u76 76),Z706,Z706⟩,⟨Z1494,Z6147,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7032 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3321,Z7627,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3704,(R Z7849 u118 118),(R u65 Z118 65)⟩,⟨Z953,Z5193,Z953,Z953⟩,⟨(R u38 Z1926 38),Z6671,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u49 Z2718 49),Z7171,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z300,(R Z4058 u76 76),Z300,Z300⟩,⟨Z1087,Z5350,Z1087,Z1087⟩,⟨Z2105,(R Z6803 u88 88),Z2105,Z2105⟩,⟨Z2997,Z7274,Z2997,Z2997⟩⟩,⟨⟨Z512,Z4806,Z512,Z512⟩,⟨(R u26 Z1307 26),(R Z5778 u100 100),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2319,Z6931,Z2319,Z2319⟩,⟨Z3177,(R (R Z7509 u28 28) u88 88),Z3177,Z3177⟩⟩,⟨⟨Z723,(R (R Z5014 u76 76) u100 100),Z723,Z723⟩,⟨(R u32 Z1514 32),Z6203,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u108 Z2497 108),(R Z7054 u88 88),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3437,(R (R Z7665 u28 28) u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z164,Z3756,Z164,Z164⟩,⟨Z983,Z5220,Z983,Z983⟩,⟨Z1998,Z6724,Z1998,Z1998⟩,⟨(R u63 Z2821 63),Z7198,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z365,(R Z4733 u76 76),Z365,Z365⟩,⟨(R (R Z1124 u88 88) u118 118),Z5395,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2143,Z6850,Z2143,Z2143⟩,⟨(R u63 Z3037 63),(R (R Z7318 u88 88) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4867 u100 100),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1376,Z5964,Z1376,Z1376⟩,⟨(R u38 Z2353 38),Z6964,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3219,(R Z7548 u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z750 79),Z5061,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u32 (R (R Z1627 u28 28) u31 31) 32),Z6282,(R u32 (R (R Z1627 u28 28) u31 31) 32),(R u32 (R (R Z1627 u28 28) u31 31) 32)⟩,⟨(R u113 (R Z2540 u97 97) 113),(R Z7092 u88 88),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨Z3505,Z7708,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3614,Z7791,(R u65 Z31 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z5092 u100 100),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1788,Z6438,Z1788,Z1788⟩,⟨(R u113 Z2622 113),Z7120,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3829,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1023,Z5294,Z1023,Z1023⟩,⟨(R u56 Z2036 56),(R Z6750 u88 88),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u49 Z2917 49),Z7223,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z406,Z4764,Z406,Z406⟩,⟨(R u32 Z1190 32),(R Z5466 u100 100),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u98 Z2180 98),Z6884,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3106,(R Z7404 u88 88),Z3106,Z3106⟩⟩,⟨⟨Z689,(R Z4920 u76 76),Z689,Z689⟩,⟨(R Z1470 u31 31),Z6106,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2381,Z7013,Z2381,Z2381⟩,⟨(R u127 Z3259 127),Z7601,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3660,(R Z7817 u118 118),(R u65 Z69 65)⟩,⟨Z913,Z5165,Z913,Z913⟩,⟨(R u38 Z1873 38),Z6627,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2682,Z7151,Z2682,Z2682⟩⟩,⟨⟨Z276,Z3874,Z276,Z276⟩,⟨Z1075,Z5319,Z1075,Z1075⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6777 u118 118),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2961,Z7257,Z2961,Z2961⟩⟩,⟨⟨Z470,Z4787,Z470,Z470⟩,⟨(R Z1283 u90 90),(R Z5616 u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 Z2280 108),Z6904,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u63 Z3138 63),(R Z7488 u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z711,(R Z4948 u76 76),Z711,Z711⟩,⟨Z1499,Z6159,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7036 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3328,(R Z7632 u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3712,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z965,Z5200,Z965,Z965⟩,⟨(R u38 Z1933 38),Z6700,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2743 113),(R Z7176 u28 28),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4246,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1091,Z5361,Z1091,Z1091⟩,⟨Z2110,Z6812,Z2110,Z2110⟩,⟨Z3008,(R Z7281 u118 118),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z519 15),Z4811,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R u26 Z1311 26) u28 28),(R Z5788 u100 100),(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩,⟨Z2330,Z6943,Z2330,Z2330⟩,⟨Z3196,(R Z7515 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z731 15),(R Z5032 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1534,Z6218,Z1534,Z1534⟩,⟨(R u49 Z2515 49),Z7067,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3455,(R (R Z7671 u28 28) u118 118),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z179,Z3761,Z179,Z179⟩,⟨(R Z996 u28 28),Z5253,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2006,Z6731,Z2006,Z2006⟩,⟨(R u127 Z2849 127),(R (R Z7203 u28 28) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z377,(R Z4738 u76 76),Z377,Z377⟩,⟨(R (R Z1128 u88 88) u118 118),Z5399,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R (R Z2158 u34 34) u44 44),(R Z6861 u118 118),(R (R Z2158 u34 34) u44 44),(R (R Z2158 u34 34) u44 44)⟩,⟨(R u127 Z3051 127),Z7369,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4887,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1389,Z6016,Z1389,Z1389⟩,⟨Z2358,(R Z6974 u28 28),Z2358,Z2358⟩,⟨Z3226,(R (R Z7555 u88 88) u118 118),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z755 79),Z5067,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z6306,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64)⟩,⟨(R u49 Z2545 49),Z7096,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3519,Z7717,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3536,(R Z7730 u118 118),(R u1 Z9 1)⟩,⟨(R u32 (R u15 Z761 15) 32),Z5073,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R Z6386 u88 88),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨(R u113 Z2571 113),Z7104,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3767,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1005,(R Z5271 u100 100),Z1005,Z1005⟩,⟨Z2016,(R Z6736 u28 28),Z2016,Z2016⟩,⟨(R u56 Z2863 56),(R Z7209 u88 88),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z386,(R Z4745 u76 76),Z386,Z386⟩,⟨Z1167,Z5407,Z1167,Z1167⟩,⟨(R u108 Z2165 108),(R Z6867 u118 118),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3063 127),Z7379,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4903,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6031,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2363 38),(R Z6981 u28 28),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3238 63),(R Z7565 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,Z7797,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5117 u100 100),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6570,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u113 Z2635 113),(R Z7126 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3854,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1051,Z5301,Z1051,Z1051⟩,⟨(R u38 Z2041 38),Z6756,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u49 Z2930 49),(R Z7229 u28 28),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4772,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u56 (R u32 Z1197 32) 56),Z5481,(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨(R Z2214 u44 44),Z6890,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3111 108),(R (R Z7432 u28 28) u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z694,(R Z4933 u76 76),Z694,Z694⟩,⟨Z1481,Z6134,Z1481,Z1481⟩,⟨Z2393,(R Z7020 u118 118),Z2393,Z2393⟩,⟨(R u127 Z3293 127),Z7611,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3680,Z7827,(R u1 Z90 1)⟩,⟨Z938,Z5177,Z938,Z938⟩,⟨Z1897,(R Z6648 u118 118),Z1897,Z1897⟩,⟨(R Z2697 u100 100),Z7157,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z290,Z3880,Z290,Z290⟩,⟨Z1080,Z5326,Z1080,Z1080⟩,⟨Z2083,Z6792,Z2083,Z2083⟩,⟨(R u26 Z2978 26),Z7265,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z492,Z4794,Z492,Z492⟩,⟨(R u26 Z1294 26),(R Z5762 u100 100),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6910,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u127 Z3154 127),(R (R Z7499 u88 88) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z716,(R Z4959 u76 76),Z716,Z716⟩,⟨(R u32 Z1504 32),Z6174,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2477 u44 44) u64 64),Z7044,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3378,(R Z7642 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z148,Z3721,Z148,Z148⟩,⟨Z971,Z5206,Z971,Z971⟩,⟨(R u38 Z1944 38),(R Z6710 u118 118),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u38 Z2761 38),Z7185,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4561 u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1096,(R Z5377 u100 100),Z1096,Z1096⟩,⟨Z2125,(R Z6825 u28 28),Z2125,Z2125⟩,⟨(R Z3017 u90 90),Z7291,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z556 79),Z4848,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5864,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2345,(R Z6948 u88 88),Z2345,Z2345⟩,⟨(R Z3201 u64 64),(R Z7535 u88 88),(R Z3201 u64 64),(R Z3201 u64 64)⟩⟩,⟨⟨(R u79 Z743 79),(R Z5047 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6227 u118 118),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2526 113),(R Z7082 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3465,(R Z7684 u28 28),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,(R Z7774 u118 118),(R u65 Z20 65)⟩,⟨(R u15 Z765 15),Z5080,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R Z6395 u88 88) u118 118),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2594,(R Z7109 u28 28),Z2594,Z2594⟩⟩,⟨⟨(R u1 Z201 1),Z3793,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1012,(R Z5276 u100 100),Z1012,Z1012⟩,⟨Z2028,Z6741,Z2028,Z2028⟩,⟨(R u56 Z2878 56),(R Z7214 u88 88),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z397,(R Z4750 u76 76),Z397,Z397⟩,⟨(R Z1176 u88 88),Z5413,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 (R u98 Z2173 98) 108),Z6873,(R u108 (R u98 Z2173 98) 108),(R u108 (R u98 Z2173 98) 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7395 u118 118),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4908 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z6046 u88 88),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2367,Z6991,Z2367,Z2367⟩,⟨(R u127 Z3249 127),(R Z7575 u28 28),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R Z7806 u118 118),(R u65 Z62 65)⟩,⟨Z864,(R Z5149 u100 100),Z864,Z864⟩,⟨Z1825,(R Z6594 u118 118),Z1825,Z1825⟩,⟨(R u56 Z2652 56),Z7141,(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R u38 Z251 38),Z3861,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1058,Z5306,Z1058,Z1058⟩,⟨(R u56 (R u38 Z2046 38) 56),(R Z6762 u118 118),(R u56 (R u38 Z2046 38) 56),(R u56 (R u38 Z2046 38) 56)⟩,⟨(R u113 Z2946 113),(R Z7235 u28 28),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4778,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1235,Z5492,Z1235,Z1235⟩,⟨(R u108 Z2224 108),Z6897,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3115,Z7465,Z3115,Z3115⟩⟩,⟨⟨Z702,(R Z4939 u76 76),Z702,Z702⟩,⟨Z1491,Z6140,Z1491,Z1491⟩,⟨(R Z2399 u102 102),(R Z7025 u118 118),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3318,Z7617,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3699,(R Z7832 u118 118),(R u65 Z115 65)⟩,⟨Z949,Z5186,Z949,Z949⟩,⟨(R (R Z1920 u97 97) u102 102),Z6660,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u49 Z2706 49),(R Z7168 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z297 u102 102),Z3986,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1084,Z5345,Z1084,Z1084⟩,⟨Z2096,(R Z6799 u88 88),Z2096,Z2096⟩,⟨Z2986,(R Z7270 u118 118),Z2986,Z2986⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4800,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1298 26),(R Z5770 u100 100),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2313,(R Z6915 u118 118),Z2313,Z2313⟩,⟨(R u127 Z3165 127),(R (R Z7504 u28 28) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z720,(R (R Z4981 u76 76) u100 100),Z720,Z720⟩,⟨(R u32 (R u26 Z1511 26) 32),Z6198,(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u108 Z2492 108),Z7050,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3399,(R Z7659 u28 28),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z160,Z3735,Z160,Z160⟩,⟨Z977,Z5215,Z977,Z977⟩,⟨(R u38 (R Z1950 u34 34) 38),Z6714,(R u38 (R Z1950 u34 34) 38),(R u38 (R Z1950 u34 34) 38)⟩,⟨Z2806,Z7191,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z346 79),(R Z4582 u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1110,Z5390,Z1110,Z1110⟩,⟨(R Z2135 u97 97),Z6832,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u63 Z3024 63),(R Z7313 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z576,(R Z4863 u100 100),Z576,Z576⟩,⟨Z1370,Z5960,Z1370,Z1370⟩,⟨(R u38 Z2350 38),(R Z6956 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3213,(R Z7542 u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z747 79),Z5057,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6242,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2531 113),(R Z7087 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3496,Z7698,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R Z7780 u118 118),(R u65 Z25 65)⟩,⟨(R u79 Z786 79),Z5084,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1772,Z6418,Z1772,Z1772⟩,⟨(R u49 Z2598 49),(R Z7115 u28 28),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3826,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1019 u88 88),Z5290,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u56 (R u38 Z2033 38) 56),Z6747,(R u56 (R u38 Z2033 38) 56),(R u56 (R u38 Z2033 38) 56)⟩,⟨(R (R u56 Z2884 56) u64 64),Z7219,(R (R u56 Z2884 56) u64 64),(R (R u56 Z2884 56) u64 64)⟩⟩,⟨⟨(R Z403 u88 88),Z4756,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1181,Z5439,Z1181,Z1181⟩,⟨(R u108 (R u98 Z2177 98) 108),(R Z6881 u118 118),(R u108 (R u98 Z2177 98) 108),(R u108 (R u98 Z2177 98) 108)⟩,⟨(R u108 Z3100 108),(R Z7400 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z669,(R Z4916 u76 76),Z669,Z669⟩,⟨Z1467,Z6088,Z1467,Z1467⟩,⟨Z2377,Z7009,Z2377,Z2377⟩,⟨(R u127 Z3254 127),Z7587,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3654,Z7814,(R u65 Z66 65)⟩,⟨Z903,(R Z5153 u100 100),Z903,Z903⟩,⟨(R Z1843 u44 44),Z6615,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u56 Z2665 56),Z7148,(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R u38 Z267 38),Z3866,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1071,Z5314,Z1071,Z1071⟩,⟨(R u56 Z2050 56),Z6772,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u113 Z2955 113),Z7245,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4783,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1277,Z5505,Z1277,Z1277⟩,⟨(R u108 Z2269 108),Z6901,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3124,Z7483,Z3124,Z3124⟩⟩,⟨⟨Z707,(R Z4945 u76 76),Z707,Z707⟩,⟨Z1495,Z6155,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7033,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3324,(R Z7628 u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3706,Z7850,(R u65 Z126 65)⟩,⟨Z960,Z5195,Z960,Z960⟩,⟨(R u38 Z1927 38),Z6690,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2719 49),(R Z7172 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z302 15),Z4126,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1088,Z5351,Z1088,Z1088⟩,⟨Z2107,(R (R Z6804 u88 88) u118 118),Z2107,Z2107⟩,⟨Z3002,Z7275,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z513 15),Z4807,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u26 Z1308 26),(R Z5782 u100 100),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2326,(R Z6932 u88 88),Z2326,Z2326⟩,⟨Z3186,(R (R (R Z7510 u28 28) u88 88) u118 118),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5017 u76 76) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u32 Z1515 32),Z6206,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u108 Z2498 108),Z7055,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3439,(R Z7666 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z165,Z3758,Z165,Z165⟩,⟨Z986,Z5221,Z986,Z986⟩,⟨Z2001,Z6728,Z2001,Z2001⟩,⟨(R u63 Z2826 63),Z7199,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z366,(R Z4734 u76 76),Z366,Z366⟩,⟨(R (R Z1125 u88 88) u118 118),Z5396,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2146,(R Z6854 u118 118),Z2146,Z2146⟩,⟨(R u127 Z3045 127),(R Z7319 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4877,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1377,(R Z5974 u88 88),Z1377,Z1377⟩,⟨Z2354,Z6967,Z2354,Z2354⟩,⟨Z3222,(R Z7549 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z751 79),(R Z5063 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R Z6286 u118 118),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64)⟩,⟨Z2541,(R (R Z7093 u88 88) u118 118),Z2541,Z2541⟩,⟨Z3506,Z7711,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3615,(R Z7792 u118 118),(R (R u65 Z34 65) u97 97)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5095,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1789,Z6446,Z1789,Z1789⟩,⟨(R u113 Z2623 113),Z7121,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3830,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1025,Z5296,Z1025,Z1025⟩,⟨Z2037,Z6751,Z2037,Z2037⟩,⟨(R u49 Z2920 49),Z7224,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4767,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R Z5467 u100 100),(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨(R u98 Z2182 98),Z6886,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u108 Z3107 108),(R Z7408 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z690,(R Z4921 u76 76),Z690,Z690⟩,⟨(R Z1471 u31 31),Z6110,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2384,(R Z7014 u118 118),Z2384,Z2384⟩,⟨(R u127 Z3260 127),Z7604,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3661,Z7819,(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z914 u90 90),Z5168,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u38 Z1874 38),Z6631,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2688,Z7152,Z2688,Z2688⟩⟩,⟨⟨Z281,Z3875,Z281,Z281⟩,⟨Z1076,Z5320,Z1076,Z1076⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z6778,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨Z2965,Z7261,Z2965,Z2965⟩⟩,⟨⟨(R u26 Z471 26),(R Z4789 u100 100),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R Z1285 u90 90),Z5634,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6905 u28 28),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u63 Z3140 63),(R Z7490 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z712,(R Z4950 u76 76),Z712,Z712⟩,⟨Z1500,(R Z6163 u118 118),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7039 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3351,(R Z7636 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3713,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z966,Z5201,Z966,Z966⟩,⟨(R u38 Z1934 38),(R Z6703 u118 118),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2744 113),Z7177,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4274 u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1092,Z5362,Z1092,Z1092⟩,⟨Z2112,Z6814,Z2112,Z2112⟩,⟨(R Z3013 u90 90),Z7287,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z531 15),Z4812,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R u26 Z1312 26) u28 28),Z5822,(R (R u26 Z1312 26) u28 28),(R (R u26 Z1312 26) u28 28)⟩,⟨Z2341,(R Z6944 u118 118),Z2341,Z2341⟩,⟨Z3197,(R Z7518 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z732 15),(R Z5037 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1535,Z6219,Z1535,Z1535⟩,⟨(R u49 Z2518 49),(R Z7068 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3456,(R Z7672 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3762,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z998,Z5254,Z998,Z998⟩,⟨Z2007,Z6732,Z2007,Z2007⟩,⟨(R u127 Z2850 127),(R Z7204 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z378,(R Z4739 u76 76),Z378,Z378⟩,⟨Z1129,Z5401,Z1129,Z1129⟩,⟨(R Z2159 u44 44),Z6862,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3056 127),Z7370,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4888,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1390,Z6026,Z1390,Z1390⟩,⟨(R u38 Z2359 38),(R Z6975 u28 28),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R Z3227 u118 118),(R Z7561 u88 88),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z757 79),Z5068,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6346,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2548 49),Z7098,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3521,Z7720,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3538,Z7731,(R u1 Z12 1)⟩,⟨(R u15 Z762 15),Z5075,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R Z6388 u88 88),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨(R u113 (R u98 Z2575 98) 113),(R Z7105 u118 118),(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩⟩,⟨⟨Z194,Z3769,Z194,Z194⟩,⟨Z1006,(R Z5272 u100 100),Z1006,Z1006⟩,⟨Z2024,Z6737,Z2024,Z2024⟩,⟨(R u56 Z2871 56),(R Z7211 u88 88),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨Z390,(R Z4746 u76 76),Z390,Z390⟩,⟨Z1168,Z5408,Z1168,Z1168⟩,⟨(R u108 Z2166 108),Z6868,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3071,Z7380,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z647 79),(R Z4904 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1442 u90 90) u96 96),Z6032,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2364,Z6988,Z2364,Z2364⟩,⟨(R u63 Z3241 63),(R (R Z7566 u88 88) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,Z7800,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5120,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6579,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u113 Z2636 113),Z7127,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z244,Z3858,Z244,Z244⟩,⟨Z1052,Z5302,Z1052,Z1052⟩,⟨(R u56 (R u38 Z2042 38) 56),Z6757,(R u56 (R u38 Z2042 38) 56),(R u56 (R u38 Z2042 38) 56)⟩,⟨(R u49 Z2932 49),(R Z7230 u28 28),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4774 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1199 32),Z5488,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u108 Z2217 108),Z6892,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3112,(R Z7442 u118 118),Z3112,Z3112⟩⟩,⟨⟨Z695,(R Z4935 u76 76),Z695,Z695⟩,⟨Z1482,Z6135,Z1482,Z1482⟩,⟨(R Z2395 u102 102),Z7021,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3296 127),Z7612,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3684,Z7829,(R u1 Z91 1)⟩,⟨Z940,Z5179,Z940,Z940⟩,⟨Z1911,Z6650,Z1911,Z1911⟩,⟨(R (R Z2698 u100 100) u120 120),Z7160,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨Z294,Z3881,Z294,Z294⟩,⟨Z1081,Z5340,Z1081,Z1081⟩,⟨Z2084,(R Z6793 u88 88),Z2084,Z2084⟩,⟨(R u26 Z2980 26),Z7266,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨Z503,Z4795,Z503,Z503⟩,⟨(R u26 Z1295 26),(R Z5764 u100 100),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2295,Z6911,Z2295,Z2295⟩,⟨(R u127 Z3162 127),(R Z7500 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z717,(R Z4962 u76 76),Z717,Z717⟩,⟨(R u26 Z1506 26),(R Z6178 u88 88),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2478 u64 64),Z7045,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3392,(R Z7653 u28 28),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z152,Z3722,Z152,Z152⟩,⟨Z973,Z5207,Z973,Z973⟩,⟨(R u38 (R Z1945 u34 34) 38),(R Z6711 u118 118),(R u38 (R Z1945 u34 34) 38),(R u38 (R Z1945 u34 34) 38)⟩,⟨(R u56 (R u38 Z2767 38) 56),(R Z7186 u118 118),(R u56 (R u38 Z2767 38) 56),(R u56 (R u38 Z2767 38) 56)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4566 u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1100,(R Z5378 u100 100),Z1100,Z1100⟩,⟨(R Z2131 u97 97),(R Z6826 u28 28),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3018,(R Z7292 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z557 79),(R Z4860 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5865,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2347,(R Z6951 u88 88),Z2347,Z2347⟩,⟨(R Z3203 u64 64),(R (R Z7537 u88 88) u118 118),(R Z3203 u64 64),(R Z3203 u64 64)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5050 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6230,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2527 113),(R (R Z7083 u28 28) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3488,(R (R Z7685 u28 28) u118 118),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,Z7776,(R u65 Z21 65)⟩,⟨(R u32 (R u15 Z766 15) 32),Z5081,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1765,(R Z6398 u88 88),Z1765,Z1765⟩,⟨(R u49 Z2595 49),(R Z7110 u28 28),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3794,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1016,Z5285,Z1016,Z1016⟩,⟨Z2029,Z6744,Z2029,Z2029⟩,⟨(R (R u56 Z2880 56) u64 64),(R Z7215 u28 28),(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨(R Z400 u88 88),Z4751,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1177 u88 88),Z5414,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2174 108),Z6878,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R (R (R Z3096 u28 28) u44 44) u64 64),Z7396,(R (R (R Z3096 u28 28) u44 44) u64 64),(R (R (R Z3096 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4911 u76 76) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6050,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2368 38),Z7002,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3250 127),(R (R Z7576 u28 28) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,Z7807,(R u65 Z63 65)⟩,⟨(R u26 Z875 26),(R Z5150 u100 100),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1828,Z6599,Z1828,Z1828⟩,⟨(R u56 Z2653 56),(R Z7143 u118 118),(R u56 Z2653 56),(R u56 Z2653 56)⟩⟩,⟨⟨(R u38 Z256 38),Z3862,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1063,Z5308,Z1063,Z1063⟩,⟨(R u56 Z2047 56),Z6763,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u113 Z2947 113),(R (R Z7236 u28 28) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4779,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1236 26),Z5493,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2230,Z6898,Z2230,Z2230⟩,⟨(R u108 Z3116 108),Z7467,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z703,(R Z4940 u76 76),Z703,Z703⟩,⟨Z1492,Z6142,Z1492,Z1492⟩,⟨(R Z2400 u102 102),Z7026,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3319,Z7619,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3701,(R Z7838 u118 118),(R u65 Z116 65)⟩,⟨Z950,Z5188,Z950,Z950⟩,⟨(R (R Z1922 u97 97) u102 102),Z6663,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u49 Z2707 49),Z7169,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3987,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1085,Z5346,Z1085,Z1085⟩,⟨Z2099,(R Z6800 u88 88),Z2099,Z2099⟩,⟨Z2992,Z7271,Z2992,Z2992⟩⟩,⟨⟨(R Z510 u90 90),Z4801,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u26 Z1305 26),(R Z5772 u100 100),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2314,Z6916,Z2314,Z2314⟩,⟨(R u127 Z3166 127),(R (R Z7505 u28 28) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z721,(R (R Z4992 u76 76) u100 100),Z721,Z721⟩,⟨(R u32 (R u26 Z1512 26) 32),Z6199,(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u108 Z2493 108),(R Z7051 u118 118),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3432,(R Z7660 u28 28),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z161,Z3739,Z161,Z161⟩,⟨Z980,Z5217,Z980,Z980⟩,⟨Z1977,Z6715,Z1977,Z1977⟩,⟨(R u63 (R u56 Z2814 56) 63),Z7193,(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩⟩,⟨⟨Z349,(R Z4585 u100 100),Z349,Z349⟩,⟨Z1119,Z5391,Z1119,Z1119⟩,⟨Z2136,Z6836,Z2136,Z2136⟩,⟨(R u63 Z3025 63),(R Z7316 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z586 u28 28),(R Z4864 u100 100),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1371,Z5962,Z1371,Z1371⟩,⟨Z2351,(R (R Z6957 u88 88) u118 118),Z2351,Z2351⟩,⟨Z3215,(R (R Z7544 u88 88) u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z748 79),Z5058,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6246 u28 28),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2534 113),(R Z7088 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3498,Z7702,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,Z7781,(R u65 Z26 65)⟩,⟨(R u79 Z788 79),Z5086,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1783,Z6426,Z1783,Z1783⟩,⟨(R u49 Z2610 49),(R (R Z7116 u28 28) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3827,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1021 u88 88),Z5292,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u38 Z2034 38),Z6748,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R (R u56 Z2885 56) u64 64),Z7220,(R (R u56 Z2885 56) u64 64),(R (R u56 Z2885 56) u64 64)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4758 u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u32 Z1184 32),(R Z5444 u100 100),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u108 Z2178 108),Z6882,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3101,(R Z7402 u88 88),Z3101,Z3101⟩⟩,⟨⟨Z671,(R Z4917 u76 76),Z671,Z671⟩,⟨(R Z1468 u31 31),Z6099,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2378,Z7010,Z2378,Z2378⟩,⟨(R u127 Z3256 127),Z7597,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,(R Z7815 u118 118),(R u65 Z67 65)⟩,⟨(R Z911 u90 90),(R Z5155 u100 100),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R (R Z1844 u34 34) u44 44),Z6616,(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,⟨(R u56 Z2666 56),Z7149,(R u56 Z2666 56),(R u56 Z2666 56)⟩⟩,⟨⟨Z268,Z3868,Z268,Z268⟩,⟨Z1072,Z5315,Z1072,Z1072⟩,⟨Z2065,Z6775,Z2065,Z2065⟩,⟨(R u113 Z2956 113),(R Z7246 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z455,Z4784,Z455,Z455⟩,⟨Z1280,(R Z5611 u100 100),Z1280,Z1280⟩,⟨(R u108 Z2271 108),Z6902,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 Z3127 63),(R Z7486 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z708,(R Z4946 u76 76),Z708,Z708⟩,⟨Z1496,Z6156,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7034 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3325,Z7629,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3708,(R Z7851 u118 118),(R u65 Z127 65)⟩,⟨Z961,Z5196,Z961,Z961⟩,⟨(R u38 Z1928 38),(R Z6696 u118 118),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2738 113),Z7173,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4190,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1089,(R Z5353 u100 100),Z1089,Z1089⟩,⟨Z2108,(R Z6805 u88 88),Z2108,Z2108⟩,⟨Z3003,(R Z7276 u118 118),Z3003,Z3003⟩⟩,⟨⟨(R u15 Z517 15),Z4808,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R u26 Z1309 26) u28 28),(R Z5784 u100 100),(R (R u26 Z1309 26) u28 28),(R (R u26 Z1309 26) u28 28)⟩,⟨Z2328,Z6935,Z2328,Z2328⟩,⟨Z3194,(R (R Z7511 u28 28) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5020 u76 76) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u32 Z1516 32),Z6207,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u108 Z2499 108),Z7065,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3445,(R Z7669 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z167,Z3759,Z167,Z167⟩,⟨Z989,(R Z5248 u100 100),Z989,Z989⟩,⟨Z2002,(R Z6729 u118 118),Z2002,Z2002⟩,⟨(R u127 Z2846 127),(R Z7200 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z374,(R Z4735 u76 76),Z374,Z374⟩,⟨(R (R Z1126 u88 88) u118 118),Z5397,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2155,Z6857,Z2155,Z2155⟩,⟨(R u127 Z3049 127),(R Z7339 u28 28),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4881,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1381,Z5978,Z1381,Z1381⟩,⟨(R u38 Z2356 38),Z6970,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3224 u118 118),(R (R Z7550 u88 88) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z752 79),Z5065,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z6290,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64)⟩,⟨(R u49 Z2542 49),(R Z7094 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3510,Z7715,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3616,Z7793,Z35⟩,⟨(R u49 (R u1 Z827 1) 49),Z5098,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1809,(R Z6466 u28 28),Z1809,Z1809⟩,⟨(R u113 Z2624 113),Z7122,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3831,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1039,Z5297,Z1039,Z1039⟩,⟨(R u56 Z2038 56),(R Z6752 u28 28),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u49 Z2921 49),(R Z7225 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4768,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u56 Z1192 56),(R Z5469 u100 100),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2189,(R Z6887 u88 88),Z2189,Z2189⟩,⟨Z3108,(R (R Z7409 u88 88) u118 118),Z3108,Z3108⟩⟩,⟨⟨Z691,(R (R Z4927 u76 76) u100 100),Z691,Z691⟩,⟨Z1478,(R Z6114 u88 88),Z1478,Z1478⟩,⟨Z2386,Z7015,Z2386,Z2386⟩,⟨(R u127 Z3261 127),Z7606,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3672,Z7820,(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z915 u90 90),Z5173,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u38 Z1879 38),Z6639,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R Z2694 u100 100) u120 120),Z7154,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨Z284,Z3876,Z284,Z284⟩,⟨Z1077,Z5321,Z1077,Z1077⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z6779 u88 88),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z2968,Z7262,Z2968,Z2968⟩⟩,⟨⟨Z472,Z4791,Z472,Z472⟩,⟨(R Z1286 u90 90),(R Z5671 u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6906,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u127 Z3151 127),(R Z7494 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z713,(R Z4951 u76 76),Z713,Z713⟩,⟨(R u32 (R u26 Z1501 26) 32),(R Z6164 u118 118),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7040,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3352,(R Z7639 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z139,Z3715,Z139,Z139⟩,⟨Z967,Z5202,Z967,Z967⟩,⟨(R u38 Z1938 38),Z6706,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2745 113),Z7180,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4275 u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1093,(R Z5374 u100 100),Z1093,Z1093⟩,⟨Z2113,Z6817,Z2113,Z2113⟩,⟨(R Z3014 u90 90),(R Z7288 u118 118),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4828 u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R u26 Z1314 26) u28 28),Z5843,(R (R u26 Z1314 26) u28 28),(R (R u26 Z1314 26) u28 28)⟩,⟨Z2342,Z6945,Z2342,Z2342⟩,⟨(R Z3198 u64 64),(R Z7519 u88 88),(R Z3198 u64 64),(R Z3198 u64 64)⟩⟩,⟨⟨(R u15 Z735 15),(R Z5038 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1536,Z6220,Z1536,Z1536⟩,⟨(R u49 Z2522 49),Z7069,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3458,(R Z7677 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3763,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z999,Z5256,Z999,Z999⟩,⟨Z2009,Z6733,Z2009,Z2009⟩,⟨(R u127 Z2852 127),(R Z7206 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z379,(R (R Z4741 u76 76) u100 100),Z379,Z379⟩,⟨Z1130,Z5402,Z1130,Z1130⟩,⟨(R (R Z2162 u34 34) u44 44),Z6863,(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨(R u127 Z3057 127),Z7371,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4893,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1392,Z6027,Z1392,Z1392⟩,⟨Z2360,(R Z6978 u28 28),Z2360,Z2360⟩,⟨(R Z3228 u118 118),(R (R Z7562 u88 88) u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z758,Z5069,Z758,Z758⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6350 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2550 49),Z7099,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3524,Z7727,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3542,(R Z7732 u118 118),(R u1 Z18 1)⟩,⟨(R u15 Z763 15),Z5076,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R Z6391 u88 88),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨(R u113 Z2576 113),Z7106,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3773,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1010,(R Z5273 u100 100),Z1010,Z1010⟩,⟨Z2025,Z6739,Z2025,Z2025⟩,⟨(R u56 Z2872 56),(R Z7212 u88 88),(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨Z392,(R Z4747 u76 76),Z392,Z392⟩,⟨Z1171,Z5410,Z1171,Z1171⟩,⟨(R u98 Z2167 98),Z6870,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7381 u118 118),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4905 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6034,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2365 38),Z6989,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R (R u63 (R Z3247 u31 31) 63) u64 64),(R Z7567 u28 28),(R (R u63 (R Z3247 u31 31) 63) u64 64),(R (R u63 (R Z3247 u31 31) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,Z7802,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5128 u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1817 u97 97),Z6586,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2645,Z7137,Z2645,Z2645⟩⟩,⟨⟨Z247,Z3859,Z247,Z247⟩,⟨Z1053,Z5303,Z1053,Z1053⟩,⟨(R u38 Z2043 38),Z6760,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u113 Z2940 113),(R Z7231 u28 28),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4776,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u56 (R u32 Z1200 32) 56),Z5489,(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,⟨(R u108 Z2219 108),Z6893,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3113 108),(R Z7459 u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z696,(R Z4936 u76 76),Z696,Z696⟩,⟨Z1483,Z6138,Z1483,Z1483⟩,⟨(R Z2396 u102 102),Z7023,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7614,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3686,(R Z7830 u118 118),(R u1 Z92 1)⟩,⟨Z941,Z5183,Z941,Z941⟩,⟨(R (R Z1918 u97 97) u102 102),Z6651,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R (R Z2699 u100 100) u120 120),(R Z7161 u118 118),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨(R Z295 u102 102),Z3883,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1082,(R Z5342 u100 100),Z1082,Z1082⟩,⟨Z2089,(R (R Z6794 u28 28) u88 88),Z2089,Z2089⟩,⟨(R u26 Z2981 26),Z7268,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4797,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1296 26),(R Z5766 u100 100),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2300,Z6913,Z2300,Z2300⟩,⟨(R u127 Z3163 127),(R (R Z7501 u28 28) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z718,(R Z4964 u76 76),Z718,Z718⟩,⟨(R u26 Z1507 26),Z6182,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7046,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3395,(R Z7656 u28 28),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z158,Z3724,Z158,Z158⟩,⟨Z974,Z5210,Z974,Z974⟩,⟨(R u38 (R Z1946 u34 34) 38),(R Z6712 u118 118),(R u38 (R Z1946 u34 34) 38),(R u38 (R Z1946 u34 34) 38)⟩,⟨(R u56 Z2768 56),(R Z7188 u88 88),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4567 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1107,(R Z5380 u100 100),Z1107,Z1107⟩,⟨(R Z2133 u97 97),(R Z6828 u28 28),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u63 Z3019 63),(R Z7293 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4861 u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5958,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2348,(R Z6952 u88 88),Z2348,Z2348⟩,⟨Z3209,(R Z7538 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z745 79),(R Z5052 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1550 u96 96),Z6231,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2529 113),(R Z7084 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3489,(R Z7686 u28 28),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,Z7778,(R u65 Z22 65)⟩,⟨(R u15 Z767 15),Z5082,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1770,(R Z6399 u88 88),Z1770,Z1770⟩,⟨(R u49 Z2596 49),(R Z7111 u28 28),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3800,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1017 u88 88),Z5287,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2030,Z6745,Z2030,Z2030⟩,⟨(R (R u56 Z2881 56) u64 64),Z7216,(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨Z401,Z4752,Z401,Z401⟩,⟨(R Z1179 u88 88),Z5417,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2175 108),(R Z6879 u118 118),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7397 u118 118),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4914 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1447,Z6075,Z1447,Z1447⟩,⟨Z2371,(R Z7007 u118 118),Z2371,Z2371⟩,⟨(R u127 Z3252 127),(R Z7577 u28 28),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,Z7812,(R u65 Z64 65)⟩,⟨Z887,(R Z5151 u100 100),Z887,Z887⟩,⟨Z1837,Z6603,Z1837,Z1837⟩,⟨(R u56 Z2658 56),Z7144,(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R u38 Z262 38),Z3863,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1069,Z5309,Z1069,Z1069⟩,⟨Z2048,(R Z6765 u88 88),Z2048,Z2048⟩,⟨(R u113 Z2952 113),(R Z7237 u28 28),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4780,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1273,Z5497,Z1273,Z1273⟩,⟨Z2235,(R Z6899 u118 118),Z2235,Z2235⟩,⟨(R u108 Z3117 108),Z7471,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z705,(R (R Z4942 u76 76) u100 100),Z705,Z705⟩,⟨Z1493,Z6143,Z1493,Z1493⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7031,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3320,Z7620,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3703,(R Z7842 u118 118),(R u65 Z117 65)⟩,⟨Z951,Z5189,Z951,Z951⟩,⟨(R Z1923 u97 97),Z6670,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u49 Z2717 49),(R Z7170 u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3990,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1086,Z5348,Z1086,Z1086⟩,⟨Z2104,(R Z6802 u88 88),Z2104,Z2104⟩,⟨Z2994,Z7272,Z2994,Z2994⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4803 u100 100),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 Z1306 26),(R Z5773 u100 100),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2318,Z6929,Z2318,Z2318⟩,⟨Z3175,(R (R Z7508 u28 28) u88 88),Z3175,Z3175⟩⟩,⟨⟨Z722,(R (R Z5013 u76 76) u100 100),Z722,Z722⟩,⟨(R u32 (R u26 Z1513 26) 32),Z6202,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨Z2494,Z7052,Z2494,Z2494⟩,⟨Z3434,(R Z7664 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z162,Z3745,Z162,Z162⟩,⟨Z982,Z5218,Z982,Z982⟩,⟨Z1978,Z6716,Z1978,Z1978⟩,⟨(R u63 (R u56 Z2815 56) 63),Z7195,(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩⟩,⟨⟨Z353,(R Z4587 u100 100),Z353,Z353⟩,⟨(R Z1123 u88 88),Z5393,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2142,Z6838,Z2142,Z2142⟩,⟨(R u63 Z3031 63),(R Z7317 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4866 u100 100),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1375,Z5963,Z1375,Z1375⟩,⟨Z2352,(R Z6958 u88 88),Z2352,Z2352⟩,⟨Z3216,(R Z7545 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z749 79),Z5060,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6280,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2538 113),(R Z7091 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3500,Z7704,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,Z7784,(R u65 Z28 65)⟩,⟨(R u79 Z793 79),Z5087,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1785,Z6436,Z1785,Z1785⟩,⟨(R u113 Z2621 113),(R Z7117 u28 28),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3828,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1022 u88 88),Z5293,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2035,Z6749,Z2035,Z2035⟩,⟨Z2912,Z7221,Z2912,Z2912⟩⟩,⟨⟨(R Z405 u88 88),Z4761,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u32 Z1187 32),Z5447,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u98 Z2179 98),(R Z6883 u118 118),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u108 Z3105 108),(R Z7403 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z688,(R Z4919 u76 76),Z688,Z688⟩,⟨(R Z1469 u31 31),Z6102,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2380,Z7012,Z2380,Z2380⟩,⟨(R u127 Z3257 127),Z7599,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3658,Z7816,(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z912 u90 90),(R Z5156 u100 100),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1871,(R Z6624 u118 118),Z1871,Z1871⟩,⟨Z2671,(R Z7150 u118 118),Z2671,Z2671⟩⟩,⟨⟨Z275,Z3873,Z275,Z275⟩,⟨Z1074,(R Z5317 u100 100),Z1074,Z1074⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),Z6776,(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2958 113),Z7247,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z459,Z4786,Z459,Z459⟩,⟨(R Z1282 u90 90),(R Z5613 u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2274 108),(R Z6903 u88 88),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3128 63),Z7487,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z709,(R Z4947 u76 76),Z709,Z709⟩,⟨Z1497,Z6158,Z1497,Z1497⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7035,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3327,Z7631,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3710,(R Z7852 u118 118),(R u65 Z128 65)⟩,⟨Z964,(R Z5198 u100 100),Z964,Z964⟩,⟨(R u38 Z1932 38),Z6699,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2739 113),(R Z7174 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4238,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1090,Z5356,Z1090,Z1090⟩,⟨Z2109,Z6810,Z2109,Z2109⟩,⟨Z3005,Z7277,Z3005,Z3005⟩⟩,⟨⟨(R u15 Z518 15),Z4809,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R u26 Z1310 26) u28 28),(R Z5785 u100 100),(R (R u26 Z1310 26) u28 28),(R (R u26 Z1310 26) u28 28)⟩,⟨Z2329,Z6937,Z2329,Z2329⟩,⟨Z3195,(R Z7514 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z728 15),(R Z5029 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u26 Z1519 26),Z6211,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2504,(R Z7066 u118 118),Z2504,Z2504⟩,⟨Z3452,(R Z7670 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z173,Z3760,Z173,Z173⟩,⟨(R Z995 u28 28),Z5251,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2004,Z6730,Z2004,Z2004⟩,⟨(R u127 Z2847 127),(R Z7202 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z376,(R Z4736 u76 76),Z376,Z376⟩,⟨(R Z1127 u118 118),Z5398,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z2157 u34 34) u44 44),Z6860,(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨(R u127 Z3050 127),(R Z7340 u28 28),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z618,Z4882,Z618,Z618⟩,⟨Z1388,Z6007,Z1388,Z1388⟩,⟨(R u38 Z2357 38),(R Z6971 u28 28),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R Z3225 u118 118),(R Z7551 u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z754 79),Z5066,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z6298,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R u49 Z2543 49),(R Z7095 u28 28),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3517,(R Z7716 u118 118),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3617,(R Z7794 u118 118),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5100,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1812 u97 97) u100 100),(R (R Z6487 u28 28) u118 118),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u113 Z2632 113),Z7124,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3832,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1046,Z5298,Z1046,Z1046⟩,⟨Z2039,Z6753,Z2039,Z2039⟩,⟨(R u49 Z2926 49),Z7226,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z424 1),Z4769,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u32 Z1193 32),(R Z5471 u100 100),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2203,Z6888,Z2203,Z2203⟩,⟨(R u108 Z3109 108),(R Z7430 u28 28),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z692,(R Z4930 u76 76),Z692,Z692⟩,⟨Z1479,Z6118,Z1479,Z1479⟩,⟨Z2387,Z7016,Z2387,Z2387⟩,⟨(R u127 Z3263 127),Z7608,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z88,Z3675,(R Z7821 u118 118),Z88⟩,⟨Z917,Z5174,Z917,Z917⟩,⟨Z1885,Z6640,Z1885,Z1885⟩,⟨(R Z2695 u120 120),Z7155,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z285,Z3877,Z285,Z285⟩,⟨Z1078,Z5323,Z1078,Z1078⟩,⟨(R (R Z2081 u100 100) u120 120),Z6790,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u26 Z2969 26),(R Z7263 u118 118),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u26 Z475 26),Z4792,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1287,Z5689,Z1287,Z1287⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6908,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u127 Z3152 127),(R Z7497 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z714,(R Z4954 u76 76),Z714,Z714⟩,⟨(R u32 Z1502 32),Z6166,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2454,(R Z7041 u28 28),Z2454,Z2454⟩,⟨Z3357,(R Z7640 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3716,Z141,Z141⟩,⟨Z969,Z5203,Z969,Z969⟩,⟨(R u38 Z1939 38),Z6707,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R Z2750 u118 118),Z7181,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z334 79),Z4298,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1094,(R Z5375 u100 100),Z1094,Z1094⟩,⟨Z2115,(R Z6818 u28 28),Z2115,Z2115⟩,⟨(R Z3015 u90 90),Z7289,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z551 79),Z4837,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1341,Z5849,Z1341,Z1341⟩,⟨Z2343,(R Z6946 u88 88),Z2343,Z2343⟩,⟨(R Z3199 u64 64),(R (R Z7520 u88 88) u118 118),(R Z3199 u64 64),(R Z3199 u64 64)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z5040 u76 76),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1546,Z6222,Z1546,Z1546⟩,⟨(R u49 Z2524 49),Z7079,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,(R Z7682 u28 28),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3764,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1000,(R Z5269 u100 100),Z1000,Z1000⟩,⟨Z2010,(R Z6734 u88 88),Z2010,Z2010⟩,⟨(R Z2855 u120 120),(R Z7207 u88 88),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z380,(R Z4743 u76 76),Z380,Z380⟩,⟨(R Z1153 u31 31),Z5404,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u108 Z2163 108),Z6865,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3061 127),Z7374,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z643,Z4897,Z643,Z643⟩,⟨Z1393,Z6028,Z1393,Z1393⟩,⟨Z2361,(R Z6979 u28 28),Z2361,Z2361⟩,⟨(R Z3229 u118 118),(R Z7563 u88 88),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z759 15),Z5071,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6354 u28 28) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2569 113),Z7100,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3525,(R Z7728 u118 118),Z3525,Z3525⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31677 ok31677)
