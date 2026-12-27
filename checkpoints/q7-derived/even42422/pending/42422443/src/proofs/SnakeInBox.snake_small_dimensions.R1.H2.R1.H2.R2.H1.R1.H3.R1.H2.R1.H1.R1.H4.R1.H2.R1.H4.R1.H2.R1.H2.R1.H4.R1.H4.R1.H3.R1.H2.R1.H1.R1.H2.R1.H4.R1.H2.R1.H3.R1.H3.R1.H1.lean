import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s29659 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260743) (lf 6789167521225479897124) (lf 57349)) (node (lf 15369314469) (lf 1117010368419266646) (lf 15369314469) (lf 15369314469)) (node (lf 141300197728441) (lf 7600842277067709333544) (lf 141300197728441) (lf 141300197728441)) (node (lf 1908841) (lf 891817739512496148) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 3473791) (lf 7748542331546732412970) (lf 11476787339)) (node (lf 129205167022219) (lf 7896071233846752313360) (lf 129205167022219) (lf 129205167022219)) (node (lf 1695823) (lf 963875879145439276) (lf 1695823) (lf 1695823)) (node (lf 1990835) (lf 860288695843356722) (lf 1990835) (lf 1990835))) (node (node (lf 1243039678521843716) (lf 89620667269148) (lf 8560280153176907939914) (lf 1243039678521843716)) (node (lf 32439284424723) (lf 837769596450062390) (lf 32439284424723) (lf 32439284424723)) (node (lf 1108007568553951382) (lf 9150593969139103825978) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14020102025499227422780) (lf 846753699786227720) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 121506840682645) (lf 878307492667850806) (lf 121506840682645) (lf 121506840682645)) (node (lf 101717107875993) (lf 7822176177757792567324) (lf 101717107875993) (lf 101717107875993)) (node (lf 1843423) (lf 122606686879752) (lf 1843423) (lf 1843423)) (node (lf 3293449) (lf 6936804511016068513804) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335435) (lf 3227987) (lf 7231952429390097743908) (lf 1335435)) (node (lf 127005875364007) (lf 83572547747856) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940565911115702338) (lf 8043645199630836695080) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7315742763) (lf 1004400584444756004) (lf 7315742763) (lf 7315742763))) (node (node (lf 81000834017453136398098436) (lf 89619861962768) (lf 8707854092572713254962) (lf 81000834017453136398098436)) (node (lf 4094009381) (lf 819740904289386524) (lf 4094009381) (lf 4094009381)) (node (lf 50033618214931) (lf 1117009263874179116) (lf 50033618214931) (lf 50033618214931)) (node (lf 2040037) (lf 1004413779926663224) (lf 2040037) (lf 2040037))) (node (node (lf 10268893331) (lf 107213658357800) (lf 10268893331) (lf 10268893331)) (node (lf 12685041813) (lf 1135009370880311354) (lf 12685041813) (lf 12685041813)) (node (lf 121510733439131) (lf 9150593972437638709312) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513899808129212) (lf 990885382684229640) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 86441664369572614215221262) (lf 102265521045562) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 94905178124558541550665754) (lf 1116978477548273692) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 122609640030216) (lf 942187) (lf 942187)) (node (lf 3490079) (lf 8117450174931155845132) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000375941) (lf 3539297) (lf 8707755005684329529380) (lf 10000375941)) (node (lf 57727112241161) (lf 756683905188560912) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630405) (lf 981877085260431400) (lf 1630405) (lf 1630405)) (node (lf 62129722466349) (lf 1062954526426628132) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731956871) (lf 92369177608227) (lf 7748515319844572790844) (lf 9731956871)) (node (lf 96218744414351) (lf 864783497632940072) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241820755) (lf 837765195719196718) (lf 6241820755) (lf 6241820755)) (node (lf 16577650871) (lf 1004418178778546244) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 105557613084716) (lf 1269787) (lf 1269787)) (node (lf 31339772796967) (lf 954876380901441614) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398229021) (lf 1135030259721961548) (lf 51133398229021) (lf 51133398229021)) (node (lf 1958079) (lf 1062970465587003400) (lf 1958079) (lf 1958079))) (node (node (lf 1318945) (lf 1135014321366990912) (lf 1318945) (lf 1318945)) (node (lf 68723570860061) (lf 954848888547278876) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 1004403881369075724) (lf 1990819) (lf 1990819)) (node (lf 3309873) (lf 6936714443421567451156) (lf 3309873) (lf 3309873)))) (node (node (node (lf 891803995751956615) (lf 3506545) (lf 8117414160427787976742) (lf 891803995751956615)) (node (lf 1044936279962468516) (lf 927820693310373904) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1053962173196812426) (lf 100060658843692) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449960527) (lf 1062954526560845862) (lf 7449960527) (lf 7449960527))) (node (node (lf 5570207763) (lf 117658684162134) (lf 8117477227315245695044) (lf 5570207763)) (node (lf 4362461201) (lf 117657945423916) (lf 4362461201) (lf 4362461201)) (node (lf 14832804037) (lf 7822257256844736544822) (lf 14832804037) (lf 14832804037)) (node (lf 8389615707) (lf 945866985240674378) (lf 8389615707) (lf 8389615707))) (node (node (lf 33537319477269) (lf 138551552344108) (lf 33537319477269) (lf 33537319477269)) (node (lf 9076653869361651826838) (lf 1008926173499752538) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053766813) (lf 1117010363386036310) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249018081) (lf 8707601870102859120652) (lf 17249018081) (lf 17249018081))) (node (node (lf 15101075617) (lf 963883583041880142) (lf 15101075617) (lf 15101075617)) (node (lf 16980123837) (lf 783718697226567720) (lf 16980123837) (lf 16980123837)) (node (lf 15906676901) (lf 1062926485121916940) (lf 15906676901) (lf 15906676901)) (node (lf 3309885) (lf 8117450179329202356244) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 155655) (lf 3244363) (lf 7453250307880231714852) (lf 155655)) (node (lf 30239724216359) (lf 1117012567442522202) (lf 30239724216359) (lf 30239724216359)) (node (lf 1153027620231151776) (lf 783718701655769128) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282160193960349040680) (lf 945860935041040404) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7453250302387237781643) (lf 734172510832263184) (lf 8707908131370195288106) (lf 7453250302387237781643)) (node (lf 1053944578863022218) (lf 9298023783451228373008) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893198023) (lf 1116998268757737516) (lf 13893198023) (lf 13893198023)) (node (lf 16846315699) (lf 1004411580500721714) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537312403) (lf 954852741669879836) (lf 10537312403) (lf 10537312403)) (node (lf 11289920815357025861650) (lf 981884784526180406) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8120885333) (lf 1135012667535753280) (lf 8120885333) (lf 8120885333)) (node (lf 16980599005) (lf 1062926485121237000) (lf 16980599005) (lf 16980599005))) (node (node (lf 121508719730837) (lf 954863187500105782) (lf 121508719730837) (lf 121508719730837)) (node (lf 16711688377) (lf 9150341751067296202780) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 122607492284424) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 8117396131735627300876) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3178841) (lf 8707691955289546227748) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 864774701003046928) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115943859833552900) (lf 9298023796645367906344) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040960235) (lf 882810541331480612) (lf 16040960235) (lf 16040960235))) (node (node (lf 702640716170477700) (lf 954852740864573456) (lf 7305793459875714990136) (lf 702640716170477700)) (node (lf 7315365933) (lf 927827295346475036) (lf 7315365933) (lf 7315365933)) (node (lf 120410953392339) (lf 1117010363385823276) (lf 120410953392339) (lf 120410953392339)) (node (lf 2072789) (lf 1044957721445335096) (lf 2072789) (lf 2072789))) (node (node (lf 12282159251) (lf 107213658619944) (lf 12282159251) (lf 12282159251)) (node (lf 12685090981) (lf 981890282084319296) (lf 12685090981) (lf 12685090981)) (node (lf 9224371956933029675162) (lf 963886874261880908) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105591) (lf 1044936275599491080) (lf 2105591) (lf 2105591))) (node (node (lf 1564833) (lf 105564055633984) (lf 1564833) (lf 1564833)) (node (lf 138001394393259) (lf 783712104586002460) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925349) (lf 127558314950664) (lf 1925349) (lf 1925349)) (node (lf 3227941) (lf 8560181039900245147660) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221666949) (lf 3178857) (lf 8707773020082839044132) (lf 13221666949)) (node (lf 31338833158153) (lf 7084306408210998558736) (lf 31338833158153) (lf 31338833158153)) (node (lf 15570878660) (lf 1116985074618597416) (lf 15570878660) (lf 15570878660)) (node (lf 110016824881924623630434348) (lf 860288695038050342) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 13892706443) (lf 13087473708) (lf 8707755018878469062716) (lf 13892706443)) (node (lf 855780147877691534) (lf 963862689435271208) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132995624981) (lf 8265006131814288850990) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121032761) (lf 1044957722250641476) (lf 8121032761) (lf 8121032761))) (node (node (lf 6107144219) (lf 113260637044780) (lf 6107144219) (lf 6107144219)) (node (lf 93696104730989123407855654) (lf 1135020365996589134) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555767837) (lf 9298167932724164952142) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067569) (lf 7748299120674179547148) (lf 8658067569) (lf 8658067569))) (node (node (lf 4362346513) (lf 116561319460940) (lf 4362346513) (lf 4362346513)) (node (lf 68723570745373) (lf 1116978477548535836) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315726437) (lf 1004411577950584844) (lf 7315726437) (lf 7315726437)) (node (lf 3277107) (lf 8117315071340380995604) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1188972292462395396) (lf 3449251) (lf 7748542329347709157414) (lf 1188972292462395396)) (node (lf 127555698237604) (lf 79172353753104) (lf 127555698237604) (lf 127555698237604)) (node (lf 42336231399437) (lf 1116992771199516716) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040714415) (lf 860290894329774122) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161191059) (lf 123158389784672) (lf 8560235113882099269700) (lf 14161191059)) (node (lf 3020234769) (lf 136349643374636) (lf 3020234769) (lf 3020234769)) (node (lf 990909030104334484) (lf 8265069186607118663734) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980599019) (lf 1044957722653294666) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569877) (lf 878307492130979886) (lf 51131384569877) (lf 51131384569877)) (node (lf 66524816023607) (lf 123155503775840) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053717661) (lf 9298276029010826690656) (lf 139103053717661) (lf 139103053717661)) (node (lf 3162371) (lf 8707610877302113878028) (lf 3162371) (lf 3162371))) (node (node (lf 417827) (lf 1117005970372755534) (lf 417827) (lf 417827)) (node (lf 1564735) (lf 92364077367336) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 860278798225293332) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 8560199058696801173524) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 8707628904894762926116) (lf 1138821)) (node (lf 88859811120685952419553314) (lf 1135030264486920288) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 581699) (lf 7822239234749645635624) (lf 581699) (lf 581699)) (node (lf 16712016103) (lf 1044940126843371540) (lf 16712016103) (lf 16712016103))) (node (node (lf 24740957921293) (lf 89619861700624) (lf 7305757427780161077298) (lf 24740957921293)) (node (lf 3020251149) (lf 963849492611383312) (lf 3020251149) (lf 3020251149)) (node (lf 1843407) (lf 7516815404) (lf 1843407) (lf 1843407)) (node (lf 2040051) (lf 1004423675128807474) (lf 2040051) (lf 2040051))) (node (node (lf 10268876933) (lf 981891931620196380) (lf 10268876933) (lf 10268876933)) (node (lf 16308986035) (lf 1135007171857055798) (lf 16308986035) (lf 16308986035)) (node (lf 1794139) (lf 954868681635692608) (lf 1794139) (lf 1794139)) (node (lf 17249050861) (lf 846766893925957640) (lf 17249050861) (lf 17249050861))) (node (node (lf 8117414157133615939732) (lf 102265520750650) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115288604825) (lf 864776894657429532) (lf 106115288604825) (lf 106115288604825)) (node (lf 1153045214564941984) (lf 122608163454984) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293461) (lf 7453331359479384997900) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483101701) (lf 3539291) (lf 7748479277853414228004) (lf 2483101701)) (node (lf 31338833174565) (lf 83572548304912) (lf 31338833174565) (lf 31338833174565)) (node (lf 47834057990151) (lf 927833889731887144) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943819) (lf 909832139095752740) (lf 16040943819) (lf 16040943819))) (node (node (lf 85771571798148) (lf 1008913528579162128) (lf 8707746009480191049784) (lf 85771571798148)) (node (lf 59926403915789) (lf 1008892088639291420) (lf 59926403915789) (lf 59926403915789)) (node (lf 120410819158163) (lf 123152819290156) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147447) (lf 1004418178241675324) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429905047) (lf 92369916395560) (lf 14429905047) (lf 14429905047)) (node (lf 1515685) (lf 1135012669415194688) (lf 1515685) (lf 1515685)) (node (lf 53332555817045) (lf 981902372551442508) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056439) (lf 990895278289027080) (lf 2056439) (lf 2056439))) (node (node (lf 1564827) (lf 963877535526600768) (lf 1564827) (lf 1564827)) (node (lf 9224227824150619963546) (lf 8264979100320919928860) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925351) (lf 860277698176778252) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 8560199054298754662412) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3244397) (lf 8707908128071660404772) (lf 2617319431)) (node (lf 7046897705) (lf 756683909751963664) (lf 7046897705) (lf 7046897705)) (node (lf 50032947060747) (lf 864786790262095916) (lf 50032947060747) (lf 50032947060747)) (node (lf 138554371817700) (lf 1004410480183771174) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 7600842263877932630150) (lf 107214867202106) (lf 8117513251714218213436) (lf 7600842263877932630150)) (node (lf 8781505959233624260750) (lf 1134999475275661352) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704818709) (lf 95665028431918) (lf 5704818709) (lf 5704818709)) (node (lf 136905775456441) (lf 1004413780866187334) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550643867) (lf 119857706909740) (lf 12550643867) (lf 12550643867)) (node (lf 101717107957927) (lf 116558434009172) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995575837) (lf 8265123246295321624660) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658034785) (lf 6789140486433576091660) (lf 8658034785) (lf 8658034785))) (node (node (lf 10805813393) (lf 119859854393420) (lf 10805813393) (lf 10805813393)) (node (lf 11658900734477227884572) (lf 8265096193911231774748) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7315693605) (lf 945860934504169484) (lf 7315693605) (lf 7315693605)) (node (lf 3277113) (lf 7748434233061047418900) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2885787659) (lf 3391869) (lf 7231970447087142141994) (lf 2885787659)) (node (lf 58827831894059) (lf 7822203192758487072784) (lf 58827831894059) (lf 58827831894059)) (node (lf 59929625468997) (lf 981886979388424236) (lf 59929625468997) (lf 59929625468997)) (node (lf 13577380161132323242088) (lf 1004411579963850794) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14161436819) (lf 138551552573564) (lf 8707908145663846449220) (lf 14161436819)) (node (lf 7583670289) (lf 864786796167823406) (lf 7583670289) (lf 7583670289)) (node (lf 5839151127) (lf 7822284280641524072506) (lf 5839151127) (lf 5839151127)) (node (lf 16846315707) (lf 1044950575089516626) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280076) (lf 963877534318641198) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1405189058732695592) (lf 138548666663024) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 1135030266232520860) (lf 122608834625599) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3260675) (lf 7305676342096147333132) (lf 3260675) (lf 3260675))) (node (node (lf 1466531) (lf 1008922877850550356) (lf 1466531) (lf 1466531)) (node (lf 516143) (lf 981877083783659560) (lf 516143) (lf 516143)) (node (lf 16040927463) (lf 860285395295158292) (lf 16040927463) (lf 16040927463)) (node (lf 3178821) (lf 8707854076080038838292) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 7453286336677250744356) (lf 1138823)) (node (lf 96218610196615) (lf 138551552344176) (lf 96218610196615) (lf 96218610196615)) (node (lf 1630403) (lf 837761897184313384) (lf 1630403) (lf 1630403)) (node (lf 16712016041) (lf 860278799299035172) (lf 16712016041) (lf 16712016041))) (node (node (lf 80999653353768227677749252) (lf 837759150552727568) (lf 7748515314347014651954) (lf 80999653353768227677749252)) (node (lf 59926403964965) (lf 1134986279256981520) (lf 59926403964965) (lf 59926403964965)) (node (lf 15034073232) (lf 113257214492716) (lf 15034073232) (lf 15034073232)) (node (lf 16980582629) (lf 882810542673657912) (lf 16980582629) (lf 16980582629))) (node (node (lf 14295474325) (lf 1116999920441557020) (lf 14295474325) (lf 14295474325)) (node (lf 12416606373) (lf 981886983549435962) (lf 12416606373) (lf 12416606373)) (node (lf 104576584825608357357961242) (lf 963875880890449984) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980484317) (lf 828753594659684360) (lf 16980484317) (lf 16980484317))) (node (node (lf 270363) (lf 963872585778118714) (lf 270363) (lf 270363)) (node (lf 9150449853405433495704) (lf 963856087935975452) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 827459) (lf 122608834625544) (lf 827459) (lf 827459)) (node (lf 3490077) (lf 8707709956493916209164) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630618117) (lf 3440993) (lf 7453367401470543560740) (lf 4630618117)) (node (lf 2751782921) (lf 702640709660016656) (lf 2751782921) (lf 2751782921)) (node (lf 14430101703) (lf 9150539916047970631720) (lf 14430101703) (lf 14430101703)) (node (lf 1941613) (lf 990896932388569124) (lf 1941613) (lf 1941613))) (node (node (lf 5301723147) (lf 1134996725959720976) (lf 8707854095871248138296) (lf 5301723147)) (node (lf 3154468903) (lf 92369177641000) (lf 3154468903) (lf 3154468903)) (node (lf 8929188018558074372242) (lf 138546787516460) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130775) (lf 1004411581708681284) (lf 16712130775) (lf 16712130775))) (node (node (lf 828750302635278484) (lf 107214597963820) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1548437) (lf 123155503644748) (lf 1548437) (lf 1548437)) (node (lf 51133398294605) (lf 1117012562409111628) (lf 51133398294605) (lf 51133398294605)) (node (lf 2023663) (lf 1062957271447273480) (lf 2023663) (lf 2023663))) (node (node (lf 1826967) (lf 105564055928896) (lf 1826967) (lf 1826967)) (node (lf 35738222026781) (lf 8265006121918684200988) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990891) (lf 860280996711710732) (lf 1990891) (lf 1990891)) (node (lf 3195179) (lf 8707854071681992327180) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13355835527) (lf 3408241) (lf 8560118003799113007142) (lf 13355835527)) (node (lf 128104447402149) (lf 819734300642869264) (lf 128104447402149) (lf 128104447402149)) (node (lf 129207314800843) (lf 95665028186156) (lf 129207314800843) (lf 129207314800843)) (node (lf 16913375460) (lf 1004418176765280294) (lf 16913375460) (lf 16913375460))) (node (node (lf 10805715085) (lf 13087473740) (lf 7453376426261984362564) (lf 10805715085)) (node (lf 7583686701) (lf 105563317338156) (lf 7583686701) (lf 7583686701)) (node (lf 121510330785941) (lf 9298140893534214635566) (lf 121510330785941) (lf 121510330785941)) (node (lf 141303956185273) (lf 1004423676470984774) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550627467) (lf 10939662380) (lf 12550627467) (lf 12550627467)) (node (lf 135801968320663) (lf 1008923974476496982) (lf 135801968320663) (lf 135801968320663)) (node (lf 139103322218715) (lf 981902374027870294) (lf 139103322218715) (lf 139103322218715)) (node (lf 8657838145) (lf 7453223273088327909388) (lf 8657838145) (lf 8657838145))) (node (node (lf 12953329817) (lf 138551552344140) (lf 12953329817) (lf 12953329817)) (node (lf 139101174472891) (lf 1008892085954936860) (lf 139101174472891) (lf 139101174472891)) (node (lf 15638241477) (lf 1044940126306500620) (lf 15638241477) (lf 15638241477)) (node (lf 3506491) (lf 8707709960891962720276) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9597722763) (lf 3359103) (lf 8560136020396645777450) (lf 9597722763)) (node (lf 90068884532266470469812234) (lf 7084387473004291375120) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12249052438445024641036) (lf 1135009369000722476) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7718199347) (lf 1004418177033715754) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182981046450943836164) (lf 837759151358033948) (lf 8117513257211776352326) (lf 10182981046450943836164)) (node (lf 7583834129) (lf 1008901984243941422) (lf 7583834129) (lf 7583834129)) (node (lf 118211661586583) (lf 9298023806540972556346) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 1062972122370768988) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230805) (lf 107214061568046) (lf 121506572230805) (lf 121506572230805)) (node (lf 16711622839) (lf 6862945485923151052828) (lf 16711622839) (lf 16711622839)) (node (lf 794719) (lf 122605478772744) (lf 794719) (lf 794719)) (node (lf 3350935) (lf 8707628891700623392780) (lf 3350935) (lf 3350935))) (node (node (lf 88255274378863047984037892) (lf 981902379597906006) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564847) (lf 1134999473395957800) (lf 1564847) (lf 1564847)) (node (lf 16040911015) (lf 860290892853379092) (lf 16040911015) (lf 16040911015)) (node (lf 3293509) (lf 7453232293481722200100) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 6936741473815424745508) (lf 90117)) (node (lf 15369281669) (lf 1135024766928781398) (lf 15369281669) (lf 15369281669)) (node (lf 869299194305118368) (lf 7895990182247599030312) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66528037642343) (lf 1004411578487455764) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476885643) (lf 3506559) (lf 8707773023381373927466) (lf 11476885643)) (node (lf 837765199679471754) (lf 8265006115321614434320) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12322920488879339946054) (lf 981890277923356716) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577880275) (lf 882810542271004722) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321931657363) (lf 107212853313564) (lf 8707854105766852788298) (lf 86321931657363)) (node (lf 63225878470707) (lf 864791194214334518) (lf 63225878470707) (lf 63225878470707)) (node (lf 1108007568553853078) (lf 9298167921729048674362) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792889672121417788) (lf 882782497342062600) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506840682637) (lf 100066497495094) (lf 121506840682637) (lf 121506840682637)) (node (lf 136901614297241) (lf 8043537106642709839900) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827035) (lf 105014769303560) (lf 1827035) (lf 1827035)) (node (lf 3326217) (lf 7231952416195958210572) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3277139) (lf 7305739405685070168100) (lf 1597579)) (node (lf 6715398561535624495238) (lf 783709907710230544) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11953868503918561476612) (lf 8265006128515753967656) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 8255266891) (lf 860288694903832612) (lf 8255266891) (lf 8255266891))) (node (node (lf 86321394720907) (lf 107212048007184) (lf 7305757431078695960632) (lf 86321394720907)) (node (lf 3020201997) (lf 837755302798901276) (lf 3020201997) (lf 3020201997)) (node (lf 102157552558725185994768402) (lf 981902372551442476) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2040021) (lf 945860937456959544) (lf 2040021) (lf 2040021))) (node (node (lf 10268893319) (lf 864783498371137576) (lf 10268893319) (lf 10268893319)) (node (lf 1548467) (lf 105563317436480) (lf 1548467) (lf 1548467)) (node (lf 138003407855819) (lf 1116998268758130752) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007727) (lf 1062942977795899400) (lf 1007727) (lf 1007727))) (node (node (lf 1319067) (lf 107214866874426) (lf 1319067) (lf 1319067)) (node (lf 94905178124558541550600218) (lf 1134992876326191132) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942115) (lf 120959097602056) (lf 942115) (lf 942115)) (node (lf 3522847) (lf 8560172032700990390284) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074117765) (lf 3162467) (lf 7748542328248197529636) (lf 11074117765)) (node (lf 3825541157) (lf 6420223621556246741008) (lf 3825541157) (lf 3825541157)) (node (lf 15637995717) (lf 1008898683024703528) (lf 15637995717) (lf 15637995717)) (node (lf 68726792233005) (lf 860280998456541222) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745239183) (lf 92369177829416) (lf 8560172059089269456956) (lf 11745239183)) (node (lf 131403384971431) (lf 92369177903144) (lf 131403384971431) (lf 131403384971431)) (node (lf 5704933445) (lf 864786791067549742) (lf 5704933445) (lf 5704933445)) (node (lf 9150697582724241866934) (lf 990899682979577924) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1946378259) (lf 107215269134380) (lf 1946378259) (lf 1946378259)) (node (lf 65424767508531) (lf 963883580156198990) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725718605853) (lf 1135043453861691468) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445859000902036996286) (lf 1062977062656868360) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 2214830097) (lf 113260637044812) (lf 2214830097) (lf 2214830097)) (node (lf 35738221912093) (lf 963856087936237596) (lf 35738221912093) (lf 35738221912093)) (node (lf 1597603) (lf 882810539720867852) (lf 1597603) (lf 1597603)) (node (lf 3162419) (lf 7305649324896429572116) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740061023700435124228) (lf 3252619) (lf 8707709970787567370278) (lf 9740061023700435124228)) (node (lf 127554691580068) (lf 954842291477250064) (lf 127554691580068) (lf 127554691580068)) (node (lf 8634058124478159274122) (lf 954863182198259756) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 1062972118746890278) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570453523) (lf 117660831645782) (lf 8560199085085080240196) (lf 5570453523)) (node (lf 7583834159) (lf 119856968712236) (lf 7583834159) (lf 7583834159)) (node (lf 121510330671253) (lf 7822284278442500816950) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389615675) (lf 1004418179181199434) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537319477261) (lf 819750800632234030) (lf 33537319477261) (lf 33537319477261)) (node (lf 9076653868811560468630) (lf 119856968892506) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218709) (lf 9298167939321234718810) (lf 139103322218709) (lf 139103322218709)) (node (lf 17249018049) (lf 6272640659568023879692) (lf 17249018049) (lf 17249018049))) (node (node (lf 303139) (lf 981897981551394894) (lf 303139) (lf 303139)) (node (lf 139101174472861) (lf 819747494782402600) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876165) (lf 1062972117002059788) (lf 1876165) (lf 1876165)) (node (lf 3350935) (lf 8560172037099036901396) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3375437) (lf 7748398213060121411620) (lf 155659)) (node (lf 30239724199943) (lf 1135026965952036954) (lf 30239724199943) (lf 30239724199943)) (node (lf 1153027620231119008) (lf 9150368779262130241576) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282196222757368004648) (lf 1004418175557320724) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1155085) (lf 878287698908119056) (lf 7231952437086679138354) (lf 1155085)) (node (lf 8633913991695749628042) (lf 79172354015248) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714443) (lf 1135012667535654956) (lf 16040714443) (lf 16040714443)) (node (lf 16309182643) (lf 909832140035276850) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321931657349) (lf 954870333855924252) (lf 86321931657349) (lf 86321931657349)) (node (lf 12550856883) (lf 1008906382290452534) (lf 12550856883) (lf 12550856883)) (node (lf 8120967255) (lf 927847083871420480) (lf 8120967255) (lf 8120967255)) (node (lf 16980598973) (lf 747687700647411720) (lf 16980598973) (lf 16980598973))) (node (node (lf 121508719730829) (lf 1116999922186387510) (lf 121508719730829) (lf 121508719730829)) (node (lf 12416524441) (lf 9297915703657241051164) (lf 12416524441) (lf 12416524441)) (node (lf 12987084341976450695200) (lf 105015708942344) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178773) (lf 8707691942095406694412) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1089541) (lf 3359067) (lf 7231970443788607258660) (lf 1089541)) (node (lf 8486322024707295297670) (lf 954846693550620688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14295801989) (lf 954855485617045544) (lf 14295801989) (lf 14295801989)) (node (lf 16846266603) (lf 1004410480049553444) (lf 16846266603) (lf 16846266603))) (node (node (lf 79174300680324) (lf 954870333050617872) (lf 7453367412465659838520) (lf 79174300680324)) (node (lf 7315234829) (lf 954848893110747164) (lf 7315234829) (lf 7315234829)) (node (lf 133605092925651) (lf 1008926169741606956) (lf 133605092925651) (lf 133605092925651)) (node (lf 1876181) (lf 1062972119954849848) (lf 1876181) (lf 1876181))) (node (node (lf 14429642899) (lf 954870334661230632) (lf 14429642899) (lf 14429642899)) (node (lf 12685090965) (lf 1008911879848591424) (lf 12685090965) (lf 12685090965)) (node (lf 9224371956933029609626) (lf 981901273039798348) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105583) (lf 1062950674377408520) (lf 2105583) (lf 2105583))) (node (node (lf 1826977) (lf 107215269232704) (lf 1826977) (lf 1826977)) (node (lf 7010609527555859234970) (lf 8264961085922410414108) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990885) (lf 129757338238984) (lf 1990885) (lf 1990885)) (node (lf 3260709) (lf 8707754992490189996044) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221798021) (lf 3211625) (lf 8707809048879858073636) (lf 13221798021)) (node (lf 57728185999397) (lf 756683907336044560) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663051) (lf 1134999473396514856) (lf 1663051) (lf 1663051)) (node (lf 110016824868412175078228012) (lf 1004403883113906214) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 11745222791) (lf 95668451606574) (lf 7748542341442337062972) (lf 11745222791)) (node (lf 1071961176664260774) (lf 1008898685709058088) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 46734814781461) (lf 864786793483468846) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259417144) (lf 1062957277017636932) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 6107389979) (lf 113262784528428) (lf 6107389979) (lf 6107389979)) (node (lf 93696104730989123407855638) (lf 963886878691082324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057741) (lf 8043744303011894837332) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658067553) (lf 8707529812508821061644) (lf 8658067553) (lf 8658067553))) (node (node (lf 6509830161) (lf 117658683621452) (lf 6509830161) (lf 6509830161)) (node (lf 11658630518499585654812) (lf 1134992876326453276) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 7047258181) (lf 909804095509356556) (lf 7047258181) (lf 7047258181)) (node (lf 3359031) (lf 6789203541226405904404) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1188972292932182022) (lf 3187075) (lf 6936777505910978658346) (lf 1188972292932182022)) (node (lf 1400875) (lf 1116971880478507024) (lf 1400875) (lf 1400875)) (node (lf 59929625469003) (lf 864793387331960876) (lf 59929625469003) (lf 59929625469003)) (node (lf 1076488969238724782) (lf 882810541734133802) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12013723795) (lf 13087473776) (lf 8707809066472044118084) (lf 12013723795)) (node (lf 7583670313) (lf 138548666662956) (lf 7583670313) (lf 7583670313)) (node (lf 1761367) (lf 1008906379606097974) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 1062972121162809418) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569869) (lf 107214061273134) (lf 51131384569869) (lf 51131384569869)) (node (lf 66524279136297) (lf 1117015863091724384) (lf 66524279136297) (lf 66524279136297)) (node (lf 1135030266232520916) (lf 105014367084580) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3187075) (lf 6789167508031340363788) (lf 3187075) (lf 3187075))) (node (node (lf 1351843) (lf 1135020368882270286) (lf 1351843) (lf 1351843)) (node (lf 532543) (lf 927833887449907240) (lf 532543) (lf 532543)) (node (lf 7047274567) (lf 1004393986301149204) (lf 7047274567) (lf 7047274567)) (node (lf 3506497) (lf 8117513229723985657876) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3408207) (lf 6936777502612443775012) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 136350381572208) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 614467) (lf 8264961092519480180776) (lf 614467) (lf 614467)) (node (lf 15638257833) (lf 1044957719029415956) (lf 15638257833) (lf 15638257833))) (node (node (lf 42333143965709) (lf 107212047745040) (lf 7748479285549995622450) (lf 42333143965709)) (node (lf 7315234859) (lf 1008885488885170192) (lf 7315234859) (lf 7315234859)) (node (lf 1695889) (lf 136347495530540) (lf 1695889) (lf 1695889)) (node (lf 16980533461) (lf 1044940128856637490) (lf 16980533461) (lf 16980533461))) (node (node (lf 117108257235077) (lf 1008913529384468508) (lf 117108257235077) (lf 117108257235077)) (node (lf 102816619585683) (lf 864793393237590074) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398278219) (lf 9150539929242110165056) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249050845) (lf 882795691481792520) (lf 17249050845) (lf 17249050845))) (node (node (lf 8117414157133615939724) (lf 107214866579514) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 136902151184553) (lf 85767007600668) (lf 136902151184553) (lf 136902151184553)) (node (lf 843877) (lf 107764957872136) (lf 843877) (lf 843877)) (node (lf 3326229) (lf 7748479264659274694668) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 8117414159328276348964) (lf 4630585349)) (node (lf 22542605918217) (lf 1116976280136253456) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027736550504854511682) (lf 7896161319033439420456) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943787) (lf 1004413778584485924) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 89619862257680) (lf 8707755016679445807160) (lf 1171471)) (node (lf 59927477723149) (lf 85772108431388) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605092909203) (lf 1117015860944044076) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986667575) (lf 1004423675799896124) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715094462613) (lf 107213658914856) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515669) (lf 116558433779788) (lf 1515669) (lf 1515669)) (node (lf 53332555817037) (lf 1008923970718318668) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056431) (lf 1062952873400696840) (lf 2056431) (lf 2056431))) (node (node (lf 1826971) (lf 981891934036115520) (lf 1826971) (lf 1826971)) (node (lf 9224227823600260169882) (lf 837755300114546716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 1004392886252634124) (lf 1990887) (lf 1990887)) (node (lf 3211559) (lf 8707773006888699510796) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764803079) (lf 3342701) (lf 6936741474914936373286) (lf 4764803079)) (node (lf 7046766601) (lf 9150341744470226436112) (lf 7046766601) (lf 7046766601)) (node (lf 58829979639883) (lf 95662612267052) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906717924) (lf 891817740720455718) (lf 15906717924) (lf 15906717924))) (node (node (lf 1187857) (lf 107215269855296) (lf 8707809062073997606972) (lf 1187857)) (node (lf 3154485289) (lf 95667712540716) (lf 3154485289) (lf 3154485289)) (node (lf 51132995510293) (lf 954858786031042606) (lf 51132995510293) (lf 51132995510293)) (node (lf 17249018089) (lf 945864786217418822) (lf 17249018089) (lf 17249018089))) (node (node (lf 14698127515) (lf 119859854393388) (lf 14698127515) (lf 14698127515)) (node (lf 101717107859607) (lf 1117009266021957716) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718556701) (lf 1008922872280514644) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034753) (lf 6936714439023520940044) (lf 8658034753) (lf 8658034753))) (node (node (lf 12953329821) (lf 123158389325900) (lf 12953329821) (lf 12953329821)) (node (lf 11658900736126696652828) (lf 8043744272225569259548) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 6778560549) (lf 1004418175020449804) (lf 6778560549) (lf 6778560549)) (node (lf 3326265) (lf 7231970434992514236436) (lf 3326265) (lf 3326265)))) (node (node (node (lf 5033271307) (lf 3416479) (lf 7305757423382114566186) (lf 5033271307)) (node (lf 90067113590792198824411146) (lf 783705507516235792) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132458639373) (lf 1008908577555300396) (lf 51132458639373) (lf 51132458639373)) (node (lf 1990771) (lf 909832139498405930) (lf 1990771) (lf 1990771))) (node (node (lf 7748434236364146507923) (lf 89620667007004) (lf 7748542346939895201862) (lf 7748434236364146507923)) (node (lf 4362412049) (lf 95667712786478) (lf 4362412049) (lf 4362412049)) (node (lf 7986667591) (lf 8265006138411358617658) (lf 7986667591) (lf 7986667591)) (node (lf 16846250203) (lf 1044957723190165586) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663780156267462668) (lf 981891932828155950) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953526455) (lf 1135043455740772472) (lf 12953526455) (lf 12953526455)) (node (lf 1135028616763703452) (lf 105012755791880) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3285391) (lf 7748398199865981878284) (lf 3285391) (lf 3285391))) (node (node (lf 1351717) (lf 116561319690324) (lf 1351717) (lf 1351717)) (node (lf 1581247) (lf 1008898681950535720) (lf 1581247) (lf 1581247)) (node (lf 16577798375) (lf 1004400583371014164) (lf 16577798375) (lf 16577798375)) (node (lf 3195205) (lf 6789149506826970382372) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3539279) (lf 7748434241857140441124) (lf 1204359)) (node (lf 127005338443943) (lf 1135043458626453624) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663171) (lf 864783492532666408) (lf 1663171) (lf 1663171)) (node (lf 1117020816129425576) (lf 1004393987374891044) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 81000834017446539126980612) (lf 878304191582781456) (lf 8560172053591711318066) (lf 81000834017446539126980612)) (node (lf 33538124898317) (lf 756690509506084892) (lf 33538124898317) (lf 33538124898317)) (node (lf 50033618231379) (lf 963886874261880876) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980582613) (lf 1004410481391730744) (lf 16980582613) (lf 16980582613))) (node (node (lf 7822122132367603810436) (lf 1135014318951071772) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416606357) (lf 1008908581313708090) (lf 12416606357) (lf 12416606357)) (node (lf 104576584825608357357895706) (lf 9150548936441364922432) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980484285) (lf 1044926379994693640) (lf 16980484285) (lf 16980484285))) (node (node (lf 270351) (lf 963877535123947578) (lf 270351) (lf 270351)) (node (lf 1531963) (lf 981870486713892892) (lf 1531963) (lf 1531963)) (node (lf 827427) (lf 111063492804616) (lf 827427) (lf 827427)) (node (lf 3522845) (lf 7305793435686459179020) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483200005) (lf 3473761) (lf 8117450188125295378468) (lf 2483200005)) (node (lf 7046766631) (lf 6420169578360718196752) (lf 7046766631) (lf 7046766631)) (node (lf 15503909063) (lf 8265105207707556298792) (lf 15503909063) (lf 15503909063)) (node (lf 62129722662989) (lf 1004423674189283364) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 5301723143) (lf 1135014318145765392) (lf 8707908139066776682552) (lf 5301723143)) (node (lf 3154436111) (lf 783718704340123688) (lf 3154436111) (lf 3154436111)) (node (lf 8929206032956583854226) (lf 1135043453861691436) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130743) (lf 909834889686761540) (lf 16712130743) (lf 16712130743))) (node (node (lf 101165338640532) (lf 102265520603180) (lf 101165338640532) (lf 101165338640532)) (node (lf 1351829) (lf 10201464908) (lf 1351829) (lf 1351829)) (node (lf 68725718605909) (lf 1135026961187029068) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023647) (lf 1044946171204288520) (lf 2023647) (lf 2023647))) (node (node (lf 1564815) (lf 107215269527616) (lf 1564815) (lf 1564815)) (node (lf 68723839311931) (lf 864776897878818844) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925315) (lf 860285394758287372) (lf 1925315) (lf 1925315)) (node (lf 3244331) (lf 8707908114877520871436) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208417415) (lf 3441009) (lf 8707691956389057855526) (lf 11208417415)) (node (lf 128105521160359) (lf 837748699420786704) (lf 128105521160359) (lf 128105521160359)) (node (lf 1053962173398212802) (lf 1116988373152940076) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1957999) (lf 990896932522786854) (lf 1957999) (lf 1957999))) (node (node (lf 87970662170764) (lf 113262785134670) (lf 8560181070686570725444) (lf 87970662170764)) (node (lf 4362461225) (lf 10201169964) (lf 4362461225) (lf 4362461225)) (node (lf 14295916741) (lf 1008901981559586862) (lf 14295916741) (lf 14295916741)) (node (lf 1153058410315186360) (lf 1044943978019749958) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14698373275) (lf 13087146028) (lf 14698373275) (lf 14698373275)) (node (lf 7010591510958326464662) (lf 117657945636950) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709890977949) (lf 9150566962934502342742) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249050873) (lf 7748371178268217606156) (lf 17249050873) (lf 17249050873))) (node (node (lf 15100813465) (lf 954876381639639118) (lf 15100813465) (lf 15100813465)) (node (lf 12685107357) (lf 9150593952646429409308) (lf 12685107357) (lf 12685107357)) (node (lf 15638241445) (lf 1044957718492545036) (lf 15638241445) (lf 15638241445)) (node (lf 3522875) (lf 7305793440084505690132) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10403029131) (lf 3383707) (lf 8707709972986590625834) (lf 10403029131)) (node (lf 102816082649227) (lf 837748703044780048) (lf 102816082649227) (lf 102816082649227)) (node (lf 12249124496039062568972) (lf 105558217064492) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2023667) (lf 1004423674591936554) (lf 2023667) (lf 2023667))) (node (node (lf 1243039678521843730) (lf 878304192388087836) (lf 8560280150977884684358) (lf 1243039678521843730)) (node (lf 11215908652483279650832) (lf 95667713081390) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 135804116066455) (lf 1008908577555447866) (lf 135804116066455) (lf 135804116066455)) (node (lf 68726792364093) (lf 1062977070374420584) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914386186381) (lf 1116988376039227438) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115288719529) (lf 7084306414808068325404) (lf 106115288719529) (lf 106115288719529)) (node (lf 778331) (lf 105014366601224) (lf 778331) (lf 778331)) (node (lf 3178761) (lf 7231925394598193938444) (lf 3178761) (lf 3178761))) (node (node (lf 10773348921001831055364) (lf 1008923977362178134) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1581121) (lf 6862972514117985091624) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 1004406080929234964) (lf 16577781959) (lf 16577781959)) (node (lf 3342661) (lf 8560036937906308562980) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 7231889378995314442276) (lf 155653)) (node (lf 1026913085091496068) (lf 1008926176385433690) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1153027620231151800) (lf 8043564134837543878696) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66528037642281) (lf 909832138022010900) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624369291) (lf 3539327) (lf 8707809052178392956970) (lf 13624369291)) (node (lf 1053944579064422562) (lf 864770300809052176) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12322920488879339945998) (lf 1008911876090232876) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880243) (lf 1004410480989077554) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268876947) (lf 927831143905607708) (lf 8707908148962381332554) (lf 10268876947)) (node (lf 11289668611578869858322) (lf 100065759297590) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9076798001593970114710) (lf 1135009369001164858) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025498287898684) (lf 909804095508938760) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 103914386137229) (lf 107214598144054) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953526441) (lf 8264898035527627112476) (lf 12953526441) (lf 12953526441)) (node (lf 1827031) (lf 122606955347976) (lf 1827031) (lf 1827031)) (node (lf 3178765) (lf 7453313345080875483148) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3293523) (lf 8117396144929766834212) (lf 1335443)) (node (lf 8486322024707362447522) (lf 819738704729260048) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11953940561512599404548) (lf 864783494948585512) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8255266859) (lf 1004403882979688484) (lf 8255266859) (lf 8255266859))) (node (node (lf 86321394720901) (lf 927831143100301328) (lf 8117414170323392626744) (lf 86321394720901)) (node (lf 7315234853) (lf 864776900563173404) (lf 7315234853) (lf 7315234853)) (node (lf 102158438002440724053245970) (lf 1008923970718318636) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980418773) (lf 1004418177973239864) (lf 16980418773) (lf 16980418773))) (node (node (lf 12282175639) (lf 878307491728326696) (lf 12282175639) (lf 12282175639)) (node (lf 1466533) (lf 954868684320047168) (lf 1466533) (lf 1466533)) (node (lf 9224371956933029675210) (lf 1135012667536048192) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138689183988937637950) (lf 882806686598234120) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319063) (lf 1116999922454822970) (lf 1319063) (lf 1319063)) (node (lf 103916399648939) (lf 6862972507520915324956) (lf 103916399648939) (lf 103916399648939)) (node (lf 106994141370981130044981282) (lf 122610311200776) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178789) (lf 8707745985290935238668) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221601413) (lf 3309923) (lf 8117477209723059650596) (lf 13221601413)) (node (lf 2751766537) (lf 6715371526736136437776) (lf 2751766537) (lf 2751766537)) (node (lf 1908935) (lf 9150593959243499175976) (lf 1908935) (lf 1908935)) (node (lf 110016824881924623630630956) (lf 860285396503117862) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13892722831) (lf 107213659242536) (lf 8707746011679214305340) (lf 13892722831)) (node (lf 131403384971407) (lf 927833892416241704) (lf 131403384971407) (lf 131403384971407)) (node (lf 5704933397) (lf 7600923345159537033262) (lf 5704933397) (lf 5704933397)) (node (lf 2039929) (lf 1004423676336767044) (lf 2039929) (lf 2039929))) (node (node (lf 1946378251) (lf 10939367468) (lf 1946378251) (lf 1946378251)) (node (lf 30239992635415) (lf 1008919576429985870) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555767885) (lf 8265105228598277226574) (lf 53332555767885) (lf 53332555767885)) (node (lf 2105473) (lf 6051198665889813790732) (lf 2105473) (lf 2105473))) (node (node (lf 4362346525) (lf 113262784528460) (lf 4362346525) (lf 4362346525)) (node (lf 68723839311917) (lf 981870486714155036) (lf 68723839311917) (lf 68723839311917)) (node (lf 8929278100447367282850) (lf 1004410478438940684) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195187) (lf 7748371182666264117268) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1188959098322862084) (lf 3375481) (lf 8560172046994641551398) (lf 1188959098322862084)) (node (lf 1044936279962468516) (lf 963849490866208784) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 51132458688581) (lf 1008906378532012076) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943791) (lf 860285396771553322) (lf 16040943791) (lf 16040943791))) (node (node (lf 10134659219) (lf 119859854901338) (lf 8707773037675025088580) (lf 10134659219)) (node (lf 7583686673) (lf 123155503644716) (lf 7583686673) (lf 7583686673)) (node (lf 14832803989) (lf 9298023804341949300790) (lf 14832803989) (lf 14832803989)) (node (lf 8255135803) (lf 1004423676739420234) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537050976269) (lf 837765199141748782) (lf 33537050976269) (lf 33537050976269)) (node (lf 1515577) (lf 1117012564556841050) (lf 1515577) (lf 1515577)) (node (lf 123709890928797) (lf 1117015860944175200) (lf 123709890928797) (lf 123709890928797)) (node (lf 17248821441) (lf 6936723446222775697420) (lf 17248821441) (lf 17248821441))) (node (node (lf 319523) (lf 1008919579315667022) (lf 319523) (lf 319523)) (node (lf 16980091037) (lf 837761893560320040) (lf 16980091037) (lf 16980091037)) (node (lf 1876133) (lf 860277698713649172) (lf 1876133) (lf 1876133)) (node (lf 3375425) (lf 8707745989688981749780) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 8117333094534983532580) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 123158389456992) (lf 56628540203047) (lf 56628540203047)) (node (lf 1597507) (lf 9297942731852075089960) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860044840) (lf 990896931314827284) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 15944059559947) (lf 756694357259911184) (lf 7748461271151486107698) (lf 15944059559947)) (node (lf 3020251173) (lf 7896161305839299887120) (lf 3020251173) (lf 3020251173)) (node (lf 16040714439) (lf 119852807847980) (lf 16040714439) (lf 16040714439)) (node (lf 16980582643) (lf 945860937054306354) (lf 16980582643) (lf 16980582643))) (node (node (lf 10537345173) (lf 963859940924637212) (lf 10537345173) (lf 10537345173)) (node (lf 12282388627) (lf 100065759592502) (lf 12282388627) (lf 12282388627)) (node (lf 8120967253) (lf 7896161332227578953792) (lf 8120967253) (lf 8120967253)) (node (lf 139105067180221) (lf 765702099425329160) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6936696433977169445004) (lf 864793393975787578) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16711622825) (lf 783712100156801052) (lf 16711622825) (lf 16711622825)) (node (lf 17248821469) (lf 122607894986760) (lf 17248821469) (lf 17248821469)) (node (lf 3195157) (lf 7231970430594467725324) (lf 3195157) (lf 3195157)))) (node (node (node (lf 872488965) (lf 3391835) (lf 7305757420083579682852) (lf 872488965)) (node (lf 1384489) (lf 963853892805378064) (lf 1384489) (lf 1384489)) (node (lf 1026937276495052932) (lf 92366493548584) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726091) (lf 891817740586237988) (lf 15906726091) (lf 15906726091))) (node (node (lf 85771571798154) (lf 963877532305375248) (lf 8117450199120411656248) (lf 85771571798154)) (node (lf 33538124849165) (lf 963856092365504540) (lf 33538124849165) (lf 33538124849165)) (node (lf 118211795902611) (lf 119854284357676) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135043461781422292) (lf 882810542942093372) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 12282159239) (lf 963877533915988008) (lf 12282159239) (lf 12282159239)) (node (lf 1548473) (lf 105563317731392) (lf 1548473) (lf 1548473)) (node (lf 9224371956382669815962) (lf 1008922871206674508) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105567) (lf 882808885621522440) (lf 2105567) (lf 2105567))) (node (node (lf 1269911) (lf 927848738507571264) (lf 1269911) (lf 1269911)) (node (lf 9224227824150620029098) (lf 7084387479601361141788) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876163) (lf 860268902083624972) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 7748542315054057996300) (lf 3309861) (lf 3309861)))) (node (node (node (lf 882795696851353733) (lf 3309929) (lf 8560280132286187012132) (lf 882795696851353733)) (node (lf 57727112224777) (lf 7822176171160722800656) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033081294923) (lf 819750793317302316) (lf 50033081294923) (lf 50033081294923)) (node (lf 110016824881924623227781164) (lf 860290894061338662) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 13892706439) (lf 107214061895726) (lf 8560199080687033729084) (lf 13892706439)) (node (lf 1071961176664260750) (lf 92369178198056) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6241820741) (lf 9150449847353957941294) (lf 6241820741) (lf 6241820741)) (node (lf 16712130793) (lf 1062972120760156228) (lf 16712130793) (lf 16712130793))) (node (node (lf 10537361555) (lf 116561319460908) (lf 10537361555) (lf 10537361555)) (node (lf 93696104730989123407757334) (lf 981901277200597076) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555702301) (lf 8265105231896812109908) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658067521) (lf 6272631652368769122316) (lf 8658067521) (lf 8658067521))) (node (node (lf 6510092321) (lf 117660831105100) (lf 6510092321) (lf 6510092321)) (node (lf 11658900736126696767532) (lf 7896134290838605381660) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 7047258149) (lf 909832137485139980) (lf 7047258149) (lf 7047258149)) (node (lf 3424567) (lf 7231925398996240449556) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1188972292932182020) (lf 3219847) (lf 6936804527508742930474) (lf 1188972292932182020)) (node (lf 32438747504683) (lf 1134986279256424464) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132458688525) (lf 102259682132012) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211053) (lf 1004410480452206634) (lf 7584211053) (lf 7584211053))) (node (node (lf 14161207443) (lf 136350381834360) (lf 8560280149878373056580) (lf 14161207443)) (node (lf 4362444817) (lf 819750799894036526) (lf 4362444817) (lf 4362444817)) (node (lf 5839151175) (lf 9298167919530025418806) (lf 5839151175) (lf 5839151175)) (node (lf 16980598971) (lf 990907379560972370) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127537679366701088780) (lf 927848737299611694) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 66524816023593) (lf 1135030261601239136) (lf 66524816023593) (lf 66524816023593)) (node (lf 1008927827197329564) (lf 122606687084582) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3195139) (lf 6936741460621285212172) (lf 3195139) (lf 3195139))) (node (node (lf 1368227) (lf 963886881576763476) (lf 1368227) (lf 1368227)) (node (lf 516155) (lf 954855485616783400) (lf 516155) (lf 516155)) (node (lf 7047274535) (lf 860280997248581652) (lf 7047274535) (lf 7047274535)) (node (lf 3522881) (lf 8707809040083765051412) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3440975) (lf 7231925407792333471780) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 136352529055856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 680003) (lf 819747498674798632) (lf 680003) (lf 680003)) (node (lf 16712016101) (lf 1062954525352886292) (lf 16712016101) (lf 16712016101))) (node (node (lf 42334217707533) (lf 878297594512916496) (lf 8707709977384637136946) (lf 42334217707533)) (node (lf 33538124898341) (lf 9150593946049359642640) (lf 33538124898341) (lf 33538124898341)) (node (lf 15101190289) (lf 138546787221548) (lf 15101190289) (lf 15101190289)) (node (lf 2072819) (lf 1044957721042681906) (lf 2072819) (lf 2072819))) (node (node (lf 14295441557) (lf 89620667564060) (lf 14295441557) (lf 14295441557)) (node (lf 8929061901273685835922) (lf 102264782553146) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626206978075) (lf 8043744292016778559552) (lf 67626206978075) (lf 67626206978075)) (node (lf 141304224653501) (lf 1044925280483049480) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8117414155484147122316) (lf 927843788759089210) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 136902151184537) (lf 927827290380140572) (lf 136902151184537) (lf 136902151184537)) (node (lf 876645) (lf 122608700391432) (lf 876645) (lf 876645)) (node (lf 3375389) (lf 8117414146134136815628) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3375457) (lf 8560136017098110894116) (lf 1409392645)) (node (lf 57727112241189) (lf 1134990678645768208) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736546106338197510) (lf 8265096200508301541416) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250155) (lf 945860936114782244) (lf 16846250155) (lf 16846250155))) (node (node (lf 3154255887) (lf 107212048302096) (lf 8117477220718175928376) (lf 3154255887)) (node (lf 90673421238057828838834188) (lf 1116978479696379932) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8929206034056162730178) (lf 1135030259721961516) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130803) (lf 1044957721713770556) (lf 16712130803) (lf 16712130803))) (node (node (lf 828750302635278484) (lf 95668450738220) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12684927125) (lf 117657945423948) (lf 12684927125) (lf 12684927125)) (node (lf 68725987057755) (lf 117655261069388) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056415) (lf 909834881834975240) (lf 2056415) (lf 2056415))) (node (node (lf 1237135) (lf 1008911880586788928) (lf 1237135) (lf 1237135)) (node (lf 1548349) (lf 9150422815860589019164) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 860278797688422412) (lf 1892547) (lf 1892547)) (node (lf 3309863) (lf 8707809035685718540300) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 8707628905994274553894) (lf 4765048839)) (node (lf 57728185999369) (lf 9297915697060171284496) (lf 57728185999369) (lf 57728185999369)) (node (lf 99740291233316286277107722) (lf 954858784151683116) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16913375466) (lf 909832139229970470) (lf 16913375466) (lf 16913375466))) (node (node (lf 1140957193) (lf 10201169955) (lf 8707854098070271393852) (lf 1140957193)) (node (lf 4362461229) (lf 100065759117356) (lf 4362461229) (lf 4362461229)) (node (lf 121510330785989) (lf 8043744282121173909550) (lf 121510330785989) (lf 121510330785989)) (node (lf 17249018041) (lf 1004418178912763974) (lf 17249018041) (lf 17249018041))) (node (node (lf 12550627475) (lf 123156241842220) (lf 12550627475) (lf 12550627475)) (node (lf 135802102669479) (lf 1135023664531472468) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718491165) (lf 1117009263874408532) (lf 68725718491165) (lf 68725718491165)) (node (lf 8657969249) (lf 7231862344203410636812) (lf 8657969249) (lf 8657969249))) (node (node (lf 15100813469) (lf 13087146060) (lf 15100813469) (lf 15100813469)) (node (lf 12953559227) (lf 8265105201110486532124) (lf 12953559227) (lf 12953559227)) (node (lf 15906709733) (lf 990896930777956364) (lf 15906709733) (lf 15906709733)) (node (lf 3359035) (lf 7305757411287486660628) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2885902347) (lf 3506557) (lf 7453331375972059414570) (lf 2885902347)) (node (lf 90068884532267570048622626) (lf 9297942718657935556624) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 59928551661581) (lf 102262098051116) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986896947) (lf 1004413778987139114) (lf 7986896947) (lf 7986896947))) (node (node (lf 1220629) (lf 107212853051420) (lf 8560199086184591867974) (lf 1220629)) (node (lf 7583834153) (lf 954858788715397166) (lf 7583834153) (lf 7583834153)) (node (lf 7986667543) (lf 864793390553235514) (lf 7986667543) (lf 7986667543)) (node (lf 16846250171) (lf 1062972121699680338) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736230924) (lf 1008913530592428078) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12416639145) (lf 756690502258327580) (lf 12416639145) (lf 12416639145)) (node (lf 1135030266232471708) (lf 122604941836296) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3293443) (lf 8117333081340843999244) (lf 3293443) (lf 3293443))) (node (node (lf 10773096719422698307588) (lf 1117009268907638868) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1564859) (lf 92366493286440) (lf 1564859) (lf 1564859)) (node (lf 15638257831) (lf 860288693830090772) (lf 15638257831) (lf 15638257831)) (node (lf 3227973) (lf 6936723459416915230756) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597575) (lf 3162451) (lf 8707664933691781955620) (lf 1597575)) (node (lf 100616656707719) (lf 702645114417414160) (lf 100616656707719) (lf 100616656707719)) (node (lf 1728707) (lf 7600923341861002149928) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 860280998322323492) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017453136398098442) (lf 864780748316999696) (lf 7453376416366379712562) (lf 81000834017453136398098442)) (node (lf 59927477723179) (lf 85772107874332) (lf 59927477723179) (lf 59927477723179)) (node (lf 47834460741651) (lf 1008922871206674476) (lf 47834460741651) (lf 47834460741651)) (node (lf 2072825) (lf 891817741928415288) (lf 2072825) (lf 2072825))) (node (node (lf 1237015) (lf 92369915838504) (lf 1237015) (lf 1237015)) (node (lf 1515699) (lf 102264782848058) (lf 1515699) (lf 1515699)) (node (lf 121510733439179) (lf 981890279399964736) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980353213) (lf 1062940778772611080) (lf 16980353213) (lf 16980353213))) (node (node (lf 221207) (lf 981891933633462330) (lf 221207) (lf 221207)) (node (lf 33539064487979) (lf 1008892084880769052) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 122609103093768) (lf 876647) (lf 876647)) (node (lf 3359007) (lf 7453367388276404027404) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 8560172045895129923620) (lf 4630683653)) (node (lf 31338833174537) (lf 7084252365015470014480) (lf 31338833174537) (lf 31338833174537)) (node (lf 14430036103) (lf 963862686750916648) (lf 14430036103) (lf 14430036103)) (node (lf 68727060930637) (lf 1044940127917113380) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5301985295) (lf 89620667891740) (lf 7305793462074738245692) (lf 5301985295)) (node (lf 25841409253391) (lf 819747501359153192) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929206034056095482002) (lf 7822239238048180518958) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 1004413780731969604) (lf 16577880279) (lf 16577880279))) (node (node (lf 101165808427158) (lf 107214866432044) (lf 101165808427158) (lf 101165808427158)) (node (lf 846777896962130068) (lf 136349643374668) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 51133398294557) (lf 123152819290188) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023615) (lf 1062960569982205960) (lf 2023615) (lf 2023615))) (node (node (lf 1826959) (lf 1116999922857476160) (lf 1826959) (lf 1826959)) (node (lf 33539064438813) (lf 9150449837458353291292) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925283) (lf 1004400582834143244) (lf 1925283) (lf 1925283)) (node (lf 3506477) (lf 6272631656766815633428) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13355901063) (lf 3457393) (lf 7231970444888118886438) (lf 13355901063)) (node (lf 128105521160357) (lf 864770297587662864) (lf 128105521160357) (lf 128105521160357)) (node (lf 981897982089117834) (lf 1135002771930857516) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211023) (lf 1004423674323501094) (lf 7584211023) (lf 7584211023))) (node (node (lf 1204243) (lf 116558433779747) (lf 8707755023276515573828) (lf 1204243)) (node (lf 3154452497) (lf 113259898847276) (lf 3154452497) (lf 3154452497)) (node (lf 117112149942421) (lf 1116988373153480750) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389615731) (lf 1044957722384859206) (lf 8389615731) (lf 8389615731))) (node (node (lf 8043618171440365453450) (lf 136350381572140) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9076653869361651925158) (lf 1117010365533585494) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766869) (lf 1008923971792142422) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249050849) (lf 8117306059743079727116) (lf 17249050849) (lf 17249050849))) (node (node (lf 12953329809) (lf 954876383787122766) (lf 12953329809) (lf 12953329809)) (node (lf 16980091067) (lf 1116978477548830748) (lf 16980091067) (lf 16980091067)) (node (lf 1941733) (lf 1062926485121654796) (lf 1941733) (lf 1941733)) (node (lf 3178813) (lf 7453367392674450538516) (lf 3178813) (lf 3178813)))) (node (node (node (lf 11476770955) (lf 3408255) (lf 8560172049193664806954) (lf 11476770955)) (node (lf 129205167055019) (lf 864770298393133072) (lf 129205167055019) (lf 129205167055019)) (node (lf 12249124504285601153036) (lf 927847081589604396) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2056435) (lf 1044940128319766570) (lf 2056435) (lf 2056435))) (node (node (lf 1243039678052057092) (lf 864780749122306076) (lf 8560235117180634153034) (lf 1243039678052057092)) (node (lf 11216124835161132302352) (lf 1116988375301029934) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 1108007568553951430) (lf 8265069188806141919290) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 14020102025499227553884) (lf 738667307118723080) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 121506572230797) (lf 1116999921649516590) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115288719513) (lf 756690504405811228) (lf 106115288719513) (lf 106115288719513)) (node (lf 778327) (lf 122606552645640) (lf 778327) (lf 778327)) (node (lf 3211529) (lf 7305712370893166362636) (lf 3211529) (lf 3211529))) (node (node (lf 10773348923200854310916) (lf 117658683834454) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362575929) (lf 7084333443002902364200) (lf 4362575929) (lf 4362575929)) (node (lf 16577781927) (lf 882810540257738772) (lf 16577781927) (lf 16577781927)) (node (lf 3162439) (lf 8707610890496253411364) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90119) (lf 3162443) (lf 7305676355290286866468) (lf 90119)) (node (lf 1368103) (lf 119859854573658) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595545760) (lf 8264925063722461151272) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 108807751488355205487820840) (lf 1004413777510744084) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13624500363) (lf 107212585435152) (lf 8707854088174666743850) (lf 13624500363)) (node (lf 1053937981793255562) (lf 9150449830861283524624) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12322920488879339913230) (lf 105560632983596) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315731) (lf 891817741525762098) (lf 16846315731) (lf 16846315731))) (node (node (lf 117108257235091) (lf 927848736091652124) (lf 8560280157574954451026) (lf 117108257235091)) (node (lf 11289920813158002606098) (lf 954863186761908278) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510272597) (lf 105560633081920) (lf 6510272597) (lf 6510272597)) (node (lf 16980599021) (lf 1044912086343319560) (lf 16980599021) (lf 16980599021))) (node (node (lf 121506572181645) (lf 927841589735833654) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953526425) (lf 756690506821730332) (lf 12953526425) (lf 12953526425)) (node (lf 1827023) (lf 105015306240008) (lf 1827023) (lf 1827023)) (node (lf 3293453) (lf 7748461250260765179916) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3342675) (lf 8560118002699601379364) (lf 1597587)) (node (lf 8486285992611741450374) (lf 837753103238774800) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940565910645915652) (lf 9150449844055423057960) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181262891) (lf 860290893927120932) (lf 7181262891) (lf 7181262891))) (node (node (lf 702640716170477700) (lf 927848735286345744) (lf 8707709980683172020280) (lf 702640716170477700)) (node (lf 4094009357) (lf 85772108136476) (lf 4094009357) (lf 4094009357)) (node (lf 102158438020455122562727954) (lf 117655261069356) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2072805) (lf 1004423675531460664) (lf 2072805) (lf 2072805))) (node (node (lf 14429659287) (lf 92369916100648) (lf 14429659287) (lf 14429659287)) (node (lf 1466517) (lf 963875883574804544) (lf 1466517) (lf 1466517)) (node (lf 8191345281055680184474) (lf 963883575726948428) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105595) (lf 909828284765110280) (lf 2105595) (lf 2105595))) (node (node (lf 1319055) (lf 1135014320964337722) (lf 1319055) (lf 1319055)) (node (lf 103916399583387) (lf 7084333436405832597532) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892581) (lf 127556167467016) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 7453376395475658784780) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3342691) (lf 8560199067492894195748) (lf 11074183301)) (node (lf 7046766629) (lf 6862945479326081286160) (lf 7046766629) (lf 7046766629)) (node (lf 1908933) (lf 9298167911833444024360) (lf 1908933) (lf 1908933)) (node (lf 110016382146554406048989228) (lf 1004400584578973734) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11745222795) (lf 10939990060) (lf 7453376421863937851452) (lf 11745222795)) (node (lf 131403384938639) (lf 954855490180513832) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995625029) (lf 7822284274044454305838) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528440295481) (lf 1044942878508122180) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3959660571) (lf 13086851116) (lf 3959660571) (lf 3959660571)) (node (lf 65424633258023) (lf 1117005967487074382) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057749) (lf 963883577471844430) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067577) (lf 6789068428839538032652) (lf 8658067577) (lf 8658067577))) (node (node (lf 6509830173) (lf 116559171977292) (lf 6509830173) (lf 6509830173)) (node (lf 68723839311901) (lf 1008892084881031196) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 891817738975625228) (lf 1876069) (lf 1876069)) (node (lf 3227955) (lf 8707601874500905631764) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9740061023700435124228) (lf 3424633) (lf 8707755006783841157158) (lf 9740061023700435124228)) (node (lf 127555698237606) (lf 1008885487811002384) (lf 127555698237606) (lf 127555698237606)) (node (lf 59928551710789) (lf 100063074762796) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911023) (lf 860288695306485802) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 123156242301024) (lf 8117513256112264724548) (lf 10403094675)) (node (lf 4362444841) (lf 10201464876) (lf 4362444841) (lf 4362444841)) (node (lf 14295802005) (lf 1008906378532192310) (lf 14295802005) (lf 14295802005)) (node (lf 16980599027) (lf 1044946177043005514) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129237020685) (lf 864786796906020910) (lf 51129237020685) (lf 51129237020685)) (node (lf 35737953558569) (lf 1135026963066355802) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103322218653) (lf 1135030259722092640) (lf 139103322218653) (lf 139103322218653)) (node (lf 1157563659344150720) (lf 8117315066942334484492) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 352291) (lf 113262784806990) (lf 352291) (lf 352291)) (node (lf 1135012671898730652) (lf 864783491727196200) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15369543845) (lf 1004392886789505044) (lf 15369543845) (lf 15369543845)) (node (lf 3408193) (lf 7748542319452104507412) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3490125) (lf 8560054952304818077732) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 1117015865977405536) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 565315) (lf 7084369471799921393704) (lf 565315) (lf 565315)) (node (lf 13282196226605860028456) (lf 1004423673115541524) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 42332338626571) (lf 878294295977984016) (lf 7231970451485188653106) (lf 42332338626571)) (node (lf 4094009387) (lf 954842293356625936) (lf 4094009387) (lf 4094009387)) (node (lf 8781650092016033906830) (lf 123151745384492) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712098005) (lf 1004418177570586674) (lf 16712098005) (lf 16712098005))) (node (node (lf 117108525703317) (lf 963877533110681628) (lf 117108525703317) (lf 117108525703317)) (node (lf 12550824083) (lf 1116992773347541046) (lf 12550824083) (lf 12550824083)) (node (lf 189122443133012) (lf 8265096213702441074752) (lf 189122443133012) (lf 189122443133012)) (node (lf 139105067049149) (lf 828752495148040200) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8117288054694580748428) (lf 878307492936286266) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16711622809) (lf 837755296490553372) (lf 16711622809) (lf 16711622809)) (node (lf 15101304993) (lf 105015977410568) (lf 15101304993) (lf 15101304993)) (node (lf 3277077) (lf 7305757406889440149516) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409359877) (lf 3490139) (lf 7453331372673524531236) (lf 1409359877)) (node (lf 2751782949) (lf 1008889889079164944) (lf 2751782949) (lf 2751782949)) (node (lf 1630279) (lf 8265069178910537269288) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 1004411579561197604) (lf 15906726059) (lf 15906726059))) (node (node (lf 85771370446980) (lf 981891930814890000) (lf 8560172056890246201400) (lf 85771370446980)) (node (lf 59927477723173) (lf 981870490875019292) (lf 59927477723173) (lf 59927477723173)) (node (lf 133605361361107) (lf 1117012562409111596) (lf 133605361361107) (lf 133605361361107)) (node (lf 2023543) (lf 1004410481660166204) (lf 2023543) (lf 2023543))) (node (node (lf 14429642887) (lf 1008913530189774888) (lf 14429642887) (lf 14429642887)) (node (lf 12416491669) (lf 1116998270905679936) (lf 12416491669) (lf 12416491669)) (node (lf 1810525) (lf 1135023662652096588) (lf 1810525) (lf 1810525)) (node (lf 2105535) (lf 909830483788398600) (lf 2105535) (lf 2105535))) (node (node (lf 1269903) (lf 954870336271843392) (lf 1269903) (lf 1269903)) (node (lf 9224227824150620029082) (lf 7822257242551085383708) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876131) (lf 1004384090159480844) (lf 1876131) (lf 1876131)) (node (lf 3326245) (lf 8117477196528920117260) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1105927) (lf 3342697) (lf 8707854084876131860516) (lf 1105927)) (node (lf 3825541129) (lf 8264898028930557345808) (lf 3825541129) (lf 3825541129)) (node (lf 43435877294091) (lf 837765192095219756) (lf 43435877294091) (lf 43435877294091)) (node (lf 138554371817700) (lf 882810541465698342) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13892968591) (lf 107214598766646) (lf 8707773033276978577468) (lf 13892968591)) (node (lf 1071961176664227982) (lf 1116985076766146600) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241820693) (lf 9298023799943902789678) (lf 6241820693) (lf 6241820693)) (node (lf 16712130745) (lf 909835989198389318) (lf 16712130745) (lf 16712130745))) (node (node (lf 10537361547) (lf 117660831105068) (lf 10537361547) (lf 10537361547)) (node (lf 93696104730988573316399126) (lf 1008922874964869204) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725987057693) (lf 963886876006727764) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034801) (lf 6567779557548658819084) (lf 8658034801) (lf 8658034801))) (node (node (lf 10805813401) (lf 119857706909772) (lf 10805813401) (lf 10805813401)) (node (lf 11658900736126696767516) (lf 8043735265026314502172) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 7315693637) (lf 1004413776973873164) (lf 7315693637) (lf 7315693637)) (node (lf 3506487) (lf 7305712375291212873748) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1138699) (lf 3375485) (lf 8707691958588081111082) (lf 1138699)) (node (lf 32438747488267) (lf 7084333429808762830864) (lf 32438747488267) (lf 32438747488267)) (node (lf 59928551710733) (lf 954865381221548076) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584194665) (lf 891817740988891178) (lf 7584194665) (lf 7584194665))) (node (node (lf 14161240211) (lf 136352529318008) (lf 8707854102468317904964) (lf 14161240211)) (node (lf 7583834157) (lf 837765198403551278) (lf 7583834157) (lf 7583834157)) (node (lf 7986667603) (lf 864793388137316410) (lf 7986667603) (lf 7986667603)) (node (lf 16846315739) (lf 1004423677276291154) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736280084) (lf 954870335063883822) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1405158271937331240) (lf 136349643374704) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 9298167940976811344028) (lf 107764958093380) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3219847) (lf 7231889365801174908940) (lf 3219847) (lf 3219847))) (node (node (lf 1400995) (lf 981901280086278228) (lf 1400995) (lf 1400995)) (node (lf 516151) (lf 963862685005742120) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 1004396185324437524) (lf 6912794663) (lf 6912794663)) (node (lf 3547567) (lf 8560280123490093989908) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 7305712384087305895972) (lf 1597573)) (node (lf 100617059377319) (lf 138549404860528) (lf 100617059377319) (lf 100617059377319)) (node (lf 1614019) (lf 8264979106917989695528) (lf 1614019) (lf 1614019)) (node (lf 15638241449) (lf 1062972117538930708) (lf 15638241449) (lf 15638241449))) (node (node (lf 42334217805837) (lf 878301992559493136) (lf 7305793456577180106802) (lf 42334217805837)) (node (lf 24741897609229) (lf 1116971880479064080) (lf 24741897609229) (lf 24741897609229)) (node (lf 1843345) (lf 1008919572671741996) (lf 1843345) (lf 1843345)) (node (lf 1990869) (lf 1004406083345154104) (lf 1990869) (lf 1990869))) (node (node (lf 10537312389) (lf 107212853608476) (lf 10537312389) (lf 10537312389)) (node (lf 12685090995) (lf 963872585039921210) (lf 12685090995) (lf 12685090995)) (node (lf 104575551798932480008470554) (lf 8265105220901695832128) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141304224522429) (lf 1062939679260966920) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8117414157133615890572) (lf 954870335869190202) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 136901614182553) (lf 954848888547016732) (lf 136901614182553) (lf 136901614182553)) (node (lf 942181) (lf 108864469516296) (lf 942181) (lf 942181)) (node (lf 3391773) (lf 8560136003903971360780) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3408225) (lf 8707709969688055742500) (lf 2483134469)) (node (lf 3825541159) (lf 6198808649475800924176) (lf 3825541159) (lf 3825541159)) (node (lf 12027736550504384708614) (lf 954855487496159272) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772246187) (lf 1004418176631062564) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301739535) (lf 1116999919636250640) (lf 8707773031077955321912) (lf 5301739535)) (node (lf 1433647) (lf 1134992878205894684) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 136347495825452) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130791) (lf 891820491177246788) (lf 16712130791) (lf 16712130791))) (node (node (lf 87971199107220) (lf 100066497314860) (lf 87971199107220) (lf 87971199107220)) (node (lf 1548453) (lf 119856968712268) (lf 1548453) (lf 1548453)) (node (lf 53332555816989) (lf 1008926169741606988) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056383) (lf 1044942872669356040) (lf 2056383) (lf 2056383))) (node (node (lf 1564823) (lf 1008913531800387648) (lf 1564823) (lf 1564823)) (node (lf 35738222026797) (lf 9297996768450533867548) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892515) (lf 1004393985764278284) (lf 1892515) (lf 1892515)) (node (lf 3162411) (lf 8560280119092047478796) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208351879) (lf 3375473) (lf 8117396146029278461990) (lf 11208351879)) (node (lf 101716168335525) (lf 783705503087034384) (lf 101716168335525) (lf 101716168335525)) (node (lf 99740291233317385788735498) (lf 1008901980485435436) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 138554371817700) (lf 945860936248999974) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 9731956877) (lf 10939990092) (lf 8707908141265799938108) (lf 9731956877)) (node (lf 3154485265) (lf 102264782405676) (lf 3154485265) (lf 3154485265)) (node (lf 14832804051) (lf 9150548926545760272430) (lf 14832804051) (lf 14832804051)) (node (lf 16712016057) (lf 990900782491205702) (lf 16712016057) (lf 16712016057))) (node (node (lf 14698111123) (lf 123158389325868) (lf 14698111123) (lf 14698111123)) (node (lf 135801968418983) (lf 981902376712224854) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709890978005) (lf 8265123247394833252438) (lf 123709890978005) (lf 123709890978005)) (node (lf 8657969217) (lf 7305649320498383061004) (lf 8657969217) (lf 8657969217))) (node (node (lf 10805780625) (lf 136352529055820) (lf 10805780625) (lf 10805780625)) (node (lf 106115557187741) (lf 8265123215508996046876) (lf 106115557187741) (lf 106115557187741)) (node (lf 1908965) (lf 1004423672578670604) (lf 1908965) (lf 1908965)) (node (lf 3391803) (lf 7748479269057321205780) (lf 3391803) (lf 3391803)))) (node (node (node (lf 5033517067) (lf 3539325) (lf 8117414162626811232298) (lf 5033517067)) (node (lf 90068884478223274941366282) (lf 7084369458605781860368) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59929625468941) (lf 1116994970222805036) (lf 59929625468941) (lf 59929625468941)) (node (lf 8255332403) (lf 945860936517435434) (lf 8255332403) (lf 8255332403))) (node (node (lf 1243008891726479364) (lf 783715955829489692) (lf 8707773038774536716358) (lf 1243008891726479364)) (node (lf 7583637521) (lf 963865987970154542) (lf 7583637521) (lf 7583637521)) (node (lf 135804116164807) (lf 9150449853951027707962) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846119099) (lf 1044957723861254236) (lf 16846119099) (lf 16846119099))) (node (node (lf 86322065875085) (lf 95668451278894) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416639129) (lf 6420223628153316507676) (lf 12416639129) (lf 12416639129)) (node (lf 1826911) (lf 105013292728328) (lf 1826911) (lf 1826911)) (node (lf 3326211) (lf 8560054939110678544396) (lf 3326211) (lf 3326211))) (node (node (lf 10773348923201055662114) (lf 1135023667417153620) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1564855) (lf 1116985074618040360) (lf 1564855) (lf 1564855)) (node (lf 16040911047) (lf 1004403881905946644) (lf 16040911047) (lf 16040911047)) (node (lf 3260741) (lf 7231871364596804927524) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204363) (lf 3195219) (lf 6936804524210208047140) (lf 1204363)) (node (lf 100617059360903) (lf 756688309945958416) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 7896071247040891846696) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 860285396368900132) (lf 7315742795) (lf 7315742795))) (node (node (lf 81000834017453136196747268) (lf 878307490117713936) (lf 7748542335944778924082) (lf 81000834017453136196747268)) (node (lf 59926403964941) (lf 783712107270357020) (lf 59926403964941) (lf 59926403964941)) (node (lf 63228026216531) (lf 116555749425196) (lf 63228026216531) (lf 63228026216531)) (node (lf 16711983317) (lf 1004411580903374904) (lf 16711983317) (lf 16711983317))) (node (node (lf 5838921751) (lf 92363473387560) (lf 5838921751) (lf 5838921751)) (node (lf 12685041829) (lf 1116994972370796602) (lf 12685041829) (lf 12685041829)) (node (lf 138003542139091) (lf 1008911877164236864) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104127525053) (lf 846770192460890120) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 221199) (lf 1008913531397734458) (lf 221199) (lf 221199)) (node (lf 67624059232307) (lf 85769423519772) (lf 67624059232307) (lf 67624059232307)) (node (lf 942183) (lf 115461539381256) (lf 942183) (lf 942183)) (node (lf 3408159) (lf 7748515293456293724172) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 8707745998485074772004) (lf 4630814725)) (node (lf 57728185999399) (lf 702640714223419408) (lf 57728185999399) (lf 57728185999399)) (node (lf 8486466157489704943750) (lf 9150548923247225389096) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930605) (lf 1044957720103157796) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731956875) (lf 107212853936156) (lf 7453367414664683094076) (lf 9731956875)) (node (lf 61026049810471) (lf 837761899868667944) (lf 61026049810471) (lf 61026049810471)) (node (lf 1744981) (lf 7084387489496965791790) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 945863686705791044) (lf 16577781975) (lf 16577781975))) (node (node (lf 101165808427156) (lf 105564055535660) (lf 101165808427156) (lf 101165808427156)) (node (lf 1499191) (lf 138548666662988) (lf 1499191) (lf 1499191)) (node (lf 68725718605901) (lf 1117015860944044108) (lf 68725718605901) (lf 68725718605901)) (node (lf 1958111) (lf 1044956066809085960) (lf 1958111) (lf 1958111))) (node (node (lf 8191210140627507527822) (lf 1135012670153392192) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 68723570860077) (lf 9298023790048298139676) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990851) (lf 860288693293219852) (lf 1990851) (lf 1990851)) (node (lf 3244337) (lf 6567779561946705330196) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 7453331373773036159014) (lf 13356032135)) (node (lf 101166412513444) (lf 79169937834000) (lf 101166412513444) (lf 101166412513444)) (node (lf 1053955576127045770) (lf 864791188308672556) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584210991) (lf 1044940128051331110) (lf 7584210991) (lf 7584210991))) (node (node (lf 3422724115) (lf 116561320018004) (lf 7748542345840383574084) (lf 3422724115)) (node (lf 7583686697) (lf 116558433779756) (lf 7583686697) (lf 7583686697)) (node (lf 14295916693) (lf 1135002771931398190) (lf 14295916693) (lf 14295916693)) (node (lf 8389615723) (lf 1062972120894373958) (lf 8389615723) (lf 8389615723))) (node (node (lf 1286173) (lf 136352529055788) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651925142) (lf 1135024764043100246) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733455517) (lf 9298167937122211463254) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249050817) (lf 8560027917512914272268) (lf 17249050817) (lf 17249050817))) (node (node (lf 15100813457) (lf 963883580894396494) (lf 15100813457) (lf 15100813457)) (node (lf 12953559197) (lf 1134992876326748188) (lf 12953559197) (lf 12953559197)) (node (lf 15906676933) (lf 1062954524816015372) (lf 15906676933) (lf 15906676933)) (node (lf 3277117) (lf 7748515297854340235284) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13624254603) (lf 3441023) (lf 8707746001783609655338) (lf 13624254603)) (node (lf 129204361715851) (lf 7822284257551779889168) (lf 129204361715851) (lf 129204361715851)) (node (lf 12249124504285601103884) (lf 954868679756480556) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1990867) (lf 1044957720505810986) (lf 1990867) (lf 1990867))) (node (node (lf 10182981046450943836164) (lf 878307490923020316) (lf 8707809069770579001418) (lf 10182981046450943836164)) (node (lf 1466419) (lf 1135002773810544686) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 8265123232001670463546) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14020102025499227553852) (lf 765688905285599240) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 88521223348365) (lf 1135002774548742190) (lf 88521223348365) (lf 88521223348365)) (node (lf 136902151184567) (lf 7600815248872875294748) (lf 136902151184567) (lf 136902151184567)) (node (lf 778319) (lf 105014500835336) (lf 778319) (lf 778319)) (node (lf 3260681) (lf 8707664920497642422284) (lf 3260681) (lf 3260681))) (node (node (lf 11342749829) (lf 117660831318102) (lf 11342749829) (lf 11342749829)) (node (lf 96718788228421268288241696) (lf 783718699239850024) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15503777959) (lf 1004410478975811604) (lf 15503777959) (lf 15503777959)) (node (lf 3211591) (lf 6567806592340562624548) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p29659 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa260f78288897b107425e44b7883a12da111c1ed044514162c285048a07161428145018b0a14021adc3f706b50d7e1fb835ea2470fd4891431583e20c52145c1ef051510fe20c843e88bf106c22f44618836118225dc41d097513f62c284fc89ff161427f440587e61012203c3f3080d100e1f984028b2316042c8452d8b0614b2294c5830a51149e2c185268a57160c295521988324862908c383242147e62f09186896b107425a51d383de474a2e1c5c323f10f8e0e983e2a28b16148a2514787ee451a326c1ed0c99208e0248822859b088c11485f9059948ae89282290bea1122914c03d084d489e07f8869a35a109a3e6c8690f99489602b81bea447037c5de522183a6102290fc5df0859487602f8448a4371d0c16381bea433017c2ff843ea42f032c0638028a42b016c09e4427881e109a909c0170b5a02c2908c3f70d7604941af520f8ac61642906c2e905d62a12905c1eb0bea463c0078228a41307141dc814702dd481e0e3884102de1e6e3f7879aa40b052c372849b0a31480e0eb8134a4031bb41d64d178a1a142468b4c3b8a1a142461d51ff8a1a14245ac51fd87ee04941ad486790d2219a581cb0315820da455e4b0386d60db458151fb8bea186a8d5cab5163e0ef45744cf78bce46aa5dec40f007a03f48d68426976b33dc5de8bb5076e2e8221dc5850d7e10ec2814fc983b604e267bccf719120ee463b4f679f923d9c0b29060a3f316d400e8228a3ef16040ed875d0b210ebe1fa83aea3eb068c8f9c1ad026947c60ed8590a3df012c2164b0f961e2b3c1b38b2ea3db45340e781ad032147ae07484baa3d30c54014827b02b20ec225ac5830b0a12d28f3c5fd0bf21d0a183c1e9060d47961fe8a871a460b946664cf7877a0f0c67b51e38dda0eba8f0c75f080d12e620e84b8a3bf178405851dd8bd6014c305806923b721343c0c8330f0147660f685f50449475e1f981d907c2101a1d8c3f5076147561fa86ed0761474e31b808705110b3e1fc82cea3a30fcc0e98402a39f473c7b682931f31473e154828f1ef14476153911ca39b172c30551cb83ce01c413951c98596471e33386650b89108e2078422a387079c03882789f5f1124246843e88171d942054fa19f5e470c7d084671f71470e7d791c308ca3e928e2c5cb084d470e2358faf9f663ebc2388f9ca3831d2438051bf824e14028dec3f50cfa1a041d951bb88da11a487751b9807246ca8dbc1a3035a04da8dac1e700ee09e28d9c5cf08511fe641987f8a363068c0d6813ca35f450c07e479190661e428d6c7fb0f271f8c3c951ab809602c2892c5ff224946a61f9876503c2101a8d3c76503c210221f1c3e3234b1d7c20451a38e9a0ffa8d0c5790eaa162a8cfc1dd081146762e8862103ce01c48a482770f6e1e928cdc2050eb61d0a8ccc4190b0e161421f51978da21b643a1519580ee09da3e1c86b0f8504fe09f863f0c82350209fcc8f0c7a32d209dc13b034a04fa8c9c0f109790d2e1f7834aa3231df43f9518f8bb602c28c6c0330849462e20c8059019e10fa8c4c5db230f010c058518580fe11728c1c5850cb200a40a681bea30315e42c5816d0f2f20dc374c8730f2d1b9e093813c840b1ba437385c4816307ac10240ad815a0044058422783da089a8bfc07f08bd44960f69124a2fb0fcc3b1837f081545ee1f9840aa2f3175c36b861aa2ef052428d517580fe11828b9c6ef095e14a28b8c5d522df18b4329516d8fd620f641f883ca2d7010489d8028a2d304940ec837d0279459e372814b074145962c085650b21458e061819783ba036a0cac1950346065a0fdc5cd03f545862f78055086d457e0eb813ca2bb07e48adc06710db1e9c3bec86d0ef945660f187a503f5455e0f181faa2ab034c055515390a21ea28a8c24d03f1453e123828d03f145260f18037229145360e78138a297029c0bb817f037d21464318850a2930ac40fe51478d8204c41af51458d8204c428051438f561e3e42a878e8f3f068441688730f3d1b3636686d30e8545060d381a5059e1ce41b04efd9dfa0a941518f089dfb3bf41558f16a27f01f4053513d883644f2326c5f504b60d4c02d82288c9319342ca8648a27b18dc043845ea277039c07281bea26713ec36147b1a2661ec289cc3f9059944de2c38669091d201e09283770269200e41988028ffb21ac403476b8ed61ff2899c86b1091208e20b91328f6f21ac3db47d3824e06fa3bcc7790fa51dce3b98822909717ac21a476f8ede212a3e4c7730f911ffe3b787fe8f671ecc43687c4a26b21b43d951338bc6139c21642c987f20b223dcc7b310da1ee2898c86b0f6144be2ed85e721c544b63e387bb90c61eea895c5ed0c1544a60e880a5031d1966095812f0051195632c85a90ca9449e0968129005104860918121005110261f98408a24b017c114512387ae074c20451218faa21ec437511f854a0a8c1468f78a23b0aac148907aa16b14342838b5ca15742ac8568469216942ae2368473215542de88e90b708ea42aa88ec46f08d242c288dc475217d44660f6801d0b6a08aa88bc1a7035e064a0fcc1e303f144563648b3ca2271cbc3938151075d25e644a89bb113e0b944b44895912a25e417088b4912b0b8c17c8894a2231cbc396910f80ae016c0df510d808a10b27f5c4c3099a3faa885c40f09a2108a884c1cd07fd) (ReplayFast.packedGroup 6 0x6640e38aa324f62ada979cb730a162d7a978caeb0c7a2b9a977d2bb0c822dc2976d2e9154e2c5456d8b3f038e1b8c95d9252a5d712a427e52e9a5d2152c2a78aa6a5d32cfc2a68ab6a5cf04640c652e58a1a2b7a971c641167d4aee321863f167549765b78acf1ad30bac5744d01892644f25edd25d024a0c8409c4a95818607745ed8a9522720e14395917a97b74b746b483d51a021b8c1ef8bdb028e32cc1da826b07461f546b2886f0c7e1d2495d8702a5bb0f848d24a9587e64b7454a81dd018644e4164872b081245ec1ef92e186e60b3496fc00f003202ba96ecc4505d232ca96dc38702694b661fa8151037d4b5e0a883b0a5ab2dcc29a8b64a5a7043c09b52d18eaa18fc37085350e054ab608f92aca59f01f4966c62f050d4b2e3ea83a2a593047c35981a10f9e0d2a963c0cb043e0b3a083c107022600a2957c669255d4b1616481b506c54b0e3b28590a58318d414452bf838e4a0295ec6e10e054aee95d8bdb0aaa34fa95dc54f0a962f2295cc8171075459e3ea9166a56f04c428152b585ee0bc45fb52538e96494a959d217059d4ac620e841b0a4d4abe06782cea55b1acc1a552ab827a04ec0898120a5531e7440d52a7823e1acc8d952a386f645ec394872b25454a9643b8170a4b3051c371925902e14a8e10b82cf036a0d8290dc0cf2435487e022921ea5431f8c0a486e1034213c428c529f81d600a294ec82d106d4a6e9378426a48b1d749225183814a460a94bc147252d053e0a6814f00514a660938502a52f0f0493d51a583ba469294ac82d10254a4e04f864b25231e24429528f8d7a1d0a946c44d0cc61212342c6850e854a2e305876f0f4d4a2639582cea50f073c09e52858dd615643905283828e0ee40b852818a9e1d2c2c5527f8e660ec293ec14724f71b8c1d152798c5e0a123e9c5850fa549de42a87e6a4eb042c0818028a4e71d9493252058eaa4814916527185920b3c3328288a4df1ebc3fd526d83ae497c935c1b5026949a6372844d0a35499e37b852ca4cb07641c8917aa4c712a42ba52618dc6153c3a5883710aa1c0292fc1d701b54976092835ea4b70104054524b8c7a1d242aa81490dc21134381924b0a35496638188778f3621da92bc1a7036a04da92ac74b0a96190c929d2050b1549460a9852aa49f067c926c65d0909492e3f18874a487071c9215249838e162a923c0c3227149162b39230a48748b43cb8170a483049c07a8136a47f45b42c5523d824a04e291dc14702e148e603f80aea46f05c43cb858aa46b1bac295523383be1642918c1d50b2148ae0a486e10936146290dc6692271483e42a8878a41b06d409e52058e0647a642a8836a3930fcc20551c583a645ea8ddc5d50c3546e60ec917aa367068442351a38872140a8cec6e110bd465689f80a7018e0b228c6c3a30fb71f6c420518183e247a28bbc3f92435452e020914a859b07b4166514f83da48aa8a0c3f92391442e0e39180a21316049074b0f85ce4832581c57b2409221623791ba910711d48dc48818066471243fcb03161d21ee1f591a290e7103c8d9487185624672435c40f2319218e313919490bf15ec8bb484b8352450241fc411109507ee0f181fa906717348a7430583d20c120fac1e303e909d60f3827484f3079c13c427783ce09da22bc41308ad162e2bc858a886710442194437882210da1a6c3ef069908560f2821484230794108421383ca084a107c1e5041d0d3e1f7834e86930fbc1a441f783c607da139c1e704e507f60f181fc861307a4184482f87d644221ffc3eb07fd109620784248fdf00f48854421881e1082214c40f0851129620a84a4886b104421a44a3882a128a28bc57b0a2d146e2bd851a890b15fc242479d8fde1e723f6c7ef0fd91f6e3f787da834320fc0d04799907e1e62407c83f101d206641f88188fc720fc417400d8fc600323d7c7e30f5d1e263f187888f071f8c3c1477590661dd23c3c8330f0d2096419882490bb217c42e481790be205a42ac87310e120b6439882c901b21cc40647d790e61f5a421c87b10851dde43d8776905721ec415481190f620423eac87b0fa91f2e43d87ca8fbf21543ef47d190aa1f42404c86310111efe43187be8b4b21ac2d2476990d61da240ec86b10391c96440872490fb2214392487990fa1c92423c8830e49211643f8724908721e439245a5908616923d1c8470b491e8642285a483431e840d0479d8f4606823bbc79d034100363bb800c8eeb1dd400647718ee200323b6c76d00191da63b4800ca45f0124271842c87430fb41d043a387da0e8a28cc57b0a31120e2bf8482890f15fc243445588261152253c415094d3fae2688feaa43f105c90f520b84b2482a900c3f5240147861f991e08817078420551f18b0247c2886c417221947be20b91eea37f16148df51e387ea478a8f5c41d23d5475e1c391d6a45b072c8d051b58c4e46d28c2c41b2309464e3459192a2eb106c8ba51498ba245228b2c1d522c9459e1f69166a2ff106c8bf5161882245828b9c58322e50b2e1fc82ca85a30fe4168448f8b0e123a141c1ef05050a1e0f78286850b07bc14245258b061492216c4170859118e20d846288bb106c22e445b8836116a1aec3f706b90d861fb836086c70fdc1b143b387ea0eca1d6c3f507590eae1fa83aa845307b4114422583da0892115c1ed0455)) (q (ReplayFast.packedGroup 6 0x2f721d1c20303ba43bc061916300fa33fc1618bab04d64b741f985c3070e45ec20584030e5a0ed41ef83d5152a0a242d885a90b7618bc8c391fb22d621649638b7f182e311c37183ed0e922e146098c2f24fa1ac41d146df8fae21e22e1c20303ba030c8b1807d19fe2eac96e83f30b862db436ed1a708160f7c1ea837319f5170e10183f30dba170c1b9840b1181170e36e81dd21de030c8b1807d19fe2eac36f85c3051218bc5c445c384060774061916300fa33fc5d583f307aa469c2048ab1014a05442e146df8dba080c0ee80c322c601f467f8bab02be1b7c14483d5234e23061758ae48dbf01f467646dd8e92080c0ee80c322c601f467f82c3175609ac87783f3159e2b2c8d3840b076a0f7c1ea83731536474c55f9125157a123c1f686e324fa1ac456283a38fae15fc91b420383ba030c8b1807d19fe2eac04592dd07460e1c1b98b6302be071c1018ad1159a230c460874b0a9e2e2c5ee8abf07aa2ae467583c91fe2003c0158043008a08a45618655218a17a492a90d7206e172c36e86df03f61ebc3d14b8b8c7a2b0a101c3a3070e4b741018b8b19d24b8c5754ce98c7e33a25c5c3a3070e4b745b892bb15cd080e5b181c702be0e8c1b9838703ba43bc061916300fa33fc5d5808b25ba080c5b78b710ea2153c5ee8b1d07aa33ac57383c91fe2010c32a8b8b048e40da101cb6302be0774061916300fa33fc5d583a306e60e1c87792dd19d6195410186051ad133ae2fa8cea8407057c03e8b8b015e080c8c34b8980fa0a2492e85a90c0a461c8fd8b8a96c70e8c1b9838703ba43bc061916300fa33fc5d592dd17122d8c20483df1e852d8e2008b6316e20bac5754b6383ba0fcc5b18f4395660bac54e4d498ce221743924b6380fa030c05286550b86054c0a8817d051249742d4918723f62d8c95d8ae719d318f456d4b63971618145738b1d16c60efc29a90d497173d0c122905097130e8c1b9838703ba030c8b1807d19fe2eac96e83f315a22b3454d80a507be2b0c32a84091572152c31e85c302a205f455f83bf21a90e8e0ee80c322c601f467f8bab04d64b748bd84030e5a0ed41ef83d5051216c42dd83a317122e2c90a885897174634568863f15992e261d1916300fa2eac0ee80c319fe45ec20183d5051216c42dd83df076a1cb413592dd1712216402d915e971346345c5863f17122aca5c5c2eb16e12e260e392810c7e20d49858b1c8747458c03e8bab03ba030c67f840307aa0a2487785a923f6461c31783a316ff352469e43a38746071c0ee840307aa45ec3a28bab22c6022c96e8b7f15a22afc5c1c54f17b92dfe8b1807d175607740618cff22f6100c1ea82890b6216ec1ef872d19d221625bcc5d3084d21661f98ce7170608a2363d1e90e090e8e8b1807d175607740618cff22f6100c1ea828921de16a48fd91870c5e474c1ef83b50e4e1d142bc826b25ba2e2485d8d4917162de45ba8b8715360fb437183a310b245ac9118b7f0d8e48de32e8878a447077420183df17562e1c8bd874522d619c432e8b7ea2d70f548e983df03ba030c8b1807d19fe0b0c5d5848f015e44940208b83824a4b6a1d1c6e30fae21541d1870325a20504297852b170542ee06990bb2052091c795803103f621b40364b8997122e82877c38921431d8c8bd4bdd878249625c4cbdd05d62e227f8c1dd0812030c1f985c3028248da6b1c5351a713526128824320a134f669e8253048a409a69ecf29048e3c3a2e1c5c30e5a1c9c88881bf04524a7c97b4d03a24e00a4186835e99ff0b3c395840907aa49c267ec30f075d33ee1448ced8b6233ae1148ce9801e02ba673c07d03de45aa5ecc07d015d2eae5d5916303ba0e1420183d5018645ec39582cf07be0ed43b187290e8a4a8c96e8ce717b209a2673c07d07be07fc0574bd980fa0a2431785b90b5209ac12c8447088a02bc0098041062a04ec8c692e925da1ab497784bf19ce135c27e8bd90e0a4bca5ecc87510de20f43ea927b0b152eae8b1807d070a07748bd876308060f7c061872b059e0f5414485a9092618bc2dd85b90432474c1da872d0e4e1ca43a283f308164a8c0f792dd152a2eac5ec80130082010c022831504d2111435692ab027e33a429284fd0a5e2db45b48b1b16162d645a2870507da1b8c358857d0cba483a674c4bf09ae339c5b68ab10aaa2ce2673d04f21de3fc485085d3244504fe69e813f19612f6614485bb03de00a40779300975707741c2917b0ec6100c1f9840b22c62a541ef83d509260ed43a292a304d64b74986807d051216ec2dc85a904d607bc69e86ad2556339c5d58bd917ae2ec41f786b102963522673ccfd19f633ac6768ce92496339a67dc3ef0d6233ec5b44cfd9ac633fc371930299f705246a48d0319fa492c67d4d498af61b941d187d50fae21bc43c86ff0cba3522986cc73196a32c45ce8cab0dca49f42a187d510de04fc381518d95ae2a745758147038e4a04371918ca6171f5493e530985560a947af530785560a947a853059f160a8c8144d67a0a20a8c7dd4d3d827e359c3218d3ca53f07bc13d929f075d4c0e0a383a322421bfa965c14707821b8c9655301a3a607bc296808302ae0a242dd8028a5ff18fc38252fd8262141297dc535156d4be63709252a5ef16c414452f5829a0632870cfa1110a438423a910281df03bc07681bea4f7) (ReplayFast.packedGroup 6 0x1dac2768432904b3b6c7378e011c5a3a1c76985cd052e037c33c84c503f2129c41287ac8c4f0fd41fb8315036e1cf46b98e49082601cc7298e4f1c9a3b6c7378e2d1d0e17340f38627052e07e428187a50972169433c8ed29c9f104c1fa83f7062a06dc39e8d7b1b06369c6c381e30c4e0a5c2e6850303f212e43d28e4f1b3d394e20983f507ee0c540db873d1c2237946f68df10b9a078c31382970a0607e425c87a51c12393e33c85a49c9b014c1fa83f7062a393470e8e1f03ce037c3b4877b00d1393602983f507ee0c540f18e4d0ed61da421b80e101be13ac25c8e8c9c9b1dec3d28067012a304a724ce051d9e39cc6cd8e311d1610440f3829700e2014c06f8775182535ce6ec8dad1b8e36ec6e68d731b6236e420881e901be014c03b81fb0eeb1dd43d64e458e6e06c426d84e10a51390e1fb83f91c3317fc02f822a9bd30fdc1fc845b08ba36d62d88d7f803208aa1e9c62d22e9027e1e98de9013e0ccc19c927d1c9133a6244913c89934a6c0fe43d3899233a490a926f1c3200ec1e987ad0f2203dc3c084c909a2393c92e8db502ca39341968e491afe09248914ceb8ce60c22264d26f1c3200ec90a91af07a735fc9378e1919d60914609409fa4de38641e98e5f0b9a33ac8b5803b242a07f43d6879101fa45ac67484c91c9a027c138c18b07ea0fcc38e83e6813f027c72784c91c9a49bc70c83d31cbe1734675916b007607f43d3876f065a392412586c91ca5027e6da809f1c861324726926f1c320f4c72f85cd19d645ac01d81fd0f5221443d6878707ea0fe41f98c5118d609c47228e611cae11cc2348e5b1caa1c7c31685dd0cad395e9378e1907a6397c2e68ceb22d600ec0fe87ad0f0e1ea442884c91c9a027c72183f507e631ac1fc8c5104e2391473091eb02be1c6c1f34e4587ea0fcc23a864b1c8a47aa04fc4c91c9a49bc70c83d31cbe1734675916b007607f43d488510f5a1e1c1fa83f907e648dc14282831cc218740378475013e192c722c15f0df20f9a264c3f322d603d40d481b1076a13240c68db502ca33ac5c844c98992391467592808993470c72b84c924de38641e98e5f0b9a33ac8b5803b03fa1eb43c892151b6a059407b44c9a4de38641e98e5f0b9a33ac8b5803b03fa1eb43c8921524f603fc26584c91c9e497472d527ba4de38641e98e5f0b9a33ac8b5803b03fa1eb40b48e5b25c6132c727925d8bc649728c6c3c118d545ae6f483331c9249bc70c83d31cbe092c67583f317ce0f4c937826099d749bc6758e1887a749bc70c83d319d746349378e19222248dc67543d387a649bc70c85d324f533a62678e5a87a749bc70c8ce900760fcc0fe87ad0f561f7c2eb92bb25c64b1c8b583d31c9a0f945c8516b897e49bc70c803b03fa1ea4428916b1c9a05946da910d09a2393a8b5c71b0e3a398472d916b0aa2192a971c791242a49bc70c92e1807603f295dc6f925764b1e2eb926f1c3233a401d81fd0f561f443d68791242a12fc2688e4f01ee443496352d18cfe1ab2963cdb5097e175c674926f1c320594726832d1c92131472b867f0d5a1b141b882491afd4aee9378e1919d200ec0fe87ad0f22485407e525d89c2443290ac0e101be395c72291c387ea0fdc078868b062933a66748de8a31b0a347214ce9867233a41938e44a2d718848e18e4299d30ccc9378e1919d239842e88e4d24ba392412181f70f4a1edc9408ce91cc2393492e926f1c320fd41fc83f31b6a00dc8c68c5118d6390c90a91c305ca45aa674cce91c994a7e001800504f244b41844ce9a4ba0fd41f98c6b246e33a292ed26f1c320abc14a925ca42b49bc70c85d12292470c3d687a90f0e214490a80a10782192a90ac47708ea396c72785d9242945ae9378e1922921ea442885d10c8e11d48b5528187ea0fcc635911119d149be937833b1bd149be1988e4924de0cdc93ec3fd1c9949be07a926f2222390c19881b707ea06a41fc83f3026a2c4c578826d15b144461fa83f9222149be19b926ea4f7111c727526f9c9a36d493783311c9206ec0d483f31afe036c1fe80d514b949be159829b24bb398491b8e42a4b30e7456b523787ea0fe493c52238cde191a90ac475245e393a8f5c071013d470e1fa83f90c3a187c14580871ca946361ce8621238545ae4118e4e9ca7182c2f58e52a24701a40298e538882394a888c07d050542ee07e914303f542862f58ff180a610da7a1c03b1ad303f48a1915699ff17ac8e64cfb8cf233b607184a499d739841588db499d30e747214c478cfe47aa617c3ed0dc6210a60bd26f03f11a260f781ed05951a1634486848e071b8c3814c13807607d25d5c6930d4a471a5c5c62f0c9d2e260938136970b20f43f1858b0332146a5bfc1d908052d8e034886d22ad2b460ad86f70a512b1605f80c100512afe3b092308743051c37183a095371d2c29a858a952b1cac88882ce91871acc08f834c9183077442cc39321411f5e16792710e56448a36ec3c904da49f2205c3c9078231d2101c1dd07e6030c8b1820322720b24395840922f60f7c1c292e08747153c0b842038746080c96e86dd027d0e8e10181dd21de030c8b1807d19fe2eac1f983a30fae0e1c205840318860f5414485a90c5e461c8fd8b7e8faf1f5c36ec1dd0186458c03e8cff17560fcc36e47d784060e8c5b445c3a06e091479945558aaa))) (q (q (ReplayFast.packedGroup 6 0x18bc3ff4d49803e0c52677c1f722a6191a66bc39d253d2d8e4248608962b0b5c1768cca94f336e43b68dcc8c0f19bc3034a778bd618223bacd9300a63ada1e5c2e505f22bc21a1c67f097107d607080fc813f1dd48ab408f813e0fdc1fc808f19ae476412c8b631aee07d41a1803f16290d0e1fb83f923b209641e583271c3e0ce471383fd06860fdc1fc91d904b20ce471383271c3e0fd41f98a7719de0e746f48e1c94ef06a41fb83f923b2175c12c85f50456006c007825b036e29dc53c84e51c7929e61fb83f9223207b439b81b11c7211c42328e411c620f4c31685290cfe171253bc1871c7211c42328e4122e238c21a1c3fd1af635ac30083f503760fa40d483f707f20fcc06d8e551b6229dc5378a7914fa0d0c30c839f08ea4794542874f0cbe35221e5c5d307ee0fe48ec822d22ae17d41158019001e0f2c15182a1051a37a46dc8e69030a02ba1e5c7ad0f020fdc1fc85f50456013c8ec822d00d21eac3ef87ad0ff20fdc1fc91d904b606dc0d48339027a0fdc1fc83271b0e17d4115801b001e363c1fe8d8f084e12fc08d815f07960e746f48d8283eb0fdc1fc91d9045a09647218eb71c52364c0188e011b4e07d26bbc3f707f217d4115804f23b208b412c8d771c52364c01880690efa1e9c0fa8e01851a37a47354d7787ee0fe48ec85f50456006c027822d1c8638b42e9803f1ce635dc70091571b4f369c3d64e73807e174c8ab87ad0f221e0426880fd01be39bc0348d869cdf0fd41fb8681062938b61fb83f923b208b412c8e431c5a35ec6f28033104a1dfc3c78e6f09a203f2737c0df01c2387c8e18e349cbf46442134e5581aa36c2727c03f253607e2724c033084e46440334e45807e235271ec13d02352d8e1fb83f923b2096c74c83f707f2476412d8d8b04b2388c01f85d30bea08ac027822d16c537a61fa83f707f236d61428db50505369e3c088249b472f841708be69b3f16c43274d9b8bba1ab42dc864e99af027c0478cd69b2f169c2d8865299db0be41728cc699af390c2244b3d8c5a45fa58ac0331af52c162ee87190d592bce2688de4958700ec1248b62951b12fc21348d5a536455a412c05300d11ffe03e828a813701c404d47758f5a1fe4212476d87ea0fe431b8087051510463378608811f178c04f808f08221db439e8e43036e140c1fb83f9085a003c0098049045635dc6cb85b30972367c27684c51a511db60478411013e1ffc7218d970e7a06dc28184db166a13b46cf45e9903e2cd2208c08f013e17a441184470ffe10448f784db1c861cbc1fb873d07e62c8c582876d1586095c72787750db6445476d477589da3bc435191148edb08b41b388251c9d10462238e4311aa10448e1876d0eea13b45468ef1049a38d23bad1c31db638b476984c50d021dd2546d1c300a613b40348ef1151a38d23b6ce0909da3802208c8d50eda104246ac031005e37923b6c7ff1c860fdc1fc83f3045a088c0078b23160a10b41b3882509b6393a208ce43088e1ffc59e84ed09d610447088de50b9a39248ee850916651046029841107ea0fe458a8af311aa01a43be87a719ae38f474980df03ea1db4136806f050639f266bc1fb1c6a19fc26d84b9002610b259ec72f0e7a3b6c7008e2d1d0e00bc12686271586142459e838d0db520fe3b49158903f2cf42858b388bd317a43ffc1b7035204dc0248e55085917a6047873d013e390c0db85031669023e04f8e43036e0fd439783f70e7a0fe41f9808f088e140c72a87ff04460894412804f0032006c2d885b30bd21b6c145831510fe399c7408e9d1b16136c7518e4f0cf2104425f8437100a20043b9881f1bea13746768ea2903f079c1fa83f9005e037c0068b1704de2bda3ffc09f011e111c72a873d1c8606dc28184bf1046397c41f8da709b613847228d9f0d4635dc07084ed1b4617ac66b8d870cf2129440f87ff086612046f48d9b0a262d5a66bcda31aee06a40d8831d0646362c6c781910d9205a455a483f811e208c22386a3045a395425f872f0352136c2708e450b22335c017805300d21dec3b5881d107e3bc427680e11cb710dc2cf84a4907f17ac41f8437090213b46f48eed1dc2396c226850b16c1335e029822d0e7a390c0db85031c2238242f584ed086e20143b587af1092335c3648df504ae395c6f24e618b9a4a2c0fd4e5f897e027c721872f03521cf476d8d971c0200bc27085911cbe1a3c36d877504ae38b272fce4309c23b5c722802f097e396c3648e9d04ae1a5c3ba8e2c9cb72d942998b6a9caf00c40fd4cd787f20fcc3068cd705c6346a72ac1b70352394e08a81369c9f3a742768ea29c9b21b40fc482587ee0fcc4124e4980a617ac034877b0ed610dc27684db1c11371e0348d738efe1e3c07e4a25944a0da45144a8d8efa1e9c0fd48258d460e623bac24d07ea0fdc3138e87062a037485d462781be42ea047ce43036e0fd40d483f70e7a0fe48f7842d001e0044009802b00920114111822b045a16c42d985e90c260a2c313845f08c2120424985110a0604dc25c808f1b5a37446e384ed098a2d2a047c73d036e140c25c83f507ee0c544128411011e38446bb8de51bda37c470485cd00a6078c14b807101c61dd40fc408f882212e404780711c9a35cc6bd408f882212e46c18e771c9a13b4262808f151935ce208829700e207d472687a51b3e) (ReplayFast.packedGroup 6 0x29e633f84b491ab06342b6483f81d212da3ffc41d23251f7e1238db28f8f372490c8db68f77160c2c387b38c5a116a3d4c5cb0b0a161c67f8dc9243244ac6db47a3992a323c29a8c8c8e0b1d2c38247758dee056c1d8476d878e0f04589471f83b20e548bd4675955e4bec558467387020d82325c5cb0d9208fc305441184a61042322c0550425181e1a8822a8b4320743c545998dd61492264c3dd051110d6317865287d31c7c32b43d1850e16c411343058c6e1182181c56b02a615d2180c1530a590afe1268e56857b17ac0298434851746bc8a442758f2603f2042c085010e0ec2138c6c125f9084601b80311e05082e0718309057a07f2104c01f015d002e104800b157a082c2e98e3c8417174c01f84bf253508260058abd00c6023c7418dc31bfa082c1a08e99065a3a0c0478dfd0416037c01d8ead042238042ca85970ba23b2c6b58e6b052a0e74609830904121f1c3dd827484233a0c6fe80df007612fc8d7420b811e08bc01d80df011e0a2c108400b8016082c13842bd8f861e92108c2bd0f4a455c2cb8593060e1ecc10842bda2621f0c2cc428ba22235da138cdc300c609c47414279971e39aa138d1111cd6023c0db81a907ee0fe41968e9902720d0415c8aec8417002c55e8063011e06dc0d483f7041636ec6d6832d1b7e0d0409c84d1160d09be3bb87e48417082c266820b09a209c4706420b84164444732826f065a399a137c08f07ee0fe41f98341197a338c16a8c628417174c01f808f0416361c11988d484170a3413c808f07ea0fe46378c55060209bc2e9803f081e0794104820b107d09e61fa83f707f2338465e826d18c501d6071807484e7174c106c03f099101d633c84a680172af40058ead1bf200fc2e98d8f1c01002e55e8063011e002c6e18dbb1b5a00fc2e980df00ea07f43d287ad0f561ea43d387af0f861e443fc87df10a21dbc19e820d0612167c33982731bbe09e436286d71bb208d48e642798bba2c143568dd50df205a41e842738f6e09cc53c846709a210a2106c0df041a134407f420d873a29e46dc80df081e0fdc1fc83f302d20f041dc8dd504f2377c38c8ce5199e0c0c106427988ce187c325420d811e07941fa83f9041a082c3d187690c3a01bc1454075852a0abc6dc92371bbd002e55e8063001601d20b0d1111cd501d66fe803b1d06023c19e807502c23b2c2e882af1c021e943d387b70ede09cc73587ff0b5216e4356822f0d8a1b5c76385ed0c0d09ce047839d0c420ae413a41619ad617747358295073a037c04783f507f208bc15c8c1317f61e941c687c319d61ab203acdfd011e0fd40d481b107f21be403a8ecb1ad61c647358ec303220e740b482b9174901d601d8d6f011e17441578e010f4a1eb43d587a90f6e1f0c3c087df10a201d473587ff0c3a1914117866f1d8e11143ba80691b2501d606f808f07d20e74310827504f20c241e683d1060a191415f82bd00ea19d433b875702c20d148d9400b807e174c19e8e010f5a1fe40058d831be1002e01f85d31c021ea442887a50f861edc57984d100160a548888dec8017002c6f6876d1ad61ffc7028e150c3a16a42dc84670c96488c37c8e110dae1ab2005c39d171e09d413985a100160c225c7c2b9011d2bce2e98df4957b018c7148db1157a2bcc5c78de50666388a5c7ce271c3e2e3c0af803d01be134407f878b0f1e1f0c3fb91111c3a0e741848597084d2e3e2688e2707ea0fcc8888e1d073a2e3c60886a9175e0f0c6784c1187ea0fcc6088bb7078a2eb2608c3f507e60f0c1e48cf8971f0fd41f98c6f171e31ac3548c0f878e31e2579c0631c522af41968e22957b2af45798e1f011e0d047138365011e081c1fb83f3046e0ff412f8c0e95e70ce45794abd9c3e369c6f2808f06820d94047820707ee097c11b8abd022a30426d3c0f51c3e023c1a08365040e06dc0d483f7026a097c11b8abc8b3308442cf830680c7470c0318599064a38a46d88e35064e0c741918de51c46389c71684cb222238746d3808f07ea0fe41f982b907fa32fc6638ba707821aa46674da79bca00f40af92269af744c41094681811e0fe41f98d7a8b33018c8e183f507ee369c3408315064a0c9c06e8e350b3237926bdc28f1b991666265803d0b9e165c2cc808f03ca0c946d88e411ad6387407e878b103a129c28883d31c6201dc3b480511af5369e1928e2880c7470c04780630ba617446e18ebf1d960c7419183271ad63a647568dfd1cd608c401d8e2d052a304c3d6879105f7131407e4063a386023c1938063007e0bec71c8dd11b5a132c18e8da71b7d38f601f8e019c02455a71cce6f1c13007c00980aa9beb38047224d698026007c05447bf836e06a409b42fb80c60c9c6fa8d691b5a470c704808f0462034c01f832322ae37e43d687a90ff21efc261842905420bec6f6876d1ad638142338e149ad337d403184d11c5a023c01f82311ad138b606e8e6e9beb018c1938e0101a6470c6fa831d011e3a8c6c584cb1c5937d618e8df49c5b01447244e01845e023a031c3271b8637f470080d30076023c18e8e990462455c3d687811b2601440314e01811e0fe41f991111cd60a3415c8a5718a20be462c42fb85720ff417d4dcd85720ff462847ff87ea0fe43ff4da7846223520fdd29b03f5363e3d687f91b0713442134d77857239aa6b5c3f507f2)) (q (ReplayFast.packedGroup 6 0x144c1ce828f18e1318e4118dc4982329e443ec6a30d922ed2428c4d714f11e6e3cd887c8feb1fd442892229043022c0de85810356161c4104bcd8bce47ba5d7c5ed00a209041094ba58b9a45425c7c5850b0e014c0288edf2432398a2b7c1890b02160c272856e96cf18bc14444d989b220fa5aac5ed0bd612de70d92191c5d12862c0858309c2128425b4b478b0a161c2f685eb1bd648647014b45a5521212579c01105112abe2c285870bda17ac46ace5124323ae2441d219089103a62c2858301d121ce2c285870bda17ac429ce5d24323b62410c0db093120262c085830a7a152469b47df867638ea03ac5130fe2207403a83271c411e2638d8b8a8ee3160c2c3918488671dac40e84a50946167c2268432896f49742c081ab0366160c41188d489431c742b542758ee61dc200dc4b7096a006c2d99198813709d477984a11dee026c7748513168e3b242638b450f1201d474a8af3064e384a3c4c4670c3e20843b988090fee1154001887284eb128477b8b4501363ba45a38ec908ce16142c1841d23263a543c48e13007a134c06f827510e51e264298aae89432abc0dc81ab026e220c5a2809b1dd22d1c76484670fbe16042c1856d02be1e246ed81871c2600f45d28a7910e634ac77987fb09421e4c07c47898b0616042b6856b168a2d1c76485cf01363ba430f863900e600e415587889693136c53c4b47955e06e40d58823026d2d1655781b9035604dc4418b8f1df6026c77487df0b062ac477b8513098213b476e844116892ac62c0858315612d1669584651d912cce07e8b198f1e1fdc211416b8e3205aa584c5df245d10a62348428910704545574853822a20fa3c2c4dd107d026e04d8ef309c716142c1858708ba116c00f85b9097909d613a87fa8137160c2c3809b230a376a04dcaf31c260cec04d416b89ca138a04dc4631cfe01c45578af31c261eec77d86210b02160c71f85d1056200dc04d811502d61e142b687898df23bec0af8b4525251e1677d82b102d60454271c5810b0615aa0b5ceb51df6022c39a872d035606cc77b872103261bec0b58ba281372bcc70987bb1df616042c1809b08ee11d477b8ec90312138c2b6409b955e2bcc709810d0135191e396873b0db5026e01b87bb1df60ac42e884631cfe01c4310809b0f0a1e243c387b710a61eb413b864705be07e2231c5830b0e021c31b8462813700dc3dd8efb05621f7c04d888316923b22441c4150b02160c44184bf098e3bdc2b7c71d0add220e0388621006e0ac42e888830fe21fec3db87af04ee0b740fc4af381ea2ebc557caaf0df22c242c085830ad615c425f815f15e6138427284d71d92384c779803d0fde03845e64af38b062c242c08aaf0df215ac3ef8af30f763ba43518aa98b02160c554844d16312aa62c0858715512bce2c08b090b062abc37c856b0fbe2bcc77d4aaf96121f7c5578efb16662d1c579caf31d9213547798b4989da110476e4b4796661f7c2c08b3f0d36207a599caaf16121f7c2c18b45166e2ccc24d8b8e968b3bec5798ec916523ba4237925d1bb52ca62c1858708ba116c00885a908592bce57984671dd12c2e05c80bb0ed12abe2c185870f763ba45578b671692113459f4aaf8e322c22554cb450a162d1a553c5830b0e2a9c557844d15512c2677b85810b062c2c33a8b09035606cc594833303212ca61968b088fff16142c187fe96332d842858b6496172c2477b81ab03662c6438d833303222c2a58cc7350e5a0cb43904b1182320642584cef70b02160c5848b0b0ceb19d45888b610a9e2d9a588c5370a862db2585c5810b061aa434a84b51de613045a68b4f0a6e2aaa584cea91dee1cd40dc872d035606cc39d858316123ad4203819303220464193883f06be0ebc7798b0b0e420f4c77484c10a262d32585c58316162ca458c83bb16cd2c260dc85810e76160c1f2832307be0d7c5858b6116122ca45b383690a8e2d943518b4c961716042c18b1116da2cac585853b06d22d3c3518b6a962314d42988b3116222d541b486a325a92f368d680f8975f06e40d58136960f061c0564af38b06161c8c287bb1bb611d477d47df8b02161c24c87df15e6160c2c28d31037206ac09b88231d922c1c77b84e5107e352c2618ef2960f16142c185811aae15142a68d4b021e2f4a579c7df037216042c281ab0b06161c5838d451a661134774918508b61eec6ed85a91df611dc23a8af31ded2c1e3ef81b903562c1c09b4ba589962e3e53c8ef2960f1f7c58387550b0a160c2c38b8f230a3ba45d7844d174a14c429b8d29021e2f0a5d2c5870b0646147748baf089a022c07a85851dee061c5d28bc2975f022c07a85850b0e349c2998ef7030e2f345d2c14922152e3e0de81ab01b52c1e0dc85810b0a06ac2c185871aba351c69a8d59089a14cc7748ef7230a116c3dd8ddb0b523bec23a8af39d9248bc09b47df95e6376c3ef8da895e7161c2c28b430b062d5c8c28b35089a3ba23efc08b037a16140d580db01aa28b2016c02d01aa0a8c726806c8f53376c57987a90d920ccc6e047a995e62e3c3ef8ddb0b961ea442687f9160e109a5c7c4bf098620fc6e947df9bb60cec3ef4b07807e0cec6d940e981d212f2579cddb1b5e00f42e584d1084e1fec3c980fd157b16142c180dd01c2037c6e98dbd0d1612f2558c7190ad520fe2c28583107d) (ReplayFast.packedGroup 6 0x2ab241fc1b90b0a06ac09b8b34903f375c01a80931b4a014c21b830700c9198600d849f08a616042c281ab0366160c297866109da208c0c786750f5634cc2a08d568f5716142c1854d0a6e34c233ac5810b0a160c5e18bd30a662f52330c49f08a62d244108dd2893f114c2f18b490036497441186610cea011421681b90b0206ac2c18137093e2cdc40f8b390d3614d459f449f8c02114c00d8b4924ba208c23187ab1b4200bc0d581b9026e198433a87711dc61cb439d8aa90d8a1b6c1988e37093e17348ee47ab96924974411866109da208c33ac1b90b0216140d58583026e2cd45ab853316b119863b881b90b0a06ac2c185871dde3b942768137166a2d5c2268b42898313b42608d4a8c4f2074252457789da33ea263c0e101be3a3a25ecc330a1630d2229c01b085e114a24fc2471c6d104601788248037104425b801b0b961f1c02585c7085a006c2e587c70c02104425b86fb01ea06e42c281ab0b0e138409b885309c203d425e401b882212dc24f801b0c021bec07a81b90b0a06ac2c384e1026e131c90c8ed9097b16040d581b30b0612f2263c601082212dc37d801b093e03d40d581b9026e13842c081b30b06397425ec3370d52064433a449f8f8e006c25f8601082212dc37d84bd1779006e20884b7179a006c229c6010891006e3008411096e1bec5aa81fb0036318c20a8873093e012c229449f882212dc30086fb0bca21cc00d8c63082a2d540fd842d08a71f1c44087f10ff61e4c20a84bd16aa00bc07a87ab037216042c281ab0aee160c2c3813716962d3c5a08b4d11ba03e424f84f1161616940a481c708a619845a2401b8b0a160c00d44b78b0a161c25b44118c4e318c20a8b55006209342e681fb0c0220fc23184c700ea235427387c711021fec3f987830f5e1dbc5d2860908220bc45c7806691ab180441f8b55049a118c263807503e616142c388d52432208c22448d58c02098c731866f186d20fe4398b55049a12f401890ba8c4f2d54018824d0b0a160c300841d23262abc53c8c11097e189c23147c78b0a161c46a44c78c0220843e384630b0216142c18587097e20fc6318ccf2432338475c84c716ca3b62670c6011046118a667c60108c612fc41f8c6310421f1c2c08583199e39442638b651cb9333e25f8cbd8bc6443225ec0e101be12f4631868b155d32368a192e090e712fc2628872897b16142c180dd01c212f46314c71830a496a5a3c0e105f510a62658428955f16142c38c7090e729e463147ab8b0a161c6b892191ad907ee43985eb0bda164c2c2858303f6318c6088a7909b619fc5a38aaf097a03745de42158efa1e320fdc87303f617ac2f6859306620ccc10a8b470076038407e878f0f56455c1268b5498f31a6c2b84b65830e15b2439c5eb0bda12fc53c887318c6130c5574873897e17ac2f68a7918c61304410887324ba1f1a0fdc5eb0bda20843e38c7918c607ec26084c310e6497455741fb8bda17ac3e4860116ca1bec10a824b08c61b2439d872d0db6164c0fd8aaf037206ac273813d16a507ee01f81fa98f318045b28c1108c52d962f685eb0f921b2439d86010e5a1b6c0dc85850356160c2c380f5027223bc5b280e101be318c8c98c719d1248647234b65837206ac07a81390bd617b43e4873b0c021cb436d86c90b022dac2c28b5d0a0e160c5b28593177a2abc40f8533094221ca631c5850b0e396490c8ed496ab16142c38d99243236023e4c5850b0e3a7c90c8e4a8f8f16142c387c68f8b455403347a984261086898877a87a708d41268d80842b16142c38b5480eb118c37d88210136160c60882151c6e36cc1e9882302d638cc7158e3b0b96119426380750841191e03e8286860f1e0c4024215842a118c1998646842b1ea463187a108c6026c41185cd18222abc7608e5106663a6c1938e850cf2038c1a083070f8a1f2489a87ab042a00048ab4c6388c630443d48c6310463b02631c5870b0a48643d48c7108c6208463188231d36208c75c858307a63af404d816b1d8a144c2c285830d9213b46ad47a98f42026c2e68463182220842c1803f0f52455c1e987ad0ff21094213816b09863bbc2328ee298e30ccc2314c1189be20fa3fac7a91b891e86123809a88c71bec410809b1b5e379c2318e170b9a1e846ff803f0fea1fec3d785dd086a20cc6f747f58b060f4c7038425084e119425f8ab11c1d1e862c183d31c0e06e42c281ab243e497426d8e0f1c16144c22081371c0618862768b5688c71e8430f86211c0e118c6f747a181361bec6f387a11c1629e442884db097e37fc7078471054a17343fa84208f431bec6f388211b5e026c3d08dff24ba383c3b88e0708d6144c2c285831a6213b42208e028f43160c2c387a1230a381a3d0c5cd007e119c21287fb0f5e091c15281f88df731ac04d86fb182231bc70b925d1bfe172c4288e0b168e160c2c391851c0e187c2338415064a37cc0f486790f421fe44358d7898df1c6432a4c6b8df630440c385810b0613942b64c1190420cec6d746fb86761bea3d1ceeb0a263bd237dcc11104236bc7078e170b0e160c8c28e0708d61cd43968581035606cc19b8331032237ec39084070df61e8c68483c317953046410809b0e6a1cb40d581b30b060cec6d78e0f00860f4c7038325066e0cc46f983af032237ec6fb8407015e304403e8e0b1bde)))) (q (q (q (ReplayFast.packedGroup 6 0xbe45104e2da56a29aa711ce2305c60bd45f04e2397ce0b7c6284e1f83a602b270dca6305f231fa59bcb371c2b06d406d4e13a2da20ba708d1db00cd38360ee917a9c0b322417a8bf69be332246f2c2f914d536de2b2849896c72d8c17282e314b92d8e62882f914ad29b60c580ac8ce7322c17c8a6c814314fc2269102810b02145b180a10552179433940a18e5602145b180a1080a17946db8c870ce60ff42eb90269b6f175c6db4dcd8262085c1b04db78ce61cac0508405204e0ff46db86a7191536de81383fd0e5610146f246738bae40d2205c2170ce50286399872b0bae179481a82a9014236dc64384092442068c5cf8df11b9a102a6dbc5e50bae40d46db8df18d4e32e26dbc7330e561be41e38d6b1b6e2e7a050c0a11c0a178c2f285d7207a40d415486a71be23d7a702c0a10bae179481a82a90bc640f42d48dbb208e119c3538c949adb0bdc51c4b378b52169c3a08daf01b62cdc061866a814302841c28d6d014135c67028a5e9adb17942eb90350c7a0aa4131873318f60b8c1e383bb18a62e4c6b88c6c814317942eb90350c7a1be4154872b1bf2102491081a303ba02b47af8f15206a1ccc06a8a411ada08e41d88d771ff5027604e903b08d640e204ec46708e24112001c0a1000602726f9c0331be5381e17682e91849381617c8c7a9c032fe46f682f5233e322a6fec63d1bf137d66fa8a5d05ea29026fccc7b05ea2fa26fac2f705f22f9a6f9c067232221aa6f8c475192937be0a883ae9bdb2fe417b8a6c9bcb18f463d4b63810a2d8a6d8c24f1e2d2d8e2eb85e520a1098606182c884a320ec42e8670810b16a430080851b6219bc6f282a9052617946d6901f200601f41288287058609845b14de58cde18042f282690bca37943008d3d17e937962f2860104a209a45fa4ddf94d237561708c589b631cac04284050c0216a46d885e30bca40fc81b8dad20520a3c12883fd202201f414382b705863ff41308c2505e236e478b4c2798920bbc6134db18e56021420286010e72179481b902907fa1b6c3648c889ae30b0c96b40858c0216a40428d711b620aa41498ddf1b5a37548014ddf840202126eccf9108ce3e326d8c66f0b52324410085e31bb21a9c6d84ddb9bb640e42378f549bb711d42338f589bb340ac23a84671ea636ec8174d71810a18042d48d710bca40dc6d6828f2022375603e82870586098a6e8c4691f3135c66b880849b6701f40554d71840240dc30085a907160c7480e8db31ae2098a6d9c5a904c635bc92c90109b5f068c0d780da89170ec496b8159015d021639585e5091619bc5b1823b04a636fc04282a905263fd46bb9002810b3c442f185a90d4e1cac6d78d6b1fee119c0428ff896c716a45fa8c2d1b5a0aa414985e32056400c2338aaf010a40ba245c5e51b66179481b85a90b8e122c6d6828f202235dc03e8ffd050e17b415b85e3207e3c5c5d78db922620bc45b14db9806610860288baf0842019a6dbc1511b99122e3538db6810b1ccc245808508bd36de2f290370e661cac5fc8db91b6e2f946e6c31d075d37060e8818c9b7f324417382e91a0e467c5454dbd97ea30b43218c4a9b77122c8bf4db997f236dc5f281a302a210246c74db787760f045f3922116e936ce1298f169b631ccc3958d6b19720e1418e8c87075e0f1c0a88b9e9b5f1cac6b5831d1ae136b66d682a9054e3d826d6cf53055640da6d4cbaf1e6535de2d485a71aed369e0e880da9b1f2fe45ba83c717cd361e1798c869ad732e463a8d6b077648846434d778586089c00c82869ae31ccc1d683af0586020c1434d6f85860a126b6ca3914b60f045364d6b973e102c65c4cef8ba233ba105c67904150a2e01b828a9acf15f49644ceb8d7a33aa214c03d085100b6122802c9ab714d497c4d4ba612359a684c74925fd0e8e0e383a297b70ddc5ed488d9a12223259cd1ff1671235629b88d49a8f00ec8ab4d458b9648a2325c5ed0c9534d60ec92da952b032c54a4d33817a4a320a5c14b24d134c629e922a884b174c2124bd5825a2f5246ec4bf11b92e960188ba4901315444044673824a19ca108c03f04210e861e083a098d7076c37348818eba4422207c40f1101218e0f38862905f1d644174c4781ea31aa26fc4df188d34a63af91d69a4f0e141f34425807e1092684c2dd05ae2472491c92305aa0b6c48e492392460b4c49f488d911a0b4c4484cff8b9621aa678cd3d0486094478a4ceb8b8216fc32c8029087a140a672c6c1256d338e2f885f30e853386358834a999f097c2ed8266986b01f403c91389867162c95c84868d8f1d5431e86c7257d14a60a985289823073c969405980b206fa5eac21d06c12f4e2f28bc3849e34f25c7c1d1018206fa5b5c5ed04252d9618d831703212d368f382290246489259bc587018a06fa471c1ad166d238647088e30b892d0e36285e8968307345b54b39a16a2daa230c637010e15842304b3783a2063c89480a302412cd605b865d090d2c2e0f092c2955f01f4144471f8ec61c7a556c53324592aa60e984069537073c93680a50146048409a48dd898a134453c8ec091ab052440f4873838e05ba41fc1cb1535207e0e381708cc30714941449f85de0be4533445388a62d24330849f09423bba24fc6610036127c22981fb0c0213b40dc8585035606cc250882308c6063c41f881f026e) (ReplayFast.packedGroup 6 0x1fb4461882f194e35ac32c92d882eb08bc12382430b5a0bd46428c8b02862e4432d8755028b4afc41d885d1b0d050e711866918fa1d54061865b0e72074405180a5043e37e471f863d0a9619c442d88610f9a20f440c88c30b1632040cd8659090d03b61a3808517ea1cac3cd8e0d092e1a9c711866917d62fcc5f381cd0eae247c04581e30b8e1ccc32d8bf901da2dd46c7854f257e1e5c41a88370076204437481f911aa0e8c3d28bf1033e05040a18145186612143b4844b086214b4295926317dd03b6711866917d62f9c0e680c30eae022c2d685ab0b521d04399873f03a2028c0528df922fe18f42a5858b106e203423e844d17e2054c29681bf0a5603b426b8659097105ce0b9819902e91e6e1a38a451bba022c5ba872b03ba10241da8bf50b52169c32d92dd07120dcc10183d517f22fdc5f1866b17ca1d2435883ef028e1b8c3cd849517e51e6e2bc879b0745377639581dd07be1022522c32d1489305606181d1014605ec1ed8e5524e129165228c1517e5361e6fe8670982b125c1a3421f8e821cfc89392d9037e49c40a6821f005129163958bf50d4e0d945228b7517ce38046c78e13257d29165fa8e23068e030c2d687410e7e074405180a51c86043409091b7037d0d1e0428d87068e08bc52282a5223e0a8c6bb8f68948b2914667872b182a10148e4917b1962074c5cf83b507aa0f8463a8cb924c24afa60aca4514b6333a243cefb090d296e1c38ae6948b0d1c6b782b7199e1cac17582f7148a35b460a8405239245ec53381c1076a0f541f08a5b1bda051c371854f257e494c41a88370faa1ba494b88710745305617583871c952e0e19691c8948b333c39586df87be48821a3cccf0e560d1c20291c922f607040e983b51ade0adc66783d507c238f46b686df054a0a8c1788a47149e29543aa8b828dbf29045f98be51bda153c95f81470dc620d492192050faa21c494b43479e163c546b78669199e196c1c3838906e60f541f08317068e2fd46188b871896312460a8c19051a15fc3a3929707de1ac436f43478cb635b455c82a5051a447c15182f114a637846ee8d771efe29545238a450e9e3da41a392970dbf1b8c36f4f159e160f7c6674f0b999e1cac20481d91cde2ae277dc42f0a0539be15082a505463e6272ac7330e7e1cac39c835322ed34262a792bf23d234223cbc54f257e1e5c0ba4e3d97ea312c60c8b8718860a946fac6e30a9e494a6c3cccf1d6e333c3959221015935b66c382eb1ad9361e51b82f116e935be7038e6f17ea29a416e8c58999f2c3c6fa8bf51b0e29a25edd21923160b225e9c2ef05e229fa543c2ef05e22a1a3dcc2932001021672a8bdb010a16a42d3872b0e721ee45e9917b034a3bec6678e3d0bb63aa41618d6f050e0e9400c835f04553bee77d8bd294a7294c1788c489df71cac7068e070cd2472424c4e1f863e0d7a5e9cefb161e332c59b81d717a6176c7548d771096387c30a887e9c3f4c1c8144bd3961e2cdc0eb8ccb0bca3aa46bb884b17a51ee672a872b0f7245ec7068e1e949b0bc41758a4c8f7339543dc8efb8c2e38f61008268950b2a1417782f105b229ba3dcc5d717b6332c5878e55010a169c399873f0e561ce406c8ef31c7a1ee4092813522ee01047334e3d818616b42d387410e7e39443e981bf1c7a048c77bc0451f5d3bce7798e4785de0bac5604bd39c8e2f4c5664e479c8e1a8443f4ef3959a0b9c5964ef180b608a211dcef11e5208ec78c4ef184a608e482c4ec7849e08dc7854c27984e0b9c1758d229d533aa47634cd19a0e0b546684eed8aae2c2a774c18b1dc348c424c4e9f9d3e40fa76ed03f1ec211a48244e9f85563d52703ce9f05e20b641758a42961f381c58782ef05e2292272ec2ef05b2397276dc50b1a31332e66582ef05b20bac5fe4ed79d462dba61bcc25188630b44178759039a1fac41e858b0a8a152c61b86a51895027604e9049207e11948274ccb9996309416a8c089dab017c1134ed39e1608ec78a4ecfa32201b21a9c05b06a53b26399873f0e561ce432691769d8f40441488f609d8702ac71cc0c71c713afe61b82e9151d3ade1ef80ac8f6317b45d787b10c113ad61498f0c9d530aac1498f4c9d472da42868b509ca306bc72882c89d3f3a7c52882d314e53a7e16b82e918113a7651882d715f52c5668f82d519b52a1658a8a8505aa29ca665c2e705a6332a703ce07161e294274ac44d1f653a4e2f787a98f52019a72ec64119852f6e2f28bdb1caa39745fa85d717a72f4c6784e8f84063a36249866a9d170e2c5734e898c2e098a743c49719613a065728e7f8a162b8273ec2f714c51ee63a087330e7e1cac5a687b9045139be73782df05ee295a73bc46710d539ce56982df15711ee60078e6684271ee410948038f6a200c8b0435386a608a2737ca4105ca2f82733c07b02f602ba5edc5e50e5639545ed917b1c1a076472e8e4a9ccb28841728ad297b739542f28bdb1cbb185c1344e5995b20b8c5694c5b98b6322272bc36915a9316e1718c5a9c8f40a4337902697b7395404285ad1bea388c72181d7166e075c3a087330e7e1cac39c915f027646c45ed81111c8d395619680849c6b38d46fc4e51874e020c9384e4b94420bdc55c4e47969a38f2721cab905ea2b6271fcc5f05ea2f8a71ec1b5024238e603e82c89c6b18f46454e3195b2)) (q (ReplayFast.packedGroup 6 0x2a365e18cf094df003c1154a618e56238a52ec081050d295e0a592951a6521de37081490e0221dc0b74a53848e08bc78d4a4984a608e41228ffa948b0a347914a43a23e3aa250fca2305aa28a22b0c56124a10b7616e8a1f14860b9c1698a6e9487297416d8a56943f0b745208a4305aa292216eca1f05d20bcc16e8c50943f368c17682d717f90d8e098836292832bec1698acc91c70e1c8dc48d59ce60bac16c8aba90bb392c17582f1143d215e71c92709007200c5c3483b98960ba454c4815a40e162a401cb9f05d228fa3d4ce2d05d6294a183c05321420c1c033479b98920ba454b479790060b7a3c3c3e30ca91c1651882ed16591aae24b8cce8cef2a145b14673a07a091479b466b838e0ef491d404f8bba013a0cdc759033519865428b6314d219166ea8c868287050c6658e23190e0b6c62c462595b22b4c1718ae6890f021404cc3851c19021604282d905de2bc2042cb2d05aa2bea027c5af010a121c15281f3009e185c131828d01320b0c150907b0c070cb413440998b5e02642d485a71d1917663eb80ae8b4b384453b44878b5e02140f9804f0c2e09a41c685af010a07cc04c804f0c2e09a424b838b15ca0e2c35592e515d110c685b8f8b1f06119c7c24425990a0b8c62b436182b6055425d434780622e94029915a8133013c0428347013207cc30b911f0b52169c131826905862a14143837b1afd0266042804f068e0264212434982620d8204cc487013108461c291c883c72e0c8d340eb9af61e9204cc1f30132447c54282c31d1102666b880990c7a1a9c33940998bc62d8c334822d056e185c0f98263058635c410b80eb040e09a40f185a90b8e08440fc87a50f5a1edc3c087870ff20d2404c907f1ef211a423984272106421c22d851d0986421204cca5d10c601b47848f391e7a01c48e5849908e6116c04c839b1e82156c2ac83b907ce3cca1a4cb630cd2196c1a4843101aa3de21a4c2f91282176405b87b707de0d942bf8b63056e171c4318485102a204440b87cd10ae0e346f8874f0d6219c439283490c06189433b85a48bdf0be452f45d998fa0be453044878c2e07cc210c38504d10d1e210834688633c8c1618f1c88431cac36f80ac868f0d1c5428669010a0a3415282a1009e185c0f9872b04c60b0c83d8ee90159050601f8140868f013c04281f3068e1082212c1f30843185c7458268868f185c0f98269071638c216fc5ef0c8903ae62f82f914b1013e1a380eb009d06661c48e0c828b44147dd846921e1013e0278347010a1ccc0a282a1054a447c1518e6f199635dc3348e511ed244f41178fb3033230946168c31089a3104295852f092e310c0e687590b1620dc42a852f0e3a1c14625419985460a9488f8ccb0cd244f47d9822f056e0b14399865b05de307460d844d184214ac297849718461d540cc867110c2036c41e81c10b15066611780d303e63bf40188420828b013c1a38199028a2b9a10fc1c5078e21ea0ccc347009e390c0a2c1d7166d050e6658e2317e9050660b842481db1cac0ee8409014605ec0a2404f809e0d1c075c5a90b4e3a3a027c347092e03b4042828d054a013c11782451e4635dc78e404f810a0d1c0768ccb009e03ac0a18669054a0a8404585a90b8e1ccc6128c43170e07343ac917f185a15342c588370dd2203446a866102e605c423f8c41183200ec6a381410a561eb41ee87f9151a15d20a1c6690542022c2d4873305de0bac6118b7b0eaa071c8bf8c1b0a9a162c41b86e911aa05c461081410a561c743638c2881d7332c15b828d054a0a842e3907b1aee01f4831822f01d602bc0208f331fb230dc0288ac281d7034c32d82ef18462dec3aa81c71e6603ac297858b015e20ec022885d218a36e433840eb8e661cac39090d50a9e30a2027c34701da332c0618085051a0a9415085ad0b4e1d0439f81d10146029410f804f086205ec0c58185037e238c7788e47159a090c117905a809f02940e880c3056e034c2d685ab0b521ccc39f907b1aee2abc83192d902a208bc1d780eb2302013c02e90c91e6617bc01887a881db0d1c2d485a7028603b424a82030cd505d60578e6700fa395413040ed8e56050c1a38e0d14b6050c1a392dd01da0b7c0a18085048e0d1c32d8ddd04062e3462e8c5718a61d2431e8251257d05160ee872b1c1a030c72a87d6828702140768245048607cc2d481750286321c16d8c590cd232448bf8f2b1a7a3c9c2ec84671e49050e0a18175010a03b41228247048616a417a8e230cd231f40a292451bf245fc5c8879b0ab2320c2268f26828b02140768243048a05d417a8e351e55050e0ba808501da0d1c0a18cb1148a321c16d8c59045e090c65c8199076a20bc3f5883d090e030c2d685a70e821cfc0e880a3014a05ec0c581bf043e3244778854b20ad050e17a8c8505ea1d541178247048616b432d87971916050c0a28b9082eb0d1c24b81748f37175c3528c7f0aa23cfa0bac0ed02ea1e6c6588a458d4a1a6448fcc9f0a1a32da3cdc2f5190a1e5e352869918fe14347024175810a03b41178243068e05d46438cb119720b6c0e6875918b206641da83ff0fd620f42188487a57e2e7a218c5a7182906663ac81cd197216b40cc8b9f078e153c0cdd23f07fd066616d8c5901861d640e68cb90e7e1cac0e880a3014a087c6df8c670a96162c41c88410f9a) (ReplayFast.packedGroup 6 0x12ae10181c183822dbc0e08803084a044c395873914620bb4596917b034a16242858ea309562d6a0e0c11305e20bbc401872b145245ec20281c103a628741da83d507c2289c51a863f1be9200e41d811310061c1241dc11305e20bbc5148803870a044c2ecc85d14620ba456644258e56109440185d91c1a013c5f391c71076044a2ecc4251006013c5f391c70226176441dc8eb05de234a2eccbe7238e105c00b841901861cac0ee91630bb210247338ec90891206e4de82ef1429200e089804f0e56200c8e3888705e223aa401c1ef03da0b240d3881b100622cc17689b890070bbc178889c884b044c027842517ce471c10187a98f5226ec17389328f530bac1778924884b013c08987a9084a471a3d4cccf0226013c395801503de07b401081eb0592069c20483df07c2029c48e8a428f37223c17889328c8b07bc0f681f12589109647582eb11890e4e6b6880283931ea43cd419990760bac1788a54827f293475f4113827e2fc40e4813f02261cac0cc8142839304fc0e481131ade29a459b83930c8904fe4af813f123e044c2124be3824a0e048af4bc38e32195a09fc13f0392044c5e18645092e29a25e1c91f17070e1c8e44add820a04d2530c1ed03d6097a4afca61123d04fe0e4813e901f0e2c0868a9a829715fc0a586e5101d257663e8c7b089a320a4abc159050d247e0e48ae6895712ac280439f97ca2ba20e4c1c9092e247c089839f1cb210960a1840b87161fb21cfc113123e109472c8143073e044c48f840b0a1a316a48fc11303921cac7068385070e235248ec6290ca121ee0a883db06160eba43cc6330c8d216e4378700908315f469886e1101f20b443c46778be2186a24fc03122b62e92205cc5505c631fa137c6290ca50726089872b1ade19dc9328e648227013c089895912b6471c0e4849f0d1e3a1c65b895912b6471c39c8ae717c6142c65341c98cd2044c64c857f009e25644ad91c7123a1cac39c8a69016e127c57392650816321c63383eb03922f8c653811f0d1e32dc1b4850b1962076c2c8910922ca155c65c8b9f195a0f1c43d814904dd127e0898c9f0226203c027895912b6127a407c113009e25644ad91c70e7232dc573880f0a12329a417c311075d203e33f91be8eaf2e7c1e38cb8827f247c65841138226125c09f4693a19e374486245159fda130c7f244af802e008c057449f8d22471a09fc91d022604fc24f86650cce013c3488bc2893f078442c413f8226125c089891d027e37c4718838b18d604ec08a8e1b0a122e0a23dc38b18d504fe08982111239044e3328667009e044c5fc86910226247428a8c85093e030c3ab804f0cce19945fc865b0e7232cc572925f081630746dd8c65194a1ac41b48509193a11ec3008693027e19c442d88670d9511ee3328739081631943338bf908f60e2c133447b991e32940458669192e255c3338733040e08644618faf0f9e107c407847b0d2604fa23dc47b08fe11342978cab095e1492089c91d009e044c1cf86650cce1a444af439f872e2cda089c7550a2a24743328667009e1ccc39c8add182e030c5f3895d184207346128ae91952497c205850718d236ec6508c93073e162c08983650fdb045409d439f8a9a152c2998ba11976158465741138d660fac2bc87330cb620e441a88410f9a210c3f688c3255a20bc10382ff073e0ed471c8c77075e05448db8113015d3096285850d0d2e326a610cc890a1632024aec95d0b8a142c4a74c179be2142c5c1cc8105f2299256ec7550a2a19943338669009e1ce461080c317ce305c399865b0e72307456e8ad915d207345f28b83095610bc28081ad034a036c6dd8adb0a5a2b8c299844d0b164ae42414c218cca199c02787391be238c45e1850d17c6386a60ec1d70966497a60bc95f0b8a049c20e84190a092f0e5e182f9127e250c2e24bfd883a106427e4bf1871a2cda28ac72b123a1ce428a83931669145648e872b24ca2b9448e872b24ca2ba428a891d0e56499473f484b86f64a8c10b884a8a2b247428a8393166f1cac39c8b358c321b6a28ac515123a1cac9328ae890370e148bd4515923a1cac9328ae517fa013c48e8bf10e722cdc33482030af21d3c39592650cb61ce45f284ab0a0204740d68add15aa28841f786b1039602dc59a8c331036205c297879d0e4a45cc28a8ae2982b0e141f0840497fb2474217804f17e21ce45c1891d0e5649945f2cbe515bd2fc6395926517e11766130916300fa17624afc8c7119217124aec95d12be17125fcc95512ae17125f8c8c9118e471a59bc37b1b99247659b8ccf092e2cdc6678bf103ae2f9c061804f123a256c65891c701b612cc653850b196e141c3478c9e923b2cdc6678bf103ae2f9c061804f01b62fe448e82f5128632148e384b319021a3c5fe491d97e22fe40278bf3123a1a3c59b8ccf01862fc40eb80db009e24742598bef17fb142c7024bf9809e2cdc66780c303ae036c5f38bf905ea250c6428c7f238e12cc2838c8097f32cdc66780c3009e075c06d8bf3123a2fb4259850717dd0e0e092838322bd12ce3a08739237e1f4c5c484b300f601046754bf195ce390c59bc203166d2fae21f844897cf07bc0f6826097cb14345724b3794c22cda5f1c4ab237d2f0e44988910b89247648e8921238d2e0e25584fc96f7013c3294b3790ba2b9a55dce2d196d))) (q (q (ReplayFast.packedGroup 6 0x27ca14cc29f053118c6318845a856700848e3429f85660a741578f4c85330a7c7a982991ed90a7e158829e99db15042a68d50813f174c01f809e99d7030c06d44d589aa2f3266ecacf0a162b22128c75504a2162a669c5cd199b014c6194cc7888a4102173c2e705d6341a14fc29f0566400a5dcc94122bd2d3e5a78bb89977075c4a08136995f40ac234902e995707741f091e0992f177c1374a53857231a2524ca4914a63b4a641c0e109962ef263ec5cf0b96414263bc5cd0ba2174c8784c73846a3982634c2411b7131661198c5898cb00245de42098026082262ec333026d316e03d80ae98b301446194c5785862a02619c03122b6455a435c86b00663b3a345c05300a2419a078c68b01e12ee66198bb898ab36bc2964c4980a6174c7244c3d9486044a61bc69d01d930ce67983bd190930be29b8d2a985707ac0ff80289853395c57443dd87ba0ec255acaa115692ec65d88b2e984f3e6483d8297206d30866108b9f076e2eca612c015004202ba469c8d311dd308e2ea86528283174c0a04bb1965614345924b4f969e2ec41db8b9c98430f0c1dc8c74969f0f0c1dc8c7295e347fc5788b4e92af48044ab91e28fb7106420b844889634afc3ed929682af055c2584c1f979a1122442cfa121c2221423b847321c930763c9884e97ab33b468882e119a529c653f8a8f05c629c25d5c43919c903c607884ba944b28945194b5b8e9630ca518ce4d00d10f2e51883cb14520b8c5114a31965a28c41708afa9627005401080a895432a941b48aa096032c4c1b48b0091a7234c1b488ce95ef1d4c1ff480396de2d6c5b4467795ee200c33b8b5b8a162d6a57bc8030cee142c59382e315ed2c5631e8d5a896312c42964b0d8c7a494a258c52b096215d256ec053152300c48ae4a45961a0da45964a1397aa340a4a0c1a51c29200e4018b6e926734945dd83c119e9200e59782e315f919de5b48b2b05c62be22f8c38b027912ce7d785f708910fee23381c18b9e37ca0bac63108bd01e603d8079037d03b607685f10382044c39588e3161d03b608980ed05de0b9c1fd81c103ae17c4027817501862f9c61387a901b6471c24b84b315ba310a076c4970382075c2f88113009e03b4175867702ea030c5f380db175624cc6118803184d24ce06181d701b6199c3958c1d1c19200e0eb80c301b6013c5f38bab02260bac401480f948a3c5a0bac72b038217c440740ed8382075c2f88113009e1cac33b89331a46284c50a8c491c1a10241698cdd0cce030c8b18bab01da2c540ba4933809e07042f881d71522030c5f380db175624cc1018d1e92671cac02781c10be2250433b8a9112662a340eb80c301b6199c76d8c1d881203b40ba84af162b003c77b49338186075c06d8be71266310c8e384b315bb142c61e4a918e56203e4078142950318cc14349b58a9a30aa4a0c1d7230e203c40dc0db0186050a407c3871c1917e604181be8be3070408985f10bf2203c17682ef152e0e2c2058c6b151e1424548480f838217e42f8872b24ca044c1c5880f05e22a1c2058c6b17a61424540480f83820e2c2fc872b24ca348c2058c6b1a22142468c45f982261cac0e092650be217e417682ef152e2cdc205850d151d17e60e081130e5649942f885f905e22a1c541840b0a1a2f4a2fcc1c10e5649946918c211a3d17c624b81c10226013c2f882ef0bf2030c5f3880f141a35948e38c1d1aba102c2848d52901f07042fc80c3009e044c2f882ef17ce1cac932840b101e206c6aa91c7183a141c6b0480f8816030c92f8be702260bbc0eb804f0a1a142c5d58d4e8bf3044c2f882ef03821cac9328b1502260bbc16a8cdd0382102c2868cd28be3307c0e0872b24ca013c2f88cc91a4226dc4da80c3238e102c60e8d171a1d17c60e08c1f0e564994089804f1282030c5f385f11036471c2058c1d1a26141c68d45f183820e2c39592650e72102c2f88269088a143428592991a1917c60e08c1f1282013c06185f908162f9c40791c7183a17c2407c5bf0d5917c6061840b179a07fc92f8be70cd20e2c2f8880f015e006471c843f04b211224d8c12115ba00a22fccc1f128207045f3872b24ca17e44d8494183821cac9328ccd081625025d5c739096630924d8c50d0a1634344d88baa984b2ff48e34c218a1a102c6884c1f8e560704932811305b2348c15b8b151db617e61c581d70dcd17c62f885f904cd305e152907a928314346634703821a0e2c8f6448782ee02ba0e0c1130382121c46a8940890f044c0e0872b090e1c0a578c50b16951f661ea91a68e072bc408982d705b228c236ec54f0dba1c0c3ec82ab0f3219aa578c1c11446044c1788afa943f287c16b82ed15e11c0e1e486dd22421c0a5f8c0ad14852f961c2840490bb30bc41a41c18226070442e8be5165a2da4176849714612f9642e81c102260bbc1788b2b092e28a259bcd1f05da2a4a52ac04f04dd217610181c1022621745b48a3123920ba41c28acc90bb070408982f110ba08445174a4d854a0a8c7a5442596de0bbc59741c1884a07045b785890d2e3a8a4dec9bd05520a3c83749bda0da0a4c853495fa23a473a255d307260907060e0811305de12ac1018b2e924b0f24684491f8a9a442a41dc3db107512ae08982ef0956247c2124317862e0c7c134491f8a1a1a5c592483b862237ba401c50b183d) (ReplayFast.packedGroup 6 0x31405f845e9b7330d40554b25986a02ba429c853164936965b3828501020b3a6d1c2431b27174c7224d8f8d721b6a6b9c0c3059d35ae0e385370b1535261f786b1108d349e0928ef090d321a40024cef876a0a846d643638d820d8a413c1d9247920161988325228d08f6028823c801b131400645a38f0201aa11ec23d00d1167e8ed860a811b0c1490d845c806b015c89c400d81c2105401a805309da209c2d1859f086e20143c98783001a03e40468064904f038401a805309da129441387930f0603e4049806498a3085c1674c4f87222dfa626c7631ad50d1e12683469853064492e818c8a3b0ae45d744df8a3a137a5c6c585251d2cbe5978a3316de0bc45744b2f96de080c59782ef15d12d8e2ee865295db1384553c5e3085929e6234842289f713ec21f4a2ba392349c20449a983a206424aec533089a23662c5929d0a35214e4298b5091af17745c5487187121012429c85314560bc456f482f8de220ba429cadf16a20b641018af48fff0f543efc38508051e860618261227206fc3338ef08d0306b40c645f9850602042fc464986fe1aec36d461d935626a4014460591b2235c014459d98522b622cac1ef1486251228ac5d50c9e0fd62d885a90c350c6e2da85ad0c350c362db85af0c350b6e2de85af0c9d0b462dd85ad0c9d09e60f782d083f318140cf41b199ca34241a441618d760d7a031c30d06b5002e0a7818c800706c4765800305560a4c0b08dc2800709e40018e99001607e404781bb07ee0fe462683411d062b4c031808b24bd09e60018e99001607e40dd827905c6444492f8ae683f30fe41f98b631bbd002e04783f507ee0fe41f98c5118be09e41a0828505063a0c2dc8d4880070fd40d88ecb0016474c8888dc31d7611bc0fc831b00063ab416d82e307f20a14155861d065233bc714431b83623b2c00591111b860aac0dd81a907f20fcc18d80db16c50c6e1f981b11d96002c8888dc30556321a001c2ab05c60b8463683b90776000a0fcc1b11d96002c8888dc305560fd48e98ebb08de0fe4629400b83623b2c7358279052607e4756832b03f23ab476583291c5221c400541f987f20fd4627839d063a3a0a0d8c3f5035206c41fc83f303f20ed491b8e6b04f20a3c3408c51189e3a641ce83b91d062e3418d864900c507e6756923704f239ac04781b703520fdc1fc81f905220a340318e291d060cd419481351d320d0457641f9811e364c11c80511d5a48dc13c8e6b0a2a0ca47148031065607e4005451587f23ab491b8279011e364c11c8be1040e06dc0d4825f066a04d4569449f8a2a134426290ea808f011c8c7404b80963b143d08e0f093e12fc2658a791ddd127e24f8e3b06623a9c3d08e0f0b2a16746d287ff049e371a10ac21500d11e8624f87de8b3b012c76280331b49012e24f8e3b037206ac0d984470df6311c09b804b1bae063c2ce8ef90f763b945538165066e3aca2cec49f1c76111c0258dd71b4a1bec017809b08823b6406a85a48097127c71d804b088e1bec6d281b90356311c09b8bcd097e16743b88ee50e7e1cb42c18587015602b436f8c35143e257451082e115a5167601785950ffe034c6b98064893f214c3d0809b0b3a16042c384991b4a034c3ff849e90a7363c4294d9f888e026a6c7cda50ffe174c01f859d0b02161c24c80d3048a4572429c4471d891ffe2c2858700a2014c429478989da42822cec59d0ffe177415087891d651ffe1468e7a8b3b0a9477c459581c2037c74887ff1ddd084e01f803d1f7d07e603880eb81d616542c9821304ed03ae0fc80eb0f4a16743db827681d703ac0fc41d582a607542ad81909b0f1ae427e468f8d3e1a3c2e24d83867235fe19681389af70c8c8a34d77824e073c09b4d71864a0eba6a9c6ef1aa614aa6b6d2a50e012bde0ee84028def1c0493b8af682b7056c37b83ae9ad70e540ec84069acb1ae48d14d618b5e17043564d53883617746a94d5d809210b26adc38f02751bce0ad92668ddf1bbc37985c49aab0054012811a8d7b17cc35e85c49aa718b42e24d47830e496a125c24b1a8d3546364860e9a9f1d7c2024d3d8c3e1152698c76123e1066e0e6819a9a470fdc35d87429a431abc39c834d040e0b3a182c0870609346e00a802101553466887822a9a2f1afc2814d1387524b02688c2cb2272032c11446838d0e1a0c3a14cff818e44e235bc47319fd19f62fa82288cf719f433d87428d6b1adc35a85c499131d8c1c491c497ab1d8c70642058c221854102464981160632001c6492522000a5e9c4db085901b635c850280d701b4000806a94e32f545384aa98bf61d0a54bc7610b210b460f682d094ff00ec8ab914301ed298e5318aa905f20bb464f4a6394c629fa547ca9705da32da531ca8f05de298a554cc7f17a63442430cc89150e348a338c5a71b3d04061ef8387155103ee229809a800b040400280fa8b4b014c33785c904a616920cfc44d0cba1d2431e853f0dc219c443087e31032146c0cf84849a1f038406f909897bf0eec5ef4d0d805e360a63ec5d318f90f7637683dc982b1d7c60a483b83b64422375c6f110751586375856086931b041a44d098bfe3b52679c57b25412d162bf8b4489671f6c2594c279d022ba2476c6a9073d0ace334841b056605d2473c8ed11ce142c47042998532309a678c50715c10a7e4ff8a070936)) (q (ReplayFast.packedGroup 6 0x13d43cf85188143074c050819f040623fc4e089bb0c3a0f3c4c786e3135618f46f28497136d0f3e30e819f03a6028410189c1137638f44d688ff004e007401180170836107437983cf136518760e980a1033e080c4e088ff0792250a1e7d24b0c390c067258e571235067e0e982031c9e067a0f0c5591c99067e05088ff1c7a26b40e980c30046005c20d841d128626ac0578097137619047d9844d13661bb462a40a183a602840618023033e085c6b992710e6621ea0cfc1d30406225a050c1e103a6080c4a18e3d135a16b42dd89bb014226ac3298641083615844d986f91286057c4d5844d05d6433c20b841b21ca106487b80d3004616ec147908305123cf41cd805300660f3c03387810fc102860e98203137607844c085ad0b762704328889703a6080c71e89ad128618fc11687490cba0fbc2bf80d3082e106420d841d06020a9c1df898f0de626cc37080a10a5e26ac226819f21ee439423e880b1e7a210c01986b3060d0c060e982031c7a26b401185bb08361074867889f0512491c39983011135227e71e81d3040626b4013801d0046005c20d841d0de638fc4d9489b9c8626ca44bc7a91285224e1ed927083c3008c2dd81e10dbf0f6c14440a1883602844d541e183a6080c92389bb128616b42dd8c371382194431f80ed082e10743518339093e26ba0e9c89f03a6078436f488f87ae381236fc6df11260f7c44788eb23a20e1417b88c49127245c17888f4911f0f7c1c391d08f370d5411441e1913e074c3cd81e0907f18643ed47d983b20df40928d0506bd141620c841d0afa15fc46d8e2913c1078636f81c31c7a16fc2d685bb0b6a106420e81e1129625842bf80b70fb2212c49c83ef04222fe495f8835107e1ddc464811d023e49944a787290a0920fe20d841d0292051c4a986f312791f6636f81e112420bdc4ad41e18dbe057c0118017014e14bc3ec82f10b5a16ec328809102be106c20e8a19079220fc50386f303c2268c50686e31bca0a4c258483f838605240b886e9106e20fc475927314191f660af8023002e029c90985ad0b761944011841b083a290c14486f30fb2207e0af85708f37227c0e986df1cd630543af801d0b6a0f841b984090452069c3cd82ce8dbf207c4588765111e1b7c445488fa34e223c1f088ba911f008c00b815f014e224c8d385ad0b761be432883d503c31d940f080230b7628ac14492131485207e45a89291116071c29787550b1620dc374888f116e1d8c44988971136207c1da8870903f107420d86f3115e0524297881e912f14bc44b488f9126223c44d87550a5e24a444581c70b1620dc37488979cde19aa447c7550a5e24a444581c71c7a229c2c5883d0cba15fc4498b6505d6223c4258d49112d2d9620e841b0de622bc3708b651175207e40f8e6f812e228a5b2cd29110d24a66448929116d074e44f81d316ca1c7c4434b6596ca22da735c3e11a9d2d9658588b11253142c4568e2d110d074e44f81d31251216642c8a0f0eaa285242cc74f0ea228320e9c1d3082e10743ebc11909d1074e1f1885903a600742da87d7045245f473247d783a6008c2dd87d722f6100c39583d71cd51f5e01187d7035e074c2dd86df07be2d9439591131cd70a24165479b8f36044a42cc1d307c62164732c5bf0b5a1ab2494c89f0046005c05489289caf395c5084e598e4e102272bc537141539561c491a88f370ba43cd46ed804616ec39986ed051244e2494c9291c9f16b42dd86529c9b106c20e8598928f1b8c6f249299c9a105c20d888512520ba44a34e4d882e106c7268e4f0b5a16ec60a86569c9f22144ea4e4d9c9a16b42dd8653082e106c4428c1513b139362d685bb082e106c37c8651110a0bc44a34e4b9c96150c2a78a049c97244c29a89109c8f391c2a9854f13e1391e485854712253916926929510bd227e4dd889f05e2250a2adc55b1c45390e013801d0046005c71fc44d0c3938f633484190836033c2474e3b835a06940c84e358d722ff2716c419083a38a609384fe9c47054c9584e139c26242a70ac417083622144e44e139c2a27c4709815313de05442d680230b7627cc4e4894d0ca60a24320853321aa0a3c8434e1593e625341778e149c3726bc17c89f29c2b469c4d74e139c02237a707c0cf226d381688992209c03073c086819082c30c2c0b04dfd88d227226fcc37f0809376e1bf86bb06be06948be414d829a04240c84b919bb63b72179cb9105e628e260dcc2d18360bbc5f445238e86148c3414df58bba31f26f8c1dd22f91a0e34184ba9bdf0df48fe4ded838e14dc40a4bcf8a6615342a28bce9bcb153c0e392529bc337847ac80392071378601b803f1f39377e314862b0e852aee55d81429807142c6014ddd870e2dfa6ebd1a50ca936ee6dd84089bab174c7274abb999e03b46b941c983922aea682c72922f531f68e385c50c5e44e25efc80305d633725d9c6290c5e491a499c93317be2ecc1e38d0497bf0ee45ef4175a55e05d463e44019a2610043a14dd184fe19949234c7da27a0b2a63bc4d11b252a3e33f84ba950f31dc63e903f0b9240f234cc68d0d321712324c7630c9121864308a8f150e37926e6d2af2279337666e8aca987f14342838c3e9b8f130c7da4dc38bf61ae421f415782ae15c26dfc2cf123b013c48e4da58c5e36926ddc1a7059d117e1ef91d0818b) (ReplayFast.packedGroup 6 0x106c1688b9104e6125c24888a7115e04542268fdc8427125c45541639392009c00e8023002e158c30289d9022a0f1c10981d3063a46a205ec0730a36142c28480370a5e27c447488130aba13c422a814902c6024c45881d7092633ac4f280bd12e913c6278882d08d20daa2aec50b13a51466370885b0e0221d407e87e301c2146228dc07306960d3c4fd850d0ea227b40af852f083610743548a030ae21bcc4cd83c107421b8c405434f919e27fc17282f9014225c2039c34b006e01cc45b8a01069e27b42b18557139a280c4fc855d0a36278492589fe8a3738f424a851b12e115761e38942869f0d3c4ae8942869f105c1a7855d211e0c9c7e9495d878e1a7450148cf892e22b245bc073006e233c4ae896103a625a445b496b928204f24b4c3c70772057c44bc41b083a1a7444b89a6916f074c1e3841b083a286c4fa81e113ae2824248849b092e27a445b844d01263eb24b0d1a907120e1c477495d919e01cc01b856312ba02840e991a90eca0e244be919f142a0b9445b495d897e0f1c4ec8455092e024c45d48cf806e13c4416836b08d2233c4adc6a313ad216e20c841d10b5250e72a81d2919f0dac2ae8dfd09e1216e7ea84ed1fad157620e885a80e70d2c01b841d00e6157440a84f1105a0dac23489c910b70d3c2619093064e3f5a40ac15f0836107442d89f511be31340e983b9102a265a42dc15f083610742838a0f11d231340e983b9102a267a2aec15f0a5e16fc2d685bb0b6a106c20e89ed140227ec4708c4d03a615741dc899b102b1bcc2b6455d8b7616d42d685bf11c231340e98759069e15744fc81491bd915760e3841b083a1bcc4cd814710290d3e20b841d098a13448604073869614bc20d841d069e01cc4fd89f90de615744cd8a030dc60e843a583c110171f5442d4073869e12fc01b881300e620b422ac0230b76105c20e845509da3d6c7cf827307860a5405082871ee5115601185bb082e10647cd8f5704e60a541e1880b1ee101ce22a80728c47437c27690d888ab059425f84170832188c27684e51f8611547ed4623897e13940b28417083a3f7c7e28455855a09ca039c1c7097e14bc278807306d600e423484230fe21ff422a8d3d0c46494c4eb869b13b10dae20b8419083a0daa409c4170832106c20e8a050de615744cf89d314220f04278882d08d20dae86084ed21790d3e1a7836b13ca38f44ba849311620b94506436b806e0d2c2888149069e0dac467881291b3124c4bc48cf8a22057c63c482d883210747c784ed1f25204e4f484931c7a22dc170897c86d7071c0af80a103a6204c41688ef12fa27a424981d907e20dac05a88cf23c215c2467c36506fa359c4c5482d989a233446d849306d60b944754813814225c44f084930a3722b417289fe86d722dc6268886869f14440af834b006e14bc2b8834f141e27ec4e9836b03a63134474436b889a13c42df85ad0b7616d41b544f18832106c20e90c709da432a1a7c149038e13c41a7869b13ad0d3e0e38149069e074c28d8c4d017a28021a7c44d038e05243ac858b106a20ac1a788110905146e05081d3189a25f2241c51b0a2e1c8c276848289e316fc013801d0b5a008c2dd85b5002e2384302844d017a233405087590b16236441a8723102220ac24184ed0a2d02f622683f11a66198c05e8813168a20b42788516869f1a6c500434b9c6a38b447780370832107471684ff034a06b41a588cf0a1a237c1a792e7117d0d3e297815f069d233e01b834b108b38b4474434b97fa1abc20c841d04e238d4716872909fe06943cb811d118a0d2c3e683ef036a106c39c848f035a1cc429685bf0b5a250c46786ad0aca2444483891b0af61b843a388450cba245a4a9ce2d1295233e71688cf1297009c00e8023002e18124a1c5631279233e5fe87290832107427f81a50d5e09c471a8e2d0f2e0474462834b0f9e1f8c0da841b0e72123c0d687310a5a14bc47288f111b611348ce48c5883210747168271119d1e5e1b288c486d70f0c5fc434f8832107427f81b508362ff439c848f035a1cc4296811d0d5e38b471a827109d6009c00e8023002e239446788ef11b622fc4748605038e05243a8844d0b16257441c88350e461f344088ce1069e34cc241836b0f2d24f620c841d09fe06d420d8bfd0e72123c0d687310a5a04747168e3504e2009c00e8023002e24f447288cf11de236c1f7850d11d2491424b88eb117e1814443865d029211340e180b7168924f671688de88531bcc4cb416f88361074904816f0647266c37989f882df07140a4816e8427106420e8fd109da3f3a01bc93d06720cb41918417083a250c21484ed042640547bd8fcd211600dc6878b470f162074252859704863d0a109c9430426252c7e58da31f7d252e20d80e112963d3c80c8b47235a29e24a5c5d3177910a620b84190836427484b90171f9e3df410985d3085246b45a34943882e107484c901b1b46423249ec41d127a130c268833906463f4249ec417083a0ce41918fcd098a426249cc6bb06b924a6071839d061244b48da48ff82a20eaa462c40711a5227e20e84171137045427448978de615ca43dc763233d210e38f81d29017028414347e18ec61012376c5cf1ced1876050896a89eb197c32e84ef92d638f44e241d383a626ea1e7c10d0319074e050896905b2250a0cfc84709de))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9d43f389e3081a2772405d2450126025447a47e7817209d422689ef0a121a7450447e38afa275445189d1120627244e281c30292142405b89d7242226141f7811f0f3a20c4581899305f2074c1ec8c4c8eef13b47cd466393d618f44f34623882e106420d841d0c45187623a846704e9115620b8419083a43ac27690dc881b126c7cf871908ce371a0a5c3eb07e21872071c14b01c6279a0a5c14b115e22d445d844d0c7a058a0a5c14b089a058c13a8093122e18f448d42758832106c20e8fa709da3eb20a5c14b140d07a60a4844d1b962d120b7c4970922009c00e8023002e106c20e88870c0a236c0b788df03d249140f088bf11ca024c24d844d1f5907a646f801d002e009c011860511d613ac20b841d11e20b4422a863d0236127a0b7c01d002e009c011860511d6106c2b285630aae22fc47882d111ca024c31e8e948177275c50d82d1142a18f42488163089a27a205cc16f1c5a252c20c816f17fa1ce420d841d09fe06d424781ad0e6214b446283ef023a38b471a80370a5e02ec0f480b90cc507a67168e350fc502ee0b780bb03d22ff43948419083a13fc39c841b036a123c0d687310a5a23141f786af092e09d48b28911120e245c48d888b0af611343a4865d0dc202dc4238819249909d671a8e6483d338b492288be817705bc01b82ff0175052e17282f9014225ca071c8a705ca0be4050896c817710645fe87390836107427f81b5091e06b4398852d118a0fbc3578e2d1c6a14bc47788e511b623ac3a7865d029623441d783b524961c7447840b983d2103420b841b11d223bc47288db0a0a1d440e38149089a35ac6f0883510561ddc28b80b90176038c13a8cfa8fc723a43a9c50d11dd198e20c8bfd0e72106c20e84ff036a123c0d687310a5a23141f7811d0d5e38b471a852f11d222fc46f88ef11ca236c28287510ad2113447886e1170a1f3c4238663119a02841b48d2082df05bc1a789fa82df05bc4f687478b7e16b42dd85b50a1a238450088430e031f6c30c834b93fe0bd4496416f8a5e16fc2d685bb0b6a05bc1da871d14061a8c5008747069627ec4708561121e157c4fc86e107be102c0e9892d039a0db437b456193f6280c297841b083a071c40f86f31336273437192530c7a27fa1a5ca030e8e0ed429785650aae243c4e689f90dc2052418188ad0386024c6b64303939a280c4ff924b092a27820b7c16f03a600dc17f85bf0b5a16ec2da88e1051704541c3833c82df2734039890f0d4628043548a03078e071425f80370a5e106c20e816f13f21bcc2ab899b13f61b8c92a894e82df0f1c0e2875305fe05bc10f836510ee03d419e416f82920f1c0e2841708361fac3f3879910aa05bc0b892bd01be0a2c657429f8d52280a039c5bf0b5a16ec2da8560806f16fc2d685bb0b6a00dc1a58073053e243c181856191c2073c08791b703190c0e2b08a030606399464481d3079f0f144a743038ac216fc2d686ad0b7e16b42dd85b511c231340e989cd13da0f3c181855b13f211344f08e3d092a22521e7c417083610743804303839e158418183ce8ac315a42b089ec8e03432c26190be8ac349144fd850d0d3a280214fc073069600dc0b2829f0ac21c04481856913b11c0603980370696059414f85610e02244c351850b12311c0601b80730696059414f856112961c0437c84bf0fc6256a380c561120614bc0e7855f021e274c4e8818d0e961b840a887011326459c437456193a6141c4e4455d8a12283a28dc8df0a0e23a2241ca110a0e27da14fc037069601cc0b2841b083a13c4241829f097e141c284856b141e284447486f3189a15744cf429f890600dc039834b02ca13c414f87e30ac227dc28d89f48ac300dc1a5807302ca13c414f84830fc61a8c4778a1b021e073c0c681ad02a204e42b089a48fc7142c47489f11422043c0e7818d035a054409c899f0ac30e1c2aec3bb03a5120e01b80730696059414f85690906142428589f08907106c01b80730696059414f85610ad214bc2418507141e2814474849b189a157422689e51c7a23622aec4170836107484f90df09a20c9c7f3448393ea27c44f788df189a108e0e981cd13e6468441a88111056108c2ae89dd249e120a2aece3d092629c2211c44d13ba38f4249896f05ca22aa14fc9130a0e142c48586a3123105960b2829f248a242c45f85091232125c626888b122e0be40e9429f82ca105c20d841d053e246c4fb855b1416276424d82d1092227ac22690df1f5a11d40b1429f82ca1574284890b0ab627bc4e482d1053e1244211455d8aba252c4eb89030d03076c1c7810d0d023f222aec1650b7e16b435684f102ca106c20e8455117e15cc62686f303a60eec47d451b91be31340e983c5129911562ad8417083a1244168829f084627bc4728a070c7a043424f4423882e107422689dd13ce126c31e8fb508d243aa14fc417083610740b1863d053e3eb423a90de82c7106420d841d02c5059620c841b083a15942b185571206244448d8491122e0b44483863d089a058e87f84ed21ed02f61c391a880e701cc28d8509006e058c27889c900e6146c2848037105a0dac01c84f108461fec3c980bd0a5e009c00e8023002e158c2ab860513b227443a38149022a14620b1c0bd00e6146c284803708aa05940b18093012e084c2b185570aba125c443455d882e) (ReplayFast.packedGroup 6 0x20dc34e81c7234228620a5c537038e1d2c43b4101817a1a740e380b90a0e162424189f3162a272205ec0b90a0e00dc00e86a3071e27bc8d892b0817300dc00e8417083a02e444d89ec817300dc00e85bf0b5a12fc3a389fb03b6164454b875d0d5901ce01b801d082e107471180bd00e62afc05c89f913da27ec29881011fd63f8426290e68203043401b40b9821a007455f8e23082e107405c85071fd6281424d8fdf099e439a05cc01d017a057c70983e5017a272400e8e2313de2afc4f884830a6a108c3b1810080e700dc05e801d0172078403989f104262c2c70d407383c200742df85ad0a1201cc50740bd803a105c20e810f09d102e601b801d0b7e16b40cf89fb00e747dc3564037806e23a400e8b0b03a6125c47582f9110d00de05e816f0d46059200ec0b9029601cc00e8037141a058c507850913e21f6c205831a82c720fc497871f07d500de0a580730a0e142c01b89f30d46285201bc01d0fb600dc41f871f03a61ea417a8920806f052c039801d0636102c0f0402784520b3a00ec0b9004e0074011801711d6058c24988db0c0a00dc464416391d6221c17284991c7a233201bc0b9029601cc28d80370b5a008c2dd80170c8202bc32981630abe113447241658a1623ba05cc0b9006e16fc2d68023002e125c19180a8817300dc011801702ca159405c416582ca052c03980370046005c24b80a90316061c2ad924509220a7c4f988df189a20fc0e982f512550a7e1688417083a127c331829f141618f4503429f8836107424d844d0c4613447f34165806e0a7c0b281871ab6252a14fc165029601cc2b289d70a1227220a5c5bf0b5a38d414f814b0647159492286ac8297106420e84ff034a38b41388bfd0e5238d401b829f03161e5c0da811d0d5e231429787db0812216430081d3029634843e787cb107a21943658a0f1682162a0a5cbfd0e5200dc14f818b0832107427f81a504e238d47168731083606b4296840903a6008c3ed860110b2393c3cb81870d5e14bc2dd8417050e4b5c1a581cd0b160c8c41c8837093e219c42a88df0d96052c2b48a1a869725d41718a0c8647066c15488c880e70a7c01b818700e6074c2df85ad0b7616d44708303870e04ea14fc4af006d059601b8023002e02e624b80a880e716ec2da85ad0b7e23841a789fb00e61c040cf407393f61d640e6852f083610743518a010d52102c501892d06da01cc48783c70dee1b8c370832280e70db43ac81cd0a5e157c4fc86e1079e1bda01cc679125100de2df85ad0b7616d401c858902ca02e418180370a162384039890f053e1be42b083c71bba074a039c039006e142c18180b902ca01ca01bc0b9006e0d2c4778115066204ea1f4c1cf23e606321a5c6a301710c0e5fe87310836107420c84ff035a14b401c8165034a02e42c492e704eb1aa42b840b9807202e40f0819f1c5a1d4c46f41e18a0e142c4fa419f93da143450040b9807238d405c80bd8b1216fc2d685bb0b6a146c47040b982ca31340e986c5007216246ad810d0fb6186405c85071216205427889c8817338d41a54039817200e44e981e1017200e405e819f13f5078605c8039017a27ec4e9871908a902f605c8845007315942b18557007205940f08e2d017a243c50189f903a60f1c18188ad05f227fa0f0c0370d460cc40b291a90072158c2d685bb082e106420d841d02de09c446989530c9e10c20b7c5bf0b5a16ec2da88e082cb0cdc01b4039806e0cdc0b784eb0aae158c25f852f02ca07841b584f1105a27644e88039029202f40e9874d022a2c6428c41e189d605940b781db033e27641e381d30eca0e1c20340b9881a13bc27a80b907d22724278842903c227bc10984910126277422682748853057c20d841d13ee15cc1e0842887d313d427785ad0b7627241f48454817313d427785ad0b76242c92280b9139113d627784eb006e0cdc0b284ef0a1216fc27a89d7160a115227ac037066e13bc0b784f50d3a130c268833b083610747f38f4910b611a405d89d889eb13bc0b78037066e31340e9815f06d602ec1dc889689df13bc716834e89df13bc71a834e89df23bc2df8027003a16b401185bb0b6a005c20c841b083a23845fe84ff118a1abc3988739035a06d41f788eb092e14b4247874f110e239446d85050c0a113405b865d249a205c39286e1127a23c2206c40d108a27ea206c9f1006e146c2848a0f0676356a1f5c2f503a50bfe1cb813a8173195c22a4037806e02e422a85ad0b762f0a0cfc2d108a9052e37e86e30dc2267205dc3b5078e31340e940a187d60fc40508974816b197432f89e51c7a25d201bc0370172274c283850b12b6272201bc0b9081a0b4422a814b081a02e40b782d108aa276401b82ff092e228c4ea84f50e9213bc4e886e1016a15f429780bb1392159448181c3029233cc0cf40bb881a02e40b782d108aa276401b82ff092e228c4ea84f50e9213bc4e886e10afa14bc25f85090ae602ec9088681130a0ed4359920f238113be05a857d0836107437985570ab6264c4e4890307da051c37185090386275c90892a7130902d605b80b509dd115620b8419083a115430e862308de1ddc7cf44558832107422a816308d23ed42768faa881b02e40b78497006e0bfc297924503c2158c24887e3081a202c45788a7089a188c23a871902c5103605c8417083a)) (q (ReplayFast.packedGroup 6 0x7c40f780b32402268413c82e31319005603880b301d6005401283e305c624fa075c21300e300540f881ef016648041f180708043005405983e3004a0adc16e83cb002a07c40f5810d0415005608e80eb0232008400a816511e503ae0f881ef0166480408c820d01d623f208ec4970239046611a81f103de02cc9008021002a083408c8891023e059208cc11d023212544a4894503e207bc0599201127600942d785bd0ca609c44a8854114ad04660598c25041a07c40f792010232263407581d2846b04748d3802505c208d2138c75d250908d606981f103de02cc900898d004200540538119127d08368d3811d823a0734147828d0469073601280b3039a22448d281e184e224fa0e6c0b3004a034c170888d182a24fa08ec0b3004a04748d28c151119047608e81a19246009208ec20d12aa0834145857903e207bc0599201004a0fc40f6893f11e603ac0e68759028e414c83582bb023a06843f583ff06ca0d040f08936851708340f881ef0166480449d420d83e207bc0599201041a0a640f881ef01664804012827905ae2262106c1ef03d608341de9003184a05ba13cd1a50165083601282d9122904661de81d281670094106811904da02cc0f782db051641ea08cc279041a046414cc02505aa2632145c1ef03d60834059802504da0a94801427984f207c40f783ab02a2309213cc0b303a60832059c279041a04640f881ef078a0f2405988ff11f909e6106802502320b544df420d841a0094138c2e312b108d601281eb03da07bc80182b91fe9083608c893e84170e2c19e41e98cf2335c1054119823207a410688c68233084c08c802512620b4c4ac4119823207743ef421385b2009208cc21303d607c419e81e91ac2046410682350b5e00842de81ef002a194405388c705320f2445e4213870a084a11ac8b9142e0b940124213911a00920b2c0a703a500960b281ed03de098401241e9991207a2106c1f103d634a41458d6083d307c40f58389189a0cf43518d5483c307c40f683630b8216bc2de85b723fa24e44734055824e01b2012c16500aa009424c411d83e207b408e8345126e0dd41ad417587ca380208fc89d11320ee444440eb81d623cc1dc893a81d70edc1e188f8816724fc4df83bf131901c64ac89b9076e268202ac0cf0cd209e2012c16517ce1a243958055004a48c40f5856705b6346c2ca402582ca07b4010817502ca1a240f681ef0592069c395859102ca2f9c34481ed255e07bc16480b3034e1ce4322805500e206bc39981b50a5e07c40f783b303d607b44e18901132222844c1857f028e070c01289cb0a0611145248263124d00960f881ef076626441f689c70b820094275811f09721e7429688311606273a038c72b0b222c4c0f5856305b6165202ac1ef03da05941648689034e1cac5f381eb03c22c4c2c880550ac601c202ac16517ce07b40f786890e560b240d381e10b222c4c0f580550ab201c616d8c3c80ab05945f381ef0d1217040f08b13004a07ac25d8071148601544a840718b5e16f432940558af600542d7842d02ca2f9c0f692af03de1a243958733059206bc0d385c1056607c41d981e10b2214bc58987390c8a06d4059865b0b6e14048c5820d03d2126c02a844d130e22944ca890507de047c0e181470f3e2c0a02ac1eb03da07bc6f08fad2102410c83490f3052201c4117805501d507a65898909115226244ed80930386047c0f4420d933224344fe89df0dca113472241e18e5648c40f581ef0ace0b6c68d8c3c82cb05944b3893505de25da0e9c1eb03de05bc0cfcf530522400a0b7c28d05463db20b2c8cb03e207b40b28def12c5059638f838703a623dc0b289651a5225fc371897b12ee1d3c0b781eb0b5e16f40f689350ca218fc37f886f0faa0e840cf8ffd068240a20cfc16f12f60e1c4bb874f02ca2594694897f0dc624d431f86ff10de1f540cf81d383e207ac08683df0679067e49a816512ca23dc146929682df05944b28935077e0ef44bf83e311ed05960f881ef07aa0eac0d18e590759058e6e6826082970ebc1d586350c8d04061c2845e81c730ec25e40bd8bda173411a860a817700f491340b98d3a15aa05ac763080a0c7c6ed40a18ec22cd2039d0ab1f1100de40e8cfa80471d7441d401d8186314200bc4170832106c20e801d002e09c45fe84ff1c6a38b43948731034a1644292802311be13a401b86a906720cec199830100e61e5c85290ad080e40942e981d3078a0832039c0171c5a23c201bc41d003a105c00b8e2d00461f5c46f40238046005c7168e350ea5008e20c841d002e13fc0d2801d17fa1ca42c88844802f005c351801d006e005c69880bd00e627c405c8a111c8e283405a80a10e92068c01192b1140902e634e80168143007401b80171a6202f405a89f100e6244c05c841d1c8e02ec3a48023140a4ac40d68d8306d6130c8684023817a007401b80171a62028403989130172106420e849b108213cc87c4017817201cc01b801d0046005c20d841d0202052c0ed859123ee125c248872701520b4429280e31c2a14244eb414b806e040405e80b90aba27c2080c01d113d02f605c8037003a105c20e85070a1602f444d89f4817b02e42838073017a1a8c48540bd8b1200dc05e80bb0d3a02e43518482817b02f400e841d082e040427480f5029614dc0a488730dd2) (ReplayFast.packedGroup 6 0x1334025440f88a6006c0258851081e14142e58601048213c2207c4530036012c42884bf0a0a138c2078241096d143e3c183ca8a0b00f46c68da10c9630745a34501905e092a158c2b108ea050227dc86d09d113c604d84e303f606e42c085850356118c09b83cb15e2167a277c4c31ba913a60188051046601a226ec2bd088a38ba266c4a11b29130668684b7a3220f2a25aca2f145a142c519446d987e311222ece3709da12da22dc337080d113e227803d006635e2227cdff005e36520face3703ea379a1e9c03d166507a61ce81e8868f36046d082bd89da45820c7c20707a609046be4175807631ca00dc2bd0036063c0ba81b90b0216140d586a31a7e360c5a1418f82ea14bc0d581b30d522c441a341758a5e06cc0c7846d02ea117215ec2bd089e117400d858308da1a8c22d444f80360af42c2858116850af600d852f0366160c15e844f057a06e4608445b9ac6350a227c17508b50af6227801b0b06057c15e85370f56063c285869b1a7111b600d85810b06116c69b8d410a7634b222ec01b0b02161434e85e888b7116c2a385311a75116e69785351a55113e1a3801b09ba063c34d850b17910d1e00d85810b060d1c6a08d370a862f1a1a3c2bd179614d45e242bd8a6e153c69d418f8036160c27480e981d2152461740e9978a14c45e040758b7216ac329401b837216042c281ab0b0e063c00d82bd00ea117475e8eeb08e6373c24c844501a63b446ce805300661334074813700ca1e0c3fd8b791c6647e432a86190d521152074c18f057a01d400d845d1dd617541a380e90b72194a1a3c2bd031e01d475e84731b9e006c2228ed10e5a16140d585831dc613b41a384dd0a66061465184091a2a0bbc6ac4347857a063c2c080751d7a006c2228ed11dc613b426685850b06355c6a6853f0d52357a15ec46500ea006c2228eb908d63b342ea85850b06194c2dc82bd096a3b0428984c0857b11ac23280751d9a0796354865480eb111c00dc18f0b02161c277846d08ca116c03a87f50932034c6ca809b04a61cfc0de85850b0e1124217921900360b3c02892cf1cda0ae41a38baf03ca38aa03ac45b031e13bc23680750136006c103873f037a16042c384990882034c6cc8dc900a2090416792cf1ce20d1c15c8e2f175e079637d84f10f6901d622d818f09de11b439f81bd0b0a160c03a8d7501f62d241038da1059e144c27692cf19aa0ae46c2407588b6063c277846d013603ec03a8b49005e09040f28053082616042c3849901a6019c3bd876b22620af45b5844f056e1da455e80e1259e0ae473c445b831e13bc232846b1d9a110422d8ede89e31e041e5445b837216140d5858310462d2409b8ef50f4618820c7c5830b0e1eec0c7845a89df16042c384ef08ba3af4775849901a636742788e7509e718bc5b144f18136294c22944ef89e213bc3178e750b7a16e42d485b109e620846e744f39b3a161c2c0849901a6026c0de81b90e5a16140d58017068e38cc62391f9026e195404c869d0ced13be04d8eeb08823674768866f04a613ba278c09b09e213d43378eea89e3367404d84f31c66093427884f58bbe194a279c09b0bce094c32984f189de110476844ef81363bac2e48053013607ec3048849109a1dac3c08789079613bc77144e380a2014c00d434780620a3441983470f4a138c00d44ef8f0a118a252c0530949138e898851c88bb11c42358ebc831f16c42c1858709c6461422e84ef00322ca48cc84ef0a5e06ac0d984e7031e13c470b8ef51bc63b7c27681670ce913c629781b30356063c0dc85810b0a11dc6e48dd309da04dc26e8b5889df13bc76684771b8913be23884731bc513a62c0858309d22f445e3853917ad13a62c08583101203ac69644dd8f5619d2265c76d15460eec55244bd865a35ea25dc3371ae112be35086910495129e57a850d15f9129627680e10a1e20a43b5881d1cb5126e07084cb0949125624a849b004a0b9424a449b804a0b6444844959166009416b8958842722141094487824204da241cadf19e22b9222acaf116722d4a02cc05d00b110a630a86110495108e3aa9248883b021c31b82868837081c8f385f501f50336066802888331a9c1254417839e06b40c6840d8146029409043ff82a6157c4d484dd0a510fc62ef916e8003000400480fc87df038425343ed80f6121a1f5c67f09b612e20f6c5f503da175c36986cd0cf618d412543cf8c1e164c30643cb805e01a21d0c5f71551005e00b8c7c86fb005c6fa436b802e1a621b1c01725650d3e00b868e8697005c6a94345802e1bba19ec0170d79002e00b800a8647005c8c1414f802e053a102c01704090c6e00b86b48603005c61542e1802e284a16dc01713610b4e00b8a9a85a3005c56242c9802e340a15dc01724e9041e00b81068567005c673429f802e471a14cc01725550a2e00b914084f3005c8cd4271802e449a090c017024109b600b86588053005c014424b802e1712046d13d011a18c467f423585460a947d2421383d616520b0c37902c108363b18df8841717ec27d41d386fa209a0e6c5cd049504a6091915e80c704a4031416580fa344a08fc017056e009490b411d8e961b7208cc54b0d8d03ae2a88cec816709346694071a4362f6a010c4d110d100560e6801503de0094010826d03d6400c2d785bd0ca6305a010c021004a))) (q (q (ReplayFast.packedGroup 6 0xafc1a0832521290afe028820f05ae0b54159c06b05660dba13cc279057e213442787810ef20cc48538f3300d60bb41b842bf84f233dc15f90a707160e141c68424857f09e41e78f3305e20bbc035837105671f443bf42798d920cc48534273a1ae43242f5827304f240dc19d8fd90662429c364860b109a1e042088f3284f3432486b827305460a347cc907b00fa09e44268781008a4324799803100a61f1213cc2a31f3201142f1827314ee0bc4799842d00620c1c26d84ed21a509ce116824719ee40da126c37505c107de06c816a80b317440fb401b803601620f6c01b03d9092600d83a08483006c6ef423f8036148a119c01b0d0508c600d8400842b006c2fc41fb80361e8203cc01b00f107d600d867a837f006c68c41bd8036348a0dcc01b169906ce00d8b8e8357006c671418f80361a120bac01b25b105ae00d82b281df006c07741398036452a07fc01b232d03ee00d82788173006c89d409f80361d0a04dc01b037d017e2368c3880972b1c5648507159500fe02f804300fa07bc6d980af01b2035c2498323243100de1e3819a803702e425b809b007e02e401b809f04622d5400d804b10a236842618b790fe21fec40e87930aee2d1c6c483271af1027e05c809b0036012c04f8d7501fe365463b82b101f635e207fc01b0942012a04fc0b90036012c3b88d9d013e49746ca409f8172026c00d804b18ee027c6bc846701f705ac6d540b98036012c42880370136092401880fb017212fc2708d9301fd02e601b8365037206ac09e801b009616042c28583017103fe76080ff09e237fa07dc03706ca06e40d5813d0036012c2c085850b0603ea07fc23d104a1f1a04dc03706ca04e400d804b037216042c281ab0b0604f404d8de701f7139405c409b8036012c42881391afa00dc07f80fb01362374715802f01ea38dc0fa80e1190608fc3c5859708ba189a07fc1391afa00bc01b8365037206ac09e801b009616142038e37098a2d1c3c6877d047a11742708b4a81f7006c0258e2b0b96320c4288e36806f093401b80ff037a04e46be86c50dae026c07d818f03f602f47308175109e00fc6bc87af036636520dec1b90b0216140d58c5d08a906ce09c8d7d0036012c92e8b091aea45246d540ff897e006c02584e509c235e46ca844f027235f400d804b10a236840708b7904e61fc43fd87c30f2606cc07f418f8272026c0c780fa8367006c02588511b420cb418e8d911b120ef433c8308806f09341a381b3097e00da0d9c01b009606e42c085850356160c22a8215026d00de126803706660d1c207858516ba0d1c20781390036012c120844f08a2006c02587350b0216140d988510d520cb418e82bf16e610541d781bd04662c7a120c01b09c2012a01bc01b009613841268347006e0ccc207850b0272006c025844f048211466f38e2b10a20c742638e3708ba07d45de878b0b961dac26e809a8483006c02587350b0216140d988510d520cb418e82bf16da10541d781bd163608ce66e83bf046609cc12040378036012c270840f0272006c0258333089e1144428831d1c6e07d471080370f15114600d804b0e6a1cb42c281ab03662144354832d063a2d7c1d78b17082a0eec2048b26882b3abc7588dfb0ba6320a207c1b90356394a120cec109da1f1a0dec5810b0a1cfc0de838504b609021f7c5ab0c350d1e1a3838d071e1b5c09c809b08a61a8c0c78ac6868f04e400d804b068e214436b83331c6e1314231434786660d1c46e8447057d0d1e36b8462849b0d1c6c681391c4a00c41f78e9b049a1dfc3c78407168e3a92203c01b10a2012a126c03109d21f24412824d1b3d0fbe00d804b0ba6320c4288ea4868f0d1c6fb42bf813603ec27d82be868f006c02584d91d4a04e471281b90e5a16042c281ab0e7604f41a384550db615bc74b84471d36130c00d804b04e60abc5588eaa868f006c272804a84830b3c33b4215821a15b209cc1390036012c19881b90b0216140d58583027a02e605c84548273085404d801b0096214419884e509c2113c09c8d8d1af236546d08b4704821e2c103876b068e11146cc41398036012c27084e5089e12fc42883310b06161c09c8ea51d3637dc20a80e101fa2ef43c5878f0b36165c2e7881d0fee126c1f78eab0fde13b43d987c91d42014422887688273006c02584e109ca113c25f88510272382c7608407047a318c1278410880f006c02588510b02160c3bf87830f1e1fec0028d0d02be173c2b887191de904e610a809b0036012c27084e5089e04e411fc23d0ef61dfc3b5878f057a2d1c2228e0282730cc400d804b09ca13842278215047e12fc2c28587027209043bd87831bd61dac3fd9219084e380c2c984ed1fe104e60d581b90036012c2728139047e16142c382411bd64864701882509da101c3518b5c880f1cb42c281ab06da116c5934241897e026c0708bbd0b9e06ac0dc801b0096139409c872d0e761a8c3548337064a101c1af887f04b21954731423f8036012c27084e5097e37fc5a3878b0f1a20743be823d0f8e15dc1928e84842b006c02588510662180422986fb188e103c12084e11d36113c6ca8ec1168e08fc271821484830cc43008c470df6103c266801b009621441208bcd1d81090622982410c021bec271802f00d213c63bf878f168d133619886010df6311c20784b78036) (ReplayFast.packedGroup 6 0x111c815846706a50d460418ccb00ee185c0f392cf06a20a3c223865508a245c41a9900908ca1c64806435399a20bbc16c8cc286a3020c22780770c2e079c96780a704b608b40698f111fea400c02882b9088e1114228902d00663a4a0f3c435033d065e0228db280ef020c03b8dad014e079c14782a92022390478b90510c8e01f414185b106f6469c0cb80d701b2124c8d2835101a60a3c04182a9202236b432386350b5216c420e904904a601f414180a706a63ff41c082d918d230045ff8c0d180e40fc22683c90a9601142168c0516ee157c827438184a60aa46d68c31185a312c059844d079240fc6208b87008a0ffc216437b810601dc6d681e7051e0aa480886470b6201f41418e41014e332c131866101b20dd414241e7810601dc6d680a71c4e40d478890370cde094c14990030c8e01f414185b103ce065c06c91a51b7a0d46131837b050b08ac0df815125bd079e04180771b5a40dc14990030c8e16a420e902f206a19bc7888ccb04c61984069838119a240b4233846b0b4a40ac819802f245e3f0203bc285259e113c0698083014e035c06c8425199601d41168263040e023c03b828f201e3c34208900703ce01142ef921f0ca612fc315848b09b6402c3c484ed10020c1c3b9802f19f63ef41a88ffe83cf0a1405384251996098c208844880ef0a142128ccb04c6081c047822d089e124c59e807501b2035c96780d30106029c81a8f11200640bc0f3841300ee0e04816845b205601142ef921f0ca612fc315848b09b640c43c484ed10020c1c3b9802f19f63f04809835181720d4418a445b80a6172c01983071c92019c27584bf0ef61da406e849d097240c21c0cccb0702029a142c083033e4b34040844f01b6077432a8ccb050a098a0cfc19f051e0a9c7a642858106029c966862f086a006414285a70c0e255a228d02b051e4012059c0510bda094c01985cb0165113e0538a85032f0e147034083814e020c1c280a70106065c22783f3054a0a34150842520f621e432385b10b5218d407f861a889f0a8c15282a102de3e642ea8b8b070a469470341978106029c1c28196884b375c20ac7870159065e04182a5051a0a840538197082a41ec79990d70c8e01f42e685b1050635bc06981dd01ae0d4c62c906286a70d4c113817525bd10566eb8e06832f0a8c15282a102de3e649668081032e35ba059c7b10c120b5c7084083854a0a3415080a7199608b4041825b0c2e111c2228a8501a602cc21292cf1e6643143458414884b3c7c829907100a210562e98c3281670a8c15282a1089e05ba041cccb054a0a84053808304c619840698415259e3ccc86b84110166432220ac661092e034c665822d051a0a8483c8f1f0b9a00c4208907300a617ac18380670f06213c3058a7705de0b642858cc8870338641c0808488231044665408399960a8c15282a1014e05bc7cc92cd0c5e0064041828504c6113c32a85a70c0e478a208c3751c310ace3648f96814f0acc20e80a7082a10440698451205e3c4421282690c2e10d49679037088e40ac23385cf10d510d621a8dac88a3104415980a7082a0a94151842504d2097c30b8de9089e4b3c06b8447218a117463b805b03ee3f62227c4351f31109621284118566381c208826904be185c3098a8523a2100c6a781a3171636b403e913f0506003c22844119c0e0acc05382a5054609a430b8a8523a2353c5c580ad1f310c4e323807d0b620c4c14142b3889e029c80182911ea6389c159841115ee09a412f861308c5104622780a720060a442088f52889f113c053828d1cd205bc159861308b62bdc12f846381b2035c22e81ad010a0d1c0df445d95ee118a22dc41102dd113e13482b2814f116c2278af7051e0a8405382a71e9a117470e861304be036423181ad010a2f8c0df4463a2be021222ec26908b710942274453883608aa227c2a7051e0a840538f4d08232a148e880ac814f13cc05382b3884a381a053ccef00fa0a0c32385b108220a841548db107fa029c069825f1e2e113c007822b067e0aca227ccef0626030402d80d902ea02ba189c015005208ac0aa83130295029e2298cef00fa0a0c32385b105520a84720801504be113c50f845b014e04840a8914d039a0aea22dc00f008248f4115444f99de01f414186470b62068c0a58a1f039e44fc007844e88a733bc03e82830c8e16c48e88403227e068c007825f08a3052c227c30b0455104620882a1051e0aa4153900120524b3c7a8442595ee332a20ac4110486093c7884411a03e0a3415282a320da429c9678f80881f136c27f4407991a304a200c70d03550fde5228b6e879f09b427f43a1986e0f9a1a2c3450a550dc6127886a86df069c935434787ee049404d42e1820a044408f42bf83ae030c04d415984f6056493f913884ab177c00b41cd80b6015c04d41679fb23ccc86482550ef61e0c3be876b0ff61e9c0e6903702ce435415f90c50f12135486942bf9e66172c68641679e6609543c187fb02ce3e6415f90c509a6351215fc2550efa1e9c0e6903700861dec3b585e70f122f4c86941678a5e3ccc12a87830ff61dec3b580f506ca022c0b386b7032a431409d84cf0f122aac26d90d284ab014c12a83ca84f333dc116827921ae0964799906300a20afc3da878107960cec7ec42bf99ee08b413c90d71e660964831825d214e)) (q (ReplayFast.packedGroup 6 0x5401482890c6a05d434e815682eb22147dc852b01d100fe0618207011e005402180d902ea08640b18c35248e02bc0fb814f03222bb401f41758086030c103808f230e169c2d4804f186a491c0578289013a016c0ba403f840e023c00a8163248e00fc2244163809e058a0bfc5e1014d05f61e483bd1a4a475467a416381da1a4414f40ef95420ef458040bb84fa02ae00a82010a010276114814f04e2026a041cb2305de2cea03bc18302fa026a033c17f00ee005404e8e3900ce011405580c304c2215c167827d009e03b4333834f0859019e0bf8077013a38e404180bb00ce02b4055815f0082104c0778f111fea08e420440ef82fe01dc04e8e3900ce02ec05580411c1202b4957808307f20adc14782a9202240fc78b8ffd06f6414407781af034e0b140c884991b6e469c0ea858d14c608cc24f40ef859e1cac076861910e22c3a033c0bb00ee027404182b701a6058c03382a91e2240ac7fa902f00a208e41fd4067a07e3c5c7fe8051047200cc634806720a21dec89882df198d02ee04e817f00ee005405d80ad00ea19541f18ccf04c61754329862f051502ee0618bb3057902760bf808300ee0fe40cb80d30186027405d80ef1e2240dc149900303ee111c2208413206a40b401785a481df05fc02280770186034c04183f9051e0aa48088f1700fa02bc0e881f7088e11042099051208200bc129830709d613b482580ef07d502ee5d984f4813b01dc0cb80c301a605fc04183f905d20274788903720560a4c2e790030176036424981f7227a40bc23386ed06e21fec80f878303da40d43268137167507b6129806a8177173c0418f110c820bac3378df3206a014c222902c813b0ba403b81970186034c0bf808307f20adc14782a920223c5c81f82c30066027424b81f7082602ec222904100a601943bd87830ed61fec68685930b8e07b421b91fb09d6096c09d880281770aa481f8a8720a202ec12983c305fa1f043fc8d0c817740fc543905104a602ea0fbc0d907d9027604182e9055240fc78b803302fe0a3c808807d00ee065c06180d307f2005417582ed02be07440528493227a07dc20982a1088a410415184d1013a20940be877f039a1e3c01480dd01f10bb6175808305d20aa481f8f17006605fc147901100fa065c06980af041201042098493227a0a84222904105461344029809d104a39243bd85930ed610dc27584ed2096135c1a142a185d640fc54382a11a190ba603b819717662d8a0cbc17f00ee0ba402281970156486c0568c3509321cac027916508590ba60bf808300ee02b40af8411084a104c1ff844507020bb417882e9082a36cc015840905523c5c81f904109a2113c41244099e2240dc81585cf01750e0603b817f084a0ffc2228411082602b40af8083070210246d9802b086a0aa478b903f208213440298065089f1dfc3c78004886b40dc815864108ce190c238902f153211848194425815a01040c380ab1b6630d490d872b1dc10ffe2088a8702fe02b40af808308260ffc174842505523c5c05d903e884b2a1c788902b0177134468680bb0ff60024287441582fe02b40418077243612648d381d51a16341c8c28d1d089a40bc147900887ff10442098a8702fe02b40af8083081236cc015841505523c5c81f905104a613441ff8e48882b3c4481b902b206a1694337902d151633a4233902e8813104c0bf80ad010601dc90d84510932469c0ea8409230a02746db84d114c5104e0418fc705523f02208c17f015a01dc00a84150caa295403a8ccf186a086c055804108220b041be4411a43644e424c81af034e159c0c8440995160bbc53e43ff801202ea1c0ca8b05de0bac53e8a4b04b64742151c7ef054346440354273947a0f24544419f986e0b3a0bfc083033e13cc6d640bd80ce1dec89882df088a4322041c17f017a0a94150808304e6111c862427381a63ccc2e185d3088a3334864417f817a0a94150828d010641ec1518f9900ee0adc0bf9063045e3ccc22290c905be1ed43c084e882ff0fe41608f330b86111c86285d3088a432402980ad02fe13047ec40bd854a0a840418077056e435c13990630702030c16780ed0d8a36a4898884901790e0604182a5054209cc831807721ae0a3483d82a31f320adc0cb90c51e660dee05982f118d109ce1c082a505420a34041907b00ee0a8c7cc837b218a435c2e6844104e50dee16090d7048e0fe41bd43ed808207da1bdc0d900fa0ffc052837b03ef07dc1f681cc87ff02bc020837a87030a94150808305463e64146907b032e431403b82c121ae091c1fc80ad02fe0dee63b8fd882ff01f409c817f00b605aa1a8c5df0cad0af65bd82ce83cf123c24c416f8806353c0d38dbe810713cc04140a79766194a041c07701062ecc5bd924681070a840b780772436195424c9245015901de22780770106029c0f381dd08121b6415e8dad06a20a3c15490110c8e0e141fa435181060af46d680a700ee079c22781dd08121b640698f11206e0a4c801841d0c8e40bc1fa822d04b63fd4028844707f640aa15ec1e71bae113a0f3c44f01a601dc04180a7199608b412d861703ce0d441bd828f05523c5c8088ffd1c82107432380510b72111c22280d701b240fc820835300660274033877b0ed6458415e84eb209603bc26b84b886f70d4403b8083206e0a4c801841d205e) (ReplayFast.packedGroup 6 0x35cc033825d002e2ee4042401780ce00fc0ff8155001618640768d730c260974116820f002e2f6414580af088e01fc1a9800b032e0a9c028808b01a60a8c1268033054202f2153cf3305263c7a151d0710526431200bc03f00ce186400580ed1ae607fc0aa861317b2005c145c3b10dea02aa107c15524724b3c32a83dd002e111c32a807506a64b3c31c808b00160a2c150820f1e5a3cbc23287191e610a8603381f305b20b5415c8bbb19ea0ad483890750f7a11943cc866b092e347a107c0510412034c222820f0b461ed2107c2df041e428c19f8341062a4242145d05d20be119438c9060850b3ccc1558f0084f3010c8ca42739f2e02cc7c6420d851e0a9c7b18f771dfe02cc7b7420185520a9c7848fbb1ed23e94059c37b05b202ca0cbd0530526418a0accf650556418a0aacc5b1b5d053e82982911ec900fe00580fb04cd00d678f82911e01005e0a782ef1841002e033800b0bb609649058017041a47ea00bc067001609640aa400b8016005c01f80fb23a22c3a005c017006a00fc0338257001605620b3c727075d05668e8815707d2287a005c06703fe086401a8257002e474401f801502ae002c0e7823282af0cec0334017807e005c7038017006a00fc0ab91a700ce0e4c07d8d4f080610140cc81a70e561d8c1e491390392056404482b307920aac0488f33049e29444928a4e82b317845c54157802e055601f8b0e81f70cc403340bb8bfa1e6a050c33b05fd005e0338257006a00fc00b80a112be19842018be50346069439487270515028603382570142005c01f8660802f019c12b8035007e086c10c801712be022416080bb23a603ec8d38b7f17ca1d8c0aa8499226e110413c415585520a9c7dd86c9235503ee01a801712be019c10d8219058202ec8e982570112085c0aa815705563ccc19d80d502ce110407d4157806a019c12b8089007e3e640ab840b179a09ca0abc06702ae07b43518bcc82ab00fc01a8067042e005c12b808912be086c10c82c10176080400a8285032e09fc180869d03da041409d40bb82b202ec180401780ce095c00b80a19a9e195200bc219042e086c0338257006a00fc03381ff0402005403a86530caa005c31781a7018e033c0aa82db093207b444080a11b86307a077c0ef06010a2e19284bb06be36d2142c24b0d2a065a13cc08904e60aac79980d501f509ce1168f971f323c047c88f8d0b9219bc37687f30ede3542044c08905520a9c7c5419787fa09cc178893282ab065c14782a71ed503be5b380bb82aa02ea01ac03f00ce03bc8c385a70b52013c0568ccf23a20c646b78ccf06e6223c1148aaf00690936149907108ce41d2119c23305de1c12119ca2905e22cb20f6c3f705e22892077c067007e03bc05681010cc1063e103808f031e0d5c120824a83ab0bc416c8a3b079229d2077c043002a058c6dc403f80ce03bc01f85db04b2482c2fa80b119ee461c0078941044e47ec0bf916302c2257c8e981d503070b9c60d40899f020aac853403f807e060c0448ccb03ba469406d8655017e03041e8895e811300fc033825715ee02245e6840b0109022601f806704ae2bdc1a9818301de02244af841d03ab1a4c1558dd88113019c0c184930bc2194c317862d03aa36bc00a81ff0112036c05f81ec811300540d3808903db0934360888283ab060c03382570bc2194c6d785b1007e2bdc103808f037e075c04241979f020a448364183807e019c0c1803f00ce036424b80ef04ae2bdc0cb8441179a102c35181e504f239740ea8207011e0fdc4de807d0c8e0a0c2d8828483ab339433b416782ce435a0cbc06704ae03640218493040e023c00a8197043a220c360813100f20b220cbc03f1c32112201fc0ef00ce00fc249817f12be44f40cb806719ee05fc8b181d505563e5c7c68f911e02094c2338c1a83ab3ccc86b90c51f32433c12984691835065e03380ef007e124c0bf895f227a030c0698257042e497c8b18197179a1a8c13c82ab1f2e3e0433783f6832f03ec0abc2ab1f2e3e347c8866f08ce2cea07dcf3321ae429c8628f99219e11a42e5837081df019c15482a701de176c12c920b0bea02c48c3800f044e47ec1c1817f04060de47848f8b049e055a077c207011e019c07780fb032e2bdc0ee81d51b5e07320eac25706e6088a0cbcccb1282095c19d9203010905f608482d101b5053e0be82d9029d03ee077806701f6060e665918715ee169c1b9822481f7036406b80ef0926019c12b8af701f6060c051819702ee47d4042419780ce010c103808f002a026c090808483070d4c033804305520a3c96f80af062601ec03f89bd21060ff40be82d9198a2e9c0a7844d07921dd48ea8cd882fb05f45dd414f997e0ef45d340fb81de019c12b8af701b2035c0218497002a178432a86530b6203ec0518175029e1aa45e6921c82eb081c047809b04e206fa07dc0670086178432985b104de1954103808f002a4b7c057822b00f601e41a3813106b203ec33b40ef80ce05fc15382a9040e023c01f8fbb22c625046d78f09057e094c07783311f16055e1fe8ac081df030c03382a9007e036c0e88207011e25046d782bf09260a9c0bf828f1ef244f48b18fbb092e095c10d821704323e2c0778bcd017621f2077c2a900ce05fc1538f8b051e3de400a81ff01762d3c0778bb50d46055c6e884ae82af)))) (q (q (q (ReplayFast.packedGroup 6 0xe2c042402780b6009c1f0800a804f016c01e86490caa009c0769139036a069c923803d00b6002c1ef837322f61ca41af831f17e1018e0d382e1100d016e0138063056e00946678163248d00f60058063027e009c01e871f01da44e40be80c7036a076402d805702c2290a02bc00b02aa1d7c386805682c331c46bf405b87f2030c13081d700b6497a02bc3f9059644e402b824c82ab19c448e8d10827f002c0318027007a17641fc80c304c207748b1805b859a07ec007817b02a900f60318b0f004e018c15b802507f2002c061924704c20b34399804f001e016c14f803d074206cc0bd8da6807b00f40a88154807b0c441d9402782c2002c0cf80270fb20c840e9402782c2002c1ef8161033e1c7c03180ed0016009c19a817d07aa34d416781230452169c2d88af30161009e0b08273033e1c7c031802722c607240ec800b1a9600f43af871d23ee002c6a5870b1dfa094c03183f9041e0664286813f09ce46dc24c81b9255d0666031820c807b3bf4129916304d6066400588e307aa1d94110820e804f002c03e803d18e205940b0819f0e3e03b40ec806307f208d41eb817b155e16c42dc8d770d86027c1188a9506de009a11ac03d015908861c984b1046a09720cfc16100c6067c8b185d8841b112489292af0931067e0b0803d015a0f7c005403d84060582010c03d004105f6170832906dd05860318ccf0186058492f8063199e05840eb800b00fa067c05792df008a0104106880702f908360318ccf03ae030c1fc800b1ca20b3c3e984b2833f0adc012817b014a01420bec063224a01f40578045089105860318ccf018605846d3807d02c205f40318ccf0186224c005417d80fa018c6678161014a0adc01281d107f2030c005817b013609c477885b10dbd05860b0869d02f9060e892844882fb018c139817d04f2333c06180db03be060c2208ce517bd060e0be827300c6333c0b081830016124c89e871d110905f60b082b7004a002c0b292df033e08340de804f02f908360318ccf157601f4057804509261124031820d0015067e005816500fa018c66780c307f208843ad824d033d0886031800b157608a42d884c882c3088400583e70752018c66780c307f2036c4a081df050205840768767013e1b045ef428180c6333c061822101b6077c00583e704fa09cc15b802504f20a0c8928281059d0a0e1418cf708910a0e6678d4b1dfa094c4a0806d0d46012a13ccccf03060e6443f84ab19ee3404218422180160f9c1d483a704f609f41d28063199e030c1fc80af25be011413c80d901360a0c35d837906ba0884077428380c6333c1fc80ed15760d6404f84970ecd09e60318ccf01860adc0128279059e2aec140c667095d09e6031914e837b1d6c0de427391ae1c6c005425d946e12c4523424d883608a211ac2f11831083e52782f11885083689284bd243100661c5801884032e3435f824a83ff0cac00541ed866a0ca409d41d5a48e1cac7064197808636ca0bec68d053d05be38b809e80c7018c0b3c3370015056640182f10969055e5b482f1145d053e2868a6280ff2cdc177807e826b42cc152902281f708d474f40ef856e009413e84ae817b29347a282ab1f8d02ce36786d5013d0226196800a81033694165407f85e22a0a033c3a70135018e301800a80a30fe409082be806b0f245984019834e06d41708134802f199414f86eb0511002e00b806700320144005918f0022332c01a895f050e35bc43d83f4806b005c028800b199635bc57b91a507121452005c01900ce005c67b815900a20064033801719ee002c8ef80110069014600c80170016019c03f805100c6257c0408403080a069c9444081a31e004418c838901da0fd41678dbb051206bc0b3407f80ce002c00b801919ee01440ac806382de0c641c480ed059e0b2c6dd81af02ce3692028c00b002e019c00c8b0f002a030c167804f053e02c400892711b5e20ba00cc01700ce33dc8fc8043231e461c2d4800b0032191c028403f983230245c38c43023a312a00cc04f0b52005471c82cf06c60b2c14480c3061e44fc4478cce802f005c07d91d10016019c00a81ff00c600fc30c80ed003219840e8817d00c1006600a801902120d8a031c06703fe005c07d91d10016018c761866080c700fc30c80ed02ae005c07d91d1001600541698d73010900d6966803480c336bc6e04019802a0b3c1b181a725e9005e0778619002e019c12e8af7001603b420181a7059e353c03184050e4e068c62791a7015a00644af83b10c7201fc16b82f119be2ea4660894719b5006600b91a7189e019c077825d15ee353c20181a3080a1c9c005861901da069c16781a50c26018414180190179018630c80ed059e184c0448081088a018201ac20d029e00d4139829120f202cc838415980160804142815904e60aac86b80b3218903be00b800b070a099a05ec06704d60204044807f05ae0bc466f8ba9198212c466d407f80fe02ae16c8a2281130a040554081860233f41414051801601440cb82a7054602cc83c829321ad01fe51f8a7b15262a6408e8a7280c7075403182d719be0f245d44063947e0f2454c4051851e0aa482a90891e4602cc83f40178016019c01f825d0c26186400b866104f203b416780cb059602040d38067002a07fc16d830101de018c0f68088802f002c01f861901da) (ReplayFast.packedGroup 6 0x2c0138017009a175400c8e07161e00f403f803f06fe09bc02b403f80fe006400b800b004e013401e8b0f1c0e1d8c8bd81a722721c6c48e4019804e186401f807f009e03b400c9138809f009c02685d5001618640768085009e025c12d82cb01020f645c54097810a013c013861901da01fc89c81a722f61d7c32a804c80ff09cc026c04d0672002a026c04d00fe005c1818b0e8113069c906407f809a005c2ec404d804e1864026838b01120136026821101090136076803f002e009c026825b059e069c0da80c70196025c1c8886100fe005c24a81370a1a041c5314097810a0e14026c04d0113002c19c813a809b009c30b80890172290c0058097002e00fc1ea91d304be08642fa822d092a056459780ab0a1a058c19c8697049609fc0268443085609b4207404d817a005c24a80fb009a364c0148b9101ba0f4a05cc00b002e3adc04b40ab802e055a04bc085002e01fc43080170816053a044c00b007e009c12c808901da0b3c0d3917b0ebe031c165826b066a0dbc06581b51ca20f7c18f83d5060203cc00b809705e205ba04bca35143a28bc2588a268113009c0058335007e03b412c82cf06de021600b823280cf097c0ec83f322d246c40d4404f802e02aa01fc0170cc20e1400b866107e6009c00580ab03b204ec8b491b1066a06a412f4017804e002c01f8017007a013c0428cca809f0fcc5ea87630da2019a01ec5d50a2a47ec38a8abb07e6013a00bc017007e25046d7803d0112458c15f8ef28113005c01e8089007e009c0058ccb03ba2f5406d83290da202fc5218a810461022600b803f004e0fd404b81d701b6030c0444097804e00fc076809701860b3c04ec5d723f5025e013803f002e125c4a083f51996077406d8a5d1486176c30d843b17bd02260eb80170016036c52e8a4306520cd41b7404f809e1452042cbb31845005e044801680cf090461140518dea1bc4214404f880246ea025c1ab22f1005e01f80270016005c1f981dd1c1a2f5439583f50096013c06181d5059e30d414485f51a4e019a027c027007e005c02581dd0dce2f541fa8cab0a2a47248c4864701c60554127813b022a017a025c0170406009c00b803f17aa0fd465585152312191c0718155049e05f200bc03f004e002c0428017009617d4693915e809706847288e3900a2010409d4017810a030c1fc803f0342009c005804b03a2028c0bd80a5012e0b3c130804f002d012e042804b1766308c013404b810a030c01f81a1004e462424b844525be0274923826101c6055407686670cca08a4127834f19ca012a04ec0270016059403e809d0bea315c11480b9037a067a05cc0270bae186a04ec2cf10ae03bc55d40978bea073404e4085999600fe01f81ff012d00fe0428cab03ba00fc8b18097128219541f9800b066a0f5410a8a42807f025c042802700160cd401f839104be17d41018134812f02140b38097072249b204bc497010a0e1401380851182059c8b18e0d19561d143948941088a140c00583d507be02e400583df07aa17a404b811c82cf02140cc803f810a0e140428203010a0774013800b14c2059c12f85f50372028c0bd80a5007d06e60428e0d0e8a4724655808b00160f5408ec11d01720b6457c8aff15de071c2a7863f17b906ce2538af882df3b5c25688028173047416c8a9e810b02141c58085177202141c5816f010a075c00581b30082061419a825f040e023c0dc8219018605ac05c92470052013c14f83a100f646f20dcc0850016009c0d9833504be17d409a41b3827602120d4c5f5037d04d65f181d722be46c412f81b7037d029e1208652810b04d401385d5014e021209ac0270c3204d404280c301b6077c6d38027035203b46b9825b042e12ac55a83f705de2cac1fb82ef00160ed404180970c8215347dc81190e3a2cc20d4c2591ae6186407640ef8cce03ba0b1cb5105de214a09ac0270c32125c04280ed1ae6086410b802704b6096461a80c307f205bc11680d300160ed422380d901062cbc30b844502c604d40d482ef16d2200c0cd83230a9a2aca0d4cb2d165619042869029216231247954163965e002c076924702ca30d406183f902de009c1fb82ef16562ec42858b2706461aa40b1419f81de0f9a0b1c3e702c609f419e416f804a0b640b7417581460c8a08ecab3163a2bec5b4811d16e105be01282d51371038e071906f051a40a2071c2a50f7102be03c80ae8037006c21f40b5a43a08aa01fc0d702e900f60d481bb01b5009e071803f007a009c00583e106e619548e4816f1c0e108418b80b50fb2451c0ac416f86e6002c1ea83f303ba250470682150e52387c52140e3807a009c0718e07070a099c70c842108922f3420580aa81c700f400583e10caa0f5401f83f3004e07744a08215066e290a01fc03d00163adc071803d1be2002c19b803d01c60dcc0138421036200fa071c00b02de038a0ccc391027500fe01e91c900160f7c1ea83e1004e1084546803f05b2302c6018c0682df002c24b8337001600f41ef83d507c210840b740e39d6e00f2055ce9d05e202aa02fc0e300bd05f646a8acc82df009c00583b525be088c524803f05b22fec5bb8c07181a2ffc37181c724a9057602d807902b9058e0768767013d058620d81be82ab203c1528eb4827f1c3c0b7405b81b2035c04d403d80160cdc0138ccb04d2)) (q (ReplayFast.packedGroup 6 0x15e1bb838f00be006c24b80b1179a0e2c0eb8137236e031c0eb813702462e24058822300ad031e15b8025024a075c92f8165008a031a02fc0b10036495c06b8d5d0b5e017a00dc38b00360e3c186838706ee017c96f867d0419017e0eb81ea8037124c24b838b0162075c00d805f065604cc0888105002a02bc066405f86ee060c1c78b8900bd006e0eb832f026e006c4a085a7230d043e0a7817a820f041c2a485471745041e65a8553173902c6058810f1822058c196813a8163045408387ed070e02c41c581b325be453c106406580ca00cc72f4135826a11bc87141b3822a32ea026c04d0d2502c60ea80450366179c20580b0836706cc02381b3046d07560eb896b036704541c3838b03ae04dc0919257236e0d1c3df81b3059a08320d9c42b03ae04dc0f7848700fa25020d4c1a90ce505ee79c8f3508de3c0a05ec11318a21982042c1130cc20fe404f407f8caa0cc403f83850d2a1c6438387110bba125404285b10c5e08ac33081b302f50216042824b017a098a03fc1d50712333a027c04f00fd08e62868a6a83ab075466740ab801602aa0eac32d03a9088673e8c9e83ab469c1f981d50caa01d43838220816b08e405a4225844a2b1a11cca6f085908de2238268846b0c6c36d8611069d01a6004806883ef131425241e9852a07a20aec0d902b907c66f481f6831f07c40c742338bba0d2a04bc88304cd02162ea8613049501fe042809700fd08c63df801a845f31ec2f78c90837b18bc4ab927882b305640ad81bc84431d7c1b982208457126490d8660845344e4330401ba36e11245c4801a8443112424c848d08720882042c08500fd03a639480e881f72a348fd80fa844f10f41e74225959e14245644215888e098a064c4950882032424c420f8eba48ca0f5c941026e041408880cc83cf0cf494c41b3834e1642025c7070e22012a0c1c183149106c679080d51ee906ae38c91f68353094c1238f1282b3486c1828e0e80af292402f404f809e056402b418d835e069c0c6418197623b5c17181b282ff0de40c1411f823e44e2066c2d124bd032624780c9019905e609b80eb830205e404d4057809e03ac02b40f18eea03c41d683ab0d0e0d820acc0570a7215445eb413982a6149a074c7310e721cf4074413588d211d488240f384ca011a01ac03501e62a9201ac3c3006904be1338046823b002c2ce40f3878a2ada036c06d01e611cc23a90b881e73e2c2388f8880f301e4054406da16242b423b8f828033132c00c8b3107722c82023c04723921aaa023c06d008e1c7c09781d7070646c4079811c825f01b4023871f199d011e023806d0276002c5f98bf7022a14345f64121888a123a08ec165028503ce0f780890276497c8af8041018f01f4090409d83de010403e9111024204e2046c44503cd011e036813b042a011c2fa808d00da46c40ac8135199d011e036813b008e03ea046c06d0276085403681d9027a048c8b4813b008e19f407d406d80da002c04e808d0d46120c55c8a8d19ee201422480f3224a08ea046c09d00da002c613839f1572031c0ac8ccf15b62a3411d81eb19ee04bc0d8921d229e1124061817f095a12a427c8bab228e0c2c046843101b205d40ae409d80da002c55c8a8d013a0cdc57b409d95ce0bdc510406d801602740d4811d23120274222806d034a25048778cce823b0274005811d03531a8c241411d813a18440058445041e03ec55c409d8016309c0d5830d013a46242ed91fb0c3610ec0da8941035235ba04ec00b1572027407dc11d01f63b1a110c09f04921b0a032c03300c9085e2f291868423084459d420f99ca083a10ac33b1519084631f8b3e841f4494778806c8363451489284fd09fe17f4778412f8362088c6848225025e345a075c0eb17a106b60a48516833306b40cc420d8286044c6b9420b87b630a2100c00b11aa2b9a0e9c0a70ca901ce855807303a611947c241ff8e36353a0fdc113248e050a0dcc00b0371077631a8633016507561fa8c2283a742ac7c141bf80160e7a0ded21b23a6383a079cab901e62b620ddc00b090506e652f8be905ee32420d5c5b307dd06a614f82ce8343002c56d40a78bba1c4405340718bfe01c20cfc4330f15066e0058ab8833306940c6417d82ce09520bdc16706f905be2fd913282c7005420b415982b2058a02ec05d0415059e5f38494817b081c05e416587f207ea089c00b0225031e0638ab882c7023c11c8d8a82b308dc0474157802a0b420aacf2508ea3caa0a7c14f1e0a119c784414f88ea11a479e40e98402027a071cad915ca038c07441359a4e075c0e682bf044d047607d8f0f04723fca083c1d7100d03ee117824504863c62014c0a3014a00a206ec0dd15b103ce1b38ad481d303a40cd40ef8772303a076c7330e4103a6575854b15b5038e57583bb15ad037657583c7153902e66728c26815702ac05c8cb30a12329205cc0b90a0e32a2055cca101563272065c111020a00a2063cae906da2b6205ec08f083502e628680ab8a16326a04bcf5d05364032042c2ad052a3dd203fd0771f2a0a5c8194057809e34dc696853d178d013e5e780e8807b00f45be8545170100f62a489b4804f09b4138803c802f005c0138bad077e2efa026cdd908de446a01fd287015d00f62f986c2804f0edc1e28bb68033132c55b401787860f241de8cf88017) (ReplayFast.packedGroup 6 0x7cc0d480590f5a1e04069806b1e6d016e1578a6d2185011625f92e080770bec8744031a1360e6c184867921d2135c5478a6d02b500060058021001a119c0168f370062000c00285d10c3e07f43d287b70ed61ff401d80011fc6139402d811b06720c9c00d90c32136351c03e804520fa07a48744001807600842e8800d08ce00b479b803103fa1eb43c087a5000a01a42e88f37006207f43d687910f4a1ff43b587b703e64b8407090e909ae011406981a9000101a63fe876b0f6e0034233802d1e6e001401081f3097e1314874804501a606a4035404580ca000c30f80a91ad201bc03d807d06862a3c017907d09d6147c2c7827700f20adc09884f902c2436c8b09064807700842e8800d08ce00b479b803103fa00140c38fe31e6e00c43d6815f0f0209140348a7e80732b0c857402f8c3e15b4288810908ad00b692e8005801a11ac23390ed10460034233846b21da11bc7db8045154e12fc006846b1fde0034235802108de3edc79f82450ba200b401d91570f5a1e440558004805b034c092402180420034235846721da413422090fb1e7e2f340178fef005a136c883402d979a12fc016402f88d6119c41190ec804300342338021207a0034233846f1f460cdc861802f032e41f414e8331215e179405d86f90c7a0c9484d8039073a43a426b80f125a21f841fe8cf4817742bc0cb907d07fa02ec1ce8325213502ee8da80bb079902ae0af80ac805f119c2378fa300360cdc861802f0016085c080833101d642ba017c11300862c9405591a500910086006846f24ba0082016c0e1005e13b40cf80fc80433d7c2708bcc801b00847d88639026a208c0108fb108ee440431c81351fd200b40068f3a805b00847d890470ba2411c0168f3a801b135422090fd001a43d2032c58d0e2615d2010c065015a031c87184712202039c7f485cf02be0082075c3fd15b1019679d80c721c611c488080e700ca3fa2000c00115210196069806481cf3b9c020818701d6016c272811a80b7039c02d8d6881d7061c07640c7997a031c2738fe8818f32f4063925d01f2411c2208f3b21ea440407a84db066e04e487e8e3b01d607dc27684ff0a662d5a07cccbd018e4974880815f097e00ec26d844121fa3cec87a80e101f1031e92e80c7025103e60fb84ed01f214cc2d084a2825302b400d8ab30c820152063d101018e411c20f912f197a01142a6854102d243340568e67230e02ac2058497246a2d82063c0c71e75049600582451522002420340c78ba2110487a8053015a034c06340ab8156006c978409d8036027207dc22d01f5048e0e88174822f054410540dd81ae07c201ac03501b9044655c801b1481019626885cf18ca0192060cf5102823e0a05bc0b7029211340608795102220ac242872310bd042e78382451ebd022622284990112123a084c4810931041e02980c681ff03fc0234105a28e063c1a44103825a0d6a076c01b0159015e0308daf1282015a075c1cf236e0642072c1c515b10336254855715a1032623a81c0818f002c1228a90818b1b8c1e08de481771edc3ee40a798a632441728a5e80b7039402d40818e721d040538080816b09a40234055953a015405a813b01762e740118ba3018a0e541c88eed17422dd45cd8b9309222e7c0fc8b94818b2a7402a840b153a006c06240bb953a02d405d8b990a16356c5d040bb953a049c00d80b5026e04ec0ec838b018902d602a81151539015654e801b07262e5c54e8055072e2e8428480b51731015654e813b172e01545ce8a9d18d62e6405d80c70c322e82063c509172d02ee19d8268816b2a745cb805508f62e7202aca9d003628e40e585890a1a141c5d08b9900aa049c6b2842f172a02dc34e8ba3020e2d6c32e8b9e816318b45b1408f892e309a040c72b01d901fe0188a30807b00f41fc83f305ba00f403f808f040e0cc410a403d807a111c03f403d807a3824058807f192e0fc402280c8807b02c4198831d065a00f41ba807f04c611042ee84990caa365c0ac86a9016900f605885dd06660cc418e832d0caa1aa438c87110e0e065403f8c97085a027c00780bb01022924063800b17e62dd45208be1007a3d9c15c81b081631774198849500fe110432a8c9709ea01d46cb86a90d3a1d7438c8707035618b42168591001e004c0d181a5034e0d140be8a8f016213fc1318a490449031600580c4818f18bc0de8350818b0bcc5ba40818e6202ec1678081035e0eba060c1c3012605b205fc045164902c604f835508a5015e0e881930212045c02b40ab80364bbc00d821080e31d5c643405fa31a322a024c00b0036189201fc49317d5006e00d810d007e06dc02f403f80e2006c024803f002a061409d403f8092006c03880a503ae103401f4049803601c405180a503ae0e2c0248015021a121a024c01b00e2012405180a503ae0614243838f061901c6024801b1b4e250405f80c11976111c085810300ae0aec2de8c23018a084a02fc1d7026d015e0c4815701d5012600d810d0926006c05881d7026e32ec052840d0b6e16bc21682308037006c1fc83f30286075c00d81b70be1006e00d80470092186424b81d701621b9c05540498036011c0eb813d024a1b9c09d8089025202c4024816b04ce015c0388e1880af011c60f826880932ee400dc01b088e006c0eb805f00ae04cc02480af01b5))) (q (q (ReplayFast.packedGroup 6 0x34024403f8a8202da01dc69f046900d62a58b0c805b18f40354029802e0e1400680170716003a00ec00b00522962007c00b1c622b9a006c497001e003400d800b11d9003e0899247002e35cc10d8167001a125c00e875b0d36002c00d800e803b016c1b5400d840600ec005801b15d60034045802d15d21ac4089924704d6005c6b98219040e030c00e80d302ce167401a805f011d00d656c8aeb00aa00d4072821f0fd21fac3f287cd0f321f54461834d252e2b840ce8ad702e20e8c2a9854301362b7c0668ae2801b030c0898017003a006c005916301b6369c2ce8ad903be01540068ae480771a8c00b88c1092e044c6b982190186059c01d801b00162bac0038ae515ce01e402a8035023100ee00d81ba805b002c0898017003a006c56a402998be0be4633402781260212010c5dd0caa09bc34e802f004a19540108029088a1774329862d008e32ac1378d970926006c637802700e60474016803f2432018419280f2805b006c6558073023a1c440824029888a011c24980d9000604bc05a80971c32010c098803a804f1954655801b01062b6a010c047004a112430c85dd0ca616f432a8cab00ea13cc00d801900421aa40c040258caa00943548bcc804b1954013803d003600a400cc497007a125c8e486550eba1c642c884f3034e015a00bc01700ca0094005801917e600b40e480170a1614345f78ab9008a2fb200cc019005a0724012801700160bdc533850b0a1a2994510807d008b049c08a8d34805b006c00c801704062352012c1e3002d006600c800b17e9006600b801907aa005c0128b7f005900960128016805b002c5734019802e0064012c00b14b50066005801900aa117c00b40198032005c034800b039231d4534814715ce07640128cb10ea2142c65380070126490448f40259706005a00cc00b00362b9a00bcccf01a6006c0238017013e0e6200bcccf008e034c00b881b03be025403d869b199e006c00b881b03be029c005820d028607ec1608da700aa011c1b28ab9005a003456c4017999e011c0fd801700b62aba00bcccf022608340a181fb01b2005c06e8117017d005e6678047041a05fc66781fb004a044c05180190c6a005c0288aae802f333c02380a30da2044c00c820d028607ec16080a1004a369c223804500de0144667820d028607ec1608da70142005c8e9804d000d01be0898019004a0812022c1131a260ea404383e7008a01ba051c00b199e006c0238399092e111405c402d801600b464540a189e607ea03ec00b044101a611680658712011a030c21d020500de1cb802b814200aa017c4f3248d009e22380b4800700bc0138002805f1aa4017400f801e120a017c02f0d3a49140df402f87ca1c0c086802f0e3a073c0cc818d00d100be0138b07071604ea014c00b0d521a741cf4027804e0f9401789a902a6018400a81d1029a00a405180a5248a1a743548a8f002a006c1138454805f0ccc03083e5002a05dc0e88027029a00a401b80470676097a015c0470c3202d2013c061014602940c5801501ae01942b48c3704e21c4c384802f0d3a1a9c015802702de01f2030c0610152062400240a98152369a012c02500160782030c3e500c102a61f29116814f002c5f98cb105ea321204fc01b00162b9c0898ad900920bd400e8110812b002c04a81110136027c510838f0471027e005801b15ce080417a820315b1026e533801b15c902561c584bf00160e341cf4085812a0152036c0e925d5014e2558447088a014c218806d010a3e0c7a88dd509de13447c384df1e8d02160aa808501aa026c2e982b115ba42ca042d02108ea40a2029c0c1010a035404f9021204640a402980c8813f050404dd0b12152174408340859e4a0504787407f821a006c09d83870716333a03ed10d089101ee005801b15bd01e602f8da680ef002c02a406f910a001a035c7490aa900c635c8669234610e4707812b0062361a02bc11304510016002805680d300140bc404b800a012a032c00500ed017e002812280b700140ee4059800a074a022c005027d0106002815c807700140574039800a02ca01bc005039900c6002823e805f00140fa402b800a027a00bc017005500b617a8cb880570154077805e80430a7c9234019800a03fa009c6950831003e30c8d8e800f001c0d0400983b60a62003c01b000e002c11740078012001c005884b24ca1c7c9398c4f0e8a1d7c08083d5192632446478c61192a31b402a86b10af2031495f866d10b900362a78036801306e400480070016324417a820318f500260058be8800f001c00580a6800f006c0d0400587e60fe4397873d0e6e0124042400387c6333a000c639004207cc0008d4b001a119c23780011f4600842e881f308823c1c7d48053021601fa000c02d000a0084006846700b2016c0068467004200b40f981a9001a119c01085d1005a000401580411fc63cdc0fe80090f5a1e4401d800d08ce0084002802d00020104009802b001e01640088fe31e6e17440fe87ad0f22002402287810f4a1ff407b815f000600bc00383ca80073f8c79b81fd0f5a1e4402280f702be01941a18a8f0f021e943e1858f0ab22e2400190af063a0cb401890c3234e0062001c51f0a42000c41290db09f213dc04d809f2346034411e82c720c9002600480df21360c7401c4059805a0034233800b0042) (ReplayFast.packedGroup 5 0x9c011801103960b94005805515a615342118837101a11fc23e841f0896383c00784390002043c2e58c27090633c4002869b0fe21fec57587b722621ebc17c802d10c62ebc5d28ad915ae3de47b48b910ec6192413e912504ae00da00bc07700262ab441b880d004e14cc17287550292442c00b863d0c822bac569869d15d20074225801908f1007632085890046383c21c8e7e803318ec5568835105614cc2338c830359005e00980270a661444006858900223ee413a856c8027002c012400f8cd2004a004c00f0007005c1c58009002e00645bf81ed00ce00640ec813d003a00648e48113036a44e48e98002803b00640ec87ff002d006600c836f05c200ca00cc0170066044c1678259002e00f40198113059e04ec04e821900720074005802b0022185c017801900760da413f8445081631fc01a80208023195400f8017002200240ff800e8013002409d40038006023200ec0030039006e00d806c807b000c02b403b8036032a01cc003017900de00d803a806b006c0f3403380061982017c00310c100960018a208047000c24c401b80061252006c0030159002619d80b4800b00cc2134003801a000c96e80488007005c24b801b00162b9402183850006002c02a81c7000e15340048af7076a001430080230c7a00d439182508047006c5754005866e09a2001c0030046011400d83850335000e0018025001a0f6c0118151000a0c740a540258016008c1b284970036038a011c01b08be003a000c001028900862848c80803303ec0294013819e0482008c01f0c2618640f28019002212546cd80130c5a18a40448019037d007e008803c802b002c0044011804213cc32a831d0e361c1c1d687190006004424980251b2e0164058844900ba005496f8023087e13dc2cc40158caa1c6c38c80751b2e005400f8daf0465007e32a87070e361c640408039041e000c279801b06621aa400f40238412010200fc04f073d004632a8021186e1c44025802f01320122004c0371962002400b837523922b9c00b801b017a018c3304009802e3a2c6338037196247246438ae700120da40158cb6801300dc65891c9008619845348ae7009a01540048c9f002203d400f80230ab232b4648803f09223262011c037196201348e4804314d2198402a8ae70012327c00891f7003f03d402a8037196247246438cb900e2154c10f87eb0f32011c0b9401182762b9a004c03719624724643811312b200240118011003e32e408f821f04d609ec3f292cb18e9013603f8ae6805700ac00b4037806e32dc2868c9f15ce102c00b4037802e00dc5734047804e02446484045845a005a007c00f0087)) (q (ReplayFast.packedGroup 1 0x117a000c5890026008c00b80010c7a19045758ae305ca2b4c0028ae9003a11642448c27073e1a9400d40058b121a6c3ad8031090500062c48013001a) (ReplayFast.packedGroup 0 0xc00380150016000457281e300110006005800100260b9456980090052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29659 : (runProg 6 (evenMask 217) (s29659,get4 s29659 0) p29659).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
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
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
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
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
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
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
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
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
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
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  intro h12 h24 h44 h68 h86 h88 h90 h100 h102 h104 h108 h120 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29659 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3647,Z7190,(R u1 Z3 1)⟩,⟨(R u90 Z905 90),Z4688,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1645,Z5214,Z1645,Z1645⟩,⟨Z2647,Z6134,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z232 65),Z3884,Z7462,(R u65 Z232 65)⟩,⟨Z1069,Z4853,Z1069,Z1069⟩,⟨Z1977,(R Z5367 u86 86),Z1977,Z1977⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6402,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z4154 u102 102),Z7812,(R (R Z485 u12 12) u26 26)⟩,⟨Z1247,(R Z4979 u12 12),Z1247,Z1247⟩,⟨(R Z2238 u108 108),Z5703,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3200 u58 58),(R Z6720 u68 68),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z710,Z4428,Z710,Z710⟩,⟨Z1428,Z5066,Z1428,Z1428⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5968 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3357,Z6971,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3701,Z7228,(R u65 Z29 65)⟩,⟨Z961,(R (R Z4735 u12 12) u86 86),Z961,Z961⟩,⟨(R Z1733 u36 36),Z5263,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2707 49),Z6184,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z273,(R Z4014 u102 102),Z7628,Z273⟩,⟨(R u24 Z1087 24),(R Z4908 u12 12),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2096,(R Z5401 u86 86),Z2096,Z2096⟩,⟨(R u122 (R u90 Z3006 90) 122),Z6464,(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4192 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1320 90),(R Z5001 u12 12),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2328,Z5748,Z2328,Z2328⟩,⟨Z3227,(R Z6789 u68 68),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z741 15),(R Z4502 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1470,(R Z5086 u86 86),Z1470,Z1470⟩,⟨(R u49 Z2518 49),(R Z6008 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3465,Z6997,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,Z7263,(R u65 Z66 65)⟩,⟨Z980,(R Z4768 u86 86),Z980,Z980⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5304 u120 120),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2769,Z6226,Z2769,Z2769⟩⟩,⟨⟨(R u79 Z331 79),(R Z4053 u12 12),Z7691,(R u79 Z331 79)⟩,⟨Z1167,(R Z4926 u12 12),Z1167,Z1167⟩,⟨(R u44 Z2137 44),(R Z5451 u120 120),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3063 127),Z6548,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z618,(R Z4271 u86 86),Z618,Z618⟩,⟨Z1343,(R Z5029 u12 12),Z1343,Z1343⟩,⟨Z2357,(R Z5813 u102 102),Z2357,Z2357⟩,⟨(R u127 Z3261 127),(R Z6879 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z758,Z4552,Z758,Z758⟩,⟨Z1510,(R Z5158 u102 102),Z1510,Z1510⟩,⟨(R u113 Z2538 113),Z6056,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3550,Z7042,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3831,Z7349,(R Z139 u68 68)⟩,⟨(R Z1018 u88 88),(R Z4791 u86 86),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R Z1922 u102 102),(R (R Z5343 u86 86) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2820 63),Z6286,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4098 u12 12),Z7744,(R u1 Z415 1)⟩,⟨(R u24 Z1190 24),(R (R Z4946 u12 12) u86 86),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u122 Z2179 122),Z5591,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u63 Z3127 63),Z6606,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z683,(R Z4312 u86 86),Z683,Z683⟩,⟨Z1392,(R Z5047 u12 12),Z1392,Z1392⟩,⟨Z2384,(R Z5860 u120 120),Z2384,Z2384⟩,⟨(R u127 Z3296 127),Z6915,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4628,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u90 Z1539 90),(R Z5193 u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2574 113),Z6095,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3603,Z7133,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3665,Z7194,(R u1 Z9 1)⟩,⟨Z922,Z4704,Z922,Z922⟩,⟨(R Z1656 u88 88),(R Z5219 u120 120),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2670 u36 36),Z6146,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z244,Z3978,Z7486,Z244⟩,⟨(R Z1074 u86 86),Z4858,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2004 104),(R Z5371 u86 86),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2956 113),Z6416,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u90 Z491 90),Z4162,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1260 u26 26),(R Z4986 u12 12),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 Z2245 44),(R Z5724 u102 102),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u122 Z3209 122),(R Z6729 u68 68),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨Z716,Z4442,Z716,Z716⟩,⟨(R u90 Z1433 90),Z5071,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2454,(R Z5980 u68 68),Z2454,Z2454⟩,⟨Z3380,Z6978,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3725,Z7236,(R u65 Z34 65)⟩,⟨Z967,(R Z4740 u12 12),Z967,Z967⟩,⟨Z1737,Z5267,Z1737,Z1737⟩,⟨(R u113 Z2727 113),Z6194,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4022,Z7643,(R Z295 u102 102)⟩,⟨(R u24 Z1091 24),(R Z4913 u12 12),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2110,(R Z5406 u86 86),Z2110,Z2110⟩,⟨(R u122 (R u90 Z3010 90) 122),Z6484,(R u122 (R u90 Z3010 90) 122),(R u122 (R u90 Z3010 90) 122)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4220 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1325 90),(R Z5007 u12 12),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2344,(R Z5796 u102 102),Z2344,Z2344⟩,⟨(R u127 Z3249 127),(R Z6826 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4518 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1482,(R Z5099 u120 120),Z1482,Z1482⟩,⟨(R u113 Z2526 113),(R Z6020 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3491,Z7006,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,Z7270,(R u65 Z70 65)⟩,⟨Z984,Z4773,Z984,Z984⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u108 108),(R Z5310 u120 120),(R (R u100 (R Z1868 u68 68) 100) u108 108),(R (R u100 (R Z1868 u68 68) 100) u108 108)⟩,⟨Z2777,Z6246,Z2777,Z2777⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4060 u12 12) u86 86),Z7703,(R u79 Z341 79)⟩,⟨(R Z1176 u88 88),(R Z4931 u12 12),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2143,Z5460,Z2143,Z2143⟩,⟨(R u44 Z3091 44),Z6560,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4282 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1363,(R Z5035 u12 12),Z1363,Z1363⟩,⟨Z2361,Z5834,Z2361,Z2361⟩,⟨(R u63 Z3266 63),Z6895,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4596 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1520,(R Z5163 u102 102),Z1520,Z1520⟩,⟨(R u49 Z2542 49),Z6068,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3559,Z7064,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3861,Z7371,(R (R Z165 u12 12) u36 36)⟩,⟨(R (R Z1022 u68 68) u88 88),(R (R Z4796 u86 86) u120 120),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z1931,(R Z5350 u86 86),Z1931,Z1931⟩,⟨(R u127 Z2852 127),Z6306,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4108 u12 12),Z7756,(R u65 Z441 65)⟩,⟨(R u24 Z1194 24),(R (R Z4950 u12 12) u86 86),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R Z2184 u108 108),Z5628,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3152 127),Z6620,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z690,Z4328,Z690,Z690⟩,⟨Z1401,(R (R Z5051 u12 12) u120 120),Z1401,Z1401⟩,⟨Z2393,Z5871,Z2393,Z2393⟩,⟨Z3317,Z6930,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4644,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1553,(R (R Z5199 u86 86) u102 102),Z1553,Z1553⟩,⟨Z2594,Z6106,Z2594,Z2594⟩,⟨Z3616,Z7149,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,Z7200,(R u65 Z20 65)⟩,⟨Z939,Z4720,Z939,Z939⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5240,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2681 100),Z6158,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨Z261,(R Z3986 u86 86),Z7579,Z261⟩,⟨(R u24 Z1079 24),(R Z4891 u120 120),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R (R (R Z5387 u86 86) u102 102) u120 120),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u122 (R u90 Z2995 90) 122),Z6436,(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨(R u90 Z499 90),Z4172,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1268 90),(R Z4990 u12 12),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2295,(R Z5735 u120 120),Z2295,Z2295⟩,⟨(R u122 Z3214 122),(R Z6753 u68 68),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨Z720,(R Z4478 u102 102),Z720,Z720⟩,⟨Z1437,(R Z5077 u86 86),Z1437,Z1437⟩,⟨(R Z2503 u108 108),(R Z5988 u68 68),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3418,Z6984,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3741,Z7242,(R u1 Z38 1)⟩,⟨Z972,(R (R Z4748 u12 12) u120 120),Z972,Z972⟩,⟨Z1783,(R Z5289 u120 120),Z1783,Z1783⟩,⟨(R u113 Z2738 113),Z6202,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4036,Z7650,(R (R Z299 u86 86) u102 102)⟩,⟨Z1095,(R Z4917 u12 12),Z1095,Z1095⟩,⟨Z2116,(R (R Z5412 u86 86) u120 120),Z2116,Z2116⟩,⟨(R u63 Z3025 63),Z6512,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4242 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u122 (R u90 Z1329 90) 122),(R Z5011 u12 12),(R u122 (R u90 Z1329 90) 122),(R u122 (R u90 Z1329 90) 122)⟩,⟨Z2349,(R Z5802 u102 102),Z2349,Z2349⟩,⟨(R u127 Z3253 127),(R Z6835 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4532,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1497,Z5134,Z1497,Z1497⟩,⟨(R u113 Z2530 113),Z6034,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3498,Z7013,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,Z7290,(R u1 Z91 1)⟩,⟨(R u24 Z988 24),(R Z4781 u120 120),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1880,(R Z5316 u86 86),Z1880,Z1880⟩,⟨(R (R Z2801 u86 86) u120 120),Z6256,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨Z349,(R Z4076 u12 12),Z7719,Z349⟩,⟨Z1181,(R Z4936 u12 12),Z1181,Z1181⟩,⟨(R u44 Z2151 44),(R (R Z5478 u102 102) u120 120),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3106,Z6572,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z647 79),(R Z4294 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1369,(R (R Z5039 u12 12) u120 120),Z1369,Z1369⟩,⟨Z2366,Z5843,Z2366,Z2366⟩,⟨(R u63 Z3270 63),Z6905,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4604 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1525 u26 26),Z5174,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2548 49),Z6078,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3585,Z7101,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3874,Z7434,(R u1 Z200 1)⟩,⟨Z1038,Z4806,Z1038,Z1038⟩,⟨Z1941,(R Z5358 u86 86),Z1941,Z1941⟩,⟨(R Z2880 u40 40),Z6316,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4120 u12 12),Z7766,(R u65 Z452 65)⟩,⟨(R u24 Z1198 24),(R Z4955 u12 12),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u44 Z2193 44),Z5656,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3163 127),Z6662,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z695,Z4348,Z695,Z695⟩,⟨(R (R Z1420 u12 12) u26 26),(R (R Z5055 u12 12) u120 120),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R Z2398 u102 102),Z5918,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3323,Z6937,Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4660,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5203 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2621 113),Z6118,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3632,Z7168,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,Z7219,(R u65 Z24 65)⟩,⟨Z949,(R Z4728 u120 120),Z949,Z949⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5255 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2693 100),Z6170,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨Z268,Z4002,Z7591,Z268⟩,⟨Z1083,(R Z4902 u120 120),Z1083,Z1083⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R Z5394 u86 86) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,⟨(R u122 Z3002 122),Z6454,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u90 Z504 90),Z4184,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1316 90),(R Z4997 u12 12),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2318,(R Z5740 u120 120),Z2318,Z2318⟩,⟨(R u122 Z3220 122),(R Z6767 u68 68),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u15 Z726 15),Z4490,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1445,(R Z5082 u86 86),Z1445,Z1445⟩,⟨(R u49 Z2512 49),(R Z5996 u68 68),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3456,Z6990,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,Z7249,(R u1 Z42 1)⟩,⟨(R u24 Z976 24),(R Z4752 u86 86),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u100 Z1796 100),Z5296,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2753,Z6218,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z315 15),Z4046,Z7683,(R u15 Z315 15)⟩,⟨(R u24 Z1130 24),(R (R Z4921 u12 12) u86 86),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2133,(R (R Z5416 u86 86) u120 120),Z2133,Z2133⟩,⟨(R u127 Z3050 127),Z6536,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4264 u86 86),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u122 (R u90 Z1333 90) 122),(R (R Z5025 u12 12) u102 102),(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨Z2353,(R Z5809 u102 102),Z2353,Z2353⟩,⟨(R u127 Z3257 127),(R Z6846 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4542 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1503,Z5144,Z1503,Z1503⟩,⟨(R u113 Z2534 113),Z6042,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3519,Z7032,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3827,Z7340,(R u65 Z127 65)⟩,⟨Z1000,(R Z4786 u86 86),Z1000,Z1000⟩,⟨Z1911,(R (R Z5324 u86 86) u120 120),Z1911,Z1911⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z6272,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4088 u12 12) u102 102),Z7733,(R u104 Z394 104)⟩,⟨(R u24 Z1186 24),(R (R Z4941 u12 12) u86 86),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2169,Z5502,Z2169,Z2169⟩,⟨Z3115,Z6588,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4302 u86 86) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1387,(R Z5043 u12 12),Z1387,Z1387⟩,⟨Z2377,(R Z5854 u120 120),Z2377,Z2377⟩,⟨(R u63 Z3274 63),Z6909,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z790 79),(R Z4620 u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1530,(R Z5187 u120 120),Z1530,Z1530⟩,⟨(R u113 Z2570 113),Z6090,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3595,Z7126,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3880,Z7441,(R u65 Z221 65)⟩,⟨Z1048,Z4838,Z1048,Z1048⟩,⟨(R Z1946 u40 40),(R Z5362 u86 86),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2932 49),Z6328,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z481 u12 12),Z4142,Z7783,(R Z481 u12 12)⟩,⟨(R u24 Z1202 24),(R Z4962 u12 12),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2230,Z5662,Z2230,Z2230⟩,⟨Z3177,Z6696,Z3177,Z3177⟩⟩,⟨⟨Z704,(R Z4360 u120 120),Z704,Z704⟩,⟨(R u90 Z1424 90),Z5061,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5960 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3328,Z6944,Z3328,Z3328⟩⟩,⟨⟨Z887,Z4676,Z887,Z887⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5207 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2633 113),Z6126,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3639,Z7180,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,Z7191,(R u1 Z4 1)⟩,⟨(R u90 Z910 90),Z4692,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1653 u88 88),Z5216,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2652,Z6136,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z237 65),Z3885,Z7466,(R u65 Z237 65)⟩,⟨(R Z1070 u86 86),Z4855,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1998 u40 40),(R Z5368 u86 86),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2952 113),Z6410,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z486,(R Z4156 u102 102),Z7813,Z486⟩,⟨Z1248,(R Z4980 u12 12),Z1248,Z1248⟩,⟨(R Z2240 u108 108),Z5704,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3201,(R Z6721 u68 68),Z3201,Z3201⟩⟩,⟨⟨Z712,(R Z4434 u102 102),Z712,Z712⟩,⟨Z1430,Z5068,Z1430,Z1430⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5970 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3359,Z6972,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3703,Z7229,(R u65 Z30 65)⟩,⟨Z964,(R Z4736 u12 12),Z964,Z964⟩,⟨(R Z1734 u36 36),Z5264,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2717 49),Z6186,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z275,(R Z4016 u102 102),Z7634,Z275⟩,⟨(R u24 Z1088 24),(R Z4909 u12 12),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2105,(R Z5403 u86 86),Z2105,Z2105⟩,⟨(R u122 (R u90 Z3007 90) 122),Z6470,(R u122 (R u90 Z3007 90) 122),(R u122 (R u90 Z3007 90) 122)⟩⟩,⟨⟨(R u79 Z543 79),Z4210,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u122 (R u90 Z1321 90) 122),(R (R Z5003 u12 12) u102 102),(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨Z2338,(R Z5750 u120 120),Z2338,Z2338⟩,⟨(R u63 Z3238 63),(R Z6791 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4504 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1471,(R Z5087 u86 86),Z1471,Z1471⟩,⟨(R u49 Z2522 49),(R Z6014 u68 68),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3467,Z6998,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3765,Z7266,(R u65 Z67 65)⟩,⟨(R u24 Z981 24),Z4769,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u100 Z1847 100),(R Z5307 u120 120),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2773,Z6234,Z2773,Z2773⟩⟩,⟨⟨(R u79 Z334 79),(R Z4055 u12 12),Z7694,(R u79 Z334 79)⟩,⟨Z1168,(R (R Z4928 u12 12) u102 102),Z1168,Z1168⟩,⟨(R u44 Z2138 44),(R Z5455 u102 102),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3068,Z6554,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z619 15),(R Z4272 u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1345,(R Z5030 u12 12),Z1345,Z1345⟩,⟨Z2358,(R Z5816 u102 102),Z2358,Z2358⟩,⟨(R u127 Z3263 127),(R Z6881 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4590 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1514,(R Z5159 u102 102),Z1514,Z1514⟩,⟨(R u113 Z2539 113),Z6062,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3553,Z7044,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3854,Z7351,(R Z162 u12 12)⟩,⟨(R (R Z1019 u68 68) u88 88),(R Z4792 u86 86),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z1923,(R Z5345 u86 86),Z1923,Z1923⟩,⟨(R u63 Z2826 63),Z6288,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4100 u12 12),Z7745,(R u1 Z426 1)⟩,⟨(R u24 Z1191 24),(R (R Z4947 u12 12) u86 86),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2180,Z5601,Z2180,Z2180⟩,⟨(R u63 Z3128 63),Z6608,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z685,Z4318,Z685,Z685⟩,⟨Z1393,(R (R Z5048 u12 12) u120 120),Z1393,Z1393⟩,⟨Z2386,Z5865,Z2386,Z2386⟩,⟨(R u127 Z3297 127),Z6917,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4632,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1542,(R Z5195 u86 86),Z1542,Z1542⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6096,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3613,Z7134,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3671,Z7196,(R u1 Z12 1)⟩,⟨Z934,Z4708,Z934,Z934⟩,⟨(R Z1657 u88 88),Z5220,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2671 u36 36),Z6148,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z247,Z3980,Z7568,Z247⟩,⟨Z1075,(R (R Z4873 u102 102) u120 120),Z1075,Z1075⟩,⟨(R u104 Z2006 104),(R Z5372 u86 86),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2958 113),Z6418,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z496,Z4164,Z496,Z496⟩,⟨(R u90 Z1262 90),(R Z4987 u12 12),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 Z2248 44),(R Z5729 u120 120),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u122 Z3210 122),(R Z6748 u68 68),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨Z717,Z4464,Z717,Z717⟩,⟨(R u90 Z1434 90),Z5072,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R Z2478 u40 40),(R Z5982 u68 68),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3412,Z6980,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z35,Z3733,Z7238,Z35⟩,⟨Z969,(R Z4744 u12 12),Z969,Z969⟩,⟨(R u100 Z1753 100),(R Z5278 u102 102),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2731 113),Z6196,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4024,Z7644,(R (R Z296 u86 86) u102 102)⟩,⟨(R u24 Z1092 24),(R Z4914 u12 12),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2112,(R Z5408 u86 86),Z2112,Z2112⟩,⟨(R u122 (R u90 Z3011 90) 122),Z6488,(R u122 (R u90 Z3011 90) 122),(R u122 (R u90 Z3011 90) 122)⟩⟩,⟨⟨(R u79 Z551 79),Z4228,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1326 90),(R Z5008 u12 12),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2345,(R Z5797 u102 102),Z2345,Z2345⟩,⟨(R u127 Z3250 127),(R Z6827 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4520 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1494,Z5123,Z1494,Z1494⟩,⟨(R u113 Z2527 113),(R Z6024 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3493,Z7007,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3794,Z7281,(R u65 Z71 65)⟩,⟨Z985,(R Z4775 u102 102),Z985,Z985⟩,⟨Z1871,(R Z5311 u120 120),Z1871,Z1871⟩,⟨Z2778,Z6248,Z2778,Z2778⟩⟩,⟨⟨(R u79 Z343 79),(R Z4062 u12 12),Z7706,(R u79 Z343 79)⟩,⟨(R Z1177 u88 88),(R Z4933 u12 12),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2145,(R Z5461 u120 120),Z2145,Z2145⟩,⟨(R Z3093 u58 58),Z6562,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4284 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1364,(R Z5036 u12 12),Z1364,Z1364⟩,⟨Z2362,Z5838,Z2362,Z2362⟩,⟨(R u63 Z3267 63),Z6899,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4598 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1521 u26 26),(R Z5164 u102 102),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u49 Z2544 49),Z6069,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3572,Z7095,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3866,Z7412,(R (R Z166 u12 12) u36 36)⟩,⟨Z1023,(R Z4797 u86 86),Z1023,Z1023⟩,⟨Z1932,(R Z5352 u86 86),Z1932,Z1932⟩,⟨(R Z2855 u120 120),Z6310,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4112 u12 12) u120 120),Z7757,(R u65 Z446 65)⟩,⟨(R u24 Z1195 24),(R (R Z4951 u12 12) u86 86),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2189,(R Z5647 u120 120),Z2189,Z2189⟩,⟨(R u127 Z3153 127),Z6624,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z691,(R Z4336 u102 102),Z691,Z691⟩,⟨Z1403,(R Z5052 u12 12),Z1403,Z1403⟩,⟨(R Z2395 u102 102),Z5887,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3318,Z6934,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4648,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5200 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2597 49),Z6108,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3618,Z7159,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3682,Z7216,(R u65 Z21 65)⟩,⟨Z940,(R Z4722 u120 120),Z940,Z940⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5243,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2683 100),Z6160,(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨Z262,(R Z3988 u86 86),Z7582,Z262⟩,⟨(R u24 Z1080 24),(R Z4898 u120 120),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R (R Z5388 u86 86) u102 102),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u122 Z2997 122),Z6438,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨Z500,Z4176,Z500,Z500⟩,⟨Z1273,(R Z4991 u12 12),Z1273,Z1273⟩,⟨Z2300,Z5736,Z2300,Z2300⟩,⟨(R u122 Z3215 122),(R Z6754 u68 68),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨Z721,(R Z4480 u102 102),Z721,Z721⟩,⟨Z1438,(R (R Z5079 u86 86) u102 102),Z1438,Z1438⟩,⟨(R u49 Z2509 49),(R Z5990 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3420,Z6986,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,Z7244,(R u1 Z39 1)⟩,⟨Z973,(R Z4749 u12 12),Z973,Z973⟩,⟨(R Z1786 u36 36),Z5292,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2739 113),Z6204,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z300,(R Z4038 u120 120),Z7658,Z300⟩,⟨Z1096,(R (R Z4918 u12 12) u120 120),Z1096,Z1096⟩,⟨Z2125,(R Z5413 u86 86),Z2125,Z2125⟩,⟨(R u63 Z3037 63),Z6520,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z594,(R Z4244 u120 120),Z594,Z594⟩,⟨(R u122 (R u90 Z1330 90) 122),(R (R Z5022 u12 12) u102 102),(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨Z2350,(R Z5803 u102 102),Z2350,Z2350⟩,⟨(R u127 Z3254 127),(R Z6837 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4536,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1499,(R Z5135 u120 120),Z1499,Z1499⟩,⟨(R u113 Z2531 113),Z6036,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3500,Z7014,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3817,Z7296,(R u1 Z92 1)⟩,⟨(R u24 Z989 24),Z4782,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1885,(R (R Z5318 u86 86) u102 102),Z1885,Z1885⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6258,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z353,(R Z4080 u12 12),Z7721,Z353⟩,⟨(R u24 Z1183 24),(R (R Z4937 u12 12) u86 86),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2154,(R Z5491 u120 120),Z2154,Z2154⟩,⟨(R u122 Z3108 122),Z6578,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4296 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1375,(R Z5040 u12 12),Z1375,Z1375⟩,⟨Z2367,(R Z5847 u120 120),Z2367,Z2367⟩,⟨(R u63 Z3271 63),Z6906,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4608 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1526 u26 26),Z5178,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u49 Z2551 49),Z6080,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3587,Z7118,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3875,Z7435,(R u1 Z201 1)⟩,⟨Z1044,(R Z4810 u120 120),Z1044,Z1044⟩,⟨Z1942,(R Z5359 u86 86),Z1942,Z1942⟩,⟨Z2912,Z6318,Z2912,Z2912⟩⟩,⟨⟨Z455,(R Z4126 u86 86),Z7770,Z455⟩,⟨(R u24 Z1199 24),(R (R Z4957 u12 12) u102 102),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u44 Z2197 44),Z5659,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3164 127),Z6664,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z696,Z4352,Z696,Z696⟩,⟨(R u90 Z1421 90),(R Z5056 u12 12),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2399 u102 102),(R Z5954 u68 68),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3324,Z6940,Z3324,Z3324⟩⟩,⟨⟨Z864,(R Z4664 u120 120),Z864,Z864⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5204 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2622 113),Z6120,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3633,Z7176,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3688,Z7221,(R u65 Z25 65)⟩,⟨Z950,Z4732,Z950,Z950⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5259 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2695 u120 120),Z6172,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z270,Z4004,Z7594,Z270⟩,⟨Z1084,(R Z4904 u12 12),Z1084,Z1084⟩,⟨Z2084,(R Z5397 u86 86),Z2084,Z2084⟩,⟨(R u122 Z3003 122),Z6456,(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨Z507,Z4188,Z507,Z507⟩,⟨(R u90 Z1317 90),(R Z4998 u12 12),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2319,Z5741,Z2319,Z2319⟩,⟨(R u122 Z3221 122),(R Z6776 u68 68),(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R u15 Z728 15),Z4492,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1447,(R Z5083 u86 86),Z1447,Z1447⟩,⟨(R u49 Z2513 49),(R Z5998 u68 68),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3458,Z6992,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3761,Z7253,(R u1 Z43 1)⟩,⟨(R u24 Z977 24),Z4753,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u100 Z1799 100),Z5299,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2765,Z6220,Z2765,Z2765⟩⟩,⟨⟨(R u15 Z318 15),Z4048,Z7685,(R u15 Z318 15)⟩,⟨(R u24 Z1135 24),(R Z4922 u12 12),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2134,(R Z5417 u86 86),Z2134,Z2134⟩,⟨(R u127 Z3051 127),Z6538,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z4266 u86 86),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u122 (R u90 Z1334 90) 122),(R (R (R Z5026 u12 12) u102 102) u120 120),(R u122 (R u90 Z1334 90) 122),(R u122 (R u90 Z1334 90) 122)⟩,⟨Z2354,(R Z5810 u102 102),Z2354,Z2354⟩,⟨(R u127 Z3258 127),(R Z6860 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4544 u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1504,(R Z5145 u120 120),Z1504,Z1504⟩,⟨(R u113 Z2535 113),Z6050,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3521,Z7034,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3828,Z7341,(R u65 Z128 65)⟩,⟨Z1005,(R Z4787 u86 86),Z1005,Z1005⟩,⟨(R Z1918 u102 102),(R Z5325 u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2806,Z6278,Z2806,Z2806⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4092 u12 12),Z7738,(R (R Z400 u68 68) u88 88)⟩,⟨(R u24 Z1187 24),(R (R (R Z4943 u12 12) u86 86) u102 102),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u122 Z2170 122),(R Z5503 u120 120),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R Z3122 u108 108),Z6590,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4304 u86 86) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1388,(R (R Z5044 u12 12) u120 120),Z1388,Z1388⟩,⟨Z2378,Z5855,Z2378,Z2378⟩,⟨(R u127 Z3291 127),Z6911,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z791 79),Z4622,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u90 Z1532 90),Z5188,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2571 113),Z6092,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3596,Z7128,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3881,Z7442,(R u65 Z225 65)⟩,⟨Z1063,(R Z4846 u120 120),Z1063,Z1063⟩,⟨(R Z1947 u40 40),(R (R Z5364 u86 86) u102 102),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6336,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4144,Z7791,(R (R Z482 u12 12) u26 26)⟩,⟨(R u24 Z1203 24),(R (R Z4963 u12 12) u120 120),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2235,(R Z5676 u102 102),Z2235,Z2235⟩,⟨Z3197,Z6704,Z3197,Z3197⟩⟩,⟨⟨Z705,Z4362,Z705,Z705⟩,⟨Z1425,Z5062,Z1425,Z1425⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5962 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3351,Z6961,Z3351,Z3351⟩⟩,⟨⟨(R Z888 u26 26),Z4680,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1606,Z5210,Z1606,Z1606⟩,⟨(R u113 Z2634 113),Z6128,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3641,Z7185,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,Z7192,(R u1 Z5 1)⟩,⟨(R Z913 u86 86),Z4696,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1654 u88 88),Z5217,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2665,Z6138,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z238 65),Z3886,Z7477,(R u65 Z238 65)⟩,⟨(R Z1071 u86 86),(R Z4856 u120 120),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2001 u40 40),(R Z5369 u86 86),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2953 113),Z6412,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u90 Z488 90),Z4158,Z7815,(R u90 Z488 90)⟩,⟨(R Z1256 u26 26),(R (R Z4982 u12 12) u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2241,(R Z5706 u120 120),Z2241,Z2241⟩,⟨(R Z3203 u58 58),(R Z6723 u68 68),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z714,(R Z4436 u102 102),Z714,Z714⟩,⟨(R u90 Z1431 90),Z5069,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5972 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3372,Z6974,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3704,Z7234,(R u65 Z31 65)⟩,⟨Z965,(R Z4738 u12 12),Z965,Z965⟩,⟨(R Z1735 u36 36),(R Z5265 u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2718 49),Z6188,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z284,Z4018,Z7639,Z284⟩,⟨(R u24 Z1089 24),(R Z4910 u12 12),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2107,(R Z5404 u86 86),Z2107,Z2107⟩,⟨(R u122 Z3008 122),Z6472,(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨(R u79 Z544 79),Z4212,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u122 (R u90 Z1323 90) 122),(R Z5005 u12 12),(R u122 (R u90 Z1323 90) 122),(R u122 (R u90 Z1323 90) 122)⟩,⟨Z2342,(R Z5751 u120 120),Z2342,Z2342⟩,⟨(R u63 Z3247 63),(R Z6819 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4508,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1478,Z5090,Z1478,Z1478⟩,⟨(R u49 Z2524 49),(R Z6016 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3488,Z6999,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3773,Z7268,(R u65 Z68 65)⟩,⟨(R u24 Z982 24),Z4771,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5308,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2775,Z6242,Z2775,Z2775⟩⟩,⟨⟨(R u79 Z335 79),(R Z4056 u12 12),Z7695,(R u79 Z335 79)⟩,⟨Z1171,(R Z4929 u12 12),Z1171,Z1171⟩,⟨(R u44 Z2140 44),Z5456,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3071,Z6556,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4278 u86 86) u102 102),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1355,(R Z5032 u12 12),Z1355,Z1355⟩,⟨Z2359,Z5824,Z2359,Z2359⟩,⟨Z3264,Z6884,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z761 15),(R Z4592 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1515,(R Z5160 u102 102),Z1515,Z1515⟩,⟨(R u113 Z2540 113),Z6064,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3555,Z7047,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3858,Z7359,(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1020 u68 68),(R Z4793 u86 86),(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨Z1929,(R Z5348 u86 86),Z1929,Z1929⟩,⟨(R u127 Z2847 127),Z6298,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4104 u12 12),Z7746,(R u65 Z434 65)⟩,⟨(R u24 Z1192 24),(R (R Z4948 u12 12) u86 86),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u122 Z2181 122),Z5607,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u63 Z3140 63),Z6616,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z688,Z4322,Z688,Z688⟩,⟨Z1394,(R Z5049 u12 12),Z1394,Z1394⟩,⟨Z2387,(R Z5869 u120 120),Z2387,Z2387⟩,⟨(R u127 Z3300 127),Z6921,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4636,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u90 Z1545 90),(R Z5196 u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u122 (R u113 Z2576 113) 122),Z6102,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,⟨Z3614,Z7135,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3672,Z7198,(R u1 Z18 1)⟩,⟨Z935,(R Z4712 u120 120),Z935,Z935⟩,⟨Z1659,Z5221,Z1659,Z1659⟩,⟨(R Z2672 u36 36),Z6154,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z249,Z3982,Z7572,Z249⟩,⟨(R u24 Z1077 24),Z4883,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u104 Z2009 104),(R (R Z5385 u86 86) u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u122 Z2992 122),Z6426,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u90 Z497 90),Z4166,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1264 90),(R (R Z4988 u12 12) u120 120),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 Z2254 44),Z5732,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3212,(R Z6749 u68 68),Z3212,Z3212⟩⟩,⟨⟨Z718,Z4470,Z718,Z718⟩,⟨(R u90 Z1435 90),(R Z5073 u86 86),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u104 Z2494 104),(R Z5984 u68 68),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3413,Z6982,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,Z7239,(R u1 Z36 1)⟩,⟨Z970,(R Z4745 u12 12),Z970,Z970⟩,⟨(R Z1763 u102 102),(R (R Z5282 u102 102) u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2732 113),Z6198,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4028,Z7648,(R (R Z297 u86 86) u102 102)⟩,⟨Z1093,(R Z4915 u12 12),Z1093,Z1093⟩,⟨Z2113,(R (R Z5409 u86 86) u120 120),Z2113,Z2113⟩,⟨(R u122 Z3012 122),Z6494,(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨(R u79 Z555 79),Z4232,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u122 (R u90 Z1327 90) 122),(R (R Z5009 u12 12) u120 120),(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨Z2347,(R Z5798 u102 102),Z2347,Z2347⟩,⟨(R u127 Z3251 127),(R Z6829 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4524,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1495,Z5127,Z1495,Z1495⟩,⟨(R u113 Z2528 113),Z6030,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3495,Z7010,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3799,Z7287,(R Z87 u68 68)⟩,⟨Z986,Z4777,Z986,Z986⟩,⟨Z1873,(R Z5314 u86 86),Z1873,Z1873⟩,⟨Z2779,Z6250,Z2779,Z2779⟩⟩,⟨⟨(R u79 Z344 79),(R Z4064 u12 12),Z7709,(R u79 Z344 79)⟩,⟨(R Z1179 u88 88),(R (R Z4934 u12 12) u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2147 44),Z5462,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u122 Z3099 122),Z6564,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4288 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1366,(R Z5037 u12 12),Z1366,Z1366⟩,⟨Z2363,Z5839,Z2363,Z2363⟩,⟨(R u63 Z3268 63),Z6902,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4600 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1522 u26 26),Z5166,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u49 Z2545 49),Z6070,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3575,Z7097,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3868,Z7423,(R (R Z167 u12 12) u36 36)⟩,⟨Z1025,(R Z4798 u86 86),Z1025,Z1025⟩,⟨Z1933,(R (R Z5354 u86 86) u102 102),Z1933,Z1933⟩,⟨(R u24 Z2863 24),Z6312,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4114 u12 12),Z7763,(R u65 Z447 65)⟩,⟨(R u24 Z1196 24),(R Z4953 u12 12),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u44 Z2191 44),Z5649,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3154 127),Z6658,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z693,Z4340,Z693,Z693⟩,⟨Z1412,(R Z5053 u12 12),Z1412,Z1412⟩,⟨(R Z2396 u102 102),Z5890,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3319,Z6935,Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4652,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5201 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2598 49),Z6110,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3619,Z7161,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3683,Z7217,(R u65 Z22 65)⟩,⟨Z941,(R Z4724 u120 120),Z941,Z941⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5244 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2687 100),Z6162,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨Z263,Z3992,Z7586,Z263⟩,⟨Z1081,Z4899,Z1081,Z1081⟩,⟨(R u104 Z2065 104),(R (R Z5389 u86 86) u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u122 (R u90 Z2998 90) 122),Z6440,(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4178 u120 120),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1287,(R (R Z4993 u12 12) u102 102),Z1287,Z1287⟩,⟨Z2305,Z5738,Z2305,Z2305⟩,⟨Z3218,(R Z6761 u68 68),Z3218,Z3218⟩⟩,⟨⟨Z722,Z4482,Z722,Z722⟩,⟨Z1439,(R Z5080 u86 86),Z1439,Z1439⟩,⟨(R u49 Z2510 49),(R Z5992 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3451,Z6988,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,Z7245,(R u1 Z40 1)⟩,⟨Z974,(R Z4750 u12 12),Z974,Z974⟩,⟨(R Z1788 u36 36),Z5294,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2744 113),Z6210,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4040 u120 120),Z7663,(R u15 Z308 15)⟩,⟨Z1101,(R Z4919 u12 12),Z1101,Z1101⟩,⟨Z2130,(R Z5414 u86 86),Z2130,Z2130⟩,⟨(R u127 Z3045 127),Z6524,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z612 u68 68),(R Z4254 u86 86),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u90 Z1331 90),(R (R Z5023 u12 12) u102 102),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2351,(R (R Z5804 u102 102) u120 120),Z2351,Z2351⟩,⟨(R u127 Z3255 127),(R Z6840 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4538,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1500,Z5136,Z1500,Z1500⟩,⟨(R u113 Z2532 113),Z6038,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3505,Z7025,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,Z7305,(R u1 Z104 1)⟩,⟨Z990,Z4783,Z990,Z990⟩,⟨Z1896,(R Z5320 u86 86),Z1896,Z1896⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z6262,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4085 u12 12) u102 102),Z7728,(R u24 Z365 24)⟩,⟨(R u24 Z1184 24),(R (R Z4939 u12 12) u86 86),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2167,Z5494,Z2167,Z2167⟩,⟨(R u122 Z3110 122),Z6580,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4298 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1376,(R Z5041 u12 12),Z1376,Z1376⟩,⟨Z2368,(R Z5850 u120 120),Z2368,Z2368⟩,⟨(R u63 Z3272 63),Z6907,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4612 u102 102) u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u90 Z1527 90),Z5179,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2568 113),Z6086,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3589,Z7119,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3878,Z7436,(R u1 Z211 1)⟩,⟨Z1045,Z4812,Z1045,Z1045⟩,⟨Z1943,(R (R Z5360 u86 86) u120 120),Z1943,Z1943⟩,⟨(R u49 Z2927 49),Z6320,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z459,(R Z4128 u86 86),Z7773,Z459⟩,⟨(R u24 Z1200 24),(R Z4959 u12 12),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u44 Z2199 44),(R Z5660 u120 120),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u127 Z3165 127),Z6668,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z697,Z4356,Z697,Z697⟩,⟨(R u90 Z1422 90),(R Z5057 u86 86),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2400 u102 102),(R Z5956 u68 68),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3325,Z6942,Z3325,Z3325⟩⟩,⟨⟨(R Z885 u26 26),Z4668,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5205 u86 86) u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2624 113),Z6122,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3635,Z7177,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3697,Z7225,(R u65 Z27 65)⟩,⟨Z951,(R Z4733 u12 12),Z951,Z951⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5260,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,Z6174,Z2700,Z2700⟩⟩,⟨⟨Z271,Z4006,Z7597,Z271⟩,⟨Z1085,(R (R Z4905 u12 12) u86 86),Z1085,Z1085⟩,⟨Z2087,(R Z5399 u86 86),Z2087,Z2087⟩,⟨(R u122 (R u90 Z3004 90) 122),Z6458,(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨Z512,(R Z4190 u86 86),Z512,Z512⟩,⟨(R u122 (R u90 Z1318 90) 122),(R (R Z4999 u12 12) u120 120),(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨Z2326,(R Z5744 u120 120),Z2326,Z2326⟩,⟨(R u122 Z3222 122),(R Z6777 u68 68),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u15 Z731 15),Z4496,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1452,(R Z5084 u86 86),Z1452,Z1452⟩,⟨(R u49 Z2514 49),(R Z6000 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3460,Z6993,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,Z7254,(R u1 Z44 1)⟩,⟨Z978,Z4757,Z978,Z978⟩,⟨(R u100 Z1800 100),(R Z5300 u120 120),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2767,Z6222,Z2767,Z2767⟩⟩,⟨⟨(R u15 Z320 15),(R Z4050 u12 12),Z7688,(R u15 Z320 15)⟩,⟨Z1141,(R Z4924 u12 12),Z1141,Z1141⟩,⟨Z2135,Z5436,Z2135,Z2135⟩,⟨(R u127 Z3056 127),Z6540,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R Z4268 u86 86),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u90 Z1335 90),(R (R Z5027 u12 12) u102 102),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2355,(R (R Z5811 u102 102) u120 120),Z2355,Z2355⟩,⟨(R u127 Z3259 127),(R Z6861 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4548,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1508,Z5146,Z1508,Z1508⟩,⟨(R u113 Z2536 113),Z6052,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3533,Z7038,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,Z7343,(R u65 Z129 65)⟩,⟨Z1011,(R Z4788 u86 86),Z1011,Z1011⟩,⟨(R Z1919 u102 102),(R Z5326 u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2814 63),Z6280,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z406,(R Z4093 u12 12),Z7739,Z406⟩,⟨(R u24 Z1188 24),(R (R Z4944 u12 12) u86 86),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2171,(R Z5506 u120 120),Z2171,Z2171⟩,⟨(R u63 Z3125 63),Z6592,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z669,(R Z4306 u86 86),Z669,Z669⟩,⟨Z1389,(R Z5045 u12 12),Z1389,Z1389⟩,⟨Z2380,(R Z5857 u120 120),Z2380,Z2380⟩,⟨(R u127 Z3293 127),Z6913,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4624,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u90 Z1533 90),(R Z5190 u120 120),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6093,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3598,Z7129,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3882,Z7450,(R u65 Z226 65)⟩,⟨Z1064,(R Z4850 u102 102),Z1064,Z1064⟩,⟨(R Z1948 u40 40),(R Z5365 u86 86),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6338,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4146,Z7805,(R (R Z483 u12 12) u26 26)⟩,⟨(R u24 Z1207 24),(R Z4964 u12 12),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R Z2236 u108 108),Z5683,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3198 u58 58),(R Z6714 u68 68),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z706,Z4364,Z706,Z706⟩,⟨Z1426,(R Z5064 u102 102),Z1426,Z1426⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5964 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3352,Z6962,Z3352,Z3352⟩⟩,⟨⟨(R Z889 u26 26),(R Z4682 u120 120),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u24 Z1617 24),Z5211,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2635 113),Z6130,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3642,Z7186,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3661,Z7193,(R u1 Z8 1)⟩,⟨Z917,(R Z4700 u120 120),Z917,Z917⟩,⟨Z1655,Z5218,Z1655,Z1655⟩,⟨Z2669,Z6140,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z239 65),(R Z3976 u12 12),Z7484,(R u65 Z239 65)⟩,⟨(R Z1072 u86 86),Z4857,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2002 u40 40),(R (R Z5370 u86 86) u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2955 113),Z6414,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z489,Z4160,Z7837,Z489⟩,⟨(R Z1259 u26 26),(R Z4984 u12 12),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 Z2243 44),(R (R Z5722 u102 102) u120 120),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u122 Z3208 122),(R Z6728 u68 68),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨Z715,Z4438,Z715,Z715⟩,⟨(R u90 Z1432 90),(R Z5070 u120 120),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5978 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3378,Z6976,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3706,Z7235,(R u65 Z32 65)⟩,⟨Z966,(R Z4739 u12 12),Z966,Z966⟩,⟨(R Z1736 u36 36),Z5266,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2719 49),Z6190,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z294 u86 86),Z4020,Z7641,(R Z294 u86 86)⟩,⟨(R u24 Z1090 24),(R (R Z4912 u12 12) u102 102),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2108,(R (R Z5405 u86 86) u120 120),Z2108,Z2108⟩,⟨(R u122 (R u90 Z3009 90) 122),Z6480,(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4218 u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u122 (R u90 Z1324 90) 122),(R Z5006 u12 12),(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨Z2343,(R Z5790 u102 102),Z2343,Z2343⟩,⟨(R u127 Z3248 127),(R Z6821 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4512,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1481,Z5091,Z1481,Z1481⟩,⟨(R u113 Z2525 113),(R Z6018 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3489,Z7001,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3774,Z7269,(R u65 Z69 65)⟩,⟨(R u24 Z983 24),Z4772,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5309,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2776,Z6244,Z2776,Z2776⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4058 u12 12) u86 86),Z7697,(R u79 Z340 79)⟩,⟨Z1174,(R Z4930 u12 12),Z1174,Z1174⟩,⟨Z2141,Z5457,Z2141,Z2141⟩,⟨Z3080,Z6558,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4280 u86 86) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1356,(R Z5034 u12 12),Z1356,Z1356⟩,⟨Z2360,(R Z5825 u120 120),Z2360,Z2360⟩,⟨(R u63 Z3265 63),Z6889,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4594 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1516,(R Z5161 u102 102),Z1516,Z1516⟩,⟨Z2541,Z6066,Z2541,Z2541⟩,⟨Z3557,Z7051,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3860,Z7368,(R Z164 u36 36)⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z4795 u86 86),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z1930,(R (R Z5349 u86 86) u120 120),Z1930,Z1930⟩,⟨(R u127 Z2850 127),Z6302,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4106 u12 12),Z7755,(R u65 Z437 65)⟩,⟨(R u24 Z1193 24),(R (R (R Z4949 u12 12) u86 86) u120 120),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u122 Z2182 122),(R Z5621 u102 102),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u127 Z3151 127),Z6618,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z689,Z4326,Z689,Z689⟩,⟨Z1399,(R Z5050 u12 12),Z1399,Z1399⟩,⟨Z2390,(R Z5870 u120 120),Z2390,Z2390⟩,⟨(R Z3316 u120 120),Z6928,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4640 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1550 u86 86),(R Z5197 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2577 113),Z6104,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3615,Z7146,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3677,Z7199,(R u65 Z19 65)⟩,⟨Z938,Z4716,Z938,Z938⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5236,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2673 u36 36),Z6156,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z251,Z3984,Z7578,Z251⟩,⟨(R u24 Z1078 24),(R Z4886 u120 120),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2029,(R (R Z5386 u86 86) u102 102),Z2029,Z2029⟩,⟨(R u122 Z2994 122),Z6428,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨Z498,Z4168,Z498,Z498⟩,⟨(R u90 Z1267 90),(R Z4989 u12 12),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),Z5734,(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,⟨Z3213,(R Z6752 u68 68),Z3213,Z3213⟩⟩,⟨⟨Z719,Z4472,Z719,Z719⟩,⟨(R u90 Z1436 90),(R Z5076 u86 86),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u104 Z2495 104),(R Z5986 u68 68),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3417,Z6983,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,Z7240,(R u1 Z37 1)⟩,⟨(R u24 Z971 24),(R Z4747 u12 12),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1765,Z5288,Z1765,Z1765⟩,⟨(R u113 Z2733 113),Z6200,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4032,Z7649,(R (R Z298 u86 86) u102 102)⟩,⟨Z1094,(R Z4916 u12 12),Z1094,Z1094⟩,⟨Z2115,(R Z5410 u86 86),Z2115,Z2115⟩,⟨Z3018,Z6496,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z556 79),Z4240,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1328 90),(R Z5010 u12 12),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2348,(R Z5801 u102 102),Z2348,Z2348⟩,⟨(R u127 Z3252 127),(R Z6831 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4528,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1496,Z5131,Z1496,Z1496⟩,⟨(R u113 Z2529 113),Z6032,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3496,Z7012,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z88,Z3800,Z7288,Z88⟩,⟨(R u24 Z987 24),Z4780,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1875,(R Z5315 u86 86),Z1875,Z1875⟩,⟨(R (R Z2800 u102 102) u120 120),Z6254,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4072 u12 12),Z7710,(R u79 Z346 79)⟩,⟨(R Z1180 u88 88),(R Z4935 u12 12),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2149 44),Z5463,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u122 Z3101 122),Z6570,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4292 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1367,(R Z5038 u12 12),Z1367,Z1367⟩,⟨Z2364,(R Z5840 u120 120),Z2364,Z2364⟩,⟨(R u63 Z3269 63),Z6904,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z785 79),(R Z4602 u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1523 u26 26),Z5173,(R Z1523 u26 26),(R Z1523 u26 26)⟩,⟨(R u49 Z2547 49),Z6072,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3578,Z7098,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z194,Z3873,Z7432,Z194⟩,⟨Z1037,Z4802,Z1037,Z1037⟩,⟨Z1934,(R Z5356 u86 86),Z1934,Z1934⟩,⟨(R u24 Z2872 24),Z6314,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4116 u12 12),Z7764,(R u65 Z450 65)⟩,⟨(R u24 Z1197 24),(R Z4954 u12 12),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u44 Z2192 44),(R Z5654 u102 102),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3162 127),Z6660,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z694,Z4344,Z694,Z694⟩,⟨(R (R Z1415 u12 12) u26 26),(R (R Z5054 u12 12) u120 120),(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2397,Z5915,Z2397,Z2397⟩,⟨Z3320,Z6936,Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4656,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5202 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),Z6112,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3620,Z7167,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,Z7218,(R u65 Z23 65)⟩,⟨Z948,(R Z4726 u120 120),Z948,Z948⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5254,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2689 100),Z6164,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨Z267,Z4000,Z7588,Z267⟩,⟨Z1082,(R Z4901 u120 120),Z1082,Z1082⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5393 u86 86),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u122 (R u90 Z3001 90) 122),Z6452,(R u122 (R u90 Z3001 90) 122),(R u122 (R u90 Z3001 90) 122)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4180 u120 120),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1315 90),(R Z4996 u12 12),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2317,Z5739,Z2317,Z2317⟩,⟨Z3219,(R Z6762 u68 68),Z3219,Z3219⟩⟩,⟨⟨Z723,Z4488,Z723,Z723⟩,⟨Z1440,(R Z5081 u86 86),Z1440,Z1440⟩,⟨(R u49 Z2511 49),(R Z5994 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3452,Z6989,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,Z7246,(R u1 Z41 1)⟩,⟨(R u24 Z975 24),Z4751,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z1789 u36 36),(R Z5295 u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2745 113),Z6212,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4044,Z7665,(R u15 Z309 15)⟩,⟨Z1129,(R Z4920 u12 12),Z1129,Z1129⟩,⟨Z2131,(R (R Z5415 u86 86) u120 120),Z2131,Z2131⟩,⟨(R u127 Z3049 127),Z6534,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z4262 u86 86),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u122 (R u90 Z1332 90) 122),(R (R Z5024 u12 12) u102 102),(R u122 (R u90 Z1332 90) 122),(R u122 (R u90 Z1332 90) 122)⟩,⟨Z2352,(R Z5807 u102 102),Z2352,Z2352⟩,⟨(R u127 Z3256 127),(R Z6845 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4540,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1502,Z5137,Z1502,Z1502⟩,⟨(R u113 Z2533 113),Z6040,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3517,Z7031,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3826,Z7339,(R u65 Z126 65)⟩,⟨Z998,(R Z4784 u86 86),Z998,Z998⟩,⟨Z1897,(R Z5323 u86 86),Z1897,Z1897⟩,⟨(R (R Z2804 u86 86) u102 102),Z6270,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4086 u12 12) u102 102),Z7730,(R u104 Z383 104)⟩,⟨(R u24 Z1185 24),(R (R Z4940 u12 12) u86 86),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u122 Z2168 122),Z5497,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u122 Z3112 122),Z6586,(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4300 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1382,(R Z5042 u12 12),Z1382,Z1382⟩,⟨Z2375,Z5853,Z2375,Z2375⟩,⟨(R u63 Z3273 63),Z6908,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z789 79),(R Z4616 u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1529,Z5183,Z1529,Z1529⟩,⟨(R u122 (R u113 Z2569 113) 122),Z6088,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3591,Z7122,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3879,Z7440,(R u1 Z213 1)⟩,⟨Z1046,Z4827,Z1046,Z1046⟩,⟨Z1944,(R Z5361 u86 86),Z1944,Z1944⟩,⟨(R u49 Z2930 49),Z6326,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4130,Z7774,(R (R Z480 u12 12) u26 26)⟩,⟨(R u24 Z1201 24),(R Z4960 u12 12),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2229,Z5661,Z2229,Z2229⟩,⟨(R u127 Z3166 127),Z6692,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z702,(R Z4358 u120 120),Z702,Z702⟩,⟨(R u90 Z1423 90),Z5058,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2401,(R Z5958 u68 68),Z2401,Z2401⟩,⟨Z3327,Z6943,Z3327,Z3327⟩⟩,⟨⟨(R Z886 u26 26),Z4672,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5206 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2632 113),Z6124,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3637,Z7178,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3699,Z7227,(R u65 Z28 65)⟩,⟨Z960,(R Z4734 u12 12),Z960,Z960⟩,⟨Z1712,Z5262,Z1712,Z1712⟩,⟨(R u49 Z2706 49),Z6182,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z272,Z4008,Z7606,Z272⟩,⟨Z1086,(R Z4906 u12 12),Z1086,Z1086⟩,⟨Z2095,(R (R Z5400 u86 86) u120 120),Z2095,Z2095⟩,⟨(R u122 Z3005 122),Z6460,(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4191 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1319 90),(R Z5000 u12 12),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2327,(R Z5747 u120 120),Z2327,Z2327⟩,⟨Z3223,(R Z6782 u68 68),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z732 15),Z4500,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1454,(R (R Z5085 u86 86) u120 120),Z1454,Z1454⟩,⟨(R u49 Z2515 49),(R Z6006 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3462,Z6995,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,Z7255,(R u1 Z45 1)⟩,⟨Z979,(R Z4765 u120 120),Z979,Z979⟩,⟨Z1817,Z5301,Z1817,Z1817⟩,⟨Z2768,Z6224,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z328 79),(R Z4052 u12 12),Z7689,(R u79 Z328 79)⟩,⟨Z1142,(R Z4925 u12 12),Z1142,Z1142⟩,⟨Z2136,Z5443,Z2136,Z2136⟩,⟨(R u127 Z3061 127),Z6546,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),(R Z4270 u86 86),(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1341,(R (R Z5028 u12 12) u102 102),Z1341,Z1341⟩,⟨Z2356,(R Z5812 u102 102),Z2356,Z2356⟩,⟨(R u127 Z3260 127),(R Z6878 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4550,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1509,Z5147,Z1509,Z1509⟩,⟨(R u113 Z2537 113),Z6054,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3547,Z7040,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,Z7345,(R u65 Z130 65)⟩,⟨(R (R Z1017 u68 68) u88 88),(R (R Z4790 u86 86) u102 102),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R Z1920 u102 102),(R Z5341 u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2815 63),Z6282,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4096 u12 12),Z7742,(R u1 Z414 1)⟩,⟨(R u24 Z1189 24),(R (R Z4945 u12 12) u86 86),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u122 Z2172 122),(R Z5507 u120 120),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u63 Z3126 63),Z6596,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z671,(R Z4308 u86 86),Z671,Z671⟩,⟨Z1390,(R Z5046 u12 12),Z1390,Z1390⟩,⟨Z2381,Z5859,Z2381,Z2381⟩,⟨(R u127 Z3294 127),Z6914,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4626,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u90 Z1538 90),(R Z5191 u120 120),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2573 113),Z6094,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3602,Z7131,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3883,Z7451,(R u65 Z227 65)⟩,⟨Z1065,Z4852,Z1065,Z1065⟩,⟨(R Z1950 u40 40),(R Z5366 u86 86),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6340,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R Z484 u26 26),Z4148,Z7806,(R Z484 u26 26)⟩,⟨Z1235,(R Z4965 u12 12),Z1235,Z1235⟩,⟨(R Z2237 u108 108),Z5698,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3199 u58 58),(R Z6716 u68 68),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z708,Z4366,Z708,Z708⟩,⟨Z1427,Z5065,Z1427,Z1427⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5966 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3355,Z6969,Z3355,Z3355⟩⟩,⟨⟨(R u90 Z904 90),(R Z4684 u120 120),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1629,(R Z5213 u102 102),Z1629,Z1629⟩,⟨(R u113 Z2636 113),Z6132,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3644,Z7189,Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29659 ok29659)
