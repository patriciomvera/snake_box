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
private def s32402 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227955) (lf 990893079265738760) (lf 57349)) (node (lf 11342749829) (lf 116559171977292) (lf 7748542345840383574084) (lf 11342749829)) (node (lf 1564847) (lf 100060658843692) (lf 1564847) (lf 1564847)) (node (lf 7047274567) (lf 860278797688422412) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476885643) (lf 3514795) (lf 8707709956493916209164) (lf 11476885643)) (node (lf 102816082649227) (lf 756683909751963664) (lf 102816082649227) (lf 102816082649227)) (node (lf 59928551710733) (lf 8265006131814288850990) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449731119) (lf 1044940126843371540) (lf 7449731119) (lf 7449731119))) (node (node (lf 7748434236364146507923) (lf 89619862257680) (lf 8117477200926966628372) (lf 7748434236364146507923)) (node (lf 7583834129) (lf 756690504405811228) (lf 7583834129) (lf 7583834129)) (node (lf 1761367) (lf 7822347334334842257472) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 882810542271004722) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914386137229) (lf 10939662380) (lf 8707709970787567370278) (lf 103914386137229)) (node (lf 8120705081) (lf 92366493286440) (lf 8120705081) (lf 8120705081)) (node (lf 123709890928797) (lf 981902374027870294) (lf 123709890928797) (lf 123709890928797)) (node (lf 17249050873) (lf 1004423677276291154) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1204363) (lf 3408193) (lf 1062960569982205960) (lf 1204363)) (node (lf 127005875314855) (lf 113262784806990) (lf 127005875314855) (lf 127005875314855)) (node (lf 1614019) (lf 927847081589604396) (lf 1614019) (lf 1614019)) (node (lf 13282160193960349040680) (lf 909804095509356556) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 702640716170477700) (lf 3408241) (lf 6272631656766815633428) (lf 702640716170477700)) (node (lf 33538124898317) (lf 6715398548333900709904) (lf 33538124898317) (lf 33538124898317)) (node (lf 1843407) (lf 9150593962542034059310) (lf 1843407) (lf 1843407)) (node (lf 1990867) (lf 882810541331480612) (lf 1990867) (lf 1990867))) (node (node (lf 5838921751) (lf 107212853313564) (lf 6936741473815424745508) (lf 5838921751)) (node (lf 12685090995) (lf 7084369465202851627036) (lf 12685090995) (lf 12685090995)) (node (lf 991319) (lf 1008911877164236864) (lf 991319) (lf 991319)) (node (lf 14020102025498287898684) (lf 909828286174543928) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1319067) (lf 963877534318641198) (lf 8707773023381373927466) (lf 1319067)) (node (lf 32439015923739) (lf 9150404808059149271080) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827023) (lf 105014501302310) (lf 1827023) (lf 1827023)) (node (lf 3178761) (lf 909804095508938760) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3342663) (lf 7453223273088327909388) (lf 10000375941)) (node (lf 31338833174537) (lf 1135024766928781398) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027736546106338197510) (lf 981897974504865836) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8255266859) (lf 1062972117002059788) (lf 8255266859) (lf 8255266859))) (node (node (lf 11745239183) (lf 3506557) (lf 8117333085738890510356) (lf 11745239183)) (node (lf 3154436111) (lf 864770298393133072) (lf 3154436111) (lf 3154436111)) (node (lf 118211795902611) (lf 8265123229802647207990) (lf 118211795902611) (lf 118211795902611)) (node (lf 2040021) (lf 860288695038050342) (lf 2040021) (lf 2040021))) (node (node (lf 3959660571) (lf 92369915838504) (lf 8117396144929766834212) (lf 3959660571)) (node (lf 12684927125) (lf 9298023790048298139676) (lf 12684927125) (lf 12684927125)) (node (lf 138003407855819) (lf 1008923970718318668) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056891) (lf 1004411581708681284) (lf 1056891) (lf 1056891))) (node (node (lf 270365) (lf 107214598438966) (lf 7453331383668640809016) (lf 270365)) (node (lf 35738222026797) (lf 1116985074618302504) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876163) (lf 122607492284424) (lf 1876163) (lf 1876163)) (node (lf 3408153) (lf 828752495148040200) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13356032135) (lf 3293523) (lf 8707628891700623392780) (lf 13356032135)) (node (lf 128105521160357) (lf 702640709660016656) (lf 128105521160357) (lf 128105521160357)) (node (lf 99739700883462732043010058) (lf 123152819290156) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129722466349) (lf 1004406080929234964) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 87970662170764) (lf 783715955024183312) (lf 8707691946493453205524) (lf 87970662170764)) (node (lf 7583686701) (lf 9150539902853831098384) (lf 7583686701) (lf 7583686701)) (node (lf 46734814781461) (lf 9298113878533520130106) (lf 46734814781461) (lf 46734814781461)) (node (lf 9150697582724241866934) (lf 860288695306485802) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 33537050976269) (lf 102265520603180) (lf 8117477209723059650596) (lf 33537050976269)) (node (lf 101717107859607) (lf 1008892085954936860) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057749) (lf 8265123242996786741326) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023647) (lf 945864786217418822) (lf 2023647) (lf 2023647))) (node (node (lf 303139) (lf 105564055633984) (lf 7748515319844572790844) (lf 303139)) (node (lf 12685107357) (lf 1116985074618597416) (lf 12685107357) (lf 12685107357)) (node (lf 7047258149) (lf 115455096930312) (lf 7047258149) (lf 7047258149)) (node (lf 3309861) (lf 990885382684229640) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155655) (lf 3408183) (lf 891816085010481160) (lf 155655)) (node (lf 30239724216359) (lf 119857706909772) (lf 8707809066472044118084) (lf 30239724216359)) (node (lf 106115557171361) (lf 100063074762796) (lf 106115557171361) (lf 106115557171361)) (node (lf 16577798375) (lf 860285394758287372) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 3309923) (lf 8117450174931155845132) (lf 1155085)) (node (lf 837765199679471754) (lf 819734300642869264) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59929625468941) (lf 1008901980485681198) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040911023) (lf 1062930883168428052) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537312403) (lf 1135014318145765392) (lf 8707809040083765051412) (lf 10537312403)) (node (lf 1466419) (lf 9150341751067296202780) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 9298086860234290741312) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980598971) (lf 891810589130145842) (lf 16980598971) (lf 16980598971))) (node (node (lf 6936696433977169445004) (lf 136352529055788) (lf 7231925411090868355114) (lf 6936696433977169445004)) (node (lf 16711622839) (lf 7084333443002902364200) (lf 16711622839) (lf 16711622839)) (node (lf 1008927827197329564) (lf 9150593984532266614870) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17249018049) (lf 1044957723861254236) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597587) (lf 3547567) (lf 6051198665889813790732) (lf 1597587)) (node (lf 8486322024707362447522) (lf 981901280086278228) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1613893) (lf 1008911876090232876) (lf 1613893) (lf 1613893)) (node (lf 16712016103) (lf 945860934504169484) (lf 16712016103) (lf 16712016103))) (node (node (lf 85771370446980) (lf 3506545) (lf 7231862348601457147924) (lf 85771370446980)) (node (lf 3020201997) (lf 8264925050528321617936) (lf 3020201997) (lf 3020201997)) (node (lf 15034073232) (lf 7822257256844736544822) (lf 15034073232) (lf 15034073232)) (node (lf 16309182643) (lf 891802892548751396) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642887) (lf 954870333855924252) (lf 7748398213060121411620) (lf 14429642887)) (node (lf 12685041829) (lf 837755297698627612) (lf 12685041829) (lf 12685041829)) (node (lf 991329) (lf 1135012667536048192) (lf 991329) (lf 991329)) (node (lf 139105067180221) (lf 990896933730746424) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1826977) (lf 95668451278894) (lf 6936804531906789441586) (lf 1826977)) (node (lf 94905178124558541550600218) (lf 9150422822457658785832) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101304993) (lf 105013292728328) (lf 15101304993) (lf 15101304993)) (node (lf 3326217) (lf 738671705165299720) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3342667) (lf 6272640659568023879692) (lf 13221666949)) (node (lf 2751766537) (lf 1135026965952036954) (lf 2751766537) (lf 2751766537)) (node (lf 15503909063) (lf 963886874261880876) (lf 15503909063) (lf 15503909063)) (node (lf 15906726091) (lf 860278798225293332) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745222791) (lf 3408255) (lf 7305712375291212873748) (lf 11745222791)) (node (lf 96218744414351) (lf 8265006115321614434320) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953375891) (lf 864793388137316410) (lf 120410953375891) (lf 120410953375891)) (node (lf 1876181) (lf 882796792805621798) (lf 1876181) (lf 1876181))) (node (node (lf 10537361555) (lf 878301994170105896) (lf 7305757420083579682852) (lf 10537361555)) (node (lf 846777896962130068) (lf 981870486714155036) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 9224371956933029609626) (lf 1135026961187029068) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 909407) (lf 945863680263340100) (lf 909407) (lf 909407))) (node (node (lf 270353) (lf 102265520750650) (lf 7305793459875714990136) (lf 270353)) (node (lf 68723570860077) (lf 7896161319033439420456) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892547) (lf 105015977410568) (lf 1892547) (lf 1892547)) (node (lf 3473693) (lf 1044925280483049480) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9740061023700435124228) (lf 3293529) (lf 6936804511016068513804) (lf 9740061023700435124228)) (node (lf 1044936279962468516) (lf 702640714223419408) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 129207314800843) (lf 138546787516460) (lf 129207314800843) (lf 129207314800843)) (node (lf 110016824881924623630434348) (lf 891817739512496148) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 5570224147) (lf 878304191582781456) (lf 7748479269057321205780) (lf 5570224147)) (node (lf 4362461201) (lf 9298122862643030704144) (lf 4362461201) (lf 4362461201)) (node (lf 51132995510293) (lf 9150566947541339553850) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130793) (lf 1004410480452206634) (lf 16712130793) (lf 16712130793))) (node (node (lf 85837127537679366701088780) (lf 107215269134380) (lf 8707854084876131860516) (lf 85837127537679366701088780)) (node (lf 135801968320663) (lf 1134992876326748188) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057693) (lf 1117005965339525198) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445859000902036996286) (lf 1044943978019749958) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1351843) (lf 954870336271843392) (lf 7453376421863937851452) (lf 1351843)) (node (lf 16980123837) (lf 837765192095219756) (lf 16980123837) (lf 16980123837)) (node (lf 15906709733) (lf 122610311200776) (lf 15906709733) (lf 15906709733)) (node (lf 3309863) (lf 882803388063301640) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 1062952873400696840) (lf 1106053)) (node (lf 56628540203047) (lf 13087146060) (lf 7748542346939895201862) (lf 56628540203047)) (node (lf 9445602264933595545760) (lf 102259682132012) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040911015) (lf 1004403881369075724) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217707533) (lf 3228009) (lf 8707754992490189996044) (lf 42334217707533)) (node (lf 8633913991695749628042) (lf 927820693310373904) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12322920488879339946054) (lf 9150539919346505515054) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7584194665) (lf 860280998322323492) (lf 7584194665) (lf 7584194665))) (node (node (lf 117108525670533) (lf 107212853051420) (lf 6789149506826970382372) (lf 117108525670533)) (node (lf 11289920815357025861650) (lf 864776894657429532) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1108007568553951430) (lf 9150539929242110165056) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250171) (lf 846777891391242296) (lf 16846250171) (lf 16846250171))) (node (node (lf 8117414155484147122316) (lf 878301994572759086) (lf 7305757423382114566186) (lf 8117414155484147122316)) (node (lf 12953526441) (lf 8043564134837543878696) (lf 12953526441) (lf 12953526441)) (node (lf 1135030266232471708) (lf 9150593986731289870426) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3187075) (lf 1062977070374420584) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3260741) (lf 7231790286609372577804) (lf 1409359877)) (node (lf 1384489) (lf 1135023667417153620) (lf 1384489) (lf 1384489)) (node (lf 11953940565910645915652) (lf 116553870311468) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241449) (lf 990868890211549196) (lf 15638241449) (lf 15638241449))) (node (node (lf 5301739535) (lf 3424633) (lf 8560027921910960783380) (lf 5301739535)) (node (lf 7315234829) (lf 7084369458605781860368) (lf 7315234829) (lf 7315234829)) (node (lf 63227623530515) (lf 864791191529979958) (lf 63227623530515) (lf 63227623530515)) (node (lf 16980533461) (lf 1004418176631062564) (lf 16980533461) (lf 16980533461))) (node (node (lf 172041) (lf 1008892084880695324) (lf 6789203550022498926628) (lf 172041)) (node (lf 1466533) (lf 9150422815860589019164) (lf 1466533) (lf 1466533)) (node (lf 104575551798932480008470554) (lf 981897974504865868) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141304224653533) (lf 1044957721445335096) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1826971) (lf 1135014320159031342) (lf 7748479285549995622450) (lf 1826971)) (node (lf 102816351084699) (lf 8043645199630836695080) (lf 102816351084699) (lf 102816351084699)) (node (lf 942181) (lf 90166329114632) (lf 942181) (lf 942181)) (node (lf 3408145) (lf 882786895388639240) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1006706695) (lf 3408207) (lf 8707610877302113878028) (lf 1006706695)) (node (lf 57727112224777) (lf 1117015865977405536) (lf 57727112224777) (lf 57727112224777)) (node (lf 15637995717) (lf 1135023662652096556) (lf 15637995717) (lf 15637995717)) (node (lf 16846250187) (lf 801722101760671764) (lf 16846250187) (lf 16846250187))) (node (node (lf 9346855575561) (lf 3539327) (lf 8560090972305744085012) (lf 9346855575561)) (node (lf 855780147877691534) (lf 927820693310636048) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206032956583854226) (lf 864793390553235514) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986667575) (lf 1004418176765280294) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627475) (lf 107213658619944) (lf 8560136017098110894116) (lf 12550627475)) (node (lf 30239992635415) (lf 7896134290838605381660) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555817037) (lf 136347495825484) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105583) (lf 1044942872669577284) (lf 2105583) (lf 2105583))) (node (node (lf 6509830161) (lf 963877535123947578) (lf 8707746009480191049784) (lf 6509830161)) (node (lf 68723839311901) (lf 8265105207707556298792) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925283) (lf 122608700391432) (lf 1925283) (lf 1925283)) (node (lf 3408159) (lf 828753594659684360) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2885902347) (lf 3490139) (lf 8117396131735627300876) (lf 2885902347)) (node (lf 32438747504683) (lf 6715371526736136437776) (lf 32438747504683) (lf 32438747504683)) (node (lf 1053955576127045770) (lf 819750797209681966) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 138554371817700) (lf 909808494965243924) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10134659219) (lf 107212048007184) (lf 7305793440084505690132) (lf 10134659219)) (node (lf 3020234769) (lf 9150593946049359642640) (lf 3020234769) (lf 3020234769)) (node (lf 14295916741) (lf 1116994970223247418) (lf 14295916741) (lf 14295916741)) (node (lf 17249018041) (lf 909832139498405930) (lf 17249018041) (lf 17249018041))) (node (node (lf 85837127663781805736230924) (lf 113262784528428) (lf 7231925408891845099558) (lf 85837127663781805736230924)) (node (lf 9076653869361651826838) (lf 837761893560320040) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718491165) (lf 9150548947436481200212) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067553) (lf 1004418179181199434) (lf 8658067553) (lf 8658067553))) (node (node (lf 1351717) (lf 107215269527616) (lf 8707773033276978577468) (lf 1351717)) (node (lf 1564735) (lf 954858784151683116) (lf 1564735) (lf 1564735)) (node (lf 1941733) (lf 129749620613128) (lf 1941733) (lf 1941733)) (node (lf 3309867) (lf 990889780730806280) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597573) (lf 3277117) (lf 1044942872669356040) (lf 1597573)) (node (lf 100617059377319) (lf 954876383787122766) (lf 8707854105766852788298) (lf 100617059377319)) (node (lf 565315) (lf 102262098051116) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 1004410478438940684) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017453136398098442) (lf 3244397) (lf 8707773006888699510796) (lf 81000834017453136398098442)) (node (lf 7315234859) (lf 1008885487811002384) (lf 7315234859) (lf 7315234859)) (node (lf 16040714443) (lf 9150548926545760272430) (lf 16040714443) (lf 16040714443)) (node (lf 8255332403) (lf 828752497765449764) (lf 8255332403) (lf 8255332403))) (node (node (lf 1237015) (lf 837759151358033948) (lf 8560036937906308562980) (lf 1237015)) (node (lf 12550824083) (lf 85769423519772) (lf 12550824083) (lf 12550824083)) (node (lf 9076798001593970114710) (lf 963875880890449984) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025499227553884) (lf 1004410481391730744) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 778273) (lf 107214061273134) (lf 8560172049193664806954) (lf 778273)) (node (lf 1116998273120780456) (lf 9297942731852075089960) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778319) (lf 1135030259722092640) (lf 778319) (lf 778319)) (node (lf 3285391) (lf 801717702841434120) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 6272631652368769122316) (lf 4630618117)) (node (lf 57727112241189) (lf 117658683834454) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 7516815404) (lf 1630279) (lf 1630279)) (node (lf 8255283307) (lf 1044957718492545036) (lf 8255283307) (lf 8255283307))) (node (node (lf 5301723143) (lf 3375485) (lf 8117315071340380995604) (lf 5301723143)) (node (lf 59927477723149) (lf 7084387473004291375120) (lf 59927477723149) (lf 59927477723149)) (node (lf 102158438020455122562727954) (lf 100063074943030) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980582613) (lf 1062954526426628132) (lf 16980582613) (lf 16980582613))) (node (node (lf 10330428900450144256008) (lf 107212853608476) (lf 7231952429390097743908) (lf 10330428900450144256008)) (node (lf 1548473) (lf 7822284264148849655836) (lf 1548473) (lf 1548473)) (node (lf 138003542139091) (lf 1008922871206674508) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980484285) (lf 891816086688284732) (lf 16980484285) (lf 16980484285))) (node (node (lf 1564815) (lf 954863187500105782) (lf 8117450195821876772914) (lf 1564815)) (node (lf 9224227824150620029082) (lf 9298023796645367906344) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106994141370981130044981282) (lf 105014769303560) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178773) (lf 1062930883167813640) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3539279) (lf 7305676342096147333132) (lf 11208351879)) (node (lf 57728185999369) (lf 138549404860528) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663051) (lf 1117010363385823276) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 860288693830090772) (lf 1941613) (lf 1941613))) (node (node (lf 1140957193) (lf 756694357259911184) (lf 7453313349478921994260) (lf 1140957193)) (node (lf 8781505959233624260750) (lf 8265069165716397735952) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704933445) (lf 1008908577555447866) (lf 5704933445) (lf 5704933445)) (node (lf 16577880247) (lf 1044926379995160614) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698373275) (lf 1116999921246863400) (lf 8560172045895129923620) (lf 14698373275)) (node (lf 93696104730989123407855638) (lf 8265105201110486532124) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605901) (lf 8043744299713359953998) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056431) (lf 1062972120760156228) (lf 2056431) (lf 2056431))) (node (node (lf 15100813469) (lf 102265521045562) (lf 8117513249515194957880) (lf 15100813469)) (node (lf 11658900734477227884572) (lf 981877085260431400) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 8929278100447367282850) (lf 111063492804616) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178789) (lf 828755793682972680) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11476770955) (lf 3408225) (lf 7453331359479384997900) (lf 11476770955)) (node (lf 90067113590792198824411146) (lf 7600815242275805528080) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928551710789) (lf 7600923345159537033262) (lf 59928551710789) (lf 59928551710789)) (node (lf 16913375460) (lf 1004418175557320724) (lf 16913375460) (lf 16913375460))) (node (node (lf 14161207443) (lf 954870333050617872) (lf 8560172037099036901396) (lf 14161207443)) (node (lf 7583670289) (lf 9298275985030361579536) (lf 7583670289) (lf 7583670289)) (node (lf 121510330671253) (lf 1008911876090331200) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056315) (lf 1004423674591936554) (lf 2056315) (lf 2056315))) (node (node (lf 121506572230797) (lf 119859854393388) (lf 8707691956389057855526) (lf 121506572230797)) (node (lf 66524816023607) (lf 954855485616783400) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053766869) (lf 9150593983432754987092) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658034753) (lf 1044957722653294666) (lf 8658034753) (lf 8658034753))) (node (node (lf 10773348923201055662114) (lf 1135012667535679552) (lf 8707854098070271393852) (lf 10773348923201055662114)) (node (lf 516143) (lf 1116988373152940076) (lf 516143) (lf 516143)) (node (lf 1876133) (lf 1004384090159480844) (lf 1876133) (lf 1876133)) (node (lf 3211569) (lf 882806686598234120) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 90117) (lf 3277107) (lf 1044936275599491080) (lf 90117)) (node (lf 15369314469) (lf 116561319460940) (lf 8117477227315245695044) (lf 15369314469)) (node (lf 1581121) (lf 954863182198259756) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 1004393985764278284) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624369291) (lf 3539297) (lf 7305793435686459179020) (lf 13624369291)) (node (lf 129205167055019) (lf 9150341744470226436112) (lf 129205167055019) (lf 129205167055019)) (node (lf 59929625468997) (lf 864786793483468846) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943823) (lf 1044916484390510612) (lf 16040943823) (lf 16040943823))) (node (node (lf 1220629) (lf 107212048302096) (lf 8560199058696801173524) (lf 1220629)) (node (lf 11215908652483279650832) (lf 7822176177757792567324) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 5839151175) (lf 7896134310629814681664) (lf 5839151175) (lf 5839151175)) (node (lf 16980599027) (lf 882803389875388466) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506572181645) (lf 7516741676) (lf 8707755006783841157158) (lf 121506572181645)) (node (lf 8120639529) (lf 1116985074618040360) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218653) (lf 9150566962934502342742) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050849) (lf 1044957723190165586) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1335435) (lf 3440961) (lf 1044956066809085960) (lf 1335435)) (node (lf 100617059360903) (lf 1117005970372755534) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630403) (lf 954868679756480556) (lf 1630403) (lf 1630403)) (node (lf 13282196222757368004648) (lf 909832137485139980) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 702640716170477700) (lf 3441009) (lf 6567779561946705330196) (lf 702640716170477700)) (node (lf 59927477723179) (lf 7084333429808762830864) (lf 59927477723179) (lf 59927477723179)) (node (lf 1695889) (lf 1116988373153480750) (lf 1695889) (lf 1695889)) (node (lf 1990835) (lf 882795693293994020) (lf 1990835) (lf 1990835))) (node (node (lf 12282159251) (lf 927831143905607708) (lf 7231889378995314442276) (lf 12282159251)) (node (lf 12416606373) (lf 8264961085922410414108) (lf 12416606373) (lf 12416606373)) (node (lf 8120967253) (lf 9150593972437638709312) (lf 8120967253) (lf 8120967253)) (node (lf 16980599021) (lf 945860937456959544) (lf 16980599021) (lf 16980599021))) (node (node (lf 1319063) (lf 981891932828155950) (lf 8707809052178392956970) (lf 1319063)) (node (lf 67623924949035) (lf 7084387486198430908456) (lf 67623924949035) (lf 67623924949035)) (node (lf 1843297) (lf 105012755791880) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 990868890009567240) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074117765) (lf 3162443) (lf 7748371178268217606156) (lf 11074117765)) (node (lf 57728185999399) (lf 1008926176385433690) (lf 57728185999399) (lf 57728185999399)) (node (lf 12027736550504384708614) (lf 1008919572671741996) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7181262891) (lf 860277698713649172) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892722831) (lf 3539325) (lf 8707628896098669903892) (lf 13892722831)) (node (lf 7449468967) (lf 7600923328666862616592) (lf 7449468967) (lf 7449468967)) (node (lf 133605361361107) (lf 1008906379606097974) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980418773) (lf 1004403883113906214) (lf 16980418773) (lf 16980418773))) (node (node (lf 6107144219) (lf 92363473387560) (lf 8560118002699601379364) (lf 6107144219)) (node (lf 1548453) (lf 927827290380402716) (lf 1548453) (lf 1548453)) (node (lf 9224371956933029675210) (lf 1117010363385823308) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056863) (lf 909834889686761540) (lf 1056863) (lf 1056863))) (node (node (lf 2214830097) (lf 1116999922186387510) (lf 7748479288848530505784) (lf 2214830097)) (node (lf 35738222026781) (lf 1134999473396219944) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876131) (lf 105015708942344) (lf 1876131) (lf 1876131)) (node (lf 3490073) (lf 846766893925957640) (lf 3490073) (lf 3490073)))) (node (node (node (lf 891803995751956615) (lf 3342675) (lf 6789203536828359393292) (lf 891803995751956615)) (node (lf 101166412513444) (lf 6420169578360718196752) (lf 101166412513444) (lf 101166412513444)) (node (lf 99740291179273090748661770) (lf 1117015860944044076) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68726792233005) (lf 882810540257738772) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1204243) (lf 878297594512916496) (lf 7231970434992514236436) (lf 1204243)) (node (lf 4362461225) (lf 8265105194513416765456) (lf 4362461225) (lf 4362461225)) (node (lf 6241820741) (lf 8265105217603160948794) (lf 6241820741) (lf 6241820741)) (node (lf 2039929) (lf 860290894329774122) (lf 2039929) (lf 2039929))) (node (node (lf 51129237020685) (lf 107214866432044) (lf 8560199067492894195748) (lf 51129237020685)) (node (lf 135802102669479) (lf 9150593952646429409308) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555767837) (lf 1008919573745631310) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023615) (lf 1004418178912763974) (lf 2023615) (lf 2023615))) (node (node (lf 319523) (lf 107215269232704) (lf 8117450201319434911804) (lf 319523)) (node (lf 16980091067) (lf 1134999473396514856) (lf 16980091067) (lf 16980091067)) (node (lf 7315693637) (lf 122609640030216) (lf 7315693637) (lf 7315693637)) (node (lf 3326245) (lf 1044928579017981960) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155659) (lf 3424567) (lf 909830483788398600) (lf 155659)) (node (lf 30239321546759) (lf 119859854393420) (lf 8560280149878373056580) (lf 30239321546759)) (node (lf 141300197728441) (lf 1116992771199516716) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257863) (lf 1004400582834143244) (lf 15638257863) (lf 15638257863))) (node (node (lf 42332338626571) (lf 3342691) (lf 8560172032700990390284) (lf 42332338626571)) (node (lf 1053944579064422562) (lf 837748699420786704) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12249124504285601153036) (lf 95665028431918) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040714415) (lf 1062972117538930708) (lf 16040714415) (lf 16040714415))) (node (node (lf 117108525670547) (lf 756694358065217564) (lf 8560280123490093989908) (lf 117108525670547)) (node (lf 32439284424723) (lf 9297915703657241051164) (lf 32439284424723) (lf 32439284424723)) (node (lf 118211661586583) (lf 7896161332227578953792) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315739) (lf 909832140035276850) (lf 16846315739) (lf 16846315739))) (node (node (lf 8117288054694580748428) (lf 138549404860460) (lf 6936804527508742930474) (lf 8117288054694580748428)) (node (lf 106115288719529) (lf 783718699239850024) (lf 106115288719529) (lf 106115288719529)) (node (lf 9298167940976811344028) (lf 9298167937122211463254) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17248821441) (lf 1062970465587028060) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 6272559594774731063308) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 1008922877850550356) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940565911115702338) (lf 105560632983596) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 136904835915945) (lf 945832893937762316) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 85771571798148) (lf 3252619) (lf 7305649324896429572116) (lf 85771571798148)) (node (lf 7315234853) (lf 783705507516235792) (lf 7315234853) (lf 7315234853)) (node (lf 1728595) (lf 864791189114060854) (lf 1728595) (lf 1728595)) (node (lf 16980582643) (lf 1004411579561197604) (lf 16980582643) (lf 16980582643))) (node (node (lf 14429905047) (lf 963859940924637212) (lf 8117333094534983532580) (lf 14429905047)) (node (lf 12685041813) (lf 7822257242551085383708) (lf 12685041813) (lf 12685041813)) (node (lf 1549304248956272724) (lf 9298276011418640646208) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 139105067049149) (lf 990893079467360312) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1269911) (lf 1116988376039227438) (lf 7231952437086679138354) (lf 1269911)) (node (lf 103916399648939) (lf 864783492532666408) (lf 103916399648939) (lf 103916399648939)) (node (lf 1153045214564941984) (lf 81370235961352) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3244301) (lf 801722100888010760) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221798021) (lf 3375437) (lf 6936723446222775697420) (lf 13221798021)) (node (lf 7046766629) (lf 123156241973344) (lf 7046766629) (lf 7046766629)) (node (lf 14430036103) (lf 1008922871206674476) (lf 14430036103) (lf 14430036103)) (node (lf 15906726059) (lf 1004393986301149204) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892706439) (lf 3441023) (lf 7453286327881157722132) (lf 13892706439)) (node (lf 131403384971431) (lf 864770300809052176) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206034056162730178) (lf 7600923351756606799930) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135043461781422292) (lf 1004410480183771174) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 10537361547) (lf 864783498371137576) (lf 7453331372673524531236) (lf 10537361547)) (node (lf 1499191) (lf 1008892084881031196) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 123152819290188) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138689183988937637950) (lf 1004418178778546244) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 532513) (lf 927843788759089210) (lf 7453367412465659838520) (lf 532513)) (node (lf 68723570860061) (lf 8265096200508301541416) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892515) (lf 122608163454984) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 1062939679260966920) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1138699) (lf 3359067) (lf 7231952416195958210572) (lf 1138699)) (node (lf 127555698237606) (lf 9150287701274697891856) (lf 127555698237606) (lf 127555698237606)) (node (lf 129207314768011) (lf 1135043453861691436) (lf 129207314768011) (lf 129207314768011)) (node (lf 110016824868412175078228012) (lf 891794096455729172) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5570256915) (lf 864780748316999696) (lf 8117414150532183326740) (lf 5570256915)) (node (lf 7583834159) (lf 8265123208911926280208) (lf 7583834159) (lf 7583834159)) (node (lf 121510330785989) (lf 1008908578629353530) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130745) (lf 891817740988891178) (lf 16712130745) (lf 16712130745))) (node (node (lf 85837127663781805736280084) (lf 10939367468) (lf 8707908128071660404772) (lf 85837127663781805736280084)) (node (lf 7010591510958326464662) (lf 9298275991627431346204) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718556749) (lf 9298276019115222040654) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105473) (lf 1062958370959122502) (lf 2105473) (lf 2105473))) (node (node (lf 1368227) (lf 981891934036115520) (lf 8707755018878469062716) (lf 1368227)) (node (lf 139101174472861) (lf 864786790262095916) (lf 139101174472861) (lf 139101174472861)) (node (lf 1908965) (lf 127556167467016) (lf 1908965) (lf 1908965)) (node (lf 3162411) (lf 891810587452260360) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 909834881834975240) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 136352529055820) (lf 8707773038774536716358) (lf 88858040197222780681601030)) (node (lf 1153027620231151776) (lf 954865381221548076) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577781959) (lf 1004406080392364044) (lf 16577781959) (lf 16577781959))) (node (node (lf 42334217805837) (lf 3309929) (lf 7748542315054057996300) (lf 42334217805837)) (node (lf 3020251173) (lf 954842291477250064) (lf 3020251173) (lf 3020251173)) (node (lf 12322920488879339945998) (lf 8043744282121173909550) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13577380161132323242088) (lf 860285396368900132) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14295474325) (lf 783715955829489692) (lf 6936723459416915230756) (lf 14295474325)) (node (lf 12550856883) (lf 85767007600668) (lf 12550856883) (lf 12550856883)) (node (lf 999917328870719638) (lf 9298113881832055013440) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846119099) (lf 1004406083345154104) (lf 16846119099) (lf 16846119099))) (node (node (lf 8117414157133615890572) (lf 837765199141748782) (lf 7453331375972059414570) (lf 8117414157133615890572)) (node (lf 16711688377) (lf 8264925063722461151272) (lf 16711688377) (lf 16711688377)) (node (lf 794719) (lf 9298167939321234718810) (lf 794719) (lf 794719)) (node (lf 3195139) (lf 666609712007053320) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 7453151215494289850380) (lf 2483101701)) (node (lf 2751782949) (lf 981902379597906006) (lf 2751782949) (lf 2751782949)) (node (lf 97926681115943859833552900) (lf 117653516156972) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16712016041) (lf 1004423672578670604) (lf 16712016041) (lf 16712016041))) (node (node (lf 3154239499) (lf 3449251) (lf 8707601874500905631764) (lf 3154239499)) (node (lf 33538124849165) (lf 8264961079325340647440) (lf 33538124849165) (lf 33538124849165)) (node (lf 102158438020456222141603906) (lf 9150449851752004452406) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2072819) (lf 990896932388569124) (lf 2072819) (lf 2072819))) (node (node (lf 466965) (lf 1008895937198424092) (lf 6936777502612443775012) (lf 466965)) (node (lf 1466517) (lf 9297996768450533867548) (lf 1466517) (lf 1466517)) (node (lf 104576584825608357357961242) (lf 1008919572671742028) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224653501) (lf 1062972119954849848) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1237135) (lf 878307492667850806) (lf 7305793456577180106802) (lf 1237135)) (node (lf 138001260044443) (lf 8265006128515753967656) (lf 138001260044443) (lf 138001260044443)) (node (lf 876647) (lf 122606552645640) (lf 876647) (lf 876647)) (node (lf 3457297) (lf 909808493555515400) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617319431) (lf 3440975) (lf 6789167508031340363788) (lf 2617319431)) (node (lf 3825541129) (lf 1135030264486920288) (lf 3825541129) (lf 3825541129)) (node (lf 1908935) (lf 981902372551442476) (lf 1908935) (lf 1908935)) (node (lf 16846250155) (lf 860285395295158292) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140973581) (lf 95668450910254) (lf 6936804515414115024916) (lf 1140973581)) (node (lf 1071961176664260774) (lf 1008885487811264528) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206034056095482002) (lf 9150449853951027707962) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 990896932522786854) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698111123) (lf 963877533915988008) (lf 8707709969688055742500) (lf 14698111123)) (node (lf 65424633258023) (lf 8265069172313467502620) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057755) (lf 1135043453861691468) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105567) (lf 1044957722250641476) (lf 2105567) (lf 2105567))) (node (node (lf 6510092321) (lf 981891933633462330) (lf 8707755016679445807160) (lf 6510092321)) (node (lf 68723570745373) (lf 963862686750916648) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990851) (lf 108864469516296) (lf 1990851) (lf 1990851)) (node (lf 3440927) (lf 846767993437601800) (lf 3440927) (lf 3440927)))) (node (node (node (lf 5033517067) (lf 3539291) (lf 8707691942095406694412) (lf 5033517067)) (node (lf 32438613270539) (lf 6862945479326081286160) (lf 32438613270539) (lf 32438613270539)) (node (lf 1053962173196812426) (lf 7084387489496965791790) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906717924) (lf 1004413777510744084) (lf 15906717924) (lf 15906717924))) (node (node (lf 10403094675) (lf 927831143100301328) (lf 7453367392674450538516) (lf 10403094675)) (node (lf 7583670313) (lf 9298167898639304491024) (lf 7583670313) (lf 7583670313)) (node (lf 117112149942421) (lf 1135009369001164858) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712016057) (lf 1004413778987139114) (lf 16712016057) (lf 16712016057))) (node (node (lf 86322065875085) (lf 117658683621420) (lf 6936804525309719674918) (lf 86322065875085)) (node (lf 9076653868811560468630) (lf 864783491727196200) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890978005) (lf 9298122900026426048596) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658067521) (lf 990902975072010314) (lf 8658067521) (lf 8658067521))) (node (node (lf 24741763391493) (lf 1116998271643877440) (lf 8560235109484052758588) (lf 24741763391493)) (node (lf 532543) (lf 981880382318559276) (lf 532543) (lf 532543)) (node (lf 15906676933) (lf 129757338238984) (lf 15906676933) (lf 15906676933)) (node (lf 3326251) (lf 1044932977064558600) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138823) (lf 3309885) (lf 1062957271447273480) (lf 1138823)) (node (lf 96218610196615) (lf 963883580894396494) (lf 8707908148962381332554) (lf 96218610196615)) (node (lf 581699) (lf 1116994970222805036) (lf 581699) (lf 581699)) (node (lf 66528037642343) (lf 891817738975625228) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81000834017453136398098436) (lf 3342701) (lf 8707809035685718540300) (lf 81000834017453136398098436)) (node (lf 33538124898341) (lf 79172353753104) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893197967) (lf 981880383795314734) (lf 13893197967) (lf 13893197967)) (node (lf 7718199347) (lf 1004403882979688484) (lf 7718199347) (lf 7718199347))) (node (node (lf 450583) (lf 864780749122306076) (lf 8707610890496253411364) (lf 450583)) (node (lf 16308986035) (lf 1116978477548273692) (lf 16308986035) (lf 16308986035)) (node (lf 712789) (lf 9150548936441364922432) (lf 712789) (lf 712789)) (node (lf 14020102025499227553852) (lf 891817741928415288) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 221199) (lf 927848737299611694) (lf 8707746001783609655338) (lf 221199)) (node (lf 1531963) (lf 7084369471799921393704) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 9298276029010826690656) (lf 1843423) (lf 1843423)) (node (lf 3293443) (lf 828739301008310280) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3227975) (lf 6789140486433576091660) (lf 2483200005)) (node (lf 3825541159) (lf 117660831318102) (lf 3825541159) (lf 3825541159)) (node (lf 47834057990151) (lf 136347495530540) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742795) (lf 1062926485121654796) (lf 7315742795) (lf 7315742795))) (node (node (lf 5301985295) (lf 3391869) (lf 6567806583544469602324) (lf 5301985295)) (node (lf 90673421238057828838834188) (lf 8264979093723850162192) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 102158438020456222074355730) (lf 1116992771199696950) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2072825) (lf 1062939679261450276) (lf 2072825) (lf 2072825))) (node (node (lf 1269787) (lf 1116982328255512604) (lf 7305739405685070168100) (lf 1269787)) (node (lf 12416491669) (lf 8265006121918684200988) (lf 12416491669) (lf 12416491669)) (node (lf 121510733439131) (lf 1117009263874179148) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980353213) (lf 1004423675799896124) (lf 16980353213) (lf 16980353213))) (node (node (lf 1826959) (lf 954870335600754742) (lf 8560172053591711318066) (lf 1826959)) (node (lf 9224227824150619963546) (lf 954855485617045544) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892581) (lf 122606955347976) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 747687700647411720) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3162451) (lf 7748398199865981878284) (lf 13355835527)) (node (lf 101716168335525) (lf 138551552344176) (lf 101716168335525) (lf 101716168335525)) (node (lf 50033081294923) (lf 1008926169741606956) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129722712141) (lf 828743701672427540) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10035172900632860393480) (lf 878294295977984016) (lf 7748461254658811691028) (lf 10035172900632860393480)) (node (lf 3154485289) (lf 7896161305839299887120) (lf 3154485289) (lf 3154485289)) (node (lf 5704933397) (lf 1116994970222952506) (lf 5704933397) (lf 5704933397)) (node (lf 16577781975) (lf 1062954526560845862) (lf 16577781975) (lf 16577781975))) (node (node (lf 8043618171440365453450) (lf 95668450738220) (lf 8707745998485074772004) (lf 8043618171440365453450)) (node (lf 93696104730989123407757334) (lf 8265123215508996046876) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398229021) (lf 8265105228598277226574) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056415) (lf 909835989198389318) (lf 2056415) (lf 2056415))) (node (node (lf 12953329809) (lf 107214866874426) (lf 8707854095871248138296) (lf 12953329809)) (node (lf 12953559227) (lf 1008898683024703528) (lf 12953559227) (lf 12953559227)) (node (lf 1876069) (lf 111057050353672) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 846770192460890120) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13624254603) (lf 3440993) (lf 7748479264659274694668) (lf 13624254603)) (node (lf 90068884532267570048622626) (lf 7822176171160722800656) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 42336231399437) (lf 7822284274044454305838) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 990896931314827284) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 963877532305375248) (lf 8707745989688981749780) (lf 12013756563)) (node (lf 4362412049) (lf 756690502258327580) (lf 4362412049) (lf 4362412049)) (node (lf 14832803989) (lf 105560633081920) (lf 14832803989) (lf 14832803989)) (node (lf 8389615731) (lf 1062942977796333610) (lf 8389615731) (lf 8389615731))) (node (node (lf 88521223348365) (lf 123156241842220) (lf 7231970444888118886438) (lf 88521223348365)) (node (lf 3825655849) (lf 963862685005742120) (lf 3825655849) (lf 3825655849)) (node (lf 121510733455517) (lf 9298167936022699835476) (lf 121510733455517) (lf 121510733455517)) (node (lf 8657969249) (lf 1062960569982378058) (lf 8657969249) (lf 8657969249))) (node (node (lf 88255274378863047984037892) (lf 1135014321366990912) (lf 8707908141265799938108) (lf 88255274378863047984037892)) (node (lf 1581247) (lf 1135002771930857516) (lf 1581247) (lf 1581247)) (node (lf 15369543845) (lf 860277698176778252) (lf 15369543845) (lf 15369543845)) (node (lf 3244337) (lf 891813885987192840) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 155653) (lf 3326259) (lf 1062950674377408520) (lf 155653)) (node (lf 1026913085091496068) (lf 117658683621452) (lf 8560199085085080240196) (lf 1026913085091496068)) (node (lf 4362575929) (lf 963870381587218476) (lf 4362575929) (lf 4362575929)) (node (lf 6912794663) (lf 860280996711710732) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624500363) (lf 3162467) (lf 7453367388276404027404) (lf 13624500363)) (node (lf 129204361715851) (lf 9297915697060171284496) (lf 129204361715851) (lf 129204361715851)) (node (lf 51132458639373) (lf 9150449847353957941294) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943791) (lf 1044957719029415956) (lf 16040943791) (lf 16040943791))) (node (node (lf 5704491029) (lf 1116999919636250640) (lf 8707773011286746021908) (lf 5704491029)) (node (lf 11216124835161132335144) (lf 8264898035527627112476) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 7986667603) (lf 8265069192104676802624) (lf 7986667603) (lf 7986667603)) (node (lf 16980599019) (lf 1004410480989077554) (lf 16980599019) (lf 16980599019))) (node (node (lf 121508719730837) (lf 13087146028) (lf 7748542329347709157414) (lf 121508719730837)) (node (lf 12953526455) (lf 1134999473395957800) (lf 12953526455) (lf 12953526455)) (node (lf 139103053717661) (lf 9298140915524447191126) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249050817) (lf 1062964968028889170) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1597579) (lf 3506497) (lf 1062970465587003400) (lf 1597579)) (node (lf 127005875364007) (lf 1135020368882270286) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663171) (lf 963875879145439276) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860044840) (lf 909804096918732812) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 79174300680324) (lf 3457393) (lf 6789140490831622602772) (lf 79174300680324)) (node (lf 59926403964941) (lf 7822203192758487072784) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101190289) (lf 1135002771931398190) (lf 15101190289) (lf 15101190289)) (node (lf 16577880275) (lf 1004410480049553444) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429642899) (lf 927848736091652124) (lf 7305676355290286866468) (lf 14429642899)) (node (lf 12416606357) (lf 9150404801462079504412) (lf 12416606357) (lf 12416606357)) (node (lf 794709) (lf 9298167925027583557696) (lf 794709) (lf 794709)) (node (lf 16980599005) (lf 945857083193573432) (lf 16980599005) (lf 16980599005))) (node (node (lf 1319055) (lf 1008901984982138926) (lf 8707854088174666743850) (lf 1319055)) (node (lf 67623924949019) (lf 8264979106917989695528) (lf 67623924949019) (lf 67623924949019)) (node (lf 12987084341976450695200) (lf 76972189384712) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3227913) (lf 1044912086343319560) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221601413) (lf 3244363) (lf 8560027917512914272268) (lf 13221601413)) (node (lf 57727112241161) (lf 119859854573658) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217821735768159698950) (lf 113257214492716) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960235) (lf 738671709124853780) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745222795) (lf 3359103) (lf 6789203541226405904404) (lf 11745222795)) (node (lf 25841409253391) (lf 7822284257551779889168) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410819158163) (lf 9298167919530025418806) (lf 120410819158163) (lf 120410819158163)) (node (lf 2072805) (lf 860290894061338662) (lf 2072805) (lf 2072805))) (node (node (lf 3959644179) (lf 107213658357800) (lf 8707691955289546227748) (lf 3959644179)) (node (lf 1548437) (lf 954848888547278876) (lf 1548437) (lf 1548437)) (node (lf 8191345281055680184474) (lf 1008926169741606988) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007727) (lf 909834883244310596) (lf 1007727) (lf 1007727))) (node (node (lf 4362346525) (lf 864793393975787578) (lf 8117414170323392626744) (lf 4362346525)) (node (lf 68723839311931) (lf 7822347321140702724136) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925351) (lf 101161445556232) (lf 1925351) (lf 1925351)) (node (lf 3375389) (lf 882795691481792520) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1140924423) (lf 3178841) (lf 6936777489418304241676) (lf 1140924423)) (node (lf 1044936279962468516) (lf 7084252365015470014480) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 99740291233316286277107722) (lf 1135030259721961516) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 110016824881924623630630956) (lf 882786897200971796) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3422724115) (lf 878301992559493136) (lf 7305757411287486660628) (lf 3422724115)) (node (lf 3154452497) (lf 963849492611383312) (lf 3154452497) (lf 3154452497)) (node (lf 6241820693) (lf 9150548933142830039098) (lf 6241820693) (lf 6241820693)) (node (lf 8121032761) (lf 882810541734133802) (lf 8121032761) (lf 8121032761))) (node (node (lf 51131384569877) (lf 105564055535660) (lf 8707773020082839044132) (lf 51131384569877)) (node (lf 100617327796375) (lf 9298167905236374257692) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057741) (lf 9150593980134220103758) (lf 68725987057741) (lf 68725987057741)) (node (lf 1958111) (lf 990900776048754758) (lf 1958111) (lf 1958111))) (node (node (lf 352291) (lf 927848738507571264) (lf 8560172059089269456956) (lf 352291)) (node (lf 139100906021021) (lf 9298275998224501112872) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693605) (lf 120959097602056) (lf 7315693605) (lf 7315693605)) (node (lf 3162407) (lf 1062942977795899400) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548875) (lf 3506487) (lf 990895278289027080) (lf 548875)) (node (lf 56628540153895) (lf 123156241842252) (lf 8707854102468317904964) (lf 56628540153895)) (node (lf 869299194305118368) (lf 1135007169977434156) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15638257831) (lf 860288693293219852) (lf 15638257831) (lf 15638257831))) (node (node (lf 24740957921293) (lf 3178857) (lf 8707745985290935238668) (lf 24740957921293)) (node (lf 1053937981793255562) (lf 864770297587662864) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12249124504285601103884) (lf 8265096203806836424750) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1076488969238724782) (lf 860278799299035172) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14295408787) (lf 878294296783290396) (lf 8707854076080038838292) (lf 14295408787)) (node (lf 63225878470707) (lf 783712100156801052) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804116164759) (lf 8265096213702441074752) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846315707) (lf 1044957721042681906) (lf 16846315707) (lf 16846315707))) (node (node (lf 8117414157133615939732) (lf 138551552344108) (lf 8707691958588081111082) (lf 8117414157133615939732)) (node (lf 136902151184567) (lf 7600842277067709333544) (lf 136902151184567) (lf 136902151184567)) (node (lf 1135030266232520860) (lf 1117010363386036310) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1157563659344150720) (lf 1062972122370768988) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1089541) (lf 3195205) (lf 6789068428839538032652) (lf 1089541)) (node (lf 8486322021408760414342) (lf 116561319690324) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11953868503918561476612) (lf 1116998268757737516) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15638257833) (lf 1004418175020449804) (lf 15638257833) (lf 15638257833))) (node (node (lf 1171471) (lf 3375481) (lf 7453223277486374420500) (lf 1171471)) (node (lf 4094009357) (lf 9150368766067990708240) (lf 4094009357) (lf 4094009357)) (node (lf 50033618231379) (lf 7822284278442500816950) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712098005) (lf 909832139095752740) (lf 16712098005) (lf 16712098005))) (node (node (lf 963870385950048390) (lf 963877533110681628) (lf 8560054952304818077732) (lf 963870385950048390)) (node (lf 1548467) (lf 8264979100320919928860) (lf 1548467) (lf 1548467)) (node (lf 1794139) (lf 954876376337989708) (lf 1794139) (lf 1794139)) (node (lf 17249050861) (lf 1004423675531460664) (lf 17249050861) (lf 17249050861))) (node (node (lf 1269903) (lf 1116999921649516590) (lf 7231970451485188653106) (lf 1269903)) (node (lf 103916399583387) (lf 7600923341861002149928) (lf 103916399583387) (lf 103916399583387)) (node (lf 843877) (lf 122605478772744) (lf 843877) (lf 843877)) (node (lf 3293453) (lf 828743699054886920) (lf 3293453) (lf 3293453)))) (node (node (node (lf 882795696851353733) (lf 3391821) (lf 8117315066942334484492) (lf 882795696851353733)) (node (lf 31338833158153) (lf 123158389456992) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486466157489704943750) (lf 116555749425196) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 860280997248581652) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892968591) (lf 3473791) (lf 7748434233061047418900) (lf 13892968591)) (node (lf 131403384971407) (lf 9150449830861283524624) (lf 131403384971407) (lf 131403384971407)) (node (lf 8043744303020015894674) (lf 7822284280641524072506) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023543) (lf 909832139229970470) (lf 2023543) (lf 2023543))) (node (node (lf 12550643867) (lf 878307491728326696) (lf 7748479277853414228004) (lf 12550643867)) (node (lf 31339772796967) (lf 1116978477548535836) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 1117015860944044108) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 990899676537126980) (lf 2105595) (lf 2105595))) (node (node (lf 794657) (lf 954870335869190202) (lf 7748515317645549535288) (lf 794657)) (node (lf 35738221912093) (lf 954855487496159272) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990891) (lf 107764957872136) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 765703198936973320) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2885787659) (lf 3391835) (lf 7453313345080875483148) (lf 2885787659)) (node (lf 127555698237604) (lf 756683905188560912) (lf 127555698237604) (lf 127555698237604)) (node (lf 1053962173398212802) (lf 7084369475098456277038) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 110016824881924623227781164) (lf 1004411578487455764) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 5570453523) (lf 878307490117713936) (lf 8560136008302017871892) (lf 5570453523)) (node (lf 7583686673) (lf 981863891120898064) (lf 7583686673) (lf 7583686673)) (node (lf 14832804051) (lf 9150593969139103825978) (lf 14832804051) (lf 14832804051)) (node (lf 136905775456441) (lf 891806191083634730) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85837127663781805736280076) (lf 13086851116) (lf 6936741474914936373286) (lf 85837127663781805736280076)) (node (lf 9076653869361651925158) (lf 783718697226567720) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51132995575837) (lf 8043744303011894837332) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658067577) (lf 1062972120894373958) (lf 8658067577) (lf 8658067577))) (node (node (lf 1400995) (lf 1008913531800387648) (lf 7748542341442337062972) (lf 1400995)) (node (lf 16980091037) (lf 95662612267052) (lf 16980091037) (lf 16980091037)) (node (lf 15638241477) (lf 127550328922120) (lf 15638241477) (lf 15638241477)) (node (lf 3195179) (lf 909824986230177800) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 945863679390810120) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 138551552344140) (lf 8707809069770579001418) (lf 88859811084653856798556166)) (node (lf 1153027620231119008) (lf 981886979388424236) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577781927) (lf 882810539720867852) (lf 16577781927) (lf 16577781927))) (node (node (lf 80999653353768227677749252) (lf 3342697) (lf 8117477196528920117260) (lf 80999653353768227677749252)) (node (lf 4094009387) (lf 963849490866208784) (lf 4094009387) (lf 4094009387)) (node (lf 12322920488879339913230) (lf 8265105211006091182126) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1990771) (lf 1004400584444756004) (lf 1990771) (lf 1990771))) (node (node (lf 14295408773) (lf 819744752848519196) (lf 7231871364596804927524) (lf 14295408773)) (node (lf 12282388627) (lf 954848888547016732) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951382) (lf 8043744292016778559552) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2072701) (lf 882810542673657912) (lf 2072701) (lf 2072701))) (node (node (lf 270363) (lf 864786796906020910) (lf 8560136020396645777450) (lf 270363)) (node (lf 16711622825) (lf 783718701655769128) (lf 16711622825) (lf 16711622825)) (node (lf 778331) (lf 1117012562409291866) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 738667307118723080) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 8559955859918876213260) (lf 4630585349)) (node (lf 31338833174565) (lf 1008923975214694486) (lf 31338833174565) (lf 31338833174565)) (node (lf 14295801989) (lf 119852807847980) (lf 14295801989) (lf 14295801989)) (node (lf 1117020816129425576) (lf 1044940126306500620) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5301723147) (lf 3187075) (lf 6789149498030877360148) (lf 5301723147)) (node (lf 59927477723173) (lf 819734304535265296) (lf 59927477723173) (lf 59927477723173)) (node (lf 102157552558725185994768402) (lf 9298023804341949300790) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1990869) (lf 1004423674189283364) (lf 1990869) (lf 1990869))) (node (node (lf 270345) (lf 1008913529384468508) (lf 7231925407792333471780) (lf 270345)) (node (lf 12685090981) (lf 864776895462899740) (lf 12685090981) (lf 12685090981)) (node (lf 104576584825608357357895706) (lf 1135020364117164108) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224522429) (lf 882810542942093372) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1564823) (lf 100066497495094) (lf 7453367409167124955186) (lf 1564823)) (node (lf 7010609527555859234970) (lf 864783494948585512) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942183) (lf 105014500835336) (lf 942183) (lf 942183)) (node (lf 3522833) (lf 945837291111350280) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4764803079) (lf 3457359) (lf 6936741460621285212172) (lf 4764803079)) (node (lf 7046897705) (lf 136350381572208) (lf 7046897705) (lf 7046897705)) (node (lf 1908933) (lf 1008923970718318636) (lf 1908933) (lf 1908933)) (node (lf 15772246187) (lf 801722103908155412) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140973577) (lf 734172510832263184) (lf 7231952420594004721684) (lf 1140973577)) (node (lf 1071961176664260750) (lf 79172354015248) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 9298023806540972556346) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 1004423674323501094) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550627467) (lf 92369916395560) (lf 7453367401470543560740) (lf 12550627467)) (node (lf 93694038668630720082395158) (lf 9298113862040845713436) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332555816989) (lf 7896161339924160348238) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105535) (lf 1062957277017636932) (lf 2105535) (lf 2105535))) (node (node (lf 10805813393) (lf 1008908582051905594) (lf 8117477220718175928376) (lf 10805813393)) (node (lf 11658630518499585654812) (lf 9150548923247225389096) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 1990819) (lf 108858027065352) (lf 1990819) (lf 1990819)) (node (lf 3490079) (lf 1044926379994693640) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597722763) (lf 3318163) (lf 7231970430594467725324) (lf 9597722763)) (node (lf 58827831877675) (lf 7084306408210998558736) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478159274122) (lf 837765195719196718) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16913375466) (lf 945860935041040404) (lf 16913375466) (lf 16913375466))) (node (node (lf 14161191059) (lf 927848735286345744) (lf 7748515297854340235284) (lf 14161191059)) (node (lf 4362444817) (lf 1116971880479064080) (lf 4362444817) (lf 4362444817)) (node (lf 14295916693) (lf 9298276008120105762874) (lf 14295916693) (lf 14295916693)) (node (lf 141303956185273) (lf 945849386612178986) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121506572230805) (lf 117660831105068) (lf 8117396146029278461990) (lf 121506572230805)) (node (lf 1515577) (lf 92364077367336) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 8265123246295321624660) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658034801) (lf 1044946177043005514) (lf 8658034801) (lf 8658034801))) (node (node (lf 55528357437477) (lf 1116999922857476160) (lf 8707809062073997606972) (lf 55528357437477)) (node (lf 516155) (lf 1008901980485435436) (lf 516155) (lf 516155)) (node (lf 15906676901) (lf 860268902083624972) (lf 15906676901) (lf 15906676901)) (node (lf 3391789) (lf 1062947375842476040) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1044943972181000200) (lf 1204359)) (node (lf 127005338443943) (lf 963883583041880142) (lf 8707908158857985982556) (lf 127005338443943)) (node (lf 614467) (lf 1135009369000722476) (lf 614467) (lf 614467)) (node (lf 66528037642281) (lf 891789698409218060) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 86321394720907) (lf 3285391) (lf 8707854071681992327180) (lf 86321394720907)) (node (lf 24741897609229) (lf 1116971880478507024) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 9298140893534214635566) (lf 16040714439) (lf 16040714439)) (node (lf 2023667) (lf 860290893927120932) (lf 2023667) (lf 2023667))) (node (node (lf 712727) (lf 878307490923020316) (lf 6567806592340562624548) (lf 712727)) (node (lf 102816619585683) (lf 7084333436405832597532) (lf 102816619585683) (lf 102816619585683)) (node (lf 8120967255) (lf 8265123235300205346880) (lf 8120967255) (lf 8120967255)) (node (lf 14020102025499227422780) (lf 891813887665029176) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 778267) (lf 954858789453594670) (lf 7748542331546732412970) (lf 778267)) (node (lf 33539064487979) (lf 8264961092519480180776) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 1135043453861691504) (lf 1827035) (lf 1827035)) (node (lf 3318163) (lf 846753699786227720) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3260743) (lf 6936714439023520940044) (lf 4630683653)) (node (lf 2751782921) (lf 1117010366271782998) (lf 2751782921) (lf 2751782921)) (node (lf 12027736550504854511682) (lf 138546787221548) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315742763) (lf 1062954524816015372) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956875) (lf 3416479) (lf 6789167512429386874900) (lf 9731956875)) (node (lf 1433647) (lf 837748703044780048) (lf 1433647) (lf 1433647)) (node (lf 120410953392339) (lf 7822347328837284118582) (lf 120410953392339) (lf 120410953392339)) (node (lf 16711983317) (lf 860280998456541222) (lf 16711983317) (lf 16711983317))) (node (node (lf 1946378259) (lf 1116999920441557020) (lf 7453313358275015016484) (lf 1946378259)) (node (lf 1515685) (lf 864776897878818844) (lf 1515685) (lf 1515685)) (node (lf 138003542139083) (lf 1135023662652096588) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104127525053) (lf 1044957721713770556) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8191210140627507527822) (lf 1008913531129298998) (lf 7231970454783723536440) (lf 8191210140627507527822)) (node (lf 9224227823600260169882) (lf 1008898681950797864) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925349) (lf 105015306240008) (lf 1925349) (lf 1925349)) (node (lf 3293461) (lf 765702099425329160) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208417415) (lf 3195219) (lf 8117333081340843999244) (lf 11208417415)) (node (lf 128104447402149) (lf 1135043458626453624) (lf 128104447402149) (lf 128104447402149)) (node (lf 43435877294091) (lf 119854284357676) (lf 43435877294091) (lf 43435877294091)) (node (lf 68727060930637) (lf 1004403881905946644) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731956877) (lf 89619861700624) (lf 8117396136133673811988) (lf 9731956877)) (node (lf 4362461229) (lf 8265096187314162008080) (lf 4362461229) (lf 4362461229)) (node (lf 51132995625029) (lf 1135009369000869946) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781943) (lf 1062972118746890278) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286173) (lf 100066497314860) (lf 8707755005684329529380) (lf 1286173)) (node (lf 101717107957927) (lf 981870488190664732) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 9150548944137946316878) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056383) (lf 909835982755938374) (lf 2056383) (lf 2056383))) (node (node (lf 15100813457) (lf 1116999922454822970) (lf 7305793462074738245692) (lf 15100813457)) (node (lf 106115557187741) (lf 9150593959243499175976) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315726437) (lf 122609103093768) (lf 7315726437) (lf 7315726437)) (node (lf 3227941) (lf 882798990016725000) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11476787339) (lf 3473761) (lf 8117414146134136815628) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 7895963147455695224848) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59929625469003) (lf 7896071250339426730030) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584211023) (lf 990873288258060308) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161240211) (lf 981891930814890000) (lf 8560181044298291658772) (lf 14161240211)) (node (lf 7583834153) (lf 6420223628153316507676) (lf 7583834153) (lf 7583834153)) (node (lf 14295802005) (lf 1116998268757835840) (lf 14295802005) (lf 14295802005)) (node (lf 8389615707) (lf 860288695843356722) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506840682645) (lf 123158389325868) (lf 7453331373773036159014) (lf 121506840682645)) (node (lf 8120639543) (lf 981877083783659560) (lf 8120639543) (lf 8120639543)) (node (lf 139103053766813) (lf 1117009263874408532) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657969217) (lf 1062972121162809418) (lf 8657969217) (lf 8657969217))) (node (node (lf 10773348921001831055364) (lf 113260637044812) (lf 7453376426261984362564) (lf 10773348921001831055364)) (node (lf 1564859) (lf 837769590141796396) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 738667311078342668) (lf 1892455) (lf 1892455)) (node (lf 3162419) (lf 909828284765110280) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 90119) (lf 3359031) (lf 882808885621522440) (lf 90119)) (node (lf 1368103) (lf 117660831105100) (lf 8707773037675025088580) (lf 1368103)) (node (lf 96718788228421268288241696) (lf 1008906378532012076) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040927463) (lf 765688908842614796) (lf 16040927463) (lf 16040927463))) (node (node (lf 7453250302387237781643) (lf 3195235) (lf 7748515293456293724172) (lf 7453250302387237781643)) (node (lf 129205167022219) (lf 783705503087034384) (lf 129205167022219) (lf 129205167022219)) (node (lf 59928551661581) (lf 9298023799943902789678) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911055) (lf 1062954525352886292) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182981046450943836164) (lf 1134996725959720976) (lf 8117513229723985657876) (lf 10182981046450943836164)) (node (lf 11216124825265393434640) (lf 756690506821730332) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 5839151127) (lf 927847083871420480) (lf 5839151127) (lf 5839151127)) (node (lf 16980599003) (lf 891817741525762098) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719730829) (lf 136350381572140) (lf 6936777505910978658346) (lf 121508719730829)) (node (lf 12416639145) (lf 6862972514117985091624) (lf 12416639145) (lf 12416639145)) (node (lf 1135030266232520916) (lf 1008923971792142422) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17249018081) (lf 1062972121699680338) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1335443) (lf 3522881) (lf 1062977062656868360) (lf 1335443)) (node (lf 6715398561535624495238) (lf 963886881576763476) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1728707) (lf 981890277923356716) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860028456) (lf 1004413776973873164) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 85771571798154) (lf 3482023) (lf 6936714443421567451156) (lf 85771571798154)) (node (lf 4094009381) (lf 7895990169053459496976) (lf 4094009381) (lf 4094009381)) (node (lf 1843345) (lf 7084387493895012302902) (lf 1843345) (lf 1843345)) (node (lf 16846315731) (lf 891817740586237988) (lf 16846315731) (lf 16846315731))) (node (node (lf 12282159239) (lf 954852741669879836) (lf 7453250307880231714852) (lf 12282159239)) (node (lf 1515699) (lf 7084387479601361141788) (lf 1515699) (lf 1515699)) (node (lf 991317) (lf 1116998268758130752) (lf 991317) (lf 991317)) (node (lf 139105067180253) (lf 1004418177973239864) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1564833) (lf 1008913530592428078) (lf 8707908131370195288106) (lf 1564833)) (node (lf 94905178124558541550665754) (lf 837761897184313384) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17248821469) (lf 122604941836296) (lf 17248821469) (lf 17248821469)) (node (lf 3293449) (lf 1062926485121237000) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3293515) (lf 8707601870102859120652) (lf 11074183301)) (node (lf 3825541157) (lf 1117012567442522202) (lf 3825541157) (lf 3825541157)) (node (lf 14430101703) (lf 1117005965339246636) (lf 14430101703) (lf 14430101703)) (node (lf 16846266603) (lf 1004392886789505044) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892706443) (lf 3383707) (lf 7231925398996240449556) (lf 13892706443)) (node (lf 61026049810471) (lf 7896071233846752313360) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605361377491) (lf 1116992771199991862) (lf 133605361377491) (lf 133605361377491)) (node (lf 2072789) (lf 882810541465698342) (lf 2072789) (lf 2072789))) (node (node (lf 6107389979) (lf 783718705078321192) (lf 7231970443788607258660) (lf 6107389979)) (node (lf 1351829) (lf 963856087936237596) (lf 1351829) (lf 1351829)) (node (lf 9224371956933029675162) (lf 1117012562409111628) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007711) (lf 1004413780731969604) (lf 1007711) (lf 1007711))) (node (node (lf 6509830173) (lf 878307492936286266) (lf 8707709980683172020280) (lf 6509830173)) (node (lf 33539064438813) (lf 927833889731887144) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990887) (lf 122607894986760) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 990882084149297160) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2751602697) (lf 3277145) (lf 8707664920497642422284) (lf 2751602697)) (node (lf 127554691580068) (lf 8264843985735028801552) (lf 127554691580068) (lf 127554691580068)) (node (lf 99740291233317385788735498) (lf 136347495825452) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110016382146554406048989228) (lf 1004410478975811604) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5570207763) (lf 837759150552727568) (lf 7453331363877431509012) (lf 5570207763)) (node (lf 7583686697) (lf 9150548910053085855760) (lf 7583686697) (lf 7583686697)) (node (lf 5704818709) (lf 8265123232001670463546) (lf 5704818709) (lf 5704818709)) (node (lf 13872528070710259417144) (lf 882798991828877354) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 51131384569869) (lf 105557613084716) (lf 8707809048879858073636) (lf 51131384569869)) (node (lf 135801968418983) (lf 1116978477548830748) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555702301) (lf 9298167932724164952142) (lf 53332555702301) (lf 53332555702301)) (node (lf 1958079) (lf 1004423676470984774) (lf 1958079) (lf 1958079))) (node (node (lf 417827) (lf 954868679756505152) (lf 8707746011679214305340) (lf 417827)) (node (lf 12953559197) (lf 819750793317302316) (lf 12953559197) (lf 12953559197)) (node (lf 6778560549) (lf 120952655151112) (lf 6778560549) (lf 6778560549)) (node (lf 3211559) (lf 846774590507466760) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 1044938474622779400) (lf 77978150488493595035746308)) (node (lf 30239724199943) (lf 123158389325900) (lf 8707908145663846449220) (lf 30239724199943)) (node (lf 1153027620231151800) (lf 864793387331960876) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911047) (lf 828739303625916428) (lf 16040911047) (lf 16040911047))) (node (node (lf 42333143965709) (lf 3211625) (lf 7453376395475658784780) (lf 42333143965709)) (node (lf 1053944578863022218) (lf 79169937834000) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1695823) (lf 954858786031042606) (lf 1695823) (lf 1695823)) (node (lf 70926084186217) (lf 1004393987374891044) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10537312389) (lf 89620667007004) (lf 8707908119275567382548) (lf 10537312389)) (node (lf 11289920813158002606098) (lf 837755296490553372) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 135804116066455) (lf 954868681635692608) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250203) (lf 1062947375842844722) (lf 16846250203) (lf 16846250203))) (node (node (lf 8117414157133615939724) (lf 819750800632234030) (lf 7231970447087142141994) (lf 8117414157133615939724)) (node (lf 136901614297257) (lf 7895990182247599030312) (lf 136901614297257) (lf 136901614297257)) (node (lf 1135028616763703452) (lf 9298276023513268551766) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3162371) (lf 1062977062656868447) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3227973) (lf 6936642381429482881036) (lf 872488965)) (node (lf 8486322024707295297670) (lf 1117009268907638868) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940561512599404548) (lf 1135012667535654956) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16712016101) (lf 990896930777956364) (lf 16712016101) (lf 16712016101))) (node (node (lf 3154255887) (lf 3408249) (lf 7748371182666264117268) (lf 3154255887)) (node (lf 7315365933) (lf 9297942718657935556624) (lf 7315365933) (lf 7315365933)) (node (lf 47834460741651) (lf 8265006136212335362102) (lf 47834460741651) (lf 47834460741651)) (node (lf 2040051) (lf 1004413778584485924) (lf 2040051) (lf 2040051))) (node (node (lf 3825377289) (lf 981891931620196380) (lf 8707628904894762926116) (lf 3825377289)) (node (lf 12013838485) (lf 837755300114546716) (lf 12013838485) (lf 12013838485)) (node (lf 51133398278219) (lf 963883575726948428) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249050845) (lf 1044936275599810616) (lf 17249050845) (lf 17249050845))) (node (node (lf 1564827) (lf 1135002774548742190) (lf 7305757427780161077298) (lf 1564827)) (node (lf 138001394393259) (lf 7896071247040891846696) (lf 138001394393259) (lf 138001394393259)) (node (lf 876645) (lf 105014366601224) (lf 876645) (lf 876645)) (node (lf 3326221) (lf 846758097832804360) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3359055) (lf 8560036924712169029644) (lf 1105927)) (node (lf 57728185999397) (lf 1117015863829921888) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630405) (lf 1117009263874179116) (lf 1630405) (lf 1630405)) (node (lf 16040943787) (lf 1004396185324437524) (lf 16040943787) (lf 16040943787))) (node (node (lf 1187857) (lf 3506559) (lf 8117369114535909539860) (lf 1187857)) (node (lf 131403384938639) (lf 9298023783451228373008) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929188018558074372242) (lf 8265006138411358617658) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147447) (lf 945860936248999974) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698127515) (lf 92369916100648) (lf 8117414159328276348964) (lf 14698127515)) (node (lf 65424767508531) (lf 1134992876326453276) (lf 65424767508531) (lf 65424767508531)) (node (lf 53332555817045) (lf 1135030259721961548) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105591) (lf 1004423676336767044) (lf 2105591) (lf 2105591))) (node (node (lf 4362346513) (lf 963872585778118714) (lf 8117450199120411656248) (lf 4362346513)) (node (lf 68723839311917) (lf 9150539916047970631720) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925315) (lf 107758515421192) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 801731996492808200) (lf 3359007) (lf 3359007)))) (node (node (node (lf 5033271307) (lf 3473755) (lf 7748461250260765179916) (lf 5033271307)) (node (lf 1400875) (lf 6420223621556246741008) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 7822239238048180518958) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 138554371817700) (lf 909832138022010900) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 82814444134824463330082835) (lf 89619861962768) (lf 8707709960891962720276) (lf 82814444134824463330082835)) (node (lf 4362444841) (lf 1008885488885170192) (lf 4362444841) (lf 4362444841)) (node (lf 121510330785941) (lf 9298167921729048674362) (lf 121510330785941) (lf 121510330785941)) (node (lf 17249018089) (lf 1004411579963850794) (lf 17249018089) (lf 17249018089))) (node (node (lf 85837127663780156267462668) (lf 113260637044780) (lf 8707628905994274553894) (lf 85837127663780156267462668)) (node (lf 9076653869361651925142) (lf 819747494782402600) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718556701) (lf 8265105231896812109908) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067569) (lf 945866978798223434) (lf 8658067569) (lf 8658067569))) (node (node (lf 1466531) (lf 105564055928896) (lf 8117477222917199183932) (lf 1466531)) (node (lf 1135012671898730652) (lf 927837185984806956) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15638241445) (lf 127558314950664) (lf 15638241445) (lf 15638241445)) (node (lf 3244331) (lf 945853783786012680) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 990899676335603720) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 954876381639639118) (lf 8560280153176907939914) (lf 88859811120682653817520134)) (node (lf 1597507) (lf 1008908577555300396) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 882782499154460684) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017446539126980612) (lf 3178861) (lf 8560199054298754662412) (lf 81000834017446539126980612)) (node (lf 3020251149) (lf 981863889644126224) (lf 3020251149) (lf 3020251149)) (node (lf 13893198023) (lf 963865985285799982) (lf 13893198023) (lf 13893198023)) (node (lf 8255332435) (lf 860288694903832612) (lf 8255332435) (lf 8255332435))) (node (node (lf 954848892909928580) (lf 878301993364799516) (lf 7453232293481722200100) (lf 954848892909928580)) (node (lf 16308953267) (lf 1008892084880769052) (lf 16308953267) (lf 16308953267)) (node (lf 1108007568553853078) (lf 8265105220901695832128) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68726792364093) (lf 882806688410271800) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 270351) (lf 878307492130979886) (lf 8707709972986590625834) (lf 270351)) (node (lf 136902151184553) (lf 9150368779262130241576) (lf 136902151184553) (lf 136902151184553)) (node (lf 778327) (lf 1117015860944175200) (lf 778327) (lf 778327)) (node (lf 3260675) (lf 765688905285599240) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 8707529812508821061644) (lf 2483134469)) (node (lf 22542605918217) (lf 1008923977362178134) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026937276495052932) (lf 123151745384492) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925227) (lf 1044912086343999500) (lf 1925227) (lf 1925227))) (node (node (lf 3154239495) (lf 3219847) (lf 6936723450620822208532) (lf 3154239495)) (node (lf 59926403915789) (lf 9150404794865009737744) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438002440724053245970) (lf 1008906378532192310) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980582629) (lf 1044957720103157796) (lf 16980582629) (lf 16980582629))) (node (node (lf 466953) (lf 89620667564060) (lf 6936804524210208047140) (lf 466953)) (node (lf 12685090965) (lf 7600923335263932383260) (lf 12685090965) (lf 12685090965)) (node (lf 121510733439179) (lf 981901273039798348) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980484317) (lf 882808887433527356) (lf 16980484317) (lf 16980484317))) (node (node (lf 1826967) (lf 927841589735833654) (lf 7748515314347014651954) (lf 1826967)) (node (lf 9224227824150620029098) (lf 9150449844055423057960) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942187) (lf 122606686879752) (lf 942187) (lf 942187)) (node (lf 3391763) (lf 1044916484389896200) (lf 3391763) (lf 3391763)))) (node (node (node (lf 4765048839) (lf 3490127) (lf 7231889365801174908940) (lf 4765048839)) (node (lf 7046766601) (lf 136352529055856) (lf 7046766601) (lf 7046766601)) (node (lf 15570878660) (lf 117655261069356) (lf 15570878660) (lf 15570878660)) (node (lf 9224444023324234301610) (lf 1004400583371014164) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 18143082815497) (lf 878287698908119056) (lf 7305739396888977145876) (lf 18143082815497)) (node (lf 1071961176664227982) (lf 7896134284241535614992) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241820755) (lf 927843783054819386) (lf 6241820755) (lf 6241820755)) (node (lf 16577880279) (lf 1044940128051331110) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698111115) (lf 107213658914856) (lf 8117450188125295378468) (lf 14698111115)) (node (lf 93696104730989123407855654) (lf 8043744272225569259548) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605909) (lf 8265096221399022469198) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056439) (lf 1062957271447494724) (lf 2056439) (lf 2056439))) (node (node (lf 12953329821) (lf 1008913531397734458) (lf 8707773031077955321912) (lf 12953329821)) (node (lf 11658900736126696767516) (lf 8265123222106065813544) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1597603) (lf 122608834625544) (lf 1597603) (lf 1597603)) (node (lf 3522847) (lf 1062940778772611080) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10403029131) (lf 3375457) (lf 7305757406889440149516) (lf 10403029131)) (node (lf 32438747488267) (lf 756683907336044560) (lf 32438747488267) (lf 32438747488267)) (node (lf 51132458688581) (lf 864786791067549742) (lf 51132458688581) (lf 51132458688581)) (node (lf 138554371817700) (lf 945837291984273428) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 12013723795) (lf 954852740864573456) (lf 8117450179329202356244) (lf 12013723795)) (node (lf 7583834157) (lf 1134986279256981520) (lf 7583834157) (lf 7583834157)) (node (lf 14832804037) (lf 927847081589702720) (lf 14832804037) (lf 14832804037)) (node (lf 1153058410315186360) (lf 1004418177033715754) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 103914386186381) (lf 119857706909740) (lf 8560118003799113007142) (lf 103914386186381)) (node (lf 4362543159) (lf 927833887449907240) (lf 4362543159) (lf 4362543159)) (node (lf 123709890977949) (lf 1008922872280514644) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658034785) (lf 1044946171204460618) (lf 8658034785) (lf 8658034785))) (node (node (lf 10773096719422698307588) (lf 1135012670153392192) (lf 8560280145480326545468) (lf 10773096719422698307588)) (node (lf 516151) (lf 95665028186156) (lf 516151) (lf 516151)) (node (lf 1876165) (lf 666609717040283660) (lf 1876165) (lf 1876165)) (node (lf 3506477) (lf 846777889042399240) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 1044946171204288520) (lf 1597575)) (node (lf 100616656707719) (lf 1008919579315667022) (lf 100616656707719) (lf 100616656707719)) (node (lf 680003) (lf 105558217064492) (lf 680003) (lf 680003)) (node (lf 13282196226605860044900) (lf 1004411577950584844) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 86321394720901) (lf 3375473) (lf 8707908114877520871436) (lf 86321394720901)) (node (lf 59926403964965) (lf 1134986279256424464) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092016033906830) (lf 1008901981559586862) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056435) (lf 846766896274964516) (lf 2056435) (lf 2056435))) (node (node (lf 5838659603) (lf 89620667269148) (lf 6789167521225479897124) (lf 5838659603)) (node (lf 8929061901273685835922) (lf 783712104586002460) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 794711) (lf 981890279399964736) (lf 794711) (lf 794711)) (node (lf 114852675792889672121417788) (lf 1004411580903374904) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86441664369572614215221262) (lf 954870335063883822) (lf 8560199070791429079082) (lf 86441664369572614215221262)) (node (lf 67624059232307) (lf 819747498674798632) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827031) (lf 105014367084580) (lf 1827031) (lf 1827031)) (node (lf 3326211) (lf 882782497342062600) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630814725) (lf 3293511) (lf 7305649320498383061004) (lf 4630814725)) (node (lf 7046766631) (lf 1117010368419266646) (lf 7046766631) (lf 7046766631)) (node (lf 12027664488512300269574) (lf 954876376337989676) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8255266891) (lf 1062926485121916940) (lf 8255266891) (lf 8255266891))) (node (node (lf 9731956871) (lf 3441021) (lf 6936741465019331723284) (lf 9731956871)) (node (lf 3154468903) (lf 9150422809263519252496) (lf 3154468903) (lf 3154468903)) (node (lf 133605092925651) (lf 8265069186607118663734) (lf 133605092925651) (lf 133605092925651)) (node (lf 2040037) (lf 860285396503117862) (lf 2040037) (lf 2040037))) (node (node (lf 1946378251) (lf 1135014318951071772) (lf 7748461263454904713252) (lf 1946378251)) (node (lf 1515669) (lf 9150449837458353291292) (lf 1515669) (lf 1515669)) (node (lf 121510733373595) (lf 981902372551442508) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445872513899808129212) (lf 891820484734795844) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1318945) (lf 100066497790006) (lf 7305757431078695960632) (lf 1318945)) (node (lf 1548349) (lf 92366493548584) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 97862910623752) (lf 1990885) (lf 1990885)) (node (lf 3326229) (lf 801730896981164040) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355901063) (lf 3277139) (lf 8560054939110678544396) (lf 13355901063)) (node (lf 128105521160359) (lf 6198808649475800924176) (lf 128105521160359) (lf 128105521160359)) (node (lf 99740291233317385855918146) (lf 1117012562409111596) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68727060930605) (lf 860290892853379092) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10805715085) (lf 107212047745040) (lf 8560117993903508357140) (lf 10805715085)) (node (lf 3154485265) (lf 954842293356625936) (lf 3154485265) (lf 3154485265)) (node (lf 51132995624981) (lf 8265069188806141919290) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577650871) (lf 860285396771553322) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944730714125) (lf 107214597963820) (lf 7748542328248197529636) (lf 15944730714125)) (node (lf 135802102669491) (lf 9298140883638609985564) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555767885) (lf 9298122896727891165262) (lf 53332555767885) (lf 53332555767885)) (node (lf 2023663) (lf 1004413780866187334) (lf 2023663) (lf 2023663))) (node (node (lf 15101075617) (lf 1135014320964337722) (lf 7453367414664683094076) (lf 15101075617)) (node (lf 139101174472891) (lf 9298167911833444024360) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047258181) (lf 115461539381256) (lf 7047258181) (lf 7047258181)) (node (lf 3260709) (lf 891806189405683720) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13624270987) (lf 3490145) (lf 8560136003903971360780) (lf 13624270987)) (node (lf 90068884532266470469812234) (lf 8264898028930557345808) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132458688525) (lf 8043645202929371578414) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584210991) (lf 1004423673115541524) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161436819) (lf 1008913528579162128) (lf 8707754996888236507156) (lf 14161436819)) (node (lf 7583637521) (lf 7084306414808068325404) (lf 7583637521) (lf 7583637521)) (node (lf 990909030104334484) (lf 1135012667535753280) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8389615675) (lf 882803388063408178) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506840682637) (lf 7516553251) (lf 8117414160427787976742) (lf 121506840682637)) (node (lf 4362543145) (lf 1008898681950535720) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218709) (lf 8265123247394833252438) (lf 139103322218709) (lf 139103322218709)) (node (lf 8657838145) (lf 990907373118521426) (lf 8657838145) (lf 8657838145))) (node (node (lf 10773348923200854310916) (lf 113262784528460) (lf 8707755023276515573828) (lf 10773348923200854310916)) (node (lf 1564855) (lf 864791188308672556) (lf 1564855) (lf 1564855)) (node (lf 7986815079) (lf 1004392886252634124) (lf 7986815079) (lf 7986815079)) (node (lf 3195187) (lf 945857082320945160) (lf 3195187) (lf 3195187)))))))
set_option maxRecDepth 524288 in
private def p32402 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x764942529b884a4a6a940c41b2501492e1fe924aa48715f492142d388020b4a16cc40105b1127e2d0849e851307b4144428d83da0a32145c1ed0515150e2ce8542886f108421b4475884a11d2237c42508dd11b6212846c86db0ffc1b6437187fe0dc21b9c3ff06e50ef61fe83bc876f0ff41db43b587fa0ed2116c1eb045908a60f58228845f07ac117428f83da0a3a269c42709a5133621384cc844f07ac11345198b3e146228bc59f0a2d14562cf851486d70ffc1b5436f87fe0dba91fc3fd247d0c7e0f7831e852307b4148444d88461132238c42508e111ce212847289a3109c26845118b3e1442289c59f0a25103e1fd840e88230fec208440d87f610322d5c59b0b55152e2ce854a8a8f16742a345458b3a15122a4c59d0a9148ce2129232a633108c98c53038bea4a7a265c42709954b960f692e48baf175c98143eb83ae0faa931c59f24c549961ff92648cdb07ac3364839809220e216ac227045a184416a5321a48208b430684568fa31f440cf52cb807a10c2459c107259610c2405c8b310154c7e0eb8412a63b17cc21b525982ae496298dc06108ad0b3e3b482cf03794c66030861708994c5e06480c5005510c620c8430a62b00642e080aaa62715fc2d5531185e20bcc565530f83d21834953801104594c360e283c3261705040b547cd90521f32984c1470e0212b429953078e120eda982c283076d22c645988b097370e0c1c0837d17354b263068634a17317ec9644b31a1722cfc59883c116354bd62cf86db0892145a85cd2f5185a0f0c60d504da17241340b0917ea607172400f822c87730ff41dc4cb38c7a01b42dc827d11161fce40e87f2974332cc1bf8377174132ce5db837b19654c060258436a5ff03d426852fd863e00ac14081550775132e2ce859f09954bee30a86110ed10c3e0f3830ea5f310145668d2725ef0bb464252f5878e0f3466944cf884e03d426752f38e120ee2978c78508214bbe21384cea5db17d405552eb91261e9e43a87a6a5d307ac306822887770ff41dd52e787fa1c241dd52e58caa021414742d788020b5a971c3fb03ae1032970d2e120aa0a6484052e1855e0a548305239855a48e296fc5df0c454b760f2806d04f14b6e16992d98d121a142ec442d883210b296bc1e500da09fa969c457093a113284ac137026240b220ac78b0829422684a92d3211211e484e52d3a12a4b4c23b908ca5ab177c21852d388fa425684c909509064212968cfd9026242f2827c257047a413a967cfd7047e409a231c41d0c86118c966520d88fe11ec90652cd83ca01cc13f483390ea20ca3dec8750f794b2e41a87bf903a1efa964c04b01554b1e24184851f4d490630b9240a58b0fec3c581df08214b0e3c581df0825228645d88bd11410fae1f592c18f0a104a95fc773080d4af62c9877b0b494aee0ed8412a573179431e81e500da499c13e87eb0fb14ade10287810ed14ad621185a10b3e1132959c13702624352958c6ed0dea1da2957c07304f91ff645a87fca55b4ab432f86611a9d4ab661b865d18c94aae07f84d286b30fdc1ac52a98f4620b2953c5ef01554a9601a842ea547108c02d80cd08994a862f7929f808602aa94ec07b08dd1f1e2cf8679005605240de470590f21c0e45e87c6840b1c1438185d8815707a410240a7814e004c055422b83d608aa94dc07b08e149060f59240a5330fec3c4838d08294a5e328847108da008c38585d8a52b0fec20a52938bd61bcc31a5291828614d2947c07b08e54a362f4928b8c9219ca944c82510ff220443f52878082211c01552858b3616042d552838182064e0ed80e0832306440d0819283fb17840fe52818c0a015c221527f846e49f60fd927b80d21f6c3d1c8b70f4549e60f087d903f949de0f081fca4eb033c052527391321f72938c25103f549be3c8882aa4db092c14981faa4cf078401b9266a4d702840b9817b037949a6417889991562262933c2b703fd499636f812b06dd210e42188b51055498e36f812b0a29498608387df0f7722743dd525f833e21b445e87d0a4bb1ba43778768a4b706940d182d70ebe0dc292cc7070a8d495e92b82ab05523e9a92bcf9505623f2a92ac0790141494621292508cdb183412f836100ba08b2334c66d0b5e19a2929c63b08fa19aa928c655010a11c2927c343249b0cf4869524b8e220eda423c0f301e206f23f2c8470fc9492620082d4911f1684345849e90bf2234311483f90ea20fa41bc8b510851e463c88836908f22d444648398842211a3f5c8b50fd51e663cc885e8f2b1e5444748038f32200a3cec7951071118e231879d0fe1225e42188b5112d1f9e45b87e6908f17dc27e843685a31004168479d8f3a211a3f6c7e7116e1fb2400c8b50fc91fbe40088ab0fdd491e30186228f67229c3d94679824a04a401546758cf216f433a5245824e048c015441387f6104a921c707029e151a920c061045948fe1ee81d7082548f640888c7117148ee15582a90526418291cc2b1052e465a91bd237239e11ec8ea523788fe12148e552359a9a147c6a152338296053c2395231a462475c24391caa463120423d91d0a45f121c8ef522d83d6007c2e4822e83f707840fd522b8eaa1d340a683b8a4531d543a9922780b201740de522585d60c045565223808a10da883c4d909c6441a910c41909ce10b290fc1d3080d) (ReplayFast.packedGroup 6 0x312a9c8c1ed05024e441dc53f78a42149c6b753f582820ea491e871aa7e7202c1aa53f1a5ca07b42a5808102a60a3c2e7802aa7df197c39053ed825614629f5c6fd26854fa62e2828ea7cf05240c45203a112232c901848724314f96294923481fb03f407c81bca7c7198432e8c6a96bf15942b3855116bd4f8625e8510a7bf044c0c44cdb9876354466d8d530cbe1bfc1e481cd26854f762519250a7b715942b3855f16a94f666a685271a714f4632f865d18752d8e06081db16c64f4492483910ea24a525b1d3d71b360f6c67686ff07ce2d8c0a08c63077e09bc1d488111b2e22e432f876f276e1c7a9ebc3e925814f461fd93d115e2076c060924905a21d44209929507ce4f561c282d527a7004400d80a8a7a32f741788c62a79f0ff40a681bca79b05341dd53cb80f24f26325828ca7434e840b653c78192088c16b53c5897a14529e1c053042d4eae34593aaa7830b440d98372a77f1e2c2d553bd8ca60a3a9b6c1c726d94eee37e871ea7734e840b553b7969a2d8c2b88d4c969b15a42b28b4ca76b215443e53b38256145a9d8c2ff05f22e0a407c80f11894d0e3b89342a75f4c5c16b53ad884e10942a253ab819a0b5a9d4c14d03194e9e3e7885899d31bfc37e8ce8a74b0e2c94a874f0ea24e6a9d1c8c302d94e863e58814a697050437f934b02d94e7e461871ca73b0fd4408879f074e0464184836ea737086416b81b306e14c160669304a7331e5441653978eba1cfa98ec04526394e568089181046e454a9c9c14f0aee063a9c8c0f700554e3e4368878a71b4d7c218538b834a104a9c4c87f0b494cc63c193308f8f027c3e3536782824d9a9c3c149029600aa9b3c3cb26cd4b060ed92c0a70b21b442853838e9e1d5c39f53818f5e226a9bfc6d70ed14df622d937b8d02124a9bcc62326ef1e543ed5233a466127a9bac75105ad4dce38883baa6e31c1c2ba873ea6df05041e1816ca6db15a43b885a4a6d71d641dd536982824d9e37f83a8a6cb192c145536390ae222296ac77b25aa4c8a9b0c2d105ae1a14147535f8fc620d29aec70108b614d29add24506e14d6605d8494a6af1c4c2a55355897a16429a9c6ff0ad21dc443c889d0e394d4602080a2a69f19743b7857102861bf422d871f267a14d29a6c7030fa14d2e38f88c38f9a230a9a4c1470e020ea29a3c771038e15a42d28879113a198c39053458ee215943319343a5aa16929a0c14f0a914cfe33e8492a67b2074460532f838e4cba99dc1590e26152299cc10502d54cde3af8516a66b0ea41379248a667030492453318b064c42997d3230e0a05b2996d2890b494cae0a0816ca6131dfc984532980f602a2993c16d0e0a1692990c7cb02d94c4e38385488f831c0c3e0531183b216aa984c37f10e11ed63da8872a60b1a2c92452fd8f3220c296dc6fd0a654b5638f92bf913a21e295cc3fb08294abe0eb9294a54b1e6c3e952978bd218d2948c19f111149fe37e88aaa4db495405080c505a1205e40b8882a4d72274390525b83de4bf2167c401059d4886020926a9967079465942d583d60b5290fc1eb2641483620092da974300cc93f4b9b8b364c4a468c2ef2621233e2ca9308919b100498248cb89024832464c03525a9118e0398462918f2e6c5d048bd87e64afa45dc2b7257122de20c92a4916b190c95748ab8b2a4a42453c1a724b507f60f081fc9103109494b48758bc249b20fbc1e103ed09ee0f2827a84ff079413f427d83ca09f2233c41d08cd16962c985a4887b106c21e44438836110a1adc3f706b5085e0f18216842b078c10a421383c6084a1abc3f706ad0d561fb835483f307840fc427983ca09e20ffc1e103fd0c460f3831090e30fcc90f440787e6101a217c419085d20a601e9220885710642154433883210ca25bc41f096d10fe20d843e8883106c220444588361112259c41f096512ee20f84ba896b107c25a45318b2a14c229ac5950a69124e2cc84928f9f20a43e748279052209a40bc829102d203e414880e8f6b20a43da419f9102067a3e5c8810f95215e4408856903b220443847c391021f0a007c81d001d1f8e40e87e28f5f20743d747a9903a1ea2402c81d10091e6e43a879a90d321d443447ad90ea1eb2430c87510c1229645388a490ab229c42a40ef917a03ba44ec8bd117521b645e886c909b22f44264813917a204a3fac8bd0fe9221646388848f3f231c3cf486b918e21aa427c8c7109d20464638810900f231c4034867913a219a40cc89d1031211645588448ff722ac3fd47ab91561eaa3fcc8b70ff11f5e45a87d68f1f22d43c7485b916a216a3a5c8cd0e952316468874a911723243a54889919e1d2a443c8cb0e952216462874a8b73221c2dc47d7910a16e23eac88b0b711f4e44485b8833f1f540cf47cf8fae067a3dbc7d3033d1e7e3e7819e81df1edc077400f8f3e003a3cdc79b001d1e5e3cb800e8f271e4c007478f8f1e003a992c04909f210da1d3c3f5074d0ea61fa83a88a67165429944918b32124224ac5990929118620e846088cb1074232445f883a117a25cc41f0971441e2739106a63b108498e52598b3a4962987c25d261d4c1e1fe9306a5e30fec978441583be1052911c42124454c062109300a5e70ff497952ff884e4bfa991c1d125794b3632192cca53b109494e52ab8d524aaa947c425251d499e2f29266a50b)) (q (ReplayFast.packedGroup 6 0x201c40f534ba6be07ea9a3c1ed03d60b4a993c6ff0e3d4ab601d81f6a47f023c0e1816c8d631ac436192d8a453192c3374d6b8356152a678c0bb26f5230638c938911812f7e05e80bf00552f5e2c08ba58f0e4c421d3c1410dfe0e9a5cec7710aa616923d9c1c310ee21f43cf87b302be036a5b5c6d102420d6a5a6c1db117f0e5c5b547f585ae4d843a8923e8f930f4c13893688baf0f4c1e58c1886ab076c1fd80c125060d5492482d10ea2104c94a83e707224f5220ac56902d90d5620a835527ae1fd466f44158bae0d543e487f5082a2f6a3fac1db01824a0c03c8d6b0f920fec9a54415a7ae4a0c0ed8ba906aa175c06080791ad6081c3e4826f01120fec6cb8d9918c21db420a83851986502440487f5169a0f6c2098753117e19d45ce83d3264e2d825cec2bb049647ea5a6cc6100f209bc044828f19d64ab41e4824b05752c168a982492021204e2b88b088baf076c060928300f235ac3e48bdf0ede10541c285d7169a4b0a2ebc35503b61f245d485d727f62f722ebc1db01824a0c03c8d6b0f922f7c3b78415070a0d54103808907f64d1c2098cf116fe2e74a04880d10121f2c409889d174a2f5c2eb809f27fa2c142b883d30e412f5e09d814d02b22c145eb81c107a615740b64ba596fe09bc1478ba50b8a1bfc1e4822d075204ec9144cf1a506076c5d480790f9203046b58bdf0ede10541c2934708261d4c30e92ad051e22fc9eb867519e122fe06081db0cda4f3c45f4cf18c3a409c678833b221f04c488752ad8b7a192c956534783b6030494180791ad61f245ef876f268e10525a6c3e707b62d325b1c813111510561aa81db1752030494180791ad61f2404483fb082a10341f383db16c60a3c2de929f25924e445828ba503822c242b88bbca7230e0c5f24bdf86aa1f249eb83fb272210545ef539186aa4a0c03c87c927ae0e149c8828f07b64b0c5efcbdf05e631929c8c35503b62ea4060928300f235ac3e493d70b8a16f4325822d253e4b2400880a907ce4b0c6cd8bdf0c3a33c29a5d2c3082a4d1e1f383db070a2d32993c09f029a175a1aac1db17520d5245fc60d117d4ab694f92c919e1487634988a50e9533c6813824922d533a69c88be499b715a45844c5f8bce10c25e0d2bf0e412ea61c98b6b8f124a52584c3cb26950d562948b6b039a4a0c3e4826f0112336c1aa8bc116120f4c5d482f319e12f061aa8cdb27a214a45b581cd0b46076c060928300f235ac3e493d707b610341c293b717822c265b382f316112f063b8807901120f4c62f8011008608b433a91530c1a47ec8088251268e2f0262fc1db082603041fd85d702764c9a1aaccdb27a24e842948b6b0ee207340ed80c1250601e46b582cb040e1f240448b1b0ad233a41ed8413081a1d341c292411816046c61d856926da21ec43c880b109a122c22c849f06aa311c184845b0772056462f4ce9a7d24ab266dd3d10a522dac0e681db01824a0c03c8d6b0f924f5c1fd809f07ce4b8c33a8413070a175c0a7814d02f233a414785bd253e4b2466d856527e2487481282571705336e66d8d478aa6351a9f8c565268a0a9c8b453d18a522dac9e88c670cc635429f4cc1b07962c6a9d0c52916d607340ed80c1250601e46b587c904de02241ba9295081a1e241df83e707b60a3c2de864b253e4b245d4939127a233c65b38cf10ad24da40a093a0a7230954123916aa55b306c9a58b1a97531dc45c18ba916122f842b4865f26952f965f282570492450a5f2d00304963f022ebc5d70ea61d3491481bd045a4e449f44b6b8f924f5c5b583e725c60e4c2948c6b1b3a0bcc5f24b6b83b64f5c5b59299070a103419692650a52147c6c75287a48a00ac18a836e9ad70b5c3a8841307b64d8265fc31907712dae3e480c103b62dac209875105ae4a0c03c8cbe998b19e428b4cbf81520044022921e96d71f24941807901820f6c9b08b4d851e171445fc22d002202a23e4d28301124f5c0ed8391252a10343b58789077e0f9c1ed84a3117e07345a68b23008609b430c852916d6367467a8d6b1aa64f8c0a0867d0ace05b434988a50f9132de03c81ed250d2d360e683bf0a522d342d28cdb10f2227438e87210dfe198c60d4b2380f202a245fd28300f20e440ed92950f1210341f380c10ea20b5c1ed828f0b7a192c2e6821b25ca0efc3a9874d0e9e1dac1fd8415274a02249eb8b63197e3314020804304da186422986cb19be32dc2a585430a2204ec2a692ad0e4222fc46088b10f96339c59181c102d9339e367837d0dcd32de25e84ed19ce32dc956c5211b1532de65b837d19df401409890e0996f2c8c2b88cb699cf4434812812f23b5337e9ff92ad18c1331614785cf03da00ac07e93f0997f076c1c892950f1210341fd841525062d8c1f383db09460efc3b593a504de4f5ca058079051e192c137858d27fe32fc5918b6116b62cb41fb86cf028e503265fcce719be330c6628cbf269e32da66fc3f70d9e337c6cc855d06fa476a673cd9319ce1bfc9fa4cdf828650346778cdf269e3362a06c5950e020ea440888131172222c38d867d1acd502e60b8c6518c22c5c62d870126d2157440888b9255a1c7aa04c37d02361b3c1ad540785620aac822540585620aac81d5403a0e60aa48a25401a2d60aa484f53ffa55a36643318d4aa7fb352c1798bbca7f70bcc63153f98a4e) (ReplayFast.packedGroup 6 0x372421884d5022e05741ea839d283e36e2a14cf1b026e37326d4cf1b026604dc6d4542787fa0ffca12c6a3063d508e06c8dfaa84300fc9c681faa74300d421892a900d13ca601f8f609e370ffc200860d045e006c027801125d208c412f825d27423a5c78a8dc30bce00fca1181fb0fc21e9c0348f1b019e028c1ff840125d2097c6e1825d1d2e00fc11893a10bce508c0fd87e10f4e20cc2188f1b2842060c2718f28a8470a4ca0f8ee0a8430ffc20092e904be370c0988e58a4f30df41c08bfe9e373c6c706805524f1507e1fe83ff08023b3e1458ecf05111ede40587b6a837149c616541996da0ba45b9541784da231aa07c5c50cdd4ffe2f886cb0b9a19ba9f2c0b30bfa4f929f4c5bb0b8a19ca63dc30105da31ea9f2d3a108ad4ede324929aa6f300d46d752ad8be21cdc365527981b201a291ac4d508613d869c692769e0f01e41484efd8fc220cc2174ed787fa100470dc655010a0a426f5c6910c4117f62fb85fc9bcb1f640fc4ddf8c7a1f5a6d1cda327ca35026eccda30a523502312c6251975374e3c792789b47140429092348c4b0ddc1be8cfc8bfb02cc9d083fd0eaa0ffc3b1840107f6368c22a8625044e08a470d804f003a171c2fe86f7063e231c77e8f1b1b8613c47918f070d361354221883d0f3204c472c84f3276e3c8a312c0b31b4611543b193a1036a145c26a8755034e20e46e986251bd613c427b93e91bbe16ac3608da901ce140c6f286011ec236f434d84b710ba1e7421e848f1dae37642978d831ed314a46bf4f619b520c9c0998dc28c4b368c41c84550d8213c4098805504621d8c9d081b50a2e3a0473a86010a06110c42087910fc6223431286e51cb2096c7858e429eb71e6441e4e698bc24de40fe4dd381664e846e981311cd13c2e01981fc8c4b10041fd8625193332641758d1a9e0f3c6c2818f229de314842948ae29dd72b9c28f8af09c370ffc1fd8e1a9d4f166405d819e9c371b041cc4da3a7420ff41ff8401260210dc0088013002a00b40248045044e08bc11885c50b8e17f431682911c3611c4239848f0a5a3a9c6fa81311b453a9e3b181b50a2e4bbc1fe83ff063e3a9c20d8eeb1d0236a47218e4d1ca639d42f0805503c20a7403680ed27fe07ea775d2ef1de204c47758dae9de304c46dc4eeb853a07dc09887d91bbe1e44281843c9d4f3da47758e691d4e3c1c7b085e1053a039434d84db03f612e443087e09c370ff41ff831f1c363bc47ad8131083a0ff41ff831f036a1d8c6d78db91bd636f40f08643053a178428b81fb25de1f647858dde9eb710741fe83ff063e06d43b18e811c86393472985e103c2190c14e851703f64bbc3ec8e751e171a6c3eb4ef19cde3d6c7788dd91d5a3c2c20d81e5053a01b402a80e527fe4ab270dce351bea386c7048e231b4637ec702841b03ce039402a807303fa4ffe3cd87e0a7d31d740d784f109ee151a9d0c3ff08024a3e30b8061045d3b5e1ff84011da711b42378ecf8b8a3b0600d822e9c9319249474db58036028a059cdb51c923b040594ecd8082060c9944ec1867e0d14a0c8ec09d8f125c9284ec5a71a07fa75fc60108793a3629b928e93cf01cc32184648167279c0598ec49c03061c1fe83fb0e760fba6d0c649016f17c433b40b387f6279c08181a7035e0efc05981891c02058405b8b10816702cc75f80b7283502ce7668ed7282e3a341fe83fb064e4fec7608ecf049e3b1c0598da09d8f3b341938ec1077e279c08181a7035e0ffc1fd8e0103120584590837d27d22cfa059d4171d1a3b3476b85e1016e279c01d81ff0fc21ef49ff80b3020e138426f8ec71d7a3b4a059d4171d1a3b3476b85e1016e279c01d81ff0fc205941e58ed3016613847638ebd8bee503a6d0c265174527e61e58c0e93cf392419f8ec1282e3a347668ed7049e02dc1fd8b731d9a505c13240b7a82e3a3475e94171d1a504ca0693a081671ef49ff94171d1a00ec0f08da107fa0fc41ff840107f6041c0e080b71a26333463d8cad13ce1aec0a0811b1a2202cca0440b78f7a505c746803b27fe041c0e081e11b420ff41f883ff08020fec36086c71a5627e466a8cb5190e50240a0811b016720340cf80b701661e6a766cdb51d99505635086ca9d8b3b1419c9414a81f13dc91153ff81ce039476793fb1d7d36d60988db4a7fb148425b53fb87fa0ffc9c8c0ff0d520c7a76dc6490cdd3b367668e489d7b0a4c75e4ecd868a3b341998ebe9d9b0cfca0b8e8d27223b6c2f28ec5281e3b0412381f90fb21faca0d93911db63b14a0794171d1a0ff420083fb1c0200dc9fe8beb181e3af49ff8ecd05da4fea9c8cec5281e0ff41fd8c0f281a4e42a07d4171d1a0ad414d940ea7ff505c74685e524ce3b343f087dd0f5a22649ff809b079619aa9ffc489090e3b4c76385ed27fd4feea0b8e8d24ce1f7444c85e50cce121c9fd541d9a4e0df4658541b87fa0fec60794132721505ea0b83471c9150662028ec4a82f0cf4a0acec1025e36d2a09c3fd08024fd2a08cc2d06ee302aa07cedb1d7a50361fe840126c9502e3488666a7ff121c9928ec69d9b0ff420086370c760a440428ecca7fb0e7431e92d6a7f720e476353f580f20a229f8c60100aa110a9f4c7550ec61bda9eac60125bd4f4634d93b781da12da9d0cedb056e38029c8c39d1d794e2635092fea6f70fd437f8884a6d3))) (q (q (ReplayFast.packedGroup 6 0x4c2de84369c2338447bc4e138306029a708c59d0b424a747628e39090e3e421ecce3907b2384c372833f1c2138ce15f82149c270f6476b8e331c72177c74988931066384c2184ed789aa136476f8e2c9c6738e41a38ed69c2700fc1a38dfe99eb03d426943d99bf200f471c85df09ce10c441a87bf1c161d4c2cd81a903621d842ce83d90dee0ce435d86c1020e384c0c4858b02ca38ca1eccdf9007a177c2738431105a1e5441a87e30f7e3bc474982551c22382c01e875b03620ce419e8327020e384c6ff83b902ca0f6471983d3078e1cdc67a4ef19bf200f42ef84e7086220d43f187bf1c161d6c2cd859f03621b947088339067a0c9c0838e131bfe0ee4294852107b20f1c6714e0b8b3e167407180e701ca38b470586a909a53bae39b85869dbf167c2ce8ede9dc71a842654ee18312162276fc0f509993b5e1258dfe9c07387c98c8e029d8b16742d08e978c9211b2749c5df0b3e16849ea8e1f2632491c7014c35987a30dc2a98c349d231dc43904e878e2605641dd4e818b5a10c273dc1eb03d20992737c3e325e5397e9cc86209bd7095c6f54e4d9de23baa430c86127f9390e02b82149c7b0d741174e35853a3f920ffc2b303fd38be93092669c1b1c1c2a14e0987c60a3a702c64b0ce507fe0b0926103fd380632484709bf714a469c4df5851a17141154dd38caa11ca6d4c7e324cd32d60a7854a995b09447854ca98c0201542204c6f8c7a0a9496b4c138c064f0a587c6010c452066041808507751f5636f93ec8f7b00dc0198f9e8b6f00840544433a5fa10ca107c53725fd083601f8c5e801716dc00587b9041a179ca13420d8bce00fc26a938c8017002c106820e84ef2c3c772420f9cc60ce4939420d80161ee4181820f1bea0ce40998e0c8417078c105820d2549083e10784e3041e139c7008e7a841f083ca098edf04ee0ce4770427781660ffc20083fb069a31bc65682dd1805083e2f3803f0166083c6de82371ec1083e14987bd01660ff42008c1317e20c2c13b85e7007e10640f18209041e374a3dec3fd07fe10046548c6f04e2300a3ddc433106a1f8c0ff406b81da01aa25cc5e707b300fc0ff42918bce084601f8ec480d71a6c25c400b8f72002c79a8e5f007e179c78d937880171ee418180b3001638547048df5007e179c0728dfb03fe1f643f087df0fba1f6c3f187fd0f7a20cc40c88990f2a0d2403583110b6a1a541088e3d05221b8c3798e3504724b7a148c5f1255a1b2c717871502ca0f62108c7eb0f7636a423c84e7086501ae072806b09ce041a035c39d1b523814072841907fe10041fd816507960f0c71782111c7a1cdc65a8c87061a01aa108c4790c7619aa035c0b303c60ff42008211041e1f543c7863700d60a426fdc29b056a3814a068e3c80171ee4181800b0b6d36bea098ee48f7702cc1ce863d057e09ea2dbce6302623732005c03f0bce0d249bc87e11066002c77e8e52801700fc2f393790fba22643ec87fd0fd61eec273800b0536504c726400b8016393476b8ee31e0e39bc74386370b7a173423c866b28161c5474086f30d95002e1ce8b0f04f609e42db800b06212c3e15f80b28f77179c79147b986063a846fd8daf28461ee4721833f1d2d1ee674e8e93161e057401e80e509ce041c3dc87bb0ffa20c4a098e91073a0c442d88430961f139c74e83fd07f6504c748839d161e50a43638b2b079a3332a14c3fd07f650a459983cf164d50a61fe83fb079a0f4c66a4b0f87fa0fec6098b0f181e1b1c60ec3d11839508e6d783391d2d4fee29b846ea5f316f42e686ca9b5f04dc6d7522d807a0574459521d90020852714c0b308020fec90e430386060cc41998e291c85487614a922c9c530c9c19881331d2d0c0e18185e725f10c0e9fd80b306664be401f8303284638a46fa84e1064e48747065427807e4de69bc9276a847509c9f2c021002a0292791d3791e5139d600a802101450c0e97c83331e464f946fa93fb1cea02cc11a80cf007e0cb493b8e5f0fc21f7441987fb09b210cc15383031c9a3b5c7718e6f08f23a1a9f2c1331e474be41999379019e4feca11832701663c8c6e184e127c9508e1938e58a7cb014c9d05379846602ca97cc3331cc60c9c939cf15025e3732181c2bf080a0c0a916c2bf080a2faa783c3fd08023c1a90ec2351ec107f69c681fc9e371f844198efd89ce10c2771c3fd0802192c7834eb3856e07ea756c021063d388e0fc92730ccd372644686209b730b7c17a8c829b53381476b8e228bfb180431043f18d424bba1eac37715110e7e1bb8be6869f3bf493b40b381660ffc20085fd27ca4ba412e8f1b1b5250a41a7803f26f10d3e1ff840125d209741ea83331d260d1474e8405069e0ffc20092e904ba0d1474e83331d260ff41fd839f19920e74a0f8e90873f0ffc20092e90bd60974306822f003a00441cf83f11b3f13ec08b43f187fe100491681eb0eba06bc759848308ee3ae47568e490c92151c35085d8873f060c759848308ee3ae49468eac869f10146d78d9f0c320ff40dc83f1034e0ffc20083fb01c2508c6fd8ab115462ae4560834f0c660e7c24392f915961dd433f921c87ab179c1ff840125d208c493b860d045e006c00883d505520a9c149941f1c0a3b8c0c080a887ab1f7c40c87e1106604dc1a283ff08020ccc6de860d045e00740088dc9080a) (ReplayFast.packedGroup 6 0x2d5c6a0855b1afd2d5e2cf859d0ace155469f4b478b36167c2ce8b4716ae15445ac4d859a86393c78d8e851c59350e30c8e4f1e36137441c8d4308ea04c46f14d438bee3af441c8ec308ea011421b88290a06350c0988ddc9a87166c2cf859d0a5e35fc69f85651e46361435c8d429d8711d40988de89adb140c26b8d6c9d6f140c9e84e938d42134a727c4dd0872393a747c03b24c249da73cc001086130d60988c349c9f186422b44dd89ba393c30c8e931869393e2cf85a11d1d35e601985e11bd60aac44a87e3248d13767278e79083e36dc01982510bc21ffc30c8e9308ea137410b8eb709fa35e44648835105a1ea43f18795248e18846f582f91f1201a275bc6191d2636dc128847509ba085c0f8859f0b423adc98c883908ad3ade30c82671dba1a445e64e4f9b6e18647278e03826211d26bcc59f0b423cc226ec6191d0a380c23a859b0b3e16742d084d51dbe39e475b93191d863d0426e8d791ecd3b0e30c883908e93ade30c847509aa3b7c73c8e851c06166c2ce8eb71d9613746bc8ed49d6f1354758c5f72445392e0c093508fff1ffc3008603067e392c749c1311b6d395e35c858c9af3060c2c447ff8c02180c7428e031d6239e43ff84d709b23adc75e8f3c8fff180c3008e570c323a4c61a87ff049e11d43b087530dee16b40fe8f3d09fa35e20fec03f03f93ac630c8e931c9e11d2749c6030c0204cc72b4e798b3e168476893191ec539b612792769b6f167c2d08dd7263236da72bc59f0b423c7c98c8ec29c07167c2d08e029bff49d40344def842a360e40087a0900708e41288db68fff167c2d08f60842f11d461a8e85036e167472782171d6237fc72488391dae3abc7528eb50bbe11dc26e8def08551f7e03c828c87b31ea44204217842e11d419f8e92842f0f646c1882f08ea06dc41c85e11c9e3cf47a58ecb067e3c641998f050d3603b41a6830f0ffe200c3f387df042e000493b4d8388ea393c1ec8d8310723d2a6c1c5a10b3e4c641ec8e5708ea3a1498088391e3220e47a0859d1c923d1c0db8ed71e9e14bc2cf859d0dca140c6c143d9905e06dc2f084751c9e3a142ce803f07b249dc72487e1106610bc2188ed709b23e0423b8f709caf0cfc23a4e4f89ea3b7a42fc3d91c3120be12581b688eb30d474281b71bf2391c23a8e8b0bc220bc733803f10be20d43f185f11c0a21d4727485f8b3a3924739842f086211dc26a8eeb1cfd20be2ce8e491ce61784725931d1d7a13c473f8e790a5e113c6d68e6d04a2015428184430f223c8c42f4475905e18ec31e8e7308ea393a417c1b7186a391c72b8e791dc6231427884d51cce39fc24182ab0bc220bc2154e57986a391c7428df9036e395c7338ebd1cfe20a4739847d0a5e167c2ce8d3f0a06113c7364e578b3a168472b929d1ce5395e2f0803f08f210bc41a87e304960aac0fd4c35a6f206dc61a92df271a3a2c75e8e670bbe231473c8e4b0b3a168494e8e730c7611e420f83311cae079c34d87d3106622dc6d6538d8e6e19d29bccc3525be060c2cd859d09f6162296fce85068e37e26efc1e50bba377a61ac34725be3a146fc8e7f1d1616842ce929d1ce611f43ad87530b3606a40d88343067a0634730873f08221c5c61a8cff079a2d3a96fce85036e1d6c3a981a9036216741a38df91cfe010c7248e7306620d0c19e8e57077206347308e5d082202a496f80791cf2393c297839d052a3052980c8391c314b7e77192d78d821b9459848c589da3b8a3e6c7cd118920be417889928152e860298ba09d0b02240dd859b0352168474252ab96fe147c5bd52a5806e1784154824b03f549ce2fd9300a4e3180c02982450429491e2f092709f2317840fd4f898b3e168402a80531eda4c6476e458b830a166c2ce84fb0b153de6325828e9ed313bc76f4f618c061804747ce8f26323aaa770c59b0b3a13dc7bc8ee09c97167c2d086030c02392c98c8e6c9ea74e9c2494f3d8b3e168430186011e633b2c98c8f409e1b4c6422b4d5d8872115a67ac59f0b3a33d26a1c59f0b3a16846c18d5d08b6350a75bc59f0b42180c3008e959daa4c647b34e8581c212a2035c52f00d538461a38eb49bdf14bc415885b00d60ccc74a4d738e7248a2414c59d0b424a720dbcd73036e3e2427d8f60836f37bc7a98e11105220d43f18e85068e3adc01f81b69d0b384441488350f7e15346f78f531ae613542cf859d1d0a13fc01e8133084e4aac7988f0d01ca0ce479e8165020d06de6f78f530bce35cc0db875303521d841a28333067e1b0493b8f3108220dbc11888c6905337bc7a98d7309aa10b44148f689c2337bc7a984771c2135e67c8859b0b3e35c66b8851f1af13e462cd859f1f0714a49fb4ee19d7a166c0d481b10b3a20e47704d739ae63d4c6f7cdef10723a127bcc73b0b0d35ce7718f8309b235ca7b4c03f1d0a0d1c75b444180ae18142204d739ec21d843a98d730b36167c9fb8d79067e1bda6b9c59b0b3e167428f8d6d1ed235cc2a985871f113da628f859f0a521aec6b84f619d0a37be0988dee8f2f1e643cb4f238b36167c2ce85211ed13c6e2788ee29dd7166c2ce8eea9daf1cdc76b4f0b8be64c92783c4f31dbd3bc62cf859d0b4211bc23680210b9a134a76bc4fb0b3616742c34e938ea61d8437b44758b3a1684042865508e9162e39d858a9c7316742d0846f08da)) (q (ReplayFast.packedGroup 6 0x302442b85990d9e18e444246fb8a42315a31cc63901621a4424a86011bd6223444887d711321bec332547783ae029aa3ac7eb116951ce5498301184537666ec947183660382944d28910e14bae9758068a8df076c94a546b985a0bf45c15457985a51561808a9ca87f2a741768bf8a867160425452cfa59e0bb41758a8ca59f2fac1808a86a433061c0535161985e2a7e1808a9ea08b156422d92189033095c96745d7903251542eb82af0bf241122ebc751103251542eb840f0bf245846159045080a17ac8a151618bd645828b1c12b04320dc28b0d0450ea2175c2079143080a45843628c2ea2c3450c2028751081e515a822c5eb22a1175e3ac87510bd617e48a882af208a45846158413263e068458c9163287e175a8b0c5f90bd645448b091638d8a31a28b0c7590ea21c541e893ed28662c62822d16122c64112a2fc49924a141162fb85f90bd645648a882af0d8a517c8225163a2c217ac2fc9151055e17dc8ac85bd286a458c23c86c518794fbe17f8a609bb316f42dd8767222a03846ec80c10d1945868b0839127de4582a18d46b151d4fbe2fc85eb22a2197415782670eb2307c17583d1078a2fb45899431182145862fc85eb22a2197438a82af0ea2518c209931f0342076c05390451f9245443ac80d914da4fbc11e83bb280244628abcc6b0a52319204dc09b22ae11f48aa409b88f2120c8b040998136000c04c52a9806a4aa2a36c2f505e22ed2a35c301183d51a65c2945905fa4aec61754678cba518aa30d461151a0bf453654658a522a62a31cc1f05fa2dd2a30c2ff06022dca954c069255222daa2fc487187951760a683b8a8b72e1432e8b74a8b32e1417f8a9ea8af197460f5455903217ac2fc916aa8a7030416854518726511e2948c66a85f21f44528692903316f430c8819288e1a44a2882af053217e4a159137224201e412a828d05960994a1754518d2218642fc826d0bf2514430c8be5170151462fc861904aa09b45c0544f85d22fdaa23c7511032103c30c85bd288e17dc2fc915b22a650ac8a2829504aa10148978079051a0af4165911b04ca2ed417c94411f95513669382dd1945512617b82e119092ede5f082f7176d511e3a88819081e18643af85f922a6451420286f70dca30b2a18c2cb2799206630c85bd103250c4a2482af05325134a159447224151361018818a89741e423c9074a8931a442de8c39040617dca2486c5285951268a3848708f240f4a1a914aa88f01e414682cb04cd511623d9080a86350c440c544380f20292a18c203067e445c85953fd987a30441e28c1ea22f04c47e55115834206b40704dc987764f340aa80a890331d442fc8dc90d2250bc11f82572876206415782992226500489048199f8617dc2de86c50ea24ff49f6911508f2206488b542f8b7a2e045df942b055e0a642fb9147224211e47658819229537262fc942f0bf2454c2de85db286250ac14a912f280201e488d828d0c060af42fb915b1f9649c4a20880105f23722a20c0351b07014c9388d8300d150ce0a6943ea8631b14a1848198eb2126440c8470a86317e48a987590ea22e14a19943116e250fe19383b8a87b07540c4543b98720bbc1788cfb25762b52a1ccb81286f2efc3318be2a86b126494d5433970a50c45b881a1029a104ca055431878a0f2c5b9931f15f550be12b8fcaa85b1d643a893ed18d20e441938c2b07720f440a68b189cbf397c21753fd8ea24fb419393fca85750ac15782ad208d50ae81e82b122a550a69389010a80316f42dd9400a84f2ee41e98afea8470754070540b970a2bec1e88b72a80f0bec61553ed98d230649f683c5263e30aaa00c2cb0456006c14653fd8eb20edc1dc82cb01020a329fbc2cb05154fbe5308a8b07962a7a9f6cb190bae31a2711c5e51c4538be01b8e2e99670a9465941fd8bbe07f20ffc03703fd37ae2ee8deaa7d7154c9f553bfa80e50029dac76f27dd10560e3841491b34ed446c4d898a4e36223ddc5e70f75393e2aa8e4e9d6700dc759537d807649da965c5df25953a9e1fc8ea6a6bb02ec9be4147828e4d729bcc5e7277d3d8e1529378824f049c7b152478066491a609c24518251ef601f87bc874f0f2c1d3539383b24e4a466c71111994f563c18b9a9193106446448b583ca22d2438c77f10e14e2627a9388a487167492153c387220fba9dfc03f085d4ed617282df1281252e4a582dd05c625024a5c94b05b6259246cc8d905b623729d9c5e709d21eea9d3c69117014e665f2824704aa3f229bcc06d0c7a09f29b7c53708e539b62ef803f1cd94cd636f93b2a603181c3048768a5bf15a496a52758d9e0d62930c2630bde09aa8f7c07900ea49228f1c5a5276a12525e0c77b0cba2f049b64f898042005406f817f01453e060a785469ecf016c0de4f63843e0dc27b0c5f91e7b094c5f24f3183aa02fc0de4e8f81ca3a3a791c60304293c7e1928321031937662d080c30379293e3718dd8947b28f428f8a4e9dc73b8c241847923dd3b8e8f1847d23bd3626292851b1b113b7e34185d89dbb02c433e84949dab077c9df4ed18d461b2a3ddc03f0f753b2e03c828e9d87075c2084e85827606b499a4e4f828638b60e3816c9b0b07149b74d4385ee0c0454c4d3f9a7e393c30c8ee110723b0a69fc4dd1a86393c2cd859f035206c42ce854d1b0a140c41c818b168e) (q (ReplayFast.packedGroup 6 0x75c58c83bf07b60fa460c8c6926a64db266dd2d51536501c3458c45016216649fb867b19b62c640e1947ea967539424a547f8726319ca5985292586318296ac353280e1a2c15e93f70ea20bcc17f8cdb14be4b5420792b9252a2a640df83bf07b60fa4545945902821bfc2b4936d268621dc43c88110e064d9c45d8414a5ab0bcc17f8a910b3208cc33d92d4a65f153476a52d587260e144c18a890eea0fdc367852928122a6440592c3110e0f6c1f48a8b0dfe516271dc3392571336e9fb8751173f0f9c98f4353a7ee1d441a9840f25724a540df81d7077e501c15e93f707b60fa4a3f8a5f173e0aac15482f914e629fc542877b19b52e7e5368b7f16e251642b4936d02821bfc43b932f25aa204445d936686a7538ca73835296c74d3c5be4353a80e1a2c9fb867b07260e141ed83e906420d4c5c08bc7160e2f8c5f08b9f174e0a4c2cc876d26ce0fdc3678b6286a7501c345867b14be53a4155829324760aa417c8a831c7e38eca009067150a29cc538877520a20d4c9b38b638dfe2d8aa74ca6d16ee51645b88b8316de070c2cc80b10ede0fd40a086ff2961539ea7183e727ed538e9fb92c329b2538aa72c4390a2d538e1c9948ea9b30a9c15582a92101523e5bf93b58a522e0a167c7590eca1d443af9489059d4afe2b4936d257e4ed2382c56926da1c140b8547f97022f8c5d38b0717b60aaca30c6ff0ad24d0a9f7d3f729864fdc3a8931f014d297e52f82f327dd297e52f82f915f5501ea36947f17022a6c1728bf6a7ef2344a308b81280e2a6a000c001085d4b4e6cb92618a3e36327b0c2f705f22b1240cc2f705f22b322ebc299223d034ea4780d30bae16f42dd87510ebe20647b092950346536493092d30bde52f416593f7051a0eac00d836f045d537665182df15e95366a6c8f6095072a0c17c8be0a9b31d44a37946d0d164ae4254549386520dba7b0d4931ec151dea3b9073052e46327b0c8d1296e37647b085ef297a500445394d90c5e231aa6cd40522893d864688dd903ba52dc2fc94bd2802229c7b0547785620a648294819a91e1d4440c929528de51da53dc2f905e629ea40cd48f1032524e31892d3840609b2565cacb05ee0be41708aa2903317ac069948f0bae4b4c46884a7296e1a2ca49881929c61afc5db549385ee0bcca498bab0cc204dc7e54f61a9b252dc34588191ec25372a6cd4930d7e231a969c329008617ec46894b7018217042de85bb0ece1d9406f92df037a5364a29805d29c2499496954e387060e045da54e180ba08b2a6fd4df200608fc7e854df84ae08f48bb54dd976a0ddc5cf54db84a608ec7dd54d99d9601e4a65c3e101512ede5db82ef05e6349aa5ed4bd2995535e67d82dd191553560c394d3a62212a2a64c07b0149530657a82f51a4d50de5f1943717b62f64a5cc1cd27d551b6a5c82f905c20bcc53748d1a8da234417b82f914e9527617b82e1293952dea5b82f705c20bcc5c44d7da97635f42928d96a09f348c2928d1090330efc2de8bcd05de530467d940124a220641588663209e34a4765807907ca02a4022873b01352f365da8bdb177e21c43bf81d3104a21fc2d2855f0aca2f343618be28137026c8b2915b08ee45a240cc81922d55306a608257299245aaa5bd4b7176a0b745ca54d180c208aaa67cfbb047e3f22a44c05d29112f0e32f8661178553362948aa8a09f413c92b54cba25e0a5c82354c9853244b2a63c0a528f30314a3c54c5979a0bc456f54c387ce029a3f2c60324e21f9431054c19f9652fe14c8fbca97b0ac414c9038a6d31de40e59368a97714a42938d76a90b06b4a4282d0a97352e454082db155552e616f82f1172936e669082dd193d2b2e6dc8acb05ba2aaaa5bc2ef05b6320aa36d46d11a22a02a5ac6051bdf37bc034549d8cc231da069c5f901a6523ca4e8b810bd63d867b09398a9670f6c1f483e7070a30646348b1918120fd40a086ff0eda52c6367811b252152be1aa94ad89461a326dac0111b6952ae1ba8395070e319c60487790396101c411880b2812081ca54c63104cd529e2538c60a94b2a6417f8b7ea94714a42908c5498b3318c28f8c58a9432de417f8a92a93f029c0c38ed48fe31e9c3f8547fa8fe0b9c17f8a868fdb11e445b42158fda085241fc7e9107e4a02a44c361045951fe53682ed16d94b7e03b81770151034e2fc85d7077e1d44a47948907b60fa41f392b9252a51bc0df949d01a533a62948bf481a7516467492df0cba527c3af80d30c5e260a069d47f07062dc457d8b7f14da1bfc0a0859326da15a4997887701a64e72a4fcfc1014e40ec06c8a8ea5bf45147e5825325bd33a6a498ce90d223f241298b7115f62dfc53681410ad203649974ce999d24b7e5b88afb16fe29b437f92dea913523c2fc9489293b18c4136549b80aa4e82a4cd4951859525e1758beca6d350249b48406a92b0bac5fc5493a28a1a448a154898d7e5222a48c37706f62dcaa47c3390bad52361aa8a98a91351aca30948905fa14a4a45c4a716fd5226a308529094e30a2a43d3b128c552161d6808126c1520e1d6828ea90314a4630547f86fa0e0c5b7547d87020e0c5b9547b97fe0bf45b7547980f20b429d8c65d185d260e9d88a9c92ff25fc17582fd16d925fe5b982e717d518e63bc83f30d2225fc4c1867b05d2073c5fb84070d160864412881f188a) (ReplayFast.packedGroup 6 0xfdc96782bd03c200cc0fd87d90fc21fac3d388b504fa3ddc006806500a1035631892cf0d1607c413382cb0ea203547f280a709524c440c18131218503561188631259e1a2c0f882670432081c13685bd253604fc967868b057a0dd42ed867b0d8600cc06a81fb243651d43ec46c38bb640841d0c8b504f31fac6f240d582360fdc96782bd03c200cc92387d90fc21fac3d388b51ef60144180896700c9014645a811b07ee2a3454880690396001c02882791ea6124c1d093f310a5019645a83010392019406a8c211ea601c43cd814504f10d4e3028e42827f2ffc1808a88809f0d4c09f804e891b1d4420ac39328dd0b3ea518c58809f013c1a980d30eb20b3c15382ab24760aa4a6c94b728021a2ca42905124a208cc84c8415176a2efc5e3845b17b215242a684a717b6074c3bf85a510f222742a6873b1d222f8a20ac2a9055648eca5b868b24a2426411982bd059a1d6433d82f7175a2eac22d8bb10a9215342538bb30ef6105434988a901c221fc0df85a4882b08cc06781f124ae00cc6c142cf809e0d4c1678c2b170230e42538c61082a2c640ea8dd8882b1dfc0e985670b4a220c413930907a22dec63443e5838a0f4445e42cf809e0d4c06982cf04960bf4a31897f018219ec07084a7037e07546148b110ef6159c29285a5184621f445286930cba1b0c61742cf86a6013ca4582cf28fa1afca3542cfa8c637645b981d30efa068c0ea8afb0ace169443b88831022209c43883bf15f61d4416786c525110b3e3af8375292251ec1b786c506120c4c5c283a716e1065ea5b897f170106569a59378809f013c1a9813f8b7a16eca57404f86a6129c027413d82864e8c9dd40f9826243ba027c0f901a60a4c155804f046609247f294011fad013e069835301f252dc027813d027e1a2c15582a7011216f42ed8759176a2f6c58381d30efe4a6c5df85670b4a21e4381884d1c9e36140b7816d091a2f645d3803b26fa04ec2a487e107c620cc91a8590827f1a2c15380890b7a1d6417b82f317662bfc3bd81c725362eac2b385a510f21c0c727816d176204ec2a4873b17822ee209ed4b7057a0a4c15582a7232e500403c9181046604f40548041202243bc0978bcc827b033c33d82f717662bfc3bd81c7202204f42a685a5015221f402288a523ce5104349413d8eb21d4439f91f90ad22ee2027c35301f252dc060868b01a60a4c15582a70b8216f42dd87670eb21d940ea809d013e4d4c94d804f059e04f40bb8187037a1524a70813f286e091c1199178827f0bdc1798bb3177252e45d8404f813e075406082bd019e17042df85bd0eb21d948cb94011d9646049e7814d04660ee407b925b009e017c8f590110c0a00cc6f740f986a616f42dd813f01f212941aa868c81f31d4409f835328de03e4a288c6081f304fc1a993d701f20b9c09f80d304960d4c33d93ef06aa2c345fd8bf517da1dbc32e942f26d904fe06980f90492091c0f885bd032e04fc61582e317ee1a2c61c929b200a2f947fe85ed08f23fe209fc13f032e034c07c82490496091c2de82fd12fe1a2c61081952662518c94d8b11128615d4613845b1ff9065606980f9048e09240cb82fd290e401209fc19701a603e41a9813f18c22dec61582e317ee08cc1238c69082a0efc438882510fe1f3406085c10b761d9c3b281d5013a027c0bb8187037a4d4c61c94e10aca45d209fc2fd027e30a209ec0c10b8216ec3b3876503aa027404f817707ca06f49a9813c827f0bf43bd82330496091c2e0867b114630bc09f81951621065e1a984a7032d250e2f586c3184615b4811419781f2065c4a18c6116f71b0c35b8c4d0a46319a4a1c2fd1852228e36186b71846148ca35419781a603e4119824706a6065c6158c6118d20b8c0e9877f17ee10541df8407104a21fc16787cda6da2c62167c5bb059d10563bf81d318d2170420a8b1907a215a421dd32d080d10561718bf701821dfc0e98c690eca1d440ea809d013e4d4ca1d8c090aca169443d88831016209c5b5887118ae4fb433c93ce832f08cc12582470b820bf46148c2f027e2c4433d877b032b4db443e88a528cd04fe4bf868b18421dec060867b0ebe075404e809f26a6518ca3d865d0aca1a4c45188a9101621fc42b8b6b0b4a30940cb8679296503e61a980d317021d443e6946f094e1b1407c413da9c24d8207cc97f0d162ddc5bf8b7303a61df44a1808903c2176c3ac867b170a03e457d940b0ad24db4382887710f200ec427870303f6393c20a87d916fa066c09d813d027e478c249878f08b210ec2a5854926aa2dea07cc97f0d162ddc5b981d301821df404485c10b7e16f43b387590eca075404e809f28c64a6c32e85650b4a21e4426848b08b62df40a7854b037a152407c84ed0cf24bba0b7c16f032a05c23e6c35325aa4fbc04487cd15f551a601d81fa8f9b1d440ed8413077e2e042de85bb0cf64f5c1c9838506aa0f6c5c28b8316de1a345b8876f0d9e0fdc0a086ff0f9a12945bf47cd8b261f3420a53ef8ea2076c1f38412859f03040ea809d02ee0f841679360a5ab4b549f78b7ea8cf519c34953ef894e0d4a9a9c7670eca49149e781bd26c20524111802aa5132bec5b9946928164a249b652d597021afc66dc52928d50d4e06993ef06a608cc66d82ab24760aa4a00905099b74b549fb875119b6103c95c929518c2))))) (q (q (q (ReplayFast.packedGroup 6 0x496c13d52dd8d0a1a244be85291313261c4c485d892fb25ec4be85d8a2c70e2c8b1523b82f202a2918c31706dd1ed63da93f7094e1ed49fb8a91001a48c491d898518c24a2696c852924d71ab4633523ba4621ed49fb8a91001a48ec17e896918524b6429486ad185948ee5bf92890d5a4ed2918d231189a14946305231a43a1ed417e8c290a4a308a90ecb7f0a4a2de23dac3550f692e16226845696c7109c211897d0a22147c4ba4a9183da07aca2947b58d161d4491881df25860efc90e93d5250a3b542a6857316c62a4454d8c45187231a458c8c5d0392019c05886fd011e116c45587b501b52a4617f945914be2a44547934f152d2d8e5c08a7916ea2e145b18afaa43b48c495c83931306149c90e5231a5ba48ec356926b24614b763428689001a4a2496a82ff1302261496c52d591be23742ec52899282251496c526b8a52260a92dc4bf0a2148ee9188525243948d60068672a463529463049839306319a79ecf3d27314876a508c4ca3c7004411751a58abe158461e51a388b63d4a8cfc07d051946660a3938526b945d62a581ab0a31458637e81431fc71c74461c8c302d509e63b683cf039609e47ef4265840e09927efc3cf070222f27eec24b04663f527ebc3b9182d3dde1e88b169d83095c11e824922312e261498fe48bb71db42ed4aa38a4e2b1217dc09307a6041417d4a75a47652f20b7c10502dd29be1c38e908f8315f49a041398f8204e2390c6cf26f50bee331857102de230c39042e585ca0bec53782ef05b62a8a537ca8d05c62a1a17dc2e514da29bc16e8a7485cb2e2417882fb05ca2faa5c4d41905ea0b7c5c44e9186264992727c12b06e5390e5bb8bda9c7751e49b04d859b0a2c1a6f7cbe305e22bda6f2cc6306fa301a6ecd4dd18cd2f965f28c609b0b2c641788a6896ef2bbc1788c6094f329e417c8b769b0729fc17c8b7e9507260c1798a829af3147c5ea43d980aa4fc41ec806899d32f841788af498b3316481d829320a531661548297223d2f9657782df193d2f3653482df163d2f06a1f8aad85c20be45564bb985c20be45504bb5976a0be41768bf4976b2aa41708a98907f20fc1a94b7d87d619d25bdc1a10a8d2dc61c08377198d25fe25393f692cf4cc433a494395964b3a457c52928ad229610c838704c9228e08d92748f2701a43d18792913f071c1e3932a801b17c4006443b8efe10ea43ec5291a411fe644e88ae86af2b2c9678a9b032f513c61540d3832e52dc4bf8c2b05c62fda027c39128dd00362e180d306ae0aac0f8804f0c62099c149800d05960a9c8cb87c3867209b2006c5c3001a16f42dd94ac8d1b4bac2fe4639908e04b22ffc3b103790d5e2e180d303e2013c318826d072a0d5a2edc56b0e410e8e628856518610d5e2e1800d094e1b24182c27b27f2318a13dc5250a52313a13cd26b1041073e918907320d611e4836413fa04e407c2408fa481ab30a4032c2eb17e90146019924700aa49ea006c04f01a6003402881f10c6248ec2de85bb04ce09b41658acb051a0e2c760405181a6013c0068051153618c40f8826d00ca1a2c3e18bf680cb176c069804f046200340288631153607c4133820704da0dd42de85bb0d1a31141658219181204fc15e80651d6603643ec87dd0fb61fac44c87951ec63f8c2fe86211fbe16cc2278667090e3f72032c0d3009e003402885db03e218c41368267040e16f42dd868d057a08640e78c2b04622a6c1ba8c450596302409f80651f2e417c9238d790fba1f6c2d988990f2a1994313871501aa18e20e7c3750462100c1cb81ce827f02c415e867b027e07ec3ec87dd0fb61fac3fd8795060a09ec06c902704f2188403685b304f909ee1fb859920c2427c45a86210c4e124c2d985ff0ef2214c42a827b10161d2c1d183568f870ba41c88c2a8d8704ac1b840518d8601423decce905da519234cc3912571190671d92c28c3748743ec405183e2014491d8acb059652a2028d43100a21974362916080a317dc028413f806600dc7d34051a59e1a2c3e18231057a18c40f88267059650c410c813f040e09b41ba859903c216f42ed867b0f7a07ec3ec87e10fd61e9c3d688330c3601448cd906108f6121421891a1234a11b429b84d92345014654688b500a23e9c80d902100da4b74254848508da02541cd90250aee15d41e183ef2021186e967868b0cf6186c13c80d920c1186e18089670f8602c43f583f706ea166496782bd0bb622d42498853109e2154405889f072a515c3ba86cf0d261d2c1ab861b0c821a643eb47cd86022a3a3e1cc2106022a42361c63103e20e861c8826c839f2a6c6048c67060a0724a04811b0ff220343ed87c303f600cc01d8138801b073c00642799fca0b2c7eb41cf8ea22e7c053400d801a2b2c34580d305260aac153804f0c6207c43a882670596465ca6a80a6832b00fc0ca400d809e034c0f8800d18562a6c1748bf70d16029c2548631266230ac13694ab01ab0efca1640658c7a2fdc3458c45016207c431882670432302461581cf07e608c42ed867b023609e42cc88b504fa01c47a9400d83e218c413382310b7a176c967868b05960354348800d1fc600cc0fd87e110664a6c8cf87ed0bee4662006c0d50d2208c431892cf0d1607c41338219040e09b42de863d253604fc967868b057a0dd42ed867b001a0e8480f400d8236) (ReplayFast.packedGroup 6 0x190434587510cf6390c5b08d631b322bbc45381c10b321db405883911986103c1fb86cf02360f6c93a8cea94e70aac154903694e315fc76a471b86aa29c4453877501aa0be40e8868b0ea219ec1c892b9081e2b6455983bf07d20f6c2cc86cf15e62aec9bd865f0dfe22e438d4a718eea035417c82f303a21a2c33d8a791b06166496183bf15f229c41f483db0d9e0c5c539937b0cbe22e4997932695f30e1495c487186fa0e0465844c7808649521d2c6b52975074657c83a501aa1d7c0e885291a4e2edc13d8b710efe131c441882710e20f3c3598d9c898f07342d28d510a3e159c2a885651b1a2d9c6ca84c71b3933a667482af052a4632674d18b0532471a669d23925c1331ea02940295f32be435983a495f3035417b81d10a520e940e687591a562be455f8b3e95f31ecc66983c90dfe4d1467e4abf87a64afa542c2ab0526430a3d9c3e10f650c86190832904d91ece18d945c898715ec26141d186aa164c34580d50ea22a1455f8529298233a46b48af5252a103c45380b103a2075c1df8cc716ce0fdc08d808d07d23674382936d02621eca55fca8501aa1d4417c852910324a5420781cd03ae0efc53583db07d22afc57c865f28c12a1606a8a851b0a14a41c894c09b0b2a1406a8529072220624abc37d13650e96294800d12ae0e9454892d9004a0064212842701aa1d643a88a571b0a07340ed928308264b7c05483bf1426152c1f58661148e4fac52e4d8593ea0bdc52b43a581aa00343a88d85074a4b648b1928927824fb417c837d13814fb61be88e4a783006401280d516c61d4494a81d70142103c342800d07b60fa414793b928ed4a261c88b62a2c7295c17c8904874b07b40f582d1034a0e946f7cdef12020bd44f74def85ee0be44754d858ebe229c53d92d916c72d8c4f882f512052d8e17b82f911d9255e06a800d150a2a4496c8355129b25344f882ef12ad253617982f712992a1606a85290829236e46d82f912ad29ee0f681eb03de4f0252fca5f1b0910565418ce8862f37bc17982f91509065e53d94c482770e4c95c40d5862e2d8c06a831702761d4420a80d281ab0c5c06a813b280e2a6c8b18397032d490e39b867697df07ac0f48262862f03546338bef0ea20c5c9429288917b160c1f6873e862f2fbc06a924325120c5c06a813b0ea22fdc61581971632072c54d81dd18721b1c63483d1117a209442b85ab0ae6129462e935d1889222e2cc81470e02222a944c13b24862fbc253852718462fc41748a92a4872fbc95c813b0722129ca034fe383461452263c4c72485309e0aa828c97df2fbc06a8c6697df0354a4044bf897e145224ac56f1fc512365f78c2081ab04ec24680d316c60352246c0d5091a12525f9c49d0a2d1ed65f982eb184d035609d87b5293204ec294928901a91ed63da9289894e12523dac751092a51bc09d928907221ed2944c751092a51bc09d83910a524a229dcc6450ce12fbe1758beea76b05341f0831307714e960f581ef06d94e8e32787dea6fb22e438e488b90da222a303c6070c694d8e1d383cb02824ee2944cb7f05ce2fd2935c2eb16193f5e019927b248d3b7e5f882eb1845216632286728f6b2fe41738b82892b1ed436084948f6b1ed409d89430f7b1a64a0347b582761d2e3de8bc08d0f1a1c76f44958276501c4a184950e9621642928bb48e9704ec24a8527178112565f882ed152504ee006813b1302261496c84951fae1ab4a2394a6892b04ec00687b51fae26044c292d924d64a246308a9b0d1631140588981130a4b6437d868b188a16643a8867b0ebe1d2c25f8515181214440d183f70d9e10e42d593d50ae631a462e84950eda1bf49b15289930226149444fd78276313409d937d001a26044c28fd6a7330c6c1dc537d82764d562938c66a6972c641e88c68862f0dd41c092b9185504ee09d84a7062d4b568f8944523cd442688484d921f54a4600c802501513f5e35792d89a870ddc60643178f6a04ec18b88590d0a1a2400686af25a921660ef88be862f04ec25383168987130c7c0485387c20ee218bc31728ae0034344868525aa149c35a94728ff31fe4673427b870e09ea3a5c2190256498c3548372862f04ec34c87b484f7086418b413b8d0a1a24006827b12fa1abc167827b18c61d7c00686890d0a1ed44be813b1852350c9488c070d9e046c1c081cb01821df41f9868b188616643ac867b0a4e312c92d84bf087214540d581a301c250d42a58c3718b6116c248885310b2215440588270e960d64203870106123f5a996c041022d3f5e1df8fd6a52308649484317862e0db2984c38704d54b76612830115294b5696a830112ca25a42ec427b84f62d8c3da5279884e108c2884b63872a458a457d279282109ee09d88af15221a14344800d0ebe09ec5b186b50bb14a46095837324c607bc21386a90bb104ee3a887b50ebe04ec1cb8edca4eb1bfc0a09290827704ec16748a787164e9410c88a682771ed409d839722c71d443af8edd8c661bda09dc13b0ebe1ed43a8800d25ba318c13d84bf0a2a068c1d2c391252904ee37187b50ebe458c34593090a52310c6038de5291a1b3c08d83f70b321dd43ac867b0162072476e885310b2215440587cf0e9649d409d83a50612305c1ed83b8a613003496e875f08724c2492d93f8a6570e441f4840ea61310e400692dd0ebe)) (q (ReplayFast.packedGroup 6 0x179c0ca49578702255a596ccc5165a0f0458b4cfd8262434a675c3cd07863062662c3cd0786305a613d307184e4bca461c4230842115a38fc6ff0282230c38f4b2586ee2c9240bd36d102e4d9a262c1530989330e9398456995f193424c846c9197422490188cb091212149034c978ade4ce2647c1a30b5531ee2bb9340959b31ec5668d0e98fb072c0e08a64959b0ba46474aa5958a2b7c1758aa4958f111c99a4ab781fe13420b4c31302d20ee2558cab707020df45584ab7959a0ddc55b4aa798fa2b1c5534ae5992e2b9263ecc7d05da0ba468c4c97995e0c046624c7d98fa0c0464b4ae599862bba563cac705d62b92657cd2105d2327a651ccaf19d6349c1748ca299d7489497b4caf995e2bd2662c2ed1901330e55482eb159132be9128acc9937005c01180a2993316648d14c958eb21d7c8ba49f593ea0ddc4e14a558e6e4ffa3bec77d080d27ce52a89f305d626aa645c779080d2f9607a811694df4b4c29485211b0d21f643e8be524c229ba5f2cbe510fb14a4290887c97cb29bc28f8c9897c311ec87d44c5898a152a5e6c65d2685118e1ce8462898b15242628590978318046f54bbb80aa2ed6019927c96e32dc4a0e4b9b806649ec0fb4b5d8ace15445ae4b899a424da46614127824e4a1a5b3c1a328e12d866948b3d07963342584d27919892bce0e08b3a90fb21f464a4705838e1c12561c4791567178c9544aa38c9a11c2537cd971a460bac650487d9b0e0bac68b47c980ee01d40de47bd8fea029a390c07724751c6e5c48fca8bb7193c14643a98ace2eea1d2c0e10182034a17dc08103790746155919682e305cc054413d8f7a074406a8751074a176c16d813d01a62f840ed841315860f6c9eb83bf03822e9c5f1876d0f9215c45df413d8f7a04f406a85db05ba0e943a8804f1a4e05c4390887c82e31d440278aa31a4d04f606a85db05ba0e943a887bd009e349c0e8813d01aa0b7443e416983560dba09ec0d505ba1d440278b3d038200343ac816910b233ec36380931a521db41e985710cc604f43e48d1f19a215cc0ac909d0a921294326929a82d3035416e8751009e2cf40e089f113de0fe400687591a1e041417d8d2910b233ec049856d02e21cfc2ba86b31a3e1a1c2ca81431a0e05a405d87c50e061f44435811d0236051c68c8cb114de33420b8c0d505ba2cf46878cfb0ada024c08281c1077e0f8c0b8871b19a21f14138814110222bcc1d48a710e0243042ba8d1e85f70bec67d4a83a7a608ba538c041015222f60108116902b14a454147c98f9205045b0881505624c822edc3a503a2035400687590ea2328c5388b1f10b2176c1f58529117a36e22edc1d1074a322c5388b1f194603543a88ca5173e198c64181cb079e3f7c410889d0bb6323c29492851b7129c61d281d119461ef406a8b09194a2d9c5cd8a7115652e6e3a885291b7207745cd4b67874a07446518527191d2c260e083a503a2328c3de80d50ea21db45b381dd1916198c2b88093161231d417d8c8f176a320c5dbc3db25852ed61e9876d03823f7c410889d277616ac2b98c9a85f71db417d4b67874a07442618ca296c715a43e48b61102a0ac43e5889e96c30f4c3e4923d264d1ef60e883a516c21ef46ec4b6195960352579c093020a15b4815905d06821cf453a47bd83a21ef45594af1814e29d2576c391081d2ace29480d515660b6c1d281d10ea22f940278bda95872e7c5e6804f160d2ae6850829921652ace1d281d1098714a464f43a583a20e9406a82e105e61d442618b97009e5122261c4c303a2129c1d2471b8c9e0a2a261c1d101aa0b8417b84c30d6314a464044c3874a035417082f30ea251bc294839117250e96a038943178214a434c8bb483a30e9425381d0874b130c06a871b29820e9406a8def16c61ac406a8aa305ea149c56f4aa38a4e343a525cd2105ea2bba1d2c1d1094e074400693b909861c6c06a875129820e9417a8af703963f7c41287cb079e149c56f9285014e29a456a8571012605b43318143213a15cc57643a581aa1c6c0068def16c64b6435a84c30e36343c06a85272981074626181d1001a365c5268a4b074a4b62261caa3094e2a8c54884c301aa0bdc38d81d113da1ac406a82f70e3607445594aa38986035438d8b631bde1ac438d80d51032035417b82f9154529e600688588e431d4494244c394f21c8400680d503a21c6c17b84a703aa2a44060868b0eb2348c4f68d051a4a1dd496c865f156633e42618d1d0dfa156422d80e10d1634142cc89ed03aa2a44060867b0112027c04e9353195e0fdc36788851096122a559cd231507149c686472194f2035417c82f70e3607443a88ac9250a1d6406a871b05ee0be453c8acf001a37bc5b192d915061c845604a8387921ecc55c472181aa0bdc17c8ac5159e197c3458ac30b3200346f78b6325b220643ba93f70eb219ec3af85db117209ec3d98ab10e422ae253cc0d505ee1c6c0e8800d14f22a4454184a713da1ad496c4a8381aa074438d82f714f2129c6918b3b1a4a34343ba82fb19f129e600680d505f20bdc38d881916c637bc5678a6525b229e435a8f6094f31dd417d8ac08e37074438d8a791b2e4ae406a83550722105253cc35501aa0be438d81d115e21a64541471b8ea22e7c1aa871b03a21d4453c8ab315770fa49614ab3a656390a53cc71b03a2) (ReplayFast.packedGroup 6 0x10041fe8be9073a0c9c780432587fa069c0d7840107f616bc1df940d1dca09dc14a8e2917d62fa478a839d07863c0458683250cd20c0a2d7cdcd1e6a503477285af05263a841a083351cc604bc78a45af8166373411e80531e6a503413b8ee517ce0cd47508033066e16bc0054be787fe1004a06827717ce0fec5f583771e2939fe88484e709b64822335c63d0cd538465a28d3d0ad234e26f4c047254d186e30d8eb5067a3cb47088e7f025e37a2708c61b1c2120be06c84928c373be441781b70c36166c2d084a91bd2033c74a8fd69df33be46f48e950bce00fc30d859b0b4212a4067824924f93be622a8f4e9d2b167c2d0805300aa3a526b9c50327e1186e30d8ef90be20a9c6b98f3a9df30a4c77c461b85563e322d7c06d04f9054e0a9810084fb186c2d785ad042b085413e461b83f6186c3ec85b30fd609f29bbc5e104a2491c9bb8b0e8c37186c0fd5461829e07642bb818ca8b3068c94a54358da6144235ec6bd0d5a17626b3c391258935961969264992f16642c98d5716a61d1c0ce81990e86359464b86bb1acd325e64b83d3188535962cc85931ac9055e0ab94349acb35942938d56a8af0cc41dc54518e1650742a4544fa4ca1aa4931544983b61032a22c385258905660ac8713077151067c284e11ead50fe1e88c96a73f170c2ea86ca992f15bc9cf8c96a87717ac365541d884a17c4a0e543782221a8434e81b50a2950d60a9802a88d712f492d93e10a261d5c36d81ab0cf21764235854aa86306cc28c542f835a152a9abc15926ad1c2e385870f0bb13d6e7ad843ea85b005c0138116917b004c45e46d78c121b5c2ec40038b32165400154258c8e19242a1541d8c921762a0cc5990b2a01cc3218466a82316642ca85970b2635fc2238d60995b129c05344618fc632b2001c83b0f2221144158461000610baa02c5990b2a5012a07c18326a14bfe27792fe841f13bc107540b84a24faa432c85b10c918ee7ad940088bf16642ca863b08bd3afe2cc85971d7d50160378460a80700f4270842d25fa50062ca859701ce12d29ffc79127e1051602a843e80e31fac038827f028a1e3a9fcc6e50c4d4fce3c2840ea7df18ec23253c18fb24f029f5c8410f221f8c9e0c88d248e19842fe443b83a610ea9dec6ab0d6e1a1a9c0c3ff0daa1da21adc6cd0ebe0d6c10382d69ba702146e9537b802e008c0525227a44e08ba9bcc6db0a2d4d9e21384c1262d4d7e1d793bca6574cac1695359a21a43ec23b91048d4f0b4c92480c904591a9635386a50ed14d4e36b87690d4e146299cc0c524914cae062828ea643183411641118d3e1a743b4410b8216044498b52f78212043c98b52af8f120e4c9574f618f1251ba749c6290c5e0812334c08903110266334938101312b363698516954b2b345524d0f8c261da257ac7870b550b660f582d8958b3a4c27f4a939526343c18082f518992a4e5498ac495bf2bd417a8c6695272b7c17b8a929a1f308c7b08d0ea5e330b440c8d26a5c350941a452d38b76503a95fc65108d922a669f81b68d1b09243e0449380aa1a442ee82570d19066e22d867d0ede19742ac86fd0d2622a440e88570a6a066c24952a981ce03948db4ccb966e332c1e58d0896d30f145b44efd80623bf28b1c5e722c5390e0c18e429a471c246914c7d839231f225fc6d7097d4a263c2932aa4631b64918427b8db209ea451c37d1145496e36b925a9d671a049ac47c18bca3aca3d9c70d0f651c1e38387c08d871b7c361527b8c2e534293ac64d28693d4e2cc8f5290c3039c43052618e720d2292cc6c7060937be345842524b22a8a51ec537195d134e28584d2946b28f42948521146934765ee8d1c9893312c28f8c4897bb37bc5ee4d178c9a11b2589cc1f1a2e2c4a92cc02325b137be15c82a3056a40e25eecbdd207a0a7c82a4bdd856e37ba5e8cbdd0a422f4291ec1ab0a8d48ee2ad85671ae90d3e2f3803f069d48e606080e0a44b18441144d198a3e3462907c4eb24e535e62948d7897a7147c5e952038a362f428d1c77b285e16928c1c5e122ef01546cc4b8396e60e045c1517588a645728a1d14520e60a748c6511985de0bcc67d4def854a0ae48904ccf9bde0a9415b8fbc965b2cb4667508999d630aa7eed2591c013f260ed83e925e13eee2f988589d830afc7ef4b9b9d823f74a6747f18fe201a212cc2491735090e25c935f26f1090612082591f923eec1218fc084b3096412782351fa9096684490028483450c12c8241049a44628a1d175222209148a1517584a208dc8bb51638bc6177c8b550c18bc217942f3920ea11308e47e8504f847239a27efc2452881376611b8dd89c8701042778be48b6f00542db4e3580ee02a26f7cf97053e3e526f5cfa71c6a3f2a6ecc0531b31367616585da9b3300cc93d9276956f015402991828d531aa455b4d95825e430a6c6c73b0691329e1e38ca6999f333c59d4d879fb20a7c7e04d85a22a152a6c1ca7501a935a635d813c95e7072c5794ccf999e0f1c6144d638aaa34da6a8c1e9040200aa695c6c70b11348e1f183ba964b0e045924d1f8a5230ea40ac815209d2bce0e68af29a3b42048cb829d22a5345e1e183cd182134361e38cc899d733ac58c83c1165d341e00b8023015127d64ab89f49a0b0cd41354cc58bd219ca445c9bd143e24d450789d714861b3c2ad888a832b))) (q (q (ReplayFast.packedGroup 6 0x8c43e087e10f5a1e9c3ec87eb056e179406884871fd200bc24091b5091203640348ba1026e04c409a800700aa45c48d580952366097c76391bb23121a4431e8c6f26c6199206bc07101a2121c07591ab04c2096c06b91ba81d7121c06881371fd103a606884871fd201c411887e30f8244d407491bb04c204dc8d540e9890e034403882310fc61f0489a8fe9047e45c409b825b235501c624380d100e23fa206bc23f22e101c60af81bf090e034404c8f05091246e424091b500e246dc29b81e101fa115c24b846f08da020c2e684d3037901c624380d102be46ec30f80d1090e107c255802f02be46ec77f8f03091246e424091b51d8e125c8c4833b03ca0a94036863d22e2091402980eb08821fac038878f1ec64aa407484b1058e0b14863834709f644d45e28fd701ae3d4a220c7d9248e04c489a8347218d03ae02982450c0618f403681e5083e00bc2ee8ddf196616e43e987a1111a0b143f3879b00d2188c60980eb01ae1eda19dc5af2631057e06884871fd2114c8d98481236a12248dc833b0caa02149b791b70262431c928848f00aa140c21f88410fc611cca2f865b068e45c40af913486770344243918901a2121c22991b31fd2015401780d9088201a41298249026246ac89a833b218d110606884871fd2114c8d98055088245c430680d900da0a940f2841b005e06fc04c8f05091246e424091b50f421e943f5878f0f5614f47b18c6f01c6025415e839b02ba08ac02e8059037a14fc0ad444181b200bc32641bf890e034424491b9090246d40df84531fd246cc01780d900aa1104313918908e245c4326c23d0fe24e3a238c48701a212048da8489237206fc7f480d90882189c15881a50c1a11c400d822b01aa4922238c48701a212048da8489237206fc7f480d90882189c22991b300aa00bc15880991e0a1a3c23891ab04a601a43d187db0d1a37a489a447188e6114c2d481a30d2a11bc23885370a26193234ac4a3260a501a326c64d25620b3a347c0d1090e1a5c7f4462788a646cc7f481a30caa0214928936f094646dc289850314fa08f4129917123561834949444181a2121c0df845323663fa402a80d9005e12248dc8481236a08c403487a10f461fac3c887db0d1a44d412e9171271e11040429188837f034424391bb047e45c434885dd056212248dc85a9037e12048da868f0462115c7638fe92312036434a8627297613ec34bc131218d1a5631e806d005e223444988910fd61eb444c8c6f012a19940989362847f034424386910bba12248dc8481236a08fc3018621111a1fac3c8938f23120214763844123651a3e98d91bb1fd2115c90f80d904ae3b1c24b931924f62a049318a3d2665196e04c8f050bd649749644441a5021104281848f27f646da328c4ed28cd187e8d9802f105d14f6240848701a246d400d80850456462415e8f6288e7194429e84728937374c982846e83c301fc24d846e82bf08dc3e0411f8a7a4afa077c059249103460af848101a220e486540d188aa187c0af8489107243448678fab0bba03448668d731eaa012ca0590a281a3187c02a802f0bba057c24490cf1caa394420d84ab09d614dc9398dd3214642ec0f082b704a201b431e805127824fac3c780d701a201c49f8811f01de1f4230fc15f089e20e4864415f82be13dc24481311fe114d602a85031eb612d20afc13124e61204244946b1f7e3fc47f68455089e3fcc7f586010bee3d54009801528ce3fbc073850302be1a542e684b708e22174247879d0879057e2448ff10bca12047f694671fde039c0ff8fe70e761b2c37192670fb61e543f088690fb2216c3c88601083617940f084811fda12247f8861f0cb61a3c3eb869528c63fbc07385030d2e38bc21e84b50a5607040af8534a8d73fc47f68f55002a136c7f794678d42518e29b84d0a787086416b47b782361edc451539982820f2c0b6405184a201429c7c2bf1ec54dfe0c68ebd031149c615f9270a59f14dc9c4527d8b3e4dfa884c3db15d9411e2f886729f1b17d41364f5589ee3d3e2fb84369e874ae49e184129e7707540c64f3587ee046c3e745358aa2116c2d2938f0a693cb62f892289e2b0e4c2074f018e1a4e6277cc1db17513b961ed8eb587221032756c0c128a649240de868929c10bee144807d05f53a861c286c29d2b0e34731c6d50ded27864f189e1005518e631c81bc9c53411c14d90609c470ae481d4cdd99ba30f41e28c1099bb0f3c1e08cdc9c2b07b453a896a9b9b17a43378daf8b8a16f431a4be78b96170c31a48bb8ba2170c33746698b9e170433742d983da0b622d7d26324810ff699a927b0d850c9636a836e862b0c541b54277a70e062204bc0d9012d02661928f5501320ac414c8daf1c2902661fe80991e2a09dc1ff8401073d0ff604c8f1504ee0ffc17582e386ee302213bc0b307fa0ffc20083fb17d62ffc13b834d05160a2478085cd1d5902661fe83251eaa16bc97294131c2a3d0c24086691176026479a82e305d6100414582b10c6e0cd47118ea091770c947aa85af2826385415881b9034e10041fd88bb01c24b3a45dc3fb064a3d542d794131c2a0ac4615409985620bac1748c1107860f1404c4669864a3d542d794131c2a0ac41fe92e51e8612042008bec8b5f0c947aa8ee504ee0a642d78f35066e16bc79a8f55066a3a8445d800a8b5f) (ReplayFast.packedGroup 6 0x27c4330909908b627ac7eb8d8483370bc40cd80c1004a0e6c10c815f26c21d649da439b85e20d54476419b8a320bc41aa89691d0a27942e085cf13e2066c4f186730cc2109438389eb0e2a25a40ae89e308b60bcc8f88421084a481c2119213019e00942e7829523420a3c810839b00aa00d41eb80690f4e206a0cdc2f106aa27c428c89b30b82173c4fd867111da0bc41aa8e8513ca25a432f82310ede19f41fb8599019e10842118425084e243415683c9138e4d5c4f586fd0fea15344f1845b0336484c903848b1096408444280350da20f62486c2f106aa3a144f280250b9e109421391f112220a3c9998759196a2432488ce8505e20d544f28029003e009400c8425084e4d5c74a89ea921b3b1c4f548ed929a25a2474c3e126c1146601285cf0a32237e1f0828e8feb109482289e28a330bc41aa933313e225a42e085cf1ad227ec338865f027a108421386c1068a39fc4f442f191da1fd4178851911bd1dee1ee8d788a331dec474877b07ce4abc1a5801f0b92108c21392c325c64c7c1c8874f045a28f428c9085121a14a452b490d85fe254c28e895891d324e417c891091bf0bc447687f50ef6108c21388df0faa229c1c288e9127228ec957852114ad23a617f85af1219237e48b83e725c60e444a482ff1381220e1b1822c8f8b075c45f42f191da1fd4178877b03863a142e985c10b9e17243e28971131a166405888df114e257c34c897d26da220c79a8425084e050c0a0897926ae258a46fc77b0f8a251417f89848f8b1dec0ae8025003202842a68e8511be229c17c85c10b9e19c4046815d084a109c5108a5b13820f4c3e28a4526ae23a44ed8a4d0dfe2a9c14c88168f8b0fdc05885990386050c0b687c502361e7a46fc15d004a006405093150b82173c3388025084a109c53a828f26ae2edc0ae858c85e323b43fa877b21764a243c2801f0b920fa41c28413045a069417882d68ef71dec47f878b11be2e7c46b48dfa586237c1f4890891bf009400c815d0142237c96185c10b9e1c5433883db11d31e2c0ef80250b9e3d0c147931514e91dee481895111ae071c2a6877b0b4a21e43818529120a1e2446f90c111d238b41df8f149c5b109c212935711fa050c2a68e2ca1831534860889e9c5b38b4860c09311e12546957852912091fd647687f512a23b5447f85250d8223e24a8c951120942ee1f493f292a33b5429488fe8feb23b43fa89508eeb1dd4528877b14ad1dd63ba8777149942165288521146d1fd63fa90418842109c7f7c11309fd3c7e32f91428feb0fac7f781d7003e17243fa822d25323faa3fac1d7004a173c3fa9295081a1d441ee90408feb00943fa81ad03ae173c5cf83e71e3e1d449159041851e0b4a178c2f101a93fbe0eb83eb117e3fae2e985c10d95254647680250032028c4a845558aaa294a7f1c74d082515562aa8a4891b70e4c96242f185e2236a7ebc0250b9e1d64384828f249125464a88fbf8b82173c3394fab884a109c706496d8dfe2a9a4a8cfab08421094465895105e225b27d5c421084a3eac7df85c10b9e4a2433b4fbf919628427d5cfab0b82173c3398421084a232c9448a149f5717042e78421084a1c5433888cb05f225b27b1ca4313ae0f2c8b04f5b9eb615742b48a429eb724d42a9892e9e534cfc9c288aa9e0b023c9cc4eff84de205a476c9f111da0be44b44e2f8aee38ba763c029003e009400c8e9588b62782742c68b08461094066849e9ca306ac0d1818c9c9f1b4c93c4e2f829e4eb24cfc423084a19ec33e849f143102be2118425015e02c44cf4de98a52147c6f48a2f0da6289a679c423084e046c08e8cf29bd3147c93c8a269bbf03344474d79a4564c7a68fc3130649346623d8a0299e726ec3ea8a26933f2864447899e9967439c875852f21d1328e1c6840e98df0e3436a836f03464a62609c149021206325e8c1d707ce06325e2c3c50dfe3a125d5cbbf17560bdc5ba47278e621c9c3b44b8f8be217fa5b4c1db25312d8635284d0965f0c4c1b94adf97da2dd41738c38954f15a40e39342954b2a94820803922a92a9601b803f2109191632286470ed1226e44d80d2954714745c74a7da58219d230fc61f082528f60d181b326ea104a4c1c5e72841226e9fb813d02bd105620a89828bff4b642ec864b24910d961b285fe91231e0437b465b94de0bcc32d48698c8a192c999486185de0bdc5ed482f8a522cfa40ccb6110322cbc1e88cf290330f0c5b447ada7562a8c3d647f19a3e30da205d35f08161da23f5cd191a411f9e142868526651f5e553852119451f4e0d2875124911eb692882d28f57139c16347a58d42134203fc07d00fe195a3d1d0c122c6456c2ee91588d6f1aac35b85d88f371e2474a4697a88e318234acca30a4e2a92347d2f115be2064a2a4665a756494232dcd7917a1193614682890ca60ee2309c6130da61132262c4c50b1918f616b8627801a4ee220fc64b083d187e0d282d68b733b441a445af87ce4b8a29ec52915dd07f612581fc89a747bc05244b1a3de02a2239c74f1fc511c6350941c8883136c430441f9ef20a2c03e82d68677091c163c5e71e510b1639b80b6847f1e1c0dfc6d30ded057e06082d6826b1b4c28a40eb838e15542d240e98c963b2a06bc3bf054e50aa068c6df1c9d025619e833124c901c6074889b01a2121c06b913500e2)) (q (ReplayFast.packedGroup 6 0x1edc513484ba3da13648ef47b7a66228dc29186bb147d1dde28f8a0e8c7f146c1cd863f0a42147c340ca510d8228aa31fc63f0a590e9e2118425084e0e9a296c423084a109c28d89291c5e4cc45148a03094228c451686690a5a286231fc423084a109c2c0857f0ae62484497893f094224e433489250a5b197422d83a7a42a140c909439b873614841cd835908ca28dc2918777144e05742a68425084e1b1c520858d26ae27441e583a70dfe1eda232c63f14760bb4180801f13410e6e1ac833b073614b451f8465144e15fc2b98a07148228cc340884b143a4d3c51d484b9d0a129428389a08d030f4446d446588ca1a0446d44658842119442591ad0666438a340c3d10d76290231fc4a711f514b61cd833b0a5a18fc340819b10a20f441e1815d084a109c35d890d13bd21460cd83d1084a109c52e8a2f07ae284c52384a1095a129c511890508b6023c8494681a58a0e4c28d8a2e8c7f14b41cd833b0afe18fc00f819b258a1e2c1c989ad2576295c17689048c7f13541e88a150c7e129c04789088a5b0cec34088510a5a11ec4a886c11425236e46d819a92a314b44258d190d01252628190e89097109c4a4439b86b20e6c47f884a9293119426c91b1066643a247fc51b10db37a4515484b944e149451b44658842109c26d84e723c10e6e1ac854d084a109c1cd8465146e28cc9ab857913a2290437f83a70ee20f2c3dbc81126f911961cd84d506761edc23288510c7f00942e78421084e18fc2819043210e0a441e6829b003e0a3482d463f804a173c2108423210640fc148829b079a212c82c44658c7e11923e8d2010a0647f231fc16109aa108421187d10a0613ec855863f21e11f4626a84fb02c2108421390f5215e18fe159829088cb071c26a854d0d0201bc296803908f610b4415883708ca4fbc31f934314261ae450a452d8842108c213852c8f6f10842118425084e290c9ab857913ae283c52983cb0d02214423d852da3c2140c8ee439b873614b450f8e85134e128c47f82ed149914b61ac839b0f6e1f44296815d1cad2146211842720ee140c83d47d19446128c742890505d226b23dbc51f003e268450e84a30a0f23ec1768a3a85e316540cf87d1111221b4178439b828614b40ae8359067615342c6839b146e283c3db801f134e070428347b788b61a042e985c10b9e17244a846818846109421391e90a0647b2283c45b07f24d7434080bb10a23d4c43685070a610e6e28f86b9147d0d6619d854d0846109421387d524f2144c72786cd0e9e1d5c3af81190356068c0d9854b093e228c4728359101a201c40f87b7148e288c4a9893d0382050c75389ad003e0f9452e89491426294422d839a92a7393c21184270a2606cc21292790ebe127c51181ab0eae152c52386cd023223941ac880d10ae21fc4438a5114264d744d6801f094e100c34748878a4a07346f48585173a29723dbc5290676221c21184270a26068c0d5852714564f7c3db4887a4f21b3421184270faa393c3a785130346228c08c88e506b2202c1fb81b3084a1d7c24f81ab0eae152c2e985c11292254c3658581125e249449f85950dfa1db4443867d1271257e4af85811241257e2938a0292a749e43a78423084e144c0d186cd0faa393c451811911ca0d64403881f101a06ac21287570a9606cc3af89530846109424f8a0b13fe07040a189591d4e26624a4c57f1291254e93c874f0846109c28981a30d9a1f5472788a3023223941ac8807103e203442b881d03661d7c0d587570a9a108c212849f084e152c0e0895912a6257c1f292c30335257e512935d1491256600f83e519160f344c649539362266c4d1891188b649fa472c423084e393c3ea89c30a5226f425389c111ca0c04176801f1321228e1ba8910873721fc40e839a8f6f108c21385130366109493c875f093e06ac3ab854b0faa174c2e085cf0b9214a449a89bd1486287c0e0814307ee228c1be85950f6e201c05d881f134e007c6458951879a25f24a4c949129b108c21385130366109493c875f093e06ac3ab854b1c9e00a400c85270a4a291c5118a512662129c08b893d14262414082808f08b640ca4a4c423084e144c0d5842524f21d5c2a581b31c9e1f544dd8a2f14520fdc6f4859514564cc4253892911f207040a180af0f6d05ae0e2814302d5251612682c688671484517433b88660d1419c832d08420cec863813323550cee4a290c50676428a4a2c945026644c24a2c29102660aa48314433884e10cc26c84e7068a0cb486644338842109c1a2832d218e136c8db406b807e179c23b843300d5247636a836c8fdf03b41ce83110fde4b3248bc14d076912ee2cb85950975244620889f4921b4d5c2c748ed8f124aea425c01f0519206e6b493328feb1e2420747ed84ba08b23a0c5e30fd91b4600f89988aab179c0fd45338cfe19f44cc8e8513fd14169378430873722ac3a080ea85e31414299419b93e2007c4cb82e112d1007e178819b07360d5448e89fb13e21b4400f89c70dfe278c32e8aa7094e27b200fc6d107360bc40cd835513f627c474289e5123a00a400f80250032109421393570aaa27aa368c2f103360e6c1aa89fb123a0f4c4b44555a69e278228ccf5b0aaa24fa1cdc2f106aa3efc1cd43d78aea3eaa1cdc19b123a3a144f282f10182009400c8425084e25a44f180a90126) (q (ReplayFast.packedGroup 6 0x289a00cc00f004a02bc51b8ed5033610842128427125a006426a84ff0d8228fc3638347067e0d14199838114820f448de91c12352471489b806b2385006601280af125a003c01484210032109c5138117020a441c87b84d721e902be00780eb02da1b0447f8ed50f0e129c250819b0b56072c1f981a1034a4eb428d811d125228b451488f91432267c0578a03028632620b6c16d001e3b540cd8521094e295c180890481d7003c07590410a3610ca075c00f174a0c22012c51f01d614a43608a3e801f003c1ac851f001e0d64012851b0a421a020b6c52114a10096007835902da05742c0852c801f174c2e08e4f0392003c2c093310d95003e21184270a26068c3ea92790e9e393c00781c9030e228c0d981190d9a23942a688c308261dd430c819b004a0d6c406880710fe22b43738a5103961692012d2790e9e003c0e481870846109c28981a30faa393c3ab84250356152c209819b004a230c30c87751f7e228c0c186cd11ca15342e78421051a4f3419d81d30b4a09e443d88791cfe22c444e8de90dce0bc42c28a5c8677269c1758a4c84f3174c2e085cf0b92074c21d85a5055e21ec4c488b119cd0726948800e82db003c0128019094e028a007c00f0a520724007816d0a3e28fa0b6c6c102d9079e43284b6839349e43ab8425084e108c28981ab0a96003c0f381a302da168c9ef86c70b1905b600785251bd103ae2d188ff0735007e061849e801f07240078a0f01d60724007801f067628da075c1c9001e007c51b8a0f0e6e03aa00fc1c9001e007c05cc6c714a5007e38a81c9001e108c93c8425084e144c3ab81ab0a96393c528854d141e09e42c6400f83ce007c2bf800f0b82173c2108423084a109c360833d258a02e45208a5d142a1f544ab83a68173079c962819b003e15fc2c085c10b9e10842118425084e05b43ea89f501720e9e33781ce817302e4490416d925a05b451f41e78686003a0e4c1e7003e072472784648393108c2128427074e289c93c851311ca33cc3ab875f035606cc1fb84a70a96127c47c8a29145a286450181c9015e267c22d863f1ea6050c29843a78a4e28fc4a6858e83cf28ac47f8a371c9e149c528400f83ce003c07585c10b9e490a19dc66901d50c2636088fe85e31c6437f86fd13a5079e19d8777001d03ae2108423084e03ac0f382f109020c2484340eb8846109c07583a708f6426c28190908677007c00743098a06420a178c4210846109421387d083cf121c23c830881d7108421184272412140c8ff401f8a9a129c250811d01d616042bf85730cd2007c50a8921142223c40e08a0b13fe1dbc37e81430a6602c417883f307f21b4200fc01f03ce288200fc01f11fa240c484845b0cba0e9a00fc01f08b60e9c184808f1272197449f430988461094213908f0a06424a00fc01f148903ae08e851b0b2e15342128427140628b429688f91432070c04780b10cfa02d4514935707ae273451883f502824d3478240b58286116c7108f52801f0d64727800f017202d44af8a128173108c93c8425084e144c0d587570a96057405c80eb0b19051e33e91a281d723940e0842324f21d7c21284270a2606cc24f81ab0eae152c1fb8e4f1426282c4ff8a150b2a050c3b686fd094e28444788533016252c205cc0eb0afe02e450140eb9c9e02d650785291425003e211835924f21d7c21284270a2606cc24f81ab0eae152c47283f70232393c3ea833b0a9a105c21080b50eea141c0a3815d038216341848a51148e288c075845b10ee2a94435800e8613057421284270a960c242948a1f149a19f4737888a8a0f108c21385130356109493c87570a96141a05ac359016a14c493c874f0846109c289875f084a06cc24f81ab0eae152c47283f70d9a129c31f9285125e249449c893f11ae165422d876f0cfa1bf4058888910ae4cfa31fce4f1fd5163e2e985c109aa1b2a298d3310afe02e449440b586b249e421184270a261d7c21281b3093e06ac3ab854b11ca0fdc08c815d038202e405a857f14522864516814308b6267c7a984a7016223e205ac35902ba0cec05c92790846109c28981ab084a1d5c2a5811911ca393c3ea854d0a6202d452284a711fa007e1768301003e268a298c42324f21d7c21284270a2606cc24f8a21094e079e47a82ed0602007c4cd40b583820fdc25380b48173108c21385130356109493c87570a9613544a6858e816b1084212845b154a050c2ca8417001e21bc4398855104e1f3c67880b111c624149f68958801f050c0f388ab0a621d1407693d11ea6218c05a80b9001d141e26a894d0b0d051e21184270a260c242a681470a5224d4515858514a609e60d181ab0ba617042e785c927be0f9c4be819b0cc609e20a3c42324f21d7c21284270a2606cc24f81ab0eae152c727854d14a224f45238a23110e21dc435814710a627721acc35908ca28da1acc35907371494513435986b2007c4d086c1147e14a451b84a70a0d0d661ac892d0d8228fc3638a4102db0f440e287790a9a14a41c08a3707ca15cc4128821140e28cc3e5881d113a050c0b6927f09024eea1acc5810d82214451b433b86760d641cd863f125a1edc2c08a37109621462948a3e90971b043dbc7b71482212c7f592af03360f3c4ba484b944e212c2928a371c5e12845198a0708b62872425c421084a109c42547b78b0a) (ReplayFast.packedGroup 6 0xb0600c81eb03da08240338fcc80db01b40cf829505260b6a0cfc01900d6067c46e92c103a70c2c4b2419f80d6006406782e911b24a244b2406d80d6006403692c125122362036c06d0233252c00c406d85b225ec16c83f50b2607bc0f6806b260e00641fc81eb12ca243c12081d30efe05048b69187058204640cf8825080e0dd41a6806d12b90fd616c81ef03da01ac983896085b307bc0f6806b260e0b6421081ef03da01ac9838019076a0b7c47342d983da07a416c83c72242341c09c43b5a58201aa16cc01905c224da11bc3c703e901ae00c82d900d609c411b81ed11760fd48cb406b876a0b64035842180320b744e243f583da07a416c8237003209c41559120876b0fd40f781ed076a053468343f5846e07d416c423787ea0b6403581ef03da0f3c1e98237122e246a1fac2d9003201ac16e89f685b30b6400c830b85d6260216dc01903d207ac0f69121057e444a16cc06b12c909f623e901680d707bc0f6806b05b609f41fa898b0ede0c2c1db86f905b10c2e16d83f513161dbc13e806b12c21bfc16cc0191282082433f83f903d60b645f389870c3a1b3ca048ed9101d09f613e81ef03d603441fa8973061614844c3430b83de07ac18543f5861a0b6e035801912aa0b6c4c0406b80d6076c75a430d85c2006213ec019137e0b844ae406b861a07a40f7834905b24e7c08992c507ea170c01185d103da005c33880a1084234741e9827d00d510864c3852912f50c361c8830c87eb241c52c82ed00310d461cb87f4861b236400c430b871a2472035c1ef03da0f4c1e489d500d624ca013c0a103e9006600c81eb03da514c01342d9a55e07bc0f4839306921b04a16427d8a5224ea13ac751271501b60f781eb01a2247451a4027803201b401384a8823307bc0f5811906a225741c3836a84e723ac47383c311a90906120890f07862582120c3c1079a246211bc96513ee0f244e24121930227bc1e089d8816b1d34988406d819a1a2c16c402780322a449a3875100da009c98881e90b0622ec9bd8e14804f00640f580230f5a00649a381eb03da0b440d287510b560064548934703d64eac0f682d1015a06943af8a7b00da02d40d68759036615340f781ed077a07a40f589fd123e272447789b50b3205040e18027140a145c2298b9b04ce253a013c1ef03da0ef44e483f514021754013850102424bbc3e7854b10e6233c50440b58ea216ac64d81e90afe22ec70a406d83da07ac00c82d1268e06943a88a9103d208dc64d85ab00da15fc05a406d80322a440f581ed268e1d4416881a5046e16ac64d81e900da15d405ac8bb1b0501b600c8a9103da4d1c2ea82371936009c0f484d1016a29d40368976816b170c2e8867280db165400b85c3086e006454881eb275607b49a387510eb20b440d681a50baa37bc0f783bd046e16ac2a68c9b0ebe29ec0d980ad0cf6172c28a92a3048202d4256806d08b626dc47989cb12460fdc09081c30282497c467406d83d207ac0f68aa5212646748af918524220a5c036823300ae09f205acc9b124e23dc4dc8a17011e070c09080b48483273c4958a3914361c0422d8f28846f1d4498881e903da160c45d937b1b05006600c899512b60bdc4d441f583d207b409c81f3a07a0a5c890413985260aa482a401992b600644a3813913560e4429492b9134904e600c89470482263c21181ef004607ac00b8789072e2d3447081391d86244c050808d209641a41a69064827300644a38b4d11c207ac4d48241131e07bc2e180230ba2005c09c83e9255e26bc33889130142197c0469051069a419a09cc1e90032251c4d48b4d072e170c01185d103da005c1f492af135e19c40508f1e803309044c784230842264c469837b027207d40f98241131e0dec13992af12260fa44d7811b0842264c0f583450d822674082856f216a08dc00c4273a55e244c0f483450d824294082899c83eb0e4c09cc231084607d409c81f5084607ac0f68293046645b20f9c1ef03d207ac0f691372352462c0f9917283eb0ce40fa4241870a07bc0f5820b86da0dac3a7945883eb07a40f5823117ce09020f9c27504e60c3418581f503e6082a211c4211326256c1e483c7135e0fac4894139928e26ac0f489a917ce18748a84019838204e400c442183de07b41ed83b503423f8c1db4417882e136426d90d4882f436c27391cc88231994a2943f387720ed41ebc6530fbd0e9e1c885ae8737060c03d935086b713a427091d88473180c2f082390c450d6614d8462867717a433743098d76161a178cd87200909e6319826a84231e24207832918dd07266678dea83371e1c76e416d80aa096208ed23720e103ae9719449014502e677191f123ce11dc8fc40af9ad2057a035c3dd122d00a606093c2804b0f849d4401987964c2a007c42108461094213800f00321f5493c85131c9e1d3c3ab81a30b56150c01280291bd213fc03586c7068a0d1c19f8519015e228c8e291cf082245042f3819b079e0842057c0250032393c2948a5c80d7109c0078421004a00a47f78de880531494012c423084e006428981a3001e49e43a785ab1c9e2944293886d0172003c21384210032108c28981a324f21d3c2d58e4f14a2149c43684ff0666040c21287570a8606ac38a876d2082146449a834503820ee47b14019801e00940578a3700322e948208a3f0a4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33b2343c1a909ee186a340c4cb0a420c242948131067e06a430d875b0b36167c0d88e470d8e0ce419384f71b1639841dc8e6719c619ee1e482908b7f16fc31a4475867e04c437984748b3b092493b458b84920b1a265c4cb1cba06a430d8f691e4e0c2474d87530b36167c3b0859d0c1e1bdc2c58f1308aa3c6426c81a90c360a4415a8eeb1e6516760d484fb0c350c2633d81a90c36166c2cf859d0612183a33dc1a90c360cf427d867b1b8e04cc6d6467b8352186c27d833d026e132c72e45538352154c30d46799e020c321b9d2c906e5168615b84870329155e26c89828aa73b846e845518aa200f401a8dac8aa3399c0188dd08a9f18343f644dd8a064a02265c1310266371a122c207100609146d9424d8d360932127c03b209d093614d87ee8353132c0d4824d0b36167c3608a4f1a990936127824c8997137412781a90b3a093436084ca89bb06a42cf859b149d132e6a38d52849b06a42cd859d049a35146a785571a71093e0d4859b0b3e1aec6d1424d849a15842a78d48849b34f42a98d3683c7078c2b18d6283c72d242a78b44837717342df86728353093c2658ddd035204c473941a9849e132c0f181bb0cf23df42f481a919ea173433941a98996093c0f18f47090a389c0dd84531ebe1d4c2cf81a90b3a3dc428184dd049a15440c08c530826345417b8d8089bb132c127859b03c63d1c0dd84531ebe3dc428184e30b3e16746bf8d6f0ab21b1c6c544cb88ee078c0dd84531e8211f47ac85e90b3e167433985cd09ba132c7a5852f1ad9137623e847703c63d6410bc6c70ce9078e22a81bb849e166c2d0868108fe11dc34381e310be12a40678dd1036e1d940dd859f0b42115c98c82d727963ba433d8c351d49078e343824f0d0211fc0f181b709ba081c3b281bb0b361684254844f019e375c70f82d727963bbc33d8c351d55078e343824f0d0211fc3b281bb0b3e16740f18da711523c6c1038de305ae14bc28193cb19260afc6dd41e38d0e093c340847f036e22a410b8f1b006209140f18055083a166c2d084a9019e01a43d08791100232a4791845d057a1e3c70580e727960afc77b4687849e1a0423b847d1eb237cc41c8e02849f16742d08ec5049e11b2340c59b0b421a0433c8f471efa12a40678ddd0d0e3bcc345c64b208d1a1e0db8ec11a7d1a0634386810c963bcc6ee85a10b3612a406781b70cf630d47574681836e3df42278ddd1ebe1a4412b86808d0f06dc34386b70d223df2343cddd036e1a2c75782510d0e1ade2f986728d1706dc2fd82570ce61a1e340844f1ebd1a060db8f7d0bba06dc3ff8621111a1e446b981310d023dc233dc033052621d402887d90cf61372340cf0708e919ee40092708cf3120c23e8f46849f17142ce85a11de24a74237824f003638e495a824f0a9a06a40d884fd031619e47458f871c823db42818163168d19e62448df90262369a127c24f1eb2122470c424f89061214720424d96ae2d1a09fc24f049a04fa337c3391ac909ee452821904f608041018123084214c2335c34328ad19a62b2843a8ccb1afc357830c8cc714942948c908cbf49ec99a46558cd6225c4f3463f8c7e195400c82ed0c7d195600c82e111b918fe480801905be260230ecc490a4a146c62a460f9f0636246b8405f80be3d9a2ffc62f0c520c322ecc5652579175604286550519174e10392fb0c1a22a22e7c0cb0055172e362830c8b93053c2bd8f3b09e63e022e1c5f3251517062e5860d0c16018c01545a5905e2cea0b8c07702e1163e3b7865d277515fe2b985ab03464f122b7c60d03d617ac377925d0222194c186455b8c1e343a007c00f0bfd15560078b8e8a67003c35b4531801e4eba296c00f0d79146600794508a0f003c385446b801e11aa274c00f0dad055e007815684ef003c13b410b801e042a26bc00f0f8d12de0079386895b003c74944a5801e4bda24dc00f26b5119600793bc88c7003c6a84127801e049a219c00f0d0d109e0078bde884b003c9434423801e32da210c00f25b10fe6007920c87eb003c95b4205801e08121dac00f24890c5600786788057003c015430d801e1762185caad29b90ba6928849b1a2e4ce20f7c1ef03d60e2448e42d98ab22442160c59f286d09ce01f855484e30e2468f42418f12328a091c123062908de03c935e8413003c15e8019262d07d61fb94b083a321c45c4419f87961c7a090c77116c501b62b6923a80d709448c1402786ee4da2011c19f004607b400c802704e207a489085c30ba219cc0e84027804e00640f781ed00d64c1c4ec83b505d62712011c06d00d60484011801907d60bac4b24121861a01b601181ef03da01ac98383eb0241009e011806b07d6008c0358019057a4cc457280270a5227ca013c6bb00d5008e11b806d03ea008c00b8027121d01b603684a703de07b4035930703ea0824120891a841307d446a81ef03da01ac983891900da00640f592c5288a0e4448a8209121508de253806c83eb0b640f781ed00d64c1c0118017058207d446e8273004d07d603681f5094a25bc4b581ef03da01ac98389610032170c2e8867305b625dc2ad919883eb01ac68382c103de07b49838237138a09040fa42d980da4b0c00c82e905b10b6e3c1937085b3033c0f781ed00d64c1c4e28023002e028411b896485834b0c03642098412019c160839d1f9d) (ReplayFast.packedGroup 6 0x2cc11887e509464edc0dd80df01ba4f2c067806b01ae45447e191212296079420e807306c245242269147008a17cc98e867309aa191c6e484f1229a35cc281883d07b21e6401893d1214e44cc1aec30906ba0c7a226c0550bbe00d41ec93a100d2140426a87a10f1e038c25792ef22990d8610380b300d6035c01180610c2e1134947926306c203f433d802b02620104853480f8bbe397a403c06b03e64f2403e87e501c2076c33a94b7100e099a0f9c1f3052a0ab481c480780d6035c9e4864b0fda006c14585bb1c7a309a301d147052a448a28ec0530c06095c01a85df0a391ff60498a768fcb035c5658193872251b2035c0d700d60e4406b806b03261f941fd82ab05260a9c311919727461f7c2e285bd0ca60fd431a47e585520aac1538139210217a49148391258251b20c9c06b01ae0e440c9462394fa18065be80a6832701ac1558293054e035c0c98601232e40448fd87df00f217842e28289280e033c0ed80dd0c4237648c04621a91208ac26593d28c0329f4a36419385520aac153813921024f2403e8193280d14763f2862105be4baa035c2ab05260a9c06b94b7046201ac12f863108aa114c56580cf0a3a188c9e5901123ce2adc30046239fb645b48c780530c03179c6cc451d85520aac15387fd027101aea5b82ab054e035c403826706ae033c28e93cb202247ec300806b23d518069e580dd040e02cc15582a700c21b3407c451d86ae037406f84a70946033ca5b823105260a9c8ca8fdb0bc200cc407919100aa18041ec80690f52225431185fd05ee0b8428e8c80901f081c0598293054e008c947806126320d841b185150cf603f4098802b008242fa406c7d5296d201ea5b82a905560a9c06b813921024f24325801b01020a2c13387fd0cea16ec71e92f28fab0e1c94747158dca41fa06bc0d70faa1c5409b8fc28fdb3814a154715900e035c3ea82ab05521fb413686310ffa4f2c38a47fd9c0a42023f6c7ed100e51b4406826d04c618c43168acb25c610349f981a1245250ac03c9255051200443fe480da8da201c06b82ab055209b43188acb25c64fcc91480a721010c763ef80790b8a0c741444807900e035c7e181370fa9201e06b82930faa04dc7ed40d7852a0a9c06b87d5026e3ef2401c5d3045d1ffe33d80a481af1a2c06b47cf990a0b8469340d781ae1fb4a3640d781ae01e414487df0b8a1f5415382af0f9e098c7e5880300821ffa401c0d7063a02fc02e80df099602a218ec023005608bc0a8831d07e51f3e06b807905121f7c2e282af054e3ae43ea802304c63f2c401812f21664d44020817307e61c9c3e7859e9007035c03c82af054e3ae40d181a508ea1ffe09790b28ffb0fcc189822e8fab1f541538295055e0ab488f9145279640ea3f7c3ff03aa027c04e80dd076a018c25b81bc8fdb5124a5b47d5a26e0a4c15582a92316471c9e590688fa313c428947cf863a0a1c015415782ae151a3e4c7290aa11f1e07b812c8b4b2c942d247b7862a144a3bfcd6907dd1de628385488eef05543bac15100551db61bb838119751da62a993d289d313a4584470f88d21c3ca17849e8abb050c3b783d30aba4eec99e92da8ecb0a040aa936b24911d862f9800e8eb71d3c2d54753892e4c62393c05d00b206f238fc251058d1c0638090ee8e2b04dc80846e78dce454c385c34721de0cf48e38701825e4042373d1eb23f61b9c15482932102465c03c870111261e9c02291eb202200cc02a8dfe8e030aa484080450bee1b9c2fe82f9202210dc01983d909e2140c8fa46e78462092c85c915287630ec40de46d787f60d8c1b0840b0da302040de4127870e049a366c0df084507e60fc8137026242920fccfc102663ea20d4c5e503f1017e0d4805e8adf06a42b7455b8352156a322c1a90c891af60d48b608d4b06a4393440b8352102a1b2c1a906c918e60d4863885f706a417d468783523ab2340c1a926a519ee0d487c88c3706a43524111835204422cfc1a9244d166e0d493808aa706a4798455183524c02265c1a9279d108e0d4842281fb06a407e4475835248821fac1a925610d3e0d483f4862306a492e43098352211a127c1a90ed106f60d481bc848b09145e5851f179109162929202846b0184021807903da510c05480df01ba128c26b931883630f4421d41a9848a154c127803f048a06c418482351b6e06a430d88c51bc6136462f882b10b63adc0998dc1066636b2184c245049e06a430d83111b4e0d3c6e887ab0b420c246d6434f83523b8430d4311848a06a430d88291bba0c4475e8dd08623091412781a90c361eac1a78dad08f20c2676b8df2849f0c246d98245826e06c20dbc7db0f2a17f20d8c4cb03620c442cd83091b661b8c37981b7115209143ff82391cd2093c44a803f1b5a1f8c6e883091b6606a430d8ebd1e16369c9338df2862313540d4861b09f613dc6d68dd10aa20c246d981a90c3623146f180e718be0a4441588350ffa1efc1888106848b0c240db824511510c460d4861b118a378c19c83271b9637041e3869b062106c626584750b3613540d8459b8b36167c30741b189961a0419f8475061206a430d875b0b3e06c434381311c8e1b1c19c832709ee363c73083b91cce19ec672468788ea0c2434386bd0262391a35ec75b0b3606c4098851f1cce1b1c19c83270522366c73083b90792)) (q (ReplayFast.packedGroup 6 0x10c2fa86730b8a216433a82070166008c9e980a9045e19ec0958369069e21f20f1c0310b92030425182ad055e0a5411a9061213e4a0c0708fa724a2075412b909903c642e45d581f311960cf48398405175a2bfc22d812f078e2ec481b8ba326ae15e40238be483c7030401882af046a03840ea911509460ab42e4829520c24944941909f094e096c10e8219043641cc0f19273089a4b5a0f1c2af006217241569073052a41840118201089a2cb41fc837d16621b040f187e70cc9078e011802b051e194c0f186bb0989078e465909d0a92078a11ac0c1040e02cc011804301be132c10d847523de4ccc05484af096e06347aa82348997010c060820701664a7c2dd85bd001a47bc99980a9051e05fc02e84ca846b081c059802308ea4ccc11a845688eb003423a45c98bea035a2c1c37d18d913761e983c71a524b9c6684475827a1abc210444d85060e2a208c04316450fe61fc82f7194e2c821fccceb19610e2e01182030cf105fe11684b7076a06f207cc1ad034a063201fc17f02f206f2018c0f90062008c2269479007e011405280c128a638ec16b8283001a04f4344852d086d00fe07c8031089a51e401f838b07f2029402084750b9203e4018844d28f20fe41c580a500824f9405393ab007e100415e8295055e44bc8ad8fcb2236124c8b58411035a0694166818d095250cc96194610b4e2a4c35e8e7e88230b5c3a8813d0c663c5446843f9871600c4226803f057a033c20883f9055e3f0c8a391132296014c11e8ac287f3456c7e5911b00a608f401a8fdf00d245ac3d0880106a645d21c5c44d01f200c4011838b014e06ec33a83eb27ee099c2f486730c960fe21c5c0c110d20e2a226c031089a030407c803f0802160c26e8fc322a60a648908603095f037c25744dd807e160c1578fcb01f20a548978031089a0304200861703aa027c26e86028c2f00fc2c182af1f9603e414a912f00f202a40208603826211d22c1c031089a21a4823444d806203e42c1844c8c03097c9644583814e01040c180a5288647bc982875129a51136226803f08ea160c2e4c1311f85160e157911688eb00fc85982af214d113607c80a70062008c300867514f206ec9fb91ef043a0294020844d05921552226d305249212a40d681a50b060632154cad505ee2b02153ca6507a62b3a11ccd6905ad07cea1383cd079e2c2a07cc03f03e61a2ca15406b80d21e84400835308a647aa01fc03f04720aac153806b01f211548f340f9819e404458285e708a645dc8f5403f84720aac153829300d6465c154908100620af407c9181046611548f3803f08a647ac1a9883f0fd220cc28d8c5e81f310041649011014e113407c423985560a9c0358031057a47ec23a91810b92030416b813d0dc650a4400888d0471172603582ab054e11d48c0803123f60a4c8cb82a921020af40c991e72022124e28e82f91fbd11d624982ab054e0a4c035919700620aa4840847523ce47ec2f0844f0dcd11d616491fb0496100423a44af8082137223ac0df00f212bc04f847509bb1b340b88726895f02a4020847489270aac153806b0552420414991970326479c01882c923f6092c20080a7089a11d63d590ee889b01e423a817b00ba108a209c5f30ced0e2e91a82d686bb1cb40884139881a4fcc0d2863c80d71a2c03540d790d219ca035c03100d621a491a933280d70a9c09c8031260a19d42549331014d00c63f2803100d6035c1ae81db08261bd41c5942b089a0a54157912f0fbe0e446d7444d80d60e2ca1580d700620d743f281db08261bd40678fc322a60a6489085d50fbe452c6d7823104be444c02984551586451a1c5c35d14fa1f921aec7e5019e00c403580d7296e08c412f863106ba0e2c2268295055e3f2c897911b1d7217543ef80530b9a115422980dd01be456c8ae841d006a026c03487a10f224a0426e850122ce03f427692ee889b0e2c018806b22a60a6489085d5229611548a3847908390e2e03594b7006218c41ae93cb07160a5422a86750c064a3420e912708ee1cdc895441da9ae0bdc1708c76871701ac3f280310c620d749e580d704be08c40678fc32226448402982bf08aa114c3019149006a52d21aec7ed03e5064e0229442806301ac1ae942b01ae00c414a82af225e3ae47e5916b0fbe01e414485c5083a4b0c0c980dd01be128c960838b019e0a5403582af225e50ac3ef86530b7a17142ea916504ae01e414480d70c42446c22682e11fbe2e345c58b991726456c22d83d30aca011421b8b9115fa15ec8b4444d84ae0abca158bc7177e2f8c28e845b07a6456c5ec8b07008a172421b441d80d60d74a158031052a0abc89787df0b8a01e41448eb901ae52dc133835701be0e1c1b0403180d60d74a1580d71d3a45447e191530d22095c14c91210fbe01e414485c50062064c06f92c128720e2e133838b06c308bc2cf814d27a500c6035835d2856454c14c91210fbe16f42ea914b22a21a447e194b704ce0d5c06780dd01be128c1b094d7229211e423e8493228e453c0189325214d0d7640393cb0fca033c03580d701ba037c31194b7037608c413382070166107414a912d1f7a2034892844d008a17cc98e867309aa191c6e484f1225235cc281883d07b21e6401893d121420d7488e444d900e035c31194b704ce203422b441d900e188ca5b8267040e) (ReplayFast.packedGroup 6 0x1ac066831d026e0542066c5d51c0a1092035c031019a0ab41578e050996021a029c0310482080422d806d0c6604f40af862d04c208c4109834b16460b74054845500f61074036863d0dea014c04480cf06a6185c01a82bb00d51bd680882991fb50d4e8c7829923cd0d2e12080310c6601b409e815f0402116c3168b23019b033416ec3bb0e220e2a109c45b26524f2c33a8d23019a115433a81bb083a4f2c32c808900da1bd415d8213200e402c23b873720190aee01881f105c20b7415f8b3d19a20aec8c791930fee11dc3e5889f094e3482109c0530b6e033c22982130fd21e9c03480350e01084e1a98213237e0d2c1a6831f235d1c0609b91bc8deb45ec8be84770e6e45fa373d01105623e72366c04324d919e683f82f520e9147614a82ad2092417c7cb82f520ad124e15782ad1f4e427c828908d05eb124c170851c85530aa417a82f919f518f68b682992301184e82582b123010fce03c83f30511116e71a911486c345b414b904a848301b4153826a82a33f6c14b8f9c819b116c17b8cea80db00c403685ef04ba4c3c066824125910336018806d04ba184a036c0cd02a201b415392e311a103be3a683b8819b00c4077825b019a021c310863d06c20ac4380463d855e0ab481b812f1f4d03360a8803104b64b8c03680cd06ad18861a3803082a301b40a8946d02a203bc0368621258600c452f82a727e610342078317034a1d443c483d32492105431c80870e2a0f4c158808d2022094c5408abf14fd18e62fa92288c430544309c06d11a10a9e19e803083e7185444141518062096c077806d02a207cc6698357081a2bb40d081a30e9e1d3431041f38062096c309815100da0d5a0a8c03104b603bc036821d0436033466980870592054497282a7258618e4254888f089e07ca31cc2af055a132e09b8fa6854f03bc0668cd30062087410d82c902a24b9412d808704320a9c26582b1068e1c02265c0ef0062096c043806d210200c426584d30c471b0493942a780da03bc0188219019a096c0438cd3043a086c1648151054e1aec26941518eca054423140cd8062096c0668613a7e619d2066c21b04320874018825b01de01b40188203004606ec3398675001e192c0d280cd063a12a426993d50336184c66141e383c6118a310c3310cd60dbc76741f3810e00c431082b103e51886118907f21023e7483c90750bba1a443a0882d0f2a4fe2043c087055e0ab483942a7880a0a9c17c8818863b0c7414a82ad20a5078e7bc815182a21132077c06d0062078c94f85bb0b7a003405393f725c60c8ca0393f7070a1dec1168ecb01dd185e14c918f08f2464a301c4e71f5d16960998fae89a72dc417c8ab083c700c403681e3014e0e9c1ab423599fa3fda115c2f905c2298c1e98aae83c7010c011847509a501b601881e300da17bc12e930f0c1a02ac85c929f00222d9c11592c90b924a0c1388cd325ca109410fd1191755021e83482b1238d01b611a821f00da52dc0ed92c101c219d405e80bf1bea334a036c21f03c600c412d806d0e160ac47ce813720d101b6018808704b649cc360844f2892129c11a860300d9021e11a803104b6512420e821f03c6021c66985d5084b4b54158944a810f00c410f84a30bea19cc3258649010e01b21b0cf9d025e40ba043d1150046080404380e1017a0d82043c023034a021c1b0c1270dbe3c32036c1e3043e00c412d85f50ce6192c18e91150cea17140dd82352892107425382070166167c11781d50022007403686c10af101b601885f5063a008c08b84250e6e146435d829720fa01b42d2431da0d20a5c8c5421f846a00c418e82350062037c25381e304b6512410f844f24e61b0410b870b293a180c10380b316e233a403c87df051217141b04603a66a21f2212cfdb025e42fa10fc03104b6037c02184a3040e02cc0118603043e3c3436f812b0cf61092301c2350b074a3c22b457996e20bdc1fc44dd8406049c18687570ebe195a11ac1e3006208d425185c919a6494426e8031217217249418579056241fc83a90791f3a095c23c8baa8af340448fd91e7210247c412b847b1755137601881e3046a128c2e48cd324a2096c10c928309ba49cc360870b056241fc834869116e1137601881f309970ac483f907520d241e4348847919f60ddc65c41f3a022471c1a3812f21dd078e01882af055a078c2f7825d261e1834055929f0022011c11592c90b920e2484a8fa683c7081c059803103c607cc26584dd2892076c2bc91150e4d15e612d8385044d137615782ad296e3e9c12d8347055e0ab4839812f206d132e0f981e3055a0a5401880230bea19d433992c10c9652dc88a825b25ce414c202845b287a075402384c58212109c070445b89960b8426241f383c600c40f9831da96e4a7ca2485bb070a08a20f9c0df01ba078c25182af052a081c059803104b651240f9845b013a0c740d58173029a0bec26e431d8062010c1578295040e02cc01181bd0e4e0c541da831d0c7213767f28d9519d1116e20e803100860abc14a93d301520c7403b807b19d2468420284cb05c231e458e84c508b60f4c74392e71939132e26e8b3c898b31cc1e38b1c83e7078c018825b2892037c06e8043094e008c2fa86750ce617140f9809d069e12dc363927326350fe63e782e10b050d3e10380b3037a0ed42cf41f38062))) (q (q (ReplayFast.packedGroup 6 0x65c09e82d3249201641f4822d082a4b4c050862114e90286018810b07ce02a4018813d2492031409c810b032e0b4c92082250141065e20080c128a6076c94182d50d0e00440bb845a821704e446880a902720af400c840100620304999945305aa1d64006801100ba1084085877f0aa605dca11410b8216053422d410b86360ef2054c0310152042c0cb832d18dd065e08580a904724a0c09c8415032e0bcc2948af916ed065e57c83aa82170d4c35280a9027208e494184cb057a006401893bf24ae095c18b83dd25ca04c415681851daa1aac31c844f0a4a065c08585a48d57115c92093ab09510c5e054803107d204e435280a9277e095c18b86ab027618e2355ca5f00620efc0988705011a1ff2265c031082a132c310c33525721884179852916ed1886018833525720eac20a44cb882a00c49df925704ae0eac95c8409866e0eb609882ac875714a431c427188121b5a11cc0a90472029c1f3803084730d540544225808a115a054c13927ee0304054942300f202a4112813927ee03044748030844b01e409c93f70152027c15e801903aa1004060803102ee06f41da94e10b8a237a054c2250d7602a210fd24108ad02a609c86a501520eac9fb80c101c2077410f844f266a196a10fc0a90d4a04e49fb8225043e00c425192510e76232a054c225057a0064018823727a608e4054859b001a132a054c13927ee226c03c80a9008a128c22b81390c4200c211cc031046e01e409c93f70182100413887810c7a08e2138c1390062226c11685c51c110896112803107de0ebc09c93f7018210040708b6703ba0eb4138813d0f1a093c36f865a875b04e49fb80c1044a03840ee803107de0a0c35282bd00320eac1d692410db20b5a1d6c3ad2172115a1d6d3f7277e495c12b8b67159a1b0412243aba7ee087c1cc88c7198e42e49ee81ce844b00c41f783af075a0a0414183ab02724fdc060840101524f4c02286ab01be06f436e86d507120db411282ba8dbb04e49fb8401027a226c1b4824f094e1e32355c13927ee030415e80190d560b5c44d86d98d121992355c139243d166e3c0859a8d4b3cb439c80308cf321845d9463d8ba608b231cca7f05f22f6a310d2410cde4c6230fc341066e09b230bd27d0db60c32309c33700611756388830c8b4b223c254455d826e04cc7dc451da12a04cc7c944cd8086510a265c6ab0841131607e92ee86c30d8434744938e6a093a212c425056233ba212d0951f350fe63b683f8883f2f848824405a06240dc23c903287f30df46554371875a05dc1f743618a52054214bc36125a204c414b8f9a86c340b414b90bc827304e41a9c34300610d2e36e86d906190c8e53782f91c990c767e382931fc10c665428ab885eb0aac5628a93099a39fa0a8ca4b05ee054215dc2bd00320abe1418664855b29cc81482b121650a9e37586f1049d07460e88d96852b0ce40184241883e0b4a096c0210259054617c8ac882731f0c01840ef8a4e2a4a055c257101d021e34284210f660a3a036c1370b4901ae6418b1d18fe15746434053967a0f1c668403180a600c4035808700da4a9c00994b70156334c146940711da36ba055c053010e01b4a5b940728924b041c98dcc80db01ac018805321720aec043806b0062014c85c806d25da004c0a8408780d6014c03680310272021c0558cd301de084e206840f034a4dd2077d2a700260c8c1c9813d1b5e0b5c30f828f035a03ba09cc03100da014c03590b9010e0aec055c13906460e4c09e82d705a6187c0d680ef083d021e0368053006201ac468802301820b5c00684210156004c9b091151e0101ae029803121724c0c02192a7253e16f403680870fbe01aa090cba7172a2c1c5ed812117c5021e00685bd004651e416b853105a60a3c060831924aa1dec9fb405380a60a9c971806d0062008c1008213048218cc09e808706ae075426280cc810f008c04381090a61084e018820100a60a9c971806d052a084c1208633027a188402982a725c601b4011815f08a61fbc2bc8234842700c41008053054e4b8c0368213052b531c1ab4213855e0a541208633027a188402982a725c601b4011815f08a61fbc10992d1279633ba115c1312009084e20283f916e105469e4815083c719143528676819b4454a1e408780460b5c29881a527cd014e156863300a600c4130944900da04f420681a505ae0c2c9f980cd0346103c3a783710e9a068496180a7010e334c18e83bb0cb2078c16f82f9194a2c7c63a896d193d021e02992c300620ab4130944927e610340d0840f0e9a01b4319813d034a0b5c0d1874f06e20c2c053862d04260a2400d8086842718cc09e82d70c5a08ac109806388a6018a0a8c51d06c2054433c8297232a0bd48c742bb80da124c37386130cf20ac48fd82f523cd0ab6029806d072209aa043c03104de18e404382130456078c16f82f9194a2c7c63a8817193d078e0f182e106fa2a82115c2870715084e2318cbf051101ae036806b0c7a1bd41a982f5232a0a648fd41e394d22af45778af702422aaa066c22b019a0b7c65283d3163d033653483d315ed01ae14a82af22de469c7f282f52335014e036803104820984316863300a60d5c366813d05ae0324169807d0062118c0f1812309a6021a029c06d048218cc09e815f0c5a00c413085ef0402116c029841d08aa) (ReplayFast.packedGroup 6 0xc4105c34102ed06e6006835707220034185800d00d600c40dc825d0556392c03c84aa837300341ab803104c6082c02181b8841700341ab803104c60d04194829904160df416f417f88ea495a0bbc2b10849035e284824e801b01ac01880d7001a021c0bb8211296d05de1fd8f610f121bb40bb40878bd23734964873311360fec043400d852a003406b806b16ce0bbc060928301c207742298acd02fd0bbe00680a1052a035c0358031296e076c7b080e1066a1bb405e8a750bb6102a14ac06b01ae04f414a80c105ae0aee2f592c8852b01ac06b800d094e2d9c6d794b703b603848cf8a750bde18d497a865a848b0204147422d8982144a043c0871b9908464348cc482ff05fc17782f30fd505fe33c817f05ee2f4a0bfc51f175d003614a800c82ef191466241198e221c342ff40878f924a5a006c00d06aa01ac00680d71ec236bc7e48dcd25421f7c255400d8632030420080d7023201ac018821103aa02740bb809f02fe0b5ca29800d010d084618c821110d2331403542118632030406b811900d64a84253845327a60aec999945304220a2c09e86890d0a08b4129852d266a091215dc06b006208dc03c82bb0c1a3674116841d0b360e8220ec06b06df17ac31a42bb85ae38ec15d889a82ff1834393817e8633035ca5b42e180d64a8418c81330421035e06b86130839035e06b8fc903b60b84941841d16ce19d41fd803106820f6c17d8a7485c300c420e833701ae1074020803103020d54195806b0682076c1fd946f1f921d3c22d82630e4e0b841b781b3084619d4255c211026e0a2a158c51d05621572249c3bd0e1a175220ec0d707220d4c06b8fc90cea0aaa192c663191a149c65042e18c1a167a06bc32500d617a406b82e082e301040b8432580d618cc19282e100d6107492b813d02be097c23ac137198d107612e815f0c6604f215dc68905750c96035863306490eb612e947908c50c96170813d02be01ac12f825d2666030420084af055707e4155855d19dd0b860358633094e0b84192852928990eae165826287430aec1f743718c164de21a7c763036a145a190c10d00550b866dc82f705c2320218bc09d09ad0ab61c88356842308448c682932289084615585d68373495403c83dd051104b600d812c82434c6c11740a1834e06e4070406b855a048403580a100620fa41c2867525720c5ca3683a1064208449328322862f0e1401883db07f6076c5b3946f05f61d3ca498a7485bf2ee416f42ad80d6028418b946d072209ac94792b90742115c93986c105590c5e035803107d219d41ed812107f602840ed8b6705f60d0c53a42df956a0b7c63842ad862e0c2a090c06b0062530c156806b16d200c41a1806b055a0e1405083a107fa0482156c031055a0d3a090c06b257200c41f383db07d202841d08f3d02420b845cb8aa317250ab601884a7068600c403583e707b60fa41d082ac869f530c0354317862e14f416f84c2862f0be417094cc855b028401883bf27a6089c5cd812105c22e1c57e8b9317322e2c37f81c72689056e112867b02b508860ea818a83a304f43c6824e8153174c2cf406b81422b2c03584a3296e44545b380a900620c8430f81d1284607541f6818b017e02f433a8a7503d2080419a846304d6040490782ad246208849fd84dc855b028403581d1296e00c405483ed0cea29d419a82ac83a300c405094b706422b2c03584a716ce07441c3831683a300c405094b70c3e01ac05481d104da0d3c93986c10af20a5a1a7c0a1296e0ab40e8c0a1159652dc035841d0946129c88a80a900620efc1ba8335072a099c53a82070cea1ca4399873d0166174c117801b1c02152419281d10a522d7421d87ce864b0bdc17086b10f9d0a66968829919dd0ab62c1826a80d700c41a180a1296e099c0548acb04da01ac156828b0062187c18ec13106310ab610380b303d6028401887290e66174c156822f1506004400d80bf03aa05dc1a742ad840e02cc1b1838f027a093a145c71b055652fa035c0a1296e099c10380b303d609b40548acb00620efc30f8387072a4a3c33a83190516011425380df01ba04c420e92df10fa167c0de85bb0c2a0c5421b8511013a4f8425584eb063a2d7c0e88cdf05ee0b84035428b814252dc11cc26704da0e1c2c141978e56124a09cd41f034a065a054c0a1159652dc11c84a7027200c46b483e3064202a419a8289051609ac00d85c50ca608bc2cd82ac847304e4050803100f20f8c144422581be03740de4139814252dc09c930904720284a5b825b02722b2c0188225094e2d9c1908317864a0ab6932887c8473028401894b7027202a4112c0790512089402194ca844b0e1c1364139827200c41a180a8832f467c2e2859e815302a492b80a1296e00c430f83ac82730284a5b803102723414133413981421f7c2e2803106e2504c565822f00ba1da2054c0a1296e00c432593c9281a0a2c00d83af1c0a19d42dd85f5001a1ccc133826d049e0d8c11740a1827202841f48030814304e4050879b0cea02a409e92490366069499980a1027200c41f38385252a1d3c1b7832915e104e60548139057a00649fb84752665042e01882250f0a1ca411c40a18152042c0cb80a084731004169924900b218f2112d2d30c4e1a9a0cbc2bd00322ea40d282d1249218443428664814300c409c80a90216)) (q (ReplayFast.packedGroup 6 0x73c06f831702b50aee0e8800d06321e2436082bb0ded0c660e8800d291e3cf418c834328910c6634b82ff0af10aee369861c83a3003415d831903a24a8415d8453159a068c5b38ba927ed074615d800d03a20c66360861c83a30aec3178629001a114c56681d1034606cc1198ba91282487492d847501a50aee00682cf09962f9c15d92a10bde4b2431a92f503662d9c23a940685770034a4782bb04670c6411994da8af3160c54c455b849e156c3704563806a00f47d6431f8c9e194c18841d1a66a15e20dcc1b90ac607448a240f781ee0c7a0dcc5630372388a184c30926590c8608a83208b0714a454e4579a482538456643fda4c6490428885130c2a5382114c3fd044e49ec114812926f1158e8349137056e471a1dbcbc328710a061db83b905021dd2255c5630956344c1e58ccc8ac712ac1e883c319c1158656d852115c10cee322833a8abf157c290851b1a21157e68d85271a15156658b8141182d0a2e5ee828a881706ac205455580460604a1644eb81a603540af40fb87c24dfa07bc0f701f5014e67580532111107e3c38e62823b48dc08e84eb08ee41b2202c405083e120424390f28aa717c432287230ce102de35c80b68a7b035499980d28a63003456f44d3801a134a296c6530c9e0a9a291cdaf198914761ff86d50c890a5699b829489d748dc83544b98f5a13aa01bc4b9006e07da1bfc0d52665034606882ce86f7003418242cda60a4b946ef403b859a0dfc1bd8bfe806f00dc01d90308a13315c28d8c4c89d7374c0ac8e1a89bb145c28881250ca1135e167822d0609134e5478b7505fe30e2265c5c70b7d130e0d6924889572cac5aa83c51671126e85d867488eb108416b445b801a1fc2212c00d291d107600682ce8817068c0c4440987921d8213dc38704f5003e1e4800e87f30f242aa4277804609da12cc00d04b104e6164813887db15642c743a9a68e14c2183c00d060d0e8e1d183a887071c341c143df8d061c3a1eec0c50ec90f26548863e8597081c16543c78ee650fa1b2c3ff06c9035600680d485ab0b545c141018d4604021e0d3a509350eb623c91d481f703ec0de43a9816608f46e143a3847602ca1d0c023084d0e367fc848720090e0e18d83b6827b1734329813d049d0d8618a851486a70d4c7d084791f4d0d4e243847b20410cd62d193db1c2215842b18b4e86571dc446043298da62242191c617049d0c763838c5a863308cc7e0823d22210406350810085df0bbc6144233846609241238fd08107020c237430b813a027c01542f78562312a17ac3c318390bce3ac873e85df3ddc63242e18212043c01542dfa66a0b3a16ac38306fe30b211bc4b7046d0b365b9837716dd0b2e05985d281a3197c06842b1a34a0e8a155cc330a3e30da154c51f18490a861e083cd16510a6614c8b010abe2c0a14cc56307510a5e08886ca852b1a049bc830c845b049411642939bf634ea145cd1d1c520a84159912e846f1ddc1f742118b76171c365410b889600aa043c08702162c9c1e48b4084173e6c7e082b720090746159907283730ad415b906882ef05dca25417f851204b417d4177890248ba0a8c12b0dbe2cba09ec6090dc1042e1e083cf1665032666e8cc9079233fa043c3cd07a60f1c66a406b8e52191c33b403187f21892006c03100d6003406485e9027a51b4468808702ee05441c68859021505460bb813d001a00c403580c9010e2344a368789252a069492487390c4d04f603580c90bd200c4319813d02a205fc0dc825f05a609041ef9228837305440bf806b0c6604f40bb9249034a4a543c28675019105fe0a8839100620034064806b0bd206e4319830b02a205fc95c81d118b20df416f866f06450746018800d298506e60dc922882a301ac319813d02fe00340188acb02ee492416980c504be08642698c591c9605420dcd36507be0d5a0bfc00d00d600c419a825d068205dc319813d05a60d5c95c8211052e00c400694c306ad05de35280c882a34b4414981f881030204a4140c982ee03240a84177806205dc064c0c900d600c495081d102fe06e419b820b00620034035840100f208dc1fa82cb059a1ef446841b98516032401881d102fe06e43c49295034a100400d807928f20b8416a832b18dd0a2e064800d006201ac9508e4b0555074609e806b01924a840068031037205fc8f78e4b03a2082e18e828a83a301ac6d7800d0062074476541b9819200349fb417f81920034a0340c980d618cc064803102a205de14c8cc70812495a0a8c031066a082a064c031001a04f40dc91ef1c96032403581510556097c16b93ab05a606cca4f8031046e00340358453055249449f280a7243231ec988874f0a2e115400682f50135054612e8043052903260a88391019205dc0bf4299826e495a14ad44305a507461ee80a682ef00c400694c302a300341b040c9806200340dc806b04ba032410583e70d9903260188341037205dc00681510d1e01ac0188341027a097416b80c505a64d7c06481b3290a100431f80430d9a0eb419483e107da048c0808ecb03a21e3430d85c50a461b849b38a92842300341ab830b06fa0b7c7508322837300341ab81b9072e0a540bf8295001a0d5c0dc839704210a560068357037201ac1cb862b00620d4c13182ab1c960cac00d8c6f045d06e60068357072206e40bf81b90423) (q (ReplayFast.packedGroup 6 0xdfe1bf86c2896303c4112449da53a020c0c541d183a206f21f1c5710ace31921c0c26d01290a5e39b829681d317d41e49303008619d41c080e90c9601e438483e3081202bc052440984360874353830c8703010c2fa881b27ca216430a4363868e09b20efc3811636077c58b852506c50ede103815e873f1b549cd438183be1b9a1b1c6c11629066e36a819a83bf0d8c0ef878b252a129c1c88a5e86c72c645888301094e298217dc649208d0bce25382ce85c740ac81b829f20510b3617182eb073d0a6626081050d7909061c08c2e80af181402b41f38ea20bca0ddc0fd0ca104862b984bd0afe16ac3ab8b7a821f043c20083fb05ca043c16880b3040e0cf431e410f821e1154168410f82424f9408782d11f76170c02286128243043c19e8327067206ec1c382d104ce113c2f884a90cea4fa416686c7024106ee08785f1067e0cf419383390cea1b1c39b872d0e4606441688fbb086e093c00881f304822e6c17d800d16fe2bec5368b6d0532413415f861a821f17c419e863f05a2113c33a8fbb0d6e06ec9f486c70d761e0c39b87230c9210dc2d58011002a06840d181a50ef210243d2810f0a26099c5cd83fc85f7192c24e841284831d5c0f982d7048206b41dc42d596ce038406082fa85130edc16a40d1801a129c068418f808a12c20c2c28d0512194ca2e410f849e0d8c401410983aa063c084810f03091bc6163827c80cb0034614806518c11bae1f9814d27e91b9e2948b168dc314a466f46dd97f230b41758c668db72fec61782eb18d11b669a58c2a8daf1f9c01543078d220c1a35ec00d0d7a2c42368c513059d1b364fc8c2e8d9703540af86c3801a307ca4b8c38878700341758b0d07862fa220dc3530262101210ac41b00aa1e4a02bc2bf00ae0852358c4a3170901c67cc80711fe9130600686b08743003406a8c23189a057c1758bf0830b06141d0817486a70d4c26046bda4d62c62358cedf189901860f5806100550cd68e7835b21b90ae615c8fc285ef198484e42b185ee0cd41588c368d57178ca4d4383a4960e0a351c755272d189e00686268a7f14fc04145ed8bda1204902417782ee4b522a9c7570e9a154a1c1c383061919c67fa84831fe109f680d827d202515ae24184792201130680d901309023e7a1b0c02109820d82291c0d527860d5a1c2c0d506ae100412742d18cea0cf41c283910d661cdc391872d0be218fc29185c50c960b4433843f9888e144a168c35705a20fe2291c6a3061a0b2c13342b1856215ac6324385870a0e4c9fb4385a7ee0ce496183fb0a4619d40dd872307090a5e2f8829689bf137c8e641218d560482323c5930b2e16646ad43fd8c8e0ff20cfc571033d1aae8f184368c9f115413646459f5e43b412890a68bff17fc8714475879211d213dc3c904f512be36d8644827306b409c444da83e12ba09ec64f02790b7622682dc8a3317c428c43c783960f1a055c03501551a9e18d82808d4b3c3413546a38bd21a26316830c8d0f09b422985168d0b30bc54f8c688d07103c3e9840c84ef076413b42a185422c4a340cc1f0f9a30e230fc321060912763258c2726c90b3630f815905990e163c283850939143e28781bc85a7035416983568cf32a646308301185119c6254930506ad156e9248356893b115c254849d088e156a333c2190d850f0610484212491088e9e382230ebe0f022f7c74f0bdd198e79e92c90465197e89b829123790db61b6836b0cb71d3c64744ef9562023c1be40d789de035a323c5270a362f52322c4490a21089e9208ddf044d18f622a82668c2718fc2278613095118e607a87b68c5f22f45f283608c5313b4a0a42d1834a16aa13ac2d104ea0b4a313c09913061ee230dcfe101b2417206bc61b01ad18966098ac48c43431c9e890f48c3f4c146e98dde8c2f1f5493d4389835a06940c44325902a35f41758324843f0e2410f461584124922113d27b044e489402c849e8c27127c2e7c0c70b9d0dce7ee8e9682fb17bc28a417582fa05d40de40d7a5fe14e406b861b099d0d2e1a583728c171d3c3054611829e1512305c7570ebe0c8a2ffd02f08f6439a2f7c7570ebe1d8c19145ed88f6121c90d45db814e043c0bd87fe8b07160c33345d7a58e406c2448f9e84d309a404a43cd97d63acc61042a18542343459a42ef879a0bba1e9ca99011e2c5a1e7cad3011a2d2a1e6c3cd1a4a0f4c59d43cd879e0f345b2458988d216222eac26301290de66018c4f06f2308a03ec07d0da1174e13580948b93003445745c79a8630ba2dfcc1f06ee30022ddcc2906ee301a1eac3d51519169624390168973021425c459f9ff211e47fe459b871a3e6a2c7c08d06fb2c94590837d167d0cae2b2832a8b0749a421744c5898a160c242848723b5160e839848320e11436588808f15190ec63e383b0819303249fe43ad8b06143424183ac8b0747448ed847723ad0a4e149852527b114368e7847d239513168e891cf091241aa1fecbc90a422f3a1d1c437002a1af218cc11128750b56a2d8b80812b025495c897e8577259c05342298bda10da0e8c50d0989056e0f6831f0cc902560e8800d0576056c360861d243a3cf485c809508ae00ec92094de82b70aec0e8800d059e0c14a4782d507464fdc3f88f3d29be07a485c822907fa4c6c90f84570182172426084bd0a162b1c932831305d2) (ReplayFast.packedGroup 6 0x1b2c1bf821d05ca129c15542e5801a307c02783c903be0a841e88283187a0b3635985ca84ab0efc006823b053e51240ef8c1f07a230f435d8254853f08ec0d382610f8a0a7c155c00b03aa013c06081a707920034365821b24720c5c155429f894e08ea130c23b04ab129c22d41bf8c6606fa11dc1b12572069c027800d25120e9c06a8c37187a077c2948c3b117e1e240d2910924923bfc60841fb886a01320d8c00d0d0106be2b481b0834f134c0d3804f001a30e417e8355183d069e0068b74809f013c006856a809f14c43618b4d001a013c3c587f082cf120c3dd40ab896e4dfa04bcb9b0156095404b40ab81562e6c7ea823b012d02ae5cd8253012f0cf4a6f405787721ddc0d581ad00c5001e02b90ed000e11548714057859a429c02b90ef0c32191404b902f01561f0204bc2cd214e3ebc01986190c8a025c0558f90812f0b34853800721c6059c02b809721dd02ae3ed87950fb21e4416690a71f5e1864322805721de179400390e3089e186c8724097853e064c85f40079f5e015c0b381af214e001c87790ed06e240bc0558479012e439a003c1af214e059c02b90ef000e11e424390e7205e025e03d80430149001e0d790a7001a015c87785e3116e20d43d781a7205e03640038096834f06bc8538261034d06be00682490016015c87781950aae260c2d0848308f243a426a902f21d60f0c8734007800e2acc129924c82cf3ebc0b381af214d059e02b90ef0bca00340678033049207ec3ee87fb02ce0af41b0830721ca114c8764167819e015c87785e506c2439409b90d3001a2e8485b928f24f60e3c253825f02ce1a5a168c24903290b367d781af867a069e09b90d282cf1a44876405780ae00340d38a8f1f5e036481780a7001a30e433a830107d6307a0a8c1510ce9015e0d7805702ce434c09b8fae80af002c00680230be6011422a844f0b864c747d7868b21da43948738257217e01cc3218057216e3af427890e9196608b42818c53284a383420941afa05e3ebc01780d9001a06bc87385ff08fe113c22a90eb21ca43b40288257214e0f649078948835f192435b902f21c6121416290ea82cf059c16881a78d1619d4960837e82cf438c33a82fb21ce11dc22141518e7a4fca097d0b30d2242c2059d3351d22185c0a840a1894e1642005c0a1001602cc103840107f6099c172400b801602cc10390b9067a06ba050c4550017069c20083fb025e002c04480a106ad04be0b3833d034e0224181812f1cb20b34729412f87fe04bc1668dbc87ff04c46e142cd87f6100400680b307fe0d341668bfe834f069c0b3c0a10eba1d543b183fb070905860ef816121de40dc0b3910c847b0154302823d1c65058e3388fe882c3058c0b281612139058e840816323f106260eb8188812f00bc04b42b99f2a0ae47e541ef907207bc2278131203907be22790fc813307bc23c84810132422c1e0c3c1107240d21e0c1311f49026628e81ef08f2026402085da813307bc23c851d01320f042f6852f096243e2297c1ef08f2147429745ed83de11e428e83c10306176e87c852f8262406228ecebd078307bc23e9023078204c488543c188fa11e441c920a845b496c28892630f6e144c116874f0eae01dc03c81a3078202a228cc4f724e507be28c90970cb217b441c81ef2205146680f8519240a120c90b851d0262440a28ecf750082060c258cd9f01e703cc2588e748a333ac40f784fd220507be098901e824f07bc0934515834e176a211c1a70845143e19e809489a308c4331434fa85a18ba18bc1d5062d03ee0a680fa852b0d3c14a444d81ba11321e0c3c907810a06011828088e740ec0ca906a88871ce439b90ea824f1b54093442d8c621a221fac0c108e90f0e74685370b9a07842688f8901f90ec6297847d0ca90dc624380aa86c3015431e425184a200cc0fd93770fb214849ff432b87ea025218ec497276d0b0664a8cb5093e1d5ca184059840e02cc6da805900ba00fa132c40d08e6103a0dac3610eae1d7c32b85ee815700d405541af88aa09aa0d3c347034e02cc103840107f60b920d3c2650c660d1418e8265004606d43b38755035e1d8c0d382c10a2a0dc4a1d93891c86146435141a78eaa069c30785ab094e384a18ec2310112135427e862684cb0cfc13280b282134cc418e40cd819a44545b38108848b3b2c122818884671974195416d808a532205bc45508a6033c0b680dd08a6128c0678233001a02da119c0cf08a611540b6800d09aa08cc4c18fc122761aac8a242338bd608c43608662816f17ac9db83b10462198c32882330d5a02dc377851d001e4ba21d8c4d513063f0489d913d006a01549d080690b5a1e843d48791106a110c216850308ee44fc276914082db003489c8ff902da4722191c50f049d05fe006869682fb0f0c029412d82fa06d4191407d804605fc03e87770762193203ec12d00f9182e30585108ca33cf430682328c97121c559463d801a09245da461b961e14849f846158bce3bf20dbc5e1036e51a22d9c00d0d09126e24d83568b071cf433a426184c24a82055c6910bba003405585b30b05184e00693a685cb13ac17245c18dfe0f2c553457f892e115a085cb0906c2042a2b8c72f0e4a1aec2a88634829306b40a485c08ad72fb461c82ed151d0206765808083174d642b590f708fa43ca040c0810315))))) (q (q (q (ReplayFast.packedGroup 6 0x154c27a812d0ab604e62cc8595058a125c698812182421d3c09c42c58a22196c289412d8b32165c23084a11a5d047e08f84a102590a5e6d48862825b047c96784fb00de083c2ca85970b2604b46a08d7f1ade121c23482c50ad504b608f849709324b3c27d833300de083c26e94350e9e1d5c1a28297004604b42438292825b126403785950b263e142a885eb09b204b42348d74823f040c19984fb259e047c23592510b321374a1a869d255a0d141a3828b187e149c623411f88d6047c29f858f0b52169c1de81e1195e0c8a2c7c06f041e16642c98d3308a6121c2a885718e6e36821dec53f24a2047c1de806f041e1d1c2cc819d03321d0c2bb85750cea114c2a884871a5a2d0c66b8d350adf0f2c24a4551841e01bc01c8f851e1e3e3c25d84d925fa1542235c20f0b3216542cb8d590c8e15dc235456b89b23e122adc5990b2634ca2a9c06f041e121c2428f8a8a6b023c57541398e9a04e21dcc5271b2101be03783b908ff3994238c1311b9d024604881de88d716642cb84a709422d44697808f15ad0ee603783b888cf0c64a1a92f88773113c22a83b909aa13c42338dab1baa378431d852e88cf04c473b84671caa04dc1fdc3271cb50ee622a844f24e60ee46d58e6b1d060fec72243b9841e04c49398455089e37b46d883b91ba9119e2cc859501da14d421bc44f1cd50dce235843685571224027406f841e01bc2278dcf067e04dc78b406f80de093e41c8f3e80df20e423385eb0a6221043f1847f1eae01bc7a286491db60b1439187390e5a008c1278471283a0dcc24c82aa8a6305146e7447f9072373c41c868d0a61119e41c8f511d7e21043f1855280df20ec42285990b2a01bca02846708fe18dc1628f4c8aa73d449528531868e3a8a297cebf028a37b2107c52f1bee083c41c8e16841f14bc6fb83471bfa0cfc707820f128a3692107c4e31c621364715820f1c3a14bc6fb855310921f8c19f83471c1e37f47368530841f14bc6fb856b107621142ad84e309b238c41078e2a8ab715ac3c8882b0ab515ae0a28da48ab708346fe852f068e37da2a9c52f1bee083e350820f1c4a0f0ca0c8e3f1c0e17c439b922889771a6c07684ba88e711cc250845e8aa3177c218440188024b2a298c4531c6d14be0988da48a5b120c027444380f601e4221451d9b563a24738814508f2000a269c035007a36aa258c59308be128469c44758b32164c32384bd1aad11ce2ca85970b26350425e8d4488c3165c2c98d4088bf16642ca85971a5e34c425e8d2c88b705146f044439dce50647a244138e6219d2204c5ef27c110069378ebe87d7129c251800d1885042608493b7260a029c1f583568213003405385950b2604221ffd40101ce1e5a1fdcebf08c221021e8c479009d05162cc859702890f0e23c845e87734a943ec87911d7d0ede2cc8cf70b26128467c43619f2a3f142438fca832b331c22a8453032a073c262836120d640ec4c1855709ce41bc967902c86c30e341db80d906c2179c2d08bbb23a50ede89c84872289065623983a101b2065489c913b228a01543254195832a0d868e891c90bca0d821d0cff9032a3f021bfc39321750d761ae837f001a313417e8b7886ff0d741bf83a1001a129c62585290d76313a1d0c00d18a203549998403074208641d580c1094e312c2948c4f072a015ca1181af03bd0ece181942287570ddc60143a3801a077a1cfc8cb009d0e2e243804e86ff0d7420184c086e31dbc409435d86e20d7477c800d18450dc61b883550a52129c64643718dc6129c40a435d9a220d54648433b81aa156a195c8af0b1e2ac2152c2e3054a0adc8504255843a0952005c00b078508b6005822c81e7002c07940f7801603da03ec00b00f90c8e0058322819b002c06641d18016074214bc00b052d0c7e00585708633002c305431780160e8a0ddc00b03750c26005830885ab002c16a40d78016035a0bac00b02e90c460058318807f002c01f430780160cea0adc00b02b50c0e005831685eb002c2a942e5801614b209ec00b0279065e0058196844b002c11240a9801602a2153c00b054d0aae005835c853f002c39341e38016078a146c00b0cf504460058110849f002c2a840fd801603f20dec00b06210616005824e82d3002c0de4139a78a12f491e405f801605cc170817b00bd015e02b826d00ae0cc403c804302d2049c1a3834304d604e414685c50822061410d84cd001607b402b81d5062e02ae05586b0851b07b4146821d0cc905a602b807903da084497c8ecb051a09b4101820106860e2c1d9840904d5015e005809503da015c18f862b0cc9015ea1d869d0d3e17ac76892f9012a0a7c00581ed1d963c043d98169034206b418485b9261e080402b429f80160254a1d869d0d3e4be403c83431d960a341d587b307b6093c656878c84ab4cac23a4087810e0952130c2fd18d109560ef82f50d99028636080a08477108499941b180160caa0d3d39522a6260c8f3404f801a0a7c61d8261180208ec06a81a7009e09541c88c1f03620edc013429f85ca08ea130c2ab047703540d3804f04c20e7c0068c0104c203540d3804f053e08ec61c825503be2d340af93330382307c10383770efa208c4058b6b18660c0c61b852518621ae40d78c3c8607002c2b7823e85cb0e540d342ab870e069a12ac255034e0e440d3804f0362) (ReplayFast.packedGroup 6 0xd1401193831611000600280010072378400184e3090612c201cc0010bc619640a28791105622dc2418035028a1e444158431003e01ac77e806f001600e2037c1450f2220ac77e851d067e04dc790406b828a1e4441580051dfa04dc73b833f1e4900e673e833f026e0ef2001c01f1bc2379c0058dda800316642cb85e308f20f0c0018837087e20ac00040098bee001400f8839244613c40964005800a002426a84db007201bc25d806a80130014004806f08fe002442e879d08aa14ba037c85d0f3a001441c8530801300142cc85950b2e500425d84b5096600242da8445107a219c2cb85930a5601bc0458e651caa115474186e507f5022e27e83331e0501be01c806b866620e47814039803e3ac473240058b3216542cb84d9007212d42598005016900e62cc859710ba1e643ce8831087a10fc2d68e78803f007c04580d7041e01bc01c85990b2a165c26c806b096a12cc05ac0090b62141421f406b80de022c06b801f09b2083c01c85990b2e21743cc879d10623a0421e401f818e02d403585a9023e007c096408b818e02d403585a9023e007c045812d9cee04c46f0408b80d6031c24b80b5271a007c037820f0b3213640968e89090e022c2b98d2c825b02d49c6806f041e500c09884871be1047e29b81e10375035e00f8e6b019704c46ea40b5816a031c03585990b2e128417d85531a5a117c09c8d2e816b007c037808d89ce138c73e408b80d616642ca84a11a6101ae2ca859300d6022c5ad85991ac2083c25185351a89022e046806b00de10a42cc8593011634cc2518ad31a9602d42768539096216442c985991a66165c6a08a0d0a4e0bfc6a68bbd08ca18cc1538328816b165c2c98d410b3234cc22394351a9a149c69c85970b2635042cc8d33088e0f7c50684090bd6115a045c20f0116023c0378487011a01ac00f84290b2e164c065863f016a2b8c9c6844705163a247b5853708d251042008add1f1e17ac20440cb841e022c04985990b26128c621408b80d616642c98b530116128c533408b841e01bc2c9806b1696121c2cc8b531262165c5ac808d003e00e4214841901160a2c9c684470a6e3a247c28f6b28820ffc02a8df0816b16642c98b531a66023c56c408d8b32164c05a8d330b26023405a820f00d6128c1e740b5816a0bec2a9408d811a128c035801f00de083c2cc859316a634cc0658485020a39f2046c06b041e164c04640cb803e01bc21485990b2611d427f8d56811b0f4c61b406b811a01ac2a9804e80d7007c04681910b2a164c2f887390cee01ac324934102b102369c6801f00de083c2ca8593011a3514a0884871d123dac065858509ce35d2065d4110b2616542cb8d7f0a9a1d1c3a185871b2613542769263286a1c642008cc10ff23642046c08d018f0a2c027408d8afa15ec046854d0b26125c29b8cdf003e01bc21487490e8e1d0c2c98e891ed651042008d771af61a4c4508718811b007c0378429041e16642ca85931ac202346998487018e14dc2bd857d1aae3684a208e88818f16642c985951ac2053c00f8221095102362ca85930b32358400f806f041e34cc23d80b51ce215ec2738d56803f047c14582c10d420a84267812d011a047c2cc85931a66007c06393130356032c35084cf0ebe2fca065c1ad0b32164c6998447093d031e0468593025a047c00f933b19b20a8469c81030e8e06740cc87431a9e0edc00f808d0b2628342cc8d33025a047c9a087590196031c24f40cb85821a8415084cf011a16642c984471a65007e0468593141a166469982a1003e164406382c10d420a84267808d0b32164c6998a0d003e164408f81750a16127c21986bf0525031e06580c705c1007e160812d011a164c50685991a661a8408f820f0e5e1c1c1dc80d7003e0f3c61b43b98d8a10ca160c2a1025a023408f81030b26118469c83b905821c942a581ab0b2616641fc8d328583040c08f808d025a164c1508d390772166469984610b22111c16043b9a6ae164c66c8747033a06643a18e0d0c22353c1dbc56f16950a86096808d023e165c2c984fb09ea02d42a185450eae06ac9e28d4082b302d46a2412d8b2a164c046811f05163512046c4a1023e023427d80b50b32165c09681211a5d04b608f808d09f602d42cc85951a6102d6037820f08f612147b9408d823e01bc10785990b2a1284253828b1a622b44096933b016a3b545a182a1068a0d1c0468158825b166469685951a621d1c0ce83450aea15dc69a812d16850a2e037820f08f6121c2428f7b271a3dca0acc2431d3d04b619f83c7258a0eda05ac0b518f5047e1dc84a105f60ee41a28347025a4e4c08f412d8b3216546e9828b1881047e17d83b9067e0d14962812d0666166416d815908d6499408f8d01095632f41bb8f10823f0ccc1a2815905f60ee416d833f258a040c3a38599033a06643a1811f166e34246658494823f0ee41a2811f05f6154c16d85991a6a047c17d85530e8e16640ce83c7168511ae3a38599033a165c6aa8b511a060f1c6af43b9823e0bec2a985990b260ee469943bd89c63caa1dcc499023e0bec2a9812d00de10a41dc93890a820a4c0de857e8773125c08f82fb0aa6118409685950b261444a1a85130eae06ac2a383b91ae904b608f82fb0aa616542c984f5025a04e41de84970a22144c3ab81ab0a8e35121dec11f05f6)) (q (ReplayFast.packedGroup 6 0x32c33a4119911a2f0207dc00d05a2435206dc3d121b1034e2f1842f0862021626a808521aa121c23c8483205a436486e800b082d021693985f7214a488c2f2902d1f5a0adc033c44f08aa435c12890de8007000c0a28085001a523c03380d3082a021400682ff28c9034e0018355010a0034a478067010a00341738bf5015b14a45fc40858c82000a033c067001a2e02033c00300ce0f6c0068003029e4b0c34b40678006003403381df001a053c6338b9f0f165202033c00d010a2a6c001814f00ce003454d940700060354056924905ae4b940bf92b9258609c41138c450162034a056c003001a02b434b80d3801a30640a092c3077e003454d81c3009e023c06d87b10e064cbc91f4085801a529c0068003029e511a002d3f505a9000e9fb84a7000a000c0068cdb0d2d000e9fb809501a60af406780fb074a0774001835d0d724fdc07d8b67010a113c56683a503ba001400684eb01a614f4164942303be02541ba92ab02c206bc15440fba7ee025429e80fb05ca3b2a07dd3f701aa13ac069853d01be021422680fb031d02169fb809509d6087c9fb853d003e03540b181b10ca6021408c8eca810b4fdc04a81630dda03540d884eb01a614f41648159003e508c22a808502e604649fb84eb01a614f4164942302b2021c972817582ee013a0b9c0d50362007c256408581aa4d7c1d7808507de065c1cf4163801a4fdc04a8399094e114c16f4161801a098461741598d1614f20aac24904a642920a7c231028b0e4c04a4139810e0554780830d050e4dca07bc5cd035606cc18a80f7050e0eea096c687059d04a6006806e823f1c94397818482131a2c9994107820e136c2739014820f3ec426c8fb4818f13549e284ed086211bc0c588350f7e031a07acfa71f2a0ad47ce407780ee207a079d0292166120485640ed801a06440b040d7826608aa063c1070262031a065c06b014d031e0728162816b010499a822f23de18e4015408d86be0d9c131408b88aa09a200cc2bd00321082035c6c700d5000600081f480f300049ce407780021e7a03ac001110901be0df861c80d71aec998837a80bf49cc327405b801a1b1c35d8304807302543198380803f006400681d280130cf41354005801a2dfc63082fd1851000e00680050006149454c8c6105fa0b9c614835517e9001626a800d072a0c12001c52516fd000600080030012114c6f640038006001427381310266371419e81fd1b6100060008dd5001304c4001400580060004065844f08e2000e0008003000a10dc73240058006007c002817b0072007c0bd883900b50016001801f0b2a002403d807700f200e40c08183013a00142a2834710723a8c2218f451dce3cdc424829b0fe62a5c62e82ed116900e600f807900f6010445e805f09fa0ccc1a383451e923d147738f031d46093479b4009801200e4227805b803e010402f8f4906660cfc781805b1e2d017e27a8be480b7002400f804101da1a6c25d8863100a0c3c1a680f300c23b2201cc009003e0604011805e8013000412740058d4213d42678001003e0a34285824e8007000400f80050d42000c02084f5099e00e402d8009051a01ac2858f3903022f92004c01f09ea1a8426780090c7e010402d8e4317ca16ac02f874f161101ae00f84f50d42133c1a380010b3201ec03c8333051a142c7218ea91e123d947768f5d08ee0d6202dc1d917c900e600f84f50d42133c004805b0072068c28a405b803e13d435084cf001218fc07a93890082000403a85cf005611d402d84e31c863d9201cc01f09ea1a842678009008200e403b8173014500e600f84f50d42133c1a380410002164c0b481d10252142c1a78e4308463aa47b281811dda138c79c829b1895002607a804117ca15540b9817b0616109c094816880070014000801f1cd6000c06f80dd01fa129c00484d5011a0fc43d2853b0a160892004c4a308ea5042001c005003e36ac01c82bb1d1201ac2a684ed0012000a035c01f00720aec74484a1000a023473e848308bd00e60008e6b003e504401c8e89063a029c3838674807300047359411000a16642c980390c8e11d425e84e3000611e46994039800239ac2cb8593092e111c73884791a8100263a088430785001600280011cd600242298e82801300146d58e7709b2002409b8e5a80132324415885b09760c9c72a4005800a002409b8001067e114c78e4005801204dc002833f1e5d001600280099bc213641a38db1041a20ac42d84bb066636fa002c005026e1c7c1a3833f1d31001600f84d509b2138c7bf818314e1000600080091ab9000600080051be216642c983eb00123d5c0a28791105620ec422801f00723deca0c8efb288613340208ebb0c2a3a2201cc01f299201040988e88800b001400f82fb0d164e3417a8675021216642ca85930946129c3238d61097a4d0464b4005800200147c28de1028a20ec42282fb1ede50643458ef48007007c738800b1cf9000600480050002000c7a48dcf09ea00e2001c4d5000a178c0018483085620ac3c8847308b5000e26a80050006134c218882b0f2205146f084ed1bcd000e27d84f51efd00060048005003e00047a48dcf00063d34721803982623992001c009003e051441d8845088600147a486590a9a013c098847d1cca3d1493a86a10bd610e400f8041099e4e242a081bd282a) (ReplayFast.packedGroup 6 0x2d345ff8c0d02b619941368283068e0d0c5fe83c5046901ce1ca800280e3003406a8003005214a42538c0680cf03541ab82d70046129407c858101dd015e5ff8301181100de3b7865d033d00861748ed2803b023c048400f801a003c00e93210462153c22a8015805e07e409889831ff1003e26a801d0c1a08bc2a78021002a00dc0f585eb001e173408081a1035a1ddc14792490ea21abc35985b9252a08da007c4d5002a08a400e800f09aa4c84118854f082e03fc319819524c250ea007d3e500ae17ac306801d045e030499082310a9e00dc88a8101001e065202bc01d2642153c306822f00e217ac26a81eb00ce01cc07f86a10476363402b407380e2105a033c02f00ce0cd41ad84de80cf030403380fc80e3135400a822880cf07542db4037806e097428740378cda00e422a85eb259208c43368037005e01747e087ab1ff10176098802e806f19b404a80370c660974078805d0cda06cc0d1860d03d6114c03380b706160c22033c42300ce4ae419d4067801a07ac06a80b5059d00de12e82310cda06cc0d180e1032a01a4033402d8d8201c401b844f00d200b40428083016613d4276800703163b5419c866f006201ca059c085005a01c401b845324c602cc27d80070c820ce4a0b802e816703ec19f8069006e113c04184a724c63b5409083ad009d020e01684a700e200dc22780db094201a426a92bf0106345c94e81e1064605a43c585a70256142c07d8345067e04840594085806e036c2508103010a4afc0418d1703c20c8c0b485a70a1603ea042c037089e01a40278085026204cc2cf80d6810b02140278037089e00b42538069067202e42c080a6810b00dc2278069010a013a059c1b90cbd0216081841a805b0efc96180d3077e00dc253863f00e2112422586c7005a029c36486b5064e0cfc18681fb010900b601680d3006e01c422780db094201a426a8581073208c4089849d009e026e0c5809b02621bc2016c0d3077e01c401b844f00d2112c25084530f46129c31f86c701b604ac36f926309ea13b476a80b302ba063424e814b029a12dc064802d03160c9c09880c704f902ce93184ed0b561d3476a84f501a60efc01b84a700e2112c36380a7010e07ec19382810165034e01b8453070201c62538071067a4ae2038c3430bf200dc22480db094201a4069846d00e201fa069c5f903d200dc225806901a6133402181b5005601c414640d38d8e0cc42fc81e9006e112422580d301d2160435a830d0a1e080404240e9806e113c034839e81a700dc227806902e901fe440808308de345c03f8168810b021c09c8383119a1ddc3264071868e00dc28580fb09ee043c09281b3067a0d0c962844908961b1c2508069068617e40f480a70a1e118c09c814102e900de36380db094201a425381190c7e06ac07482c50a22160427b87570ebe1b2418c803706860cf433592c500e2195c174835680e3374c263808702e900de07484a70c7e1b2418c85110eae0b1427d858102324cd401b832d01ee029c0fd4037809e03a416284fb09ee036c25080690a0213540a79251253a00dc0698071052240a424390b280e340c485490fb052e188201bc4d50a02168c03484af286a0b1427b84fb08ae04c41b781c900e208c40728361058e00dc80a87e10d361104042414f81d2129c16284fb09ee16040348145814e106a074d33509da3b5457a80690942036c25384f1028a0ce4027812101d105162768ed509ea13c408c81b30356129c2508069031a013c05388cb0283494419d412196e22ac417c88ae8233144c28b84ed0eb5043e2c080fb858a113c27f40e9898a4a741d640db8ae60482069c2a505c642cc14e90c281533ee40b2902480b719d402d8069894e043c03440a580d619d2034c4a7257219d43c187370b561a2c034408583ce14aa034c1a50675019e34584a9260a126a030c5e91f19011626592c907e900be017804521aa018428c90a480c33eb4006804500ce4352022c04521c20184816802f009e11ec2b890d880c301841c08061214a3eb40068155008a4384017898309aa295439b86ef0dd20c1a030c02f008a43842c190d3008617d4074868b0e4203542098151217a00340f187570776018485a82bf0cea2fac035817c80c31d5c390835701be08941b480a8808b000c022838b205a09b4030807b01b5018606d838b205a010c0228e7b0ac63eb486f80d3105a1e541358bc121ae125c3a98061253a0c54264833102a501162b18fad071640b402780850b164294069882b106a20043d4845321ae0154950823104ba01a485a80cf047a133485e402f80e603ec022902d08aa3eb4227927321be00bc06c90d704ae0f6428180a481f7011481690dd21aa1214027407380063eb48528045205a437432780fb090a4352033c45500ce178486f4045a1ba011486a8073008a435486e867500d6013c053847709464edc86c40738a5a4382022d0dd008a43647d6845521be0144870931d0d1642f43218073001a046442087f30fc609fc92390a5249e0cc41ce90c48233113c86b8fad1ae6029627890da80a311f4027404588aa437c227807b21ae0114724846f21c2123c7d68ca90f220462022c07b008a02947d68141089e435c22a90df008a033c25184a7276e4a6c00690e10b7a01443488373214a188c53741418ba218fc251929a8197))) (q (q (ReplayFast.packedGroup 6 0x8c012805b09aa0134022823104be00b419384b900c60cfc35a86c7085a194c22a8453094e1e3409e809b09da16346b5851280c70e1c022c04d0de60ce401185eb07320c9c01680df008a06ac1f98b66809b0cf4031802d009a18b419c805b001a009c2f586f30c02514c19384d5009e009436380b7010e01dc22887d1094e21f203bc077034d018e016804d0c5a0ce402d800d0bd61bcc3009453064e135401180250356124c22a84a70d8e021c36e86e1034d01362f586f30c02514c19380d1073100b62f586f30c02003400b8357004e1a3c06a852105ae069401692dc804b0cfc19c80250816008c193833d0de617ac22a804d00c618d406f80b903120e62031c33d067e1154012804d08a60ce41c4840b03221bcc2f5825f00d60034031862904ee1b42012c0db072203c403585eb0de600943148453067203d425494330b4e03aa07cc55f00da0c042b08e7f0cba146c57440eb8de603aa07ac023013a027c3db800d05e5009606d839104be0ce4011833f1ca203e403180f1004a0754609830a804b03e425481d9004a38ec1ab40f18946128400b40db88aa0cfc19c86f30bd618d406d81d9266251841088581005a189206dc6f31b5e17ac22983390046036c04e809f09d2107206dc6f31b5e17ac303863508a60ce419f83270952036c078831f0c5212bc20e40f1804639445e880df073103ae05380d500d60c42034c4ed0015019603280eb001a000c11884550741019603480eb001a3f040018231200a11547fc838d090611e47cd90011ffa3b3403240eb800601a4802825d001a009c027865d08aa3fe41c684791f363ff4021834300f61eb499480eb00d6011a034c069000503be1c9809502761e241c9812881b706b491940918122000a034c633042e01a41bd40b18e96009a042c3e925890206006837880ef197402340758d2201b6006802680cf0264027405380da08d2013c0ef18c2009c001838700a6319c37d92b90006199c253835680a7009c0778c6100060e3c0cd4027804e0204001839518ce149c3638c4c804f020419c808501de318403b81d9000602041ca8c67016230ac03a8c09004a014c013820700cd009619f802480ef3024001808102360e5463380b118560dd41fb80ef18c2077c2938c4d0a42315c2538077153502c603a80ef1daa318203ac08101de318403a8581189a000c1ca935480eb0204634837518120fdc0778c610006077c06d8c2b0db202c43b983e51536207c0148bf7072a319c3678527004e3134161857300ea1bf462e40db81660202058c1df1812020408d837507ee03bc630800318560e5463385270a42313403b8c568103302408d80ef18c24ae461583770102077c1fb8085153603c403b8c570a4203d203bc1c50d8e036c2508c6918ba31141f28143016201da078c0ef18c24ae46158c0906ee02040ef8c4d020a00bc0098be5022e03c462685270a1204d4633408581de529a040c0ef18c2129c0778c6125720d5c6158c0906ee072c0358c690ee6076406a808518ce149c62685810226009460c8053080e009c40f820710220b4c5e2826f01024b949a486530a923172042c0ef18c22f5c042823f0a1103d63608c6681df149462685a30d821a5a029c40300a6306403583c518d1023e0e1808f00e103a6118800281bf36bc1a540d38bae034a06bc2cf02160c12069cfa30b4a4092064c02b04360ea2063c4832765024604882ac8023004411140b9835602e2060c0330b39020604082448173052c0a440b780460e0a049c01d153a024c53540b58aca2f32041c0f505720adc159901080e319741b840659306139c0174013822a004a023c00d0db5005e041835680270cfc0098017008e00a4260852500c9011e00b8047000609b400980710c6614a434740178006011c1318013094e0d5c10c8003008e09b40098231001a01043198069115e0652009c047000602cc136863301664ae4009800d002e004430f40b38722000a00ac00d18ce1a3c6168015292902ae00a80648123000c1c880838052000c04183950d1d020e014852900e1015e0068057151101c600686788053129c0148015001a4962014c0d52666000c0af821d0792005425380290f021ae4094402985ca14ca00ac355010601c400180d502be087410d820700520034457801504be0cfc19c84a7012202ac2948c2905de009a055c00d03be31ac61681af18c5024606083c903aa0ecca11809f0155005606a80030052057c04184a70f1a0034457821b266604241e484a3009e494400a81a301be073c32785fb089e012c16784d70dae0a5200ac0d52666000c014815f0106129c00688af043603041e492390846024401780030462035400681df031e104408280148123003418182ce81071b0404140858c66000a041c00301060e54319836281070af41ae80d50212020c253800d0562077c0828591221a149466f4083800603540609423013e3d3c060815f04360f241d9821d0c661ac2039c65d0ab901c600180d500520034039807118162d3404184a70b75020e06a8003005200340388c0b0d76003406a80030052303404181df00e2302c999826f02be08741e48817055e2ff2041c0d5000600a4006815f043603041e483b30a3e3012039c00d01aa000c014807118161aec1e480d5000600a40af9333043a00340388c0b00e6) (ReplayFast.packedGroup 6 0x3ffc7e08ff91e7a155a029d003012e09ac309403d8cb2166c02740359f360aac800402d8ad24c8c43c889d0ee21bfc38e401d804e077c08280b906ea00b401a877d0a4e20943e5801d00a500b605c802d0d76506a016c1df0ada0dd43be8527104a1f2c0b786bb012500760ef81050ada02e41ba80350efa209428d87cb02de05ac049801d005a00f43698713014e10ec3c380a0806b00ec02d809f006a420419b903680a7077c082856d017205bc068930d003a014a068cc0f020a4c2a067c0230ba9006e01180648023006c008407f8c9201fa066c255008d02fe1df80be815702ac00140b781de308a000c0010af1005600a80b68163000405840918002024200bc001002d032e00a80d68193005406440c3802a0b3202bc00100ad024e0008092818300042d940bf802a04e205ec001065502ee000833a8173000463e40598002016205ac0011c2502be00085148157000429140a780020e12052c00109dd028e00a8320814300041e9409f8002143204ec00107a9026600084cc810700040c9407d8002510a03cc00106ad01de000868e80e70004549407180024862031c0150409018600080a280570054015405380022a2a023c015061901160008a86807f0004554403d80022a5a016c0011529009600084a8802b000431f40078abe0004003830100d9001e0128560800b001402d9010800b001c00f85dd002a401c0028f9d0d2200b47e1824b254a1f6c3ca844f0bfa4022016c04f002a401c0028f9d091249cc27b900c802b00147ce804f090a121c23d900d202215c48054005800e007c000802d1f860054808800d04960014806804f007a401c13984790fc2402c419839b0c06083201ec03f000b00548088007003e1a440168fc30496003401e9007000609b4227833f000a402201ec0150a5a4042016c02d009e00f4805847908fa401c01fcebd201900f60218001299100b600a9010800f008c01f8455200e00f47e180011fee091c3d58007001a260c2718333201a00b4053403f9f3a1154803803d1f86016c8088083090e090a01ec50f00da0cf4000825d0402003401e92c304261fd4058403d81aa3f4c19e8ff70002250c1d4812300a6015c197834d1fcd00ee00080a6806b19849d8401f80b647ec00f80351072001c098900e803f000483f803b02da007c83f403b80b6019c8fd40358716479200fc01f23c900a6000816c803f0004027801f090647dc04c807b281e001c01e85e300d247cc07384e1086220d43f1922d0146403c02180c122a1007e8fd80158002032a002c1b7000d0006001800100520012000d289000100160028633094e0c943638000800b005419e8001094602bc36386bb06620d1c3529265005200049eb80050b920a640174015815e00a411c4001800600541c89449077e51bc3a7876b03b63b941aa8ba9000a129c006802703be007c2ac8c1717ea319463186ff0cfe070401a8c43017600046038079117200346328cdf009e0f8c993403583b6030c070804f011201c200fc0150722001400681df038e013c2b3802728920efc0ed8ba9003e1864022865d016a1d148d1401f868609b200ac005015e129c579800d0156011c013802903be4db42b48877109e21ac2518061009e19f416c865d0f6a17040a3861908ae10e41e6849108b20034014802705d614a45f4801501424cea002c01f000a03a42538391255e109200fc06b00c600142928076800b00142d7806b0cea003401a809f013a00fc074801f03aa01cc01d88af0aba05c4170829f04f101ce04e809f00d619d41da822502e2157201fc02700d603a42538289007e049c3f893e30cba090201fc5c70cba16fa01ac0e9000a01ac33a800d003e009c2d79423017a02fc170804700e6013a00fcbef12810016006807d013a027c2d7801f01ba02940358047004e00a4027865d094e02ac2b291db007e0c5404481cd0bb221e4426848b000a46340f29005015e474401a8179000603a40ea80cf0946018433e91a31d8218648bc826d08ba4c6414f846323a6038c10a407d8b5e01ac06683bf07c2009c25380ab008e013c0e68669016a1bfc607400580fa07b40ea84a700d616bc014800507c2053406686eb044a027c1eb93a30fbe0c4c07b81bd0f1a04f203ec00304d609b4100802903da075400283e1029a033414f80dd0dd60c0c1b2807c815f03442fb844f08aa129c19e800d0006013c13380b924462d9c05740b983d6003401380d5000617dc22784a7086a13c405c82cf0d720a9c1cb80ab008e1be40e68232815f02bc18240d18bee113c22a84a70702174c0f4927300961b04278841d0173144c1168b66816f141c0ab40478052011a057cacd0c39026e2688194810f1354006800307220e541828527094e1a3a03bc003072a0e4401484c10d8e00542948063894e02aa030c00d09190136262811d0c92000c0308672808b14a4635402d830e060c1a440258a36149c573402381661bcc2f5804d005a009419f94150046129c22a804f00b603e2012c33f009a016c19c82db00461bcc25084a708aa013c01280630fad008e2f586f3009a009425384a108a61154016804f0672008c02d804505b60cfc34a806385d20512026c453005a0ce401186f30bd6183c99a839904be011402684a927560c92026c0af06490116a0a8466805b1bcc19e804f0672)) (q (ReplayFast.packedGroup 6 0xc00683e9001e001c1c99156800f003400183e9001e001c8ab400f8122000c00683bf07b60f9c0ef800b000a0d14167866f001300242948de48017000c1c98007800600343c480950d8201ba002c00d00da306c0168c628007000c00580230016005c00380c1067a016c0068027009e197419f80050262003a005c00b004a01dc01a80d50022149c318805b001201cc009810d008e00dc019802901564c3c04d401181aa00d42e4801f0156048c0108011036600741b5846301190096021800b804a0e04005834700790096012800d004e1b0401c841f047e02740188301005500e6360800d006a00e401885250b75006e00d803e808f032401f4045819a00fa008c011007d0016002812e8083084c01f403b85ba00fa01cc27b007d00de104803e806b0af403c4033875200fa017c8a7007d00a68f7803e80434e6c01f401d818a00fa00cc285007d005610e803e801f00147e54009809a00ba002c0030012001400c800b03e209b4131804300760e9c00f400980b6001400a81f104c6006400580430042005431880050086006422a800d009e0d4c06980090c52003c27d8304801f005422a80190462003c00e4021a572007a00ec01508aa0014022401980b600640108041003a02bc03e81b30175008600281f104da010c31881370135007e03c82190b910066002803c802b07c413680058462001404382c6800b0054002805b20360cfc09890fa802b00341c88027009e197400b80070181003e08382c6800b07c422a8267000a012419b8103040e00341c38395072201e4013807700ae005c10e821b2812001c40480c1113a149c03984f3022613e405186c9002a02e40ef804f07ba02fc01b83ed1829001622a805b0462003c019801f204e3fd47dc85e100423af419c8005204a02a400c4021806a007e01984550bca01d47db803906723af400f80290042408a01cc00f08aa3fcc07285e51f4a0ce400f808703fd00ce22a805b0072443c02d8039001a08c401981f70fb61e543ec87910bc2186c0988046807300e422a80750052019a01cc039006b0ce402d8391006a03b2023c44f21fd00d627b8034807301d422a83c103de036402a8258804308c415a81a90fba2264007871724a63ecc7f6816500331394747400f80060c9c023800d00420cb40f88263043a086419985eb00324b849c8800f009607c40068039115d012e95c87f504ca0b3a023c00303e20c9c13640198636011c00c828309864dca010c00300420e4403c4021865a01e43fa8020808b4acc00581331f6100fe074804b008a014401f83db1acd0136098800a808b011402c803f07b60132028c04500b10136022805901d2012c1a8805300a101162018078807f00fc0268045000e0142022c053007e0dfc026403f801a017c01f8bf503ae03a402588bf00a500fe1d1805d00be01b4022803f011e3222022c3cb005a011202fc0e90d32012a02ec00d17d101660068bea80a700340564051801a2fd2026c00d17f5012e0068b6c808718cc04a403d826e0172018c3ab016d007601d833f0b5d001e003833f000e00c41a380b50e764b14001805b001a1b1403c82630d7608644578042800f001c99886c7007a00749618034803b0efc1f4800d003a013a01ec6c7157601ca003c6c7000e017c04a40078d8e1aec01e8085000d00f601e8085006215d43639331009e012ca2786bb0e6e2dc404080a5007622bc33084e72119012e00487370076073a01ed3310d8e00c4042804b0e7600bc00486bb0e6e15d4027803d24e63af40798349027e1aa402f88c724c60ff201ec031009e4cc400487370079012e004873708aa013c01ec03b080900c601e803100b61e0c39f82db2662128401d92bf073d00f6018805b0d8a1e0c39f806303e60b6c0018d670d761b1c18b84af000d00c602d8339009600f4363933107d21aec018832d06d9012e01e86c72662013c01d804d24e6022a01ec6c7266200f435d83e9000600c4998803b0d8a0d0c021c09b04d900c601d808106fa2dc401888af017a15b417b403d800608641f48078806b021c039402b8a363092012c00d115e09ec03c4021801a01e495c80b08013002401080cf04ce000a004c73b0012494401285752586078405d4009804200ac08f80350c12002400140358bf201ac397802b0222011c23484a11a550086397802b023e1c9416586c50d8e030c03580350aea16a4250802106d201fa01ac589004900ae24c8caf0aea009200dc27504b61a0a005c01b00163fe401e8fc100563ffc9079001006a01447fe403580163fe401a80291f3500ae01a8f9b007a3f040058ff901323f6422a90030bba3af41a19001000a1c5c15183b1005500d6044800b1ff200f47e0804b1eaa00d201ec00b1ff2115432c81f100863cf401e404380163fe4105808305e100f6032900300163fe441c802f089e3fec34881b6805700a47fe400b8016006e02d90048017006c015900100160d1c7e08071000a0ad40b3802b09c64002015c01b00163b341e88ffc803710a401e400b885200f4017804f08f2120c7fe900100361354270800b1ffd006e21480690036013c23c8ffd00f6010c241900100b200ac071806102ba158c01785e31165006e00d805280e3013c2418071200101a6006803d1f823fe40178069018e4002034cff90036013c23c8ffd00d2) (q (ReplayFast.packedGroup 2 0x804101800f067a0014206840f0342068c3a787510022006c020801500760b3c18280cb097e00640224005800600340078007067a16bc0ef83db06820014008802f00110046176806c800b003400283cb1835003e0018007067a0d0c3fa4007800602cc001800d000e0254207874f081a068c3fa812c800f) (ReplayFast.packedGroup 1 0xc05980012572000a000c00d000a002c0004005800e0cf404a800d0006003c003833d2176455c001800d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32402 : (runProg 6 (evenMask 217) (s32402,get4 s32402 0) p32402).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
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
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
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
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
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
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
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
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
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
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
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
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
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
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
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
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h12 h24 h44 h68 h86 h88 h90 h100 h102 h104 h108 h120 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have u76 := (R u12 Z565 12)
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
  have good : Claims4 f s32402 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3557,(R Z6825 u68 68),(R u1 Z3 1)⟩,⟨(R u90 Z904 90),(R Z4594 u102 102),Z7742,(R u90 Z904 90)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5343 u86 86) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2597 49),Z6038,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3763,Z6990,(R u65 Z237 65)⟩,⟨Z1063,(R Z4781 u120 120),Z1063,Z1063⟩,⟨Z1934,Z5460,Z1934,Z1934⟩,⟨(R u63 Z2826 63),Z6158,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z455,(R Z4038 u120 120),Z7148,Z455⟩,⟨(R u24 Z1202 24),(R Z5064 u102 102),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2189,Z5725,Z2189,Z2189⟩,⟨(R u63 Z3140 63),Z6410,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z714,(R (R Z4302 u86 86) u120 120),Z7351,Z714⟩,⟨(R u12 Z1413 12),(R (R Z5205 u86 86) u120 120),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2387,(R Z5854 u120 120),Z2387,Z2387⟩,⟨(R u127 Z3291 127),Z6660,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3615,(R Z6861 u68 68),(R u65 Z28 65)⟩,⟨Z952,(R Z4640 u120 120),Z952,Z952⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5365 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2670 u36 36),Z6069,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R Z294 u86 86),Z3827,Z7038,(R Z294 u86 86)⟩,⟨Z1084,Z4800,Z1084,Z1084⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5504,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6194,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4156 u102 102),Z7191,(R u15 Z531 15)⟩,⟨(R u90 Z1315 90),Z5116,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z5747 u120 120),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R Z3203 u58 58),Z6463,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u79 Z742 79),Z4348,Z7466,(R u79 Z742 79)⟩,⟨Z1464,Z5245,Z1464,Z1464⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5891,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3351,(R Z6723 u68 68),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,Z6909,(R u65 Z66 65)⟩,⟨Z978,Z4692,Z978,Z978⟩,⟨(R Z1788 u36 36),(R Z5392 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2718 49),Z6096,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3878,Z7078,(R u79 Z334 79)⟩,⟨(R u24 Z1135 24),(R Z4850 u102 102),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2113,Z5643,Z2113,Z2113⟩,⟨(R u122 (R u90 Z3007 90) 122),Z6246,(R u122 (R u90 Z3007 90) 122),(R u122 (R u90 Z3007 90) 122)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4190 u86 86),Z7234,(R u15 Z621 15)⟩,⟨(R u90 Z1331 90),Z5147,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2338,(R Z5803 u102 102),Z2338,Z2338⟩,⟨(R u63 Z3232 63),Z6536,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z4460 u120 120),Z7635,(R u15 (R u12 Z759 12) 15)⟩,⟨Z1502,(R Z5283 u102 102),Z1502,Z1502⟩,⟨(R u113 Z2528 113),(R Z5980 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3433,(R Z6752 u68 68),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3704,Z6944,(R u65 Z130 65)⟩,⟨Z1011,(R Z4752 u86 86),Z1011,Z1011⟩,⟨Z1893,(R (R Z5412 u86 86) u120 120),Z1893,Z1893⟩,⟨Z2769,Z6128,Z2769,Z2769⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3990,Z7116,(R (R Z400 u68 68) u88 88)⟩,⟨(R u24 Z1186 24),Z4887,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2145,Z5692,Z2145,Z2145⟩,⟨Z3068,Z6302,Z3068,Z3068⟩⟩,⟨⟨Z688,(R Z4266 u86 86),Z7268,Z688⟩,⟨Z1375,(R Z5187 u120 120),Z1375,Z1375⟩,⟨Z2360,Z5828,Z2360,Z2360⟩,⟨(R u127 Z3258 127),Z6578,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4518 u102 102),Z7691,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u90 Z1532 90),(R Z5310 u120 120),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2545 49),(R Z6007 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3495,(R Z6789 u68 68),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3574,(R Z6830 u68 68),(R u1 Z9 1)⟩,⟨Z922,(R Z4602 u102 102),Z7757,Z922⟩,⟨Z1644,(R (R Z5349 u86 86) u120 120),Z1644,Z1644⟩,⟨(R u113 Z2622 113),Z6050,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z247,Z3773,Z6997,Z247⟩,⟨(R Z1070 u86 86),(R Z4786 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1944,(R Z5477 u102 102),Z1944,Z1944⟩,⟨(R u127 Z2850 127),Z6163,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4048,Z7161,(R u90 Z491 90)⟩,⟨Z1235,Z5071,Z1235,Z1235⟩,⟨Z2229,Z5731,Z2229,Z2229⟩,⟨(R u127 Z3154 127),Z6415,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z718,(R Z4308 u86 86),Z7413,Z718⟩,⟨(R u90 Z1424 90),Z5211,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2396 u102 102),Z5858,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3297 127),Z6692,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,Z6884,(R u65 Z32 65)⟩,⟨Z965,Z4656,Z965,Z965⟩,⟨Z1712,(R Z5369 u86 86),Z1712,Z1712⟩,⟨(R u100 Z2681 100),Z6078,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3831,Z7043,(R (R Z298 u86 86) u102 102)⟩,⟨(R u24 Z1088 24),Z4809,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),Z5591,(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,⟨(R u113 Z2958 113),Z6199,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4164,Z7196,(R u79 Z556 79)⟩,⟨(R u90 Z1319 90),(R Z5129 u102 102),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z5751 u120 120),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3212,Z6478,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z746 79),(R Z4358 u120 120),Z7567,(R u79 Z746 79)⟩,⟨Z1471,Z5256,Z1471,Z1471⟩,⟨(R u104 Z2495 104),(R Z5958 u68 68),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3359,(R Z6731 u68 68),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3670,Z6917,(R u65 Z70 65)⟩,⟨(R u24 Z982 24),Z4708,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u100 Z1799 100),(R Z5397 u86 86),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2732 113),Z6106,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3882,Z7098,(R u79 Z343 79)⟩,⟨Z1167,Z4855,Z1167,Z1167⟩,⟨Z2122,(R Z5654 u102 102),Z2122,Z2122⟩,⟨(R u122 (R u90 Z3011 90) 122),Z6255,(R u122 (R u90 Z3011 90) 122),(R u122 (R u90 Z3011 90) 122)⟩⟩,⟨⟨(R u79 Z645 79),Z4204,Z7239,(R u79 Z645 79)⟩,⟨(R u90 Z1335 90),(R Z5160 u102 102),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2345,(R Z5810 u102 102),Z2345,Z2345⟩,⟨(R u63 Z3244 63),Z6547,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R Z4478 u102 102),Z7643,(R u15 (R u12 Z763 12) 15)⟩,⟨Z1509,Z5292,Z1509,Z1509⟩,⟨(R u113 Z2532 113),(R Z5986 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3455,(R Z6761 u68 68),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3730,Z6971,(R Z164 u36 36)⟩,⟨(R Z1020 u68 68),(R Z4765 u120 120),(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨Z1911,(R (R Z5416 u86 86) u120 120),Z1911,Z1911⟩,⟨Z2777,Z6134,Z2777,Z2777⟩⟩,⟨⟨(R u1 Z421 1),Z4004,Z7122,(R u1 Z421 1)⟩,⟨(R u24 Z1190 24),Z4893,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2154,Z5700,Z2154,Z2154⟩,⟨(R u122 Z3099 122),Z6312,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨Z693,(R Z4272 u86 86),Z7288,Z693⟩,⟨Z1387,(R Z5191 u120 120),Z1387,Z1387⟩,⟨Z2364,(R Z5835 u120 120),Z2364,Z2364⟩,⟨(R u127 Z3263 127),Z6590,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4528,Z7697,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u90 Z1539 90),(R Z5315 u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2568 113),(R Z6016 u68 68),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3505,(R Z6808 u68 68),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R Z6837 u68 68),(R u65 Z19 65)⟩,⟨Z935,(R (R Z4612 u102 102) u120 120),Z7770,Z935⟩,⟨Z1655,(R (R Z5354 u86 86) u102 102),Z1655,Z1655⟩,⟨(R u113 Z2633 113),Z6056,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z263,Z3795,Z7007,Z263⟩,⟨Z1075,(R Z4791 u86 86),Z1075,Z1075⟩,⟨(R Z1998 u40 40),Z5492,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u24 Z2872 24),Z6174,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z503,(R Z4128 u86 86),Z7176,Z503⟩,⟨(R Z1260 u26 26),(R Z5077 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2236 u108 108),Z5736,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3165 127),Z6451,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z722,Z4320,Z7435,Z722⟩,⟨(R u90 Z1431 90),Z5217,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R Z2400 u102 102),Z5864,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3318,Z6704,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,Z6891,(R u1 Z37 1)⟩,⟨Z970,Z4672,Z970,Z970⟩,⟨(R Z1736 u36 36),(R (R Z5383 u86 86) u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2689 100),Z6087,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u15 Z309 15),Z3860,Z7050,(R u15 Z309 15)⟩,⟨(R u24 Z1092 24),Z4827,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2093,(R Z5605 u120 120),Z2093,Z2093⟩,⟨(R u122 Z2997 122),Z6212,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4173,Z7215,(R u44 (R u12 Z580 12) 44)⟩,⟨(R u122 (R u90 Z1323 90) 122),Z5136,(R u122 (R u90 Z1323 90) 122),(R u122 (R u90 Z1323 90) 122)⟩,⟨Z2317,(R Z5791 u102 102),Z2317,Z2317⟩,⟨Z3217,Z6484,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z750 79),Z4368,Z7582,(R u79 Z750 79)⟩,⟨Z1490,Z5263,Z1490,Z1490⟩,⟨(R u49 Z2511 49),(R Z5963 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3393,(R Z6738 u68 68),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3682,Z6930,(R u1 Z89 1)⟩,⟨Z986,Z4716,Z986,Z986⟩,⟨(R u100 Z1847 100),(R Z5402 u86 86),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2743 113),Z6117,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z354,Z3886,Z7104,Z354⟩,⟨(R Z1176 u88 88),(R Z4868 u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2134,(R Z5660 u120 120),Z2134,Z2134⟩,⟨(R u63 Z3037 63),Z6272,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4220 u102 102),Z7245,(R u79 Z656 79)⟩,⟨Z1355,Z5166,Z1355,Z1355⟩,⟨Z2350,(R (R Z5814 u102 102) u120 120),Z2350,Z2350⟩,⟨(R u127 Z3250 127),Z6559,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4492,Z7650,(R u15 Z767 15)⟩,⟨Z1516,Z5299,Z1516,Z1516⟩,⟨(R u113 Z2536 113),(R Z5992 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3462,(R Z6767 u68 68),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3739,Z6978,(R u1 Z211 1)⟩,⟨Z1025,Z4771,Z1025,Z1025⟩,⟨(R Z1920 u102 102),(R Z5440 u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2801 u86 86) u120 120),Z6139,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4016 u102 102),Z7128,(R u65 Z434 65)⟩,⟨(R u24 Z1194 24),Z4899,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u122 Z2170 122),(R Z5705 u120 120),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u122 Z3110 122),Z6318,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨Z697,(R Z4284 u86 86),Z7322,Z697⟩,⟨Z1392,(R Z5196 u86 86),Z1392,Z1392⟩,⟨Z2368,Z5841,Z2368,Z2368⟩,⟨(R u63 Z3267 63),Z6608,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z864,(R Z4544 u120 120),Z7710,Z864⟩,⟨Z1553,(R Z5320 u86 86),Z1553,Z1553⟩,⟨(R u122 (R u113 Z2572 113) 122),(R Z6023 u68 68),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3524,(R Z6814 u68 68),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3602,(R Z6845 u68 68),(R u65 Z23 65)⟩,⟨Z948,Z4624,Z7813,Z948⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5360 u86 86) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2647,Z6064,Z2647,Z2647⟩⟩,⟨⟨Z271,Z3813,Z7014,Z271⟩,⟨(R u24 Z1080 24),(R Z4795 u86 86),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u104 Z2006 104),Z5497,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2930 49),Z6187,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z512,Z4142,Z7185,Z512⟩,⟨(R u90 Z1267 90),(R (R Z5085 u86 86) u120 120),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2241,(R Z5740 u120 120),Z2241,Z2241⟩,⟨(R Z3198 u58 58),Z6456,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4336 u102 102),Z7450,(R u15 Z730 15)⟩,⟨(R Z1445 u76 76),Z5221,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5870 u120 120),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3324,(R Z6718 u68 68),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,Z6902,(R u1 Z42 1)⟩,⟨Z974,(R Z4682 u120 120),Z974,Z974⟩,⟨Z1765,(R (R (R Z5387 u86 86) u102 102) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2705 49),Z6092,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3873,Z7064,(R u15 Z318 15)⟩,⟨Z1096,Z4838,Z1096,Z1096⟩,⟨Z2108,(R (R Z5622 u102 102) u120 120),Z2108,Z2108⟩,⟨(R u122 Z3003 122),Z6226,(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨(R u12 Z586 12),(R Z4180 u120 120),Z7228,(R u12 Z586 12)⟩,⟨(R u122 (R u90 Z1327 90) 122),Z5141,(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨Z2327,(R Z5798 u102 102),Z2327,Z2327⟩,⟨(R u122 Z3221 122),Z6499,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R u79 Z754 79),Z4442,Z7593,(R u79 Z754 79)⟩,⟨Z1496,Z5267,Z1496,Z1496⟩,⟨(R u49 Z2524 49),(R Z5970 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3412,(R Z6746 u68 68),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3688,Z6937,(R u65 Z126 65)⟩,⟨Z990,(R Z4726 u120 120),Z990,Z990⟩,⟨Z1871,(R Z5406 u86 86),Z1871,Z1871⟩,⟨Z2753,Z6122,Z2753,Z2753⟩⟩,⟨⟨(R u24 Z365 24),Z3982,Z7110,(R u24 Z365 24)⟩,⟨Z1181,Z4879,Z1181,Z1181⟩,⟨(R u44 Z2138 44),(R Z5676 u102 102),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3057 127),Z6283,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4248,Z7254,(R u79 Z660 79)⟩,⟨Z1364,Z5179,Z1364,Z1364⟩,⟨Z2356,Z5823,Z2356,Z2356⟩,⟨(R u127 Z3254 127),Z6564,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4502 u120 120),Z7674,(R u79 Z788 79)⟩,⟨(R Z1525 u26 26),(R Z5304 u120 120),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2540 113),(R Z5998 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3488,(R Z6781 u68 68),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3759,Z6984,(R u65 Z226 65)⟩,⟨Z1044,Z4776,Z1044,Z1044⟩,⟨Z1930,Z5456,Z1930,Z1930⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z6148,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4024,Z7134,(R u65 Z447 65)⟩,⟨(R u24 Z1198 24),Z4903,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2180,(R Z5721 u102 102),Z2180,Z2180⟩,⟨Z3124,Z6336,Z3124,Z3124⟩⟩,⟨⟨Z706,(R Z4296 u86 86),Z7341,Z706⟩,⟨Z1401,(R Z5201 u86 86),Z1401,Z1401⟩,⟨Z2380,Z5848,Z2380,Z2380⟩,⟨(R u63 Z3271 63),Z6620,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z886 u26 26),Z4551,Z7728,(R Z886 u26 26)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5325 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u122 (R u113 Z2576 113) 122),Z6032,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,⟨Z3546,(R Z6819 u68 68),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3559,(R Z6826 u68 68),(R u1 Z4 1)⟩,⟨(R u90 Z905 90),(R Z4596 u102 102),Z7744,(R u90 Z905 90)⟩,⟨Z1606,(R Z5345 u86 86),Z1606,Z1606⟩,⟨(R u49 Z2598 49),Z6040,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3764,Z6992,(R u65 Z238 65)⟩,⟨Z1064,Z4782,Z1064,Z1064⟩,⟨Z1941,(R Z5461 u120 120),Z1941,Z1941⟩,⟨(R u127 Z2846 127),Z6159,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z459,(R Z4040 u120 120),Z7149,Z459⟩,⟨(R u24 Z1203 24),Z5066,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u44 Z2191 44),Z5726,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3151 127),Z6411,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z715,(R (R Z4303 u86 86) u120 120),Z7368,Z715⟩,⟨(R u12 Z1414 12),(R Z5206 u86 86),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2390,Z5855,Z2390,Z2390⟩,⟨(R u127 Z3293 127),Z6664,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3616,(R Z6878 u68 68),(R u65 Z29 65)⟩,⟨Z960,Z4644,Z960,Z960⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5366 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2671 u36 36),Z6070,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R Z295 u102 102),Z3828,Z7040,(R Z295 u102 102)⟩,⟨Z1085,Z4802,Z1085,Z1085⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5506 u120 120),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6195,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u79 Z550 79),Z4158,Z7192,(R u79 Z550 79)⟩,⟨(R u90 Z1316 90),Z5123,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u44 Z2254 44),Z5748,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u122 Z3208 122),Z6470,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u79 Z743 79),Z4352,Z7477,(R u79 Z743 79)⟩,⟨Z1465,Z5247,Z1465,Z1465⟩,⟨Z2454,(R Z5954 u68 68),Z2454,Z2454⟩,⟨Z3352,(R Z6727 u68 68),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3661,Z6911,(R u65 Z67 65)⟩,⟨Z979,Z4696,Z979,Z979⟩,⟨(R Z1789 u36 36),(R Z5393 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2719 49),Z6102,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3879,Z7080,(R u79 Z335 79)⟩,⟨(R u24 Z1136 24),Z4851,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2115,(R Z5647 u120 120),Z2115,Z2115⟩,⟨(R u122 Z3008 122),Z6248,(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4191 u86 86),Z7235,(R u15 Z622 15)⟩,⟨(R u122 (R u90 Z1332 90) 122),(R Z5157 u102 102),(R u122 (R u90 Z1332 90) 122),(R u122 (R u90 Z1332 90) 122)⟩,⟨Z2342,(R Z5805 u102 102),Z2342,Z2342⟩,⟨(R u63 Z3235 63),Z6538,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4464,Z7637,(R u15 Z760 15)⟩,⟨Z1503,(R Z5284 u102 102),Z1503,Z1503⟩,⟨(R u113 Z2529 113),(R Z5982 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3437,(R Z6753 u68 68),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3706,Z6959,(R Z139 u68 68)⟩,⟨(R (R Z1017 u68 68) u88 88),Z4753,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z1894,(R Z5413 u86 86),Z1894,Z1894⟩,⟨Z2773,Z6130,Z2773,Z2773⟩⟩,⟨⟨Z406,Z3992,Z7118,Z406⟩,⟨(R u24 Z1187 24),Z4890,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u44 Z2147 44),Z5694,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3071,Z6306,Z3071,Z3071⟩⟩,⟨⟨Z689,(R Z4268 u86 86),Z7269,Z689⟩,⟨Z1376,Z5188,Z1376,Z1376⟩,⟨Z2361,(R Z5832 u120 120),Z2361,Z2361⟩,⟨(R u127 Z3259 127),Z6580,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4520 u102 102),Z7693,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u90 Z1533 90),(R Z5311 u120 120),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2547 49),(R Z6008 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3496,(R Z6790 u68 68),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3575,(R Z6831 u68 68),(R u1 Z12 1)⟩,⟨Z925,(R Z4604 u102 102),Z7763,Z925⟩,⟨Z1645,(R Z5350 u86 86),Z1645,Z1645⟩,⟨(R u113 Z2623 113),Z6052,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z251,Z3774,Z6998,Z251⟩,⟨(R Z1071 u86 86),(R Z4787 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z1948 u40 40),(R (R Z5478 u102 102) u120 120),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2852 127),Z6164,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z492,Z4122,Z7167,Z492⟩,⟨Z1247,Z5072,Z1247,Z1247⟩,⟨Z2230,Z5732,Z2230,Z2230⟩,⟨(R u127 Z3162 127),Z6418,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z719,(R Z4310 u86 86),Z7423,Z719⟩,⟨Z1425,(R Z5213 u102 102),Z1425,Z1425⟩,⟨Z2397,Z5859,Z2397,Z2397⟩,⟨(R u127 Z3300 127),Z6695,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,Z6886,(R u65 Z34 65)⟩,⟨Z966,Z4660,Z966,Z966⟩,⟨(R Z1733 u36 36),(R (R Z5370 u86 86) u120 120),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2682,Z6079,Z2682,Z2682⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3854,Z7044,(R (R Z299 u86 86) u102 102)⟩,⟨(R u24 Z1089 24),(R Z4810 u120 120),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2083,(R Z5599 u102 102),Z2083,Z2083⟩,⟨(R u122 Z2992 122),Z6200,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u79 Z557 79),Z4166,Z7198,(R u79 Z557 79)⟩,⟨(R u90 Z1320 90),Z5131,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z5752,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3213,Z6479,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z747 79),Z4362,Z7568,(R u79 Z747 79)⟩,⟨Z1478,(R Z5259 u102 102),Z1478,Z1478⟩,⟨(R Z2503 u108 108),(R Z5959 u68 68),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3375,(R Z6735 u68 68),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3671,Z6921,(R u65 Z71 65)⟩,⟨(R u24 Z983 24),(R Z4710 u120 120),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u100 Z1800 100),(R Z5399 u86 86),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2733 113),Z6108,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3883,Z7099,(R u79 Z344 79)⟩,⟨Z1168,(R Z4856 u120 120),Z1168,Z1168⟩,⟨Z2130,Z5655,Z2130,Z2130⟩,⟨(R u122 Z3012 122),Z6256,(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨(R u79 Z646 79),Z4210,Z7240,(R u79 Z646 79)⟩,⟨Z1341,(R Z5161 u102 102),Z1341,Z1341⟩,⟨Z2347,(R (R Z5811 u102 102) u120 120),Z2347,Z2347⟩,⟨(R u63 Z3247 63),Z6548,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z4482,Z7644,(R u15 (R u12 Z764 12) 15)⟩,⟨Z1510,Z5294,Z1510,Z1510⟩,⟨(R u113 Z2533 113),(R Z5988 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3456,(R Z6762 u68 68),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z194,Z3733,Z6972,Z194⟩,⟨(R (R Z1021 u68 68) u88 88),Z4766,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z1917,(R Z5417 u86 86),Z1917,Z1917⟩,⟨Z2778,Z6135,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z424 1),Z4006,Z7124,(R u1 Z424 1)⟩,⟨(R u24 Z1191 24),Z4894,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2167,(R Z5702 u120 120),Z2167,Z2167⟩,⟨(R u122 Z3101 122),Z6314,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨Z694,(R (R Z4278 u86 86) u102 102),Z7290,Z694⟩,⟨Z1388,Z5192,Z1388,Z1388⟩,⟨Z2365,Z5837,Z2365,Z2365⟩,⟨Z3264,Z6595,Z3264,Z3264⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4536,Z7703,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1542,(R Z5316 u86 86),Z1542,Z1542⟩,⟨(R u122 (R u113 Z2569 113) 122),(R Z6018 u68 68),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3517,(R Z6809 u68 68),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R Z6840 u68 68),(R u65 Z20 65)⟩,⟨Z938,(R Z4616 u102 102),Z7774,Z938⟩,⟨(R Z1656 u88 88),(R Z5356 u86 86),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2634 113),Z6060,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z267,Z3799,Z7010,Z267⟩,⟨(R u24 Z1077 24),(R Z4792 u86 86),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z2001 u40 40),Z5494,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2880 u40 40),Z6182,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u90 Z504 90),Z4130,Z7177,(R u90 Z504 90)⟩,⟨(R u90 Z1262 90),(R (R Z5079 u86 86) u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2237 u108 108),Z5737,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3166 127),Z6452,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z723,Z4322,Z7436,Z723⟩,⟨(R u90 Z1433 90),Z5218,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5865,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3319,(R Z6713 u68 68),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,Z6893,(R u1 Z38 1)⟩,⟨(R u24 Z971 24),Z4676,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1737,(R (R Z5384 u86 86) u102 102),Z1737,Z1737⟩,⟨(R u100 Z2693 100),Z6088,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u15 Z314 15),Z3861,Z7051,(R u15 Z314 15)⟩,⟨Z1093,Z4834,Z1093,Z1093⟩,⟨Z2104,Z5606,Z2104,Z2104⟩,⟨(R u122 (R u90 Z2998 90) 122),Z6218,(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4174,Z7216,(R u44 (R u12 Z581 12) 44)⟩,⟨(R u122 (R u90 Z1324 90) 122),Z5137,(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨Z2318,(R Z5792 u102 102),Z2318,Z2318⟩,⟨Z3218,Z6488,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z751 79),Z4428,Z7588,(R u79 Z751 79)⟩,⟨Z1493,Z5264,Z1493,Z1493⟩,⟨(R u49 Z2514 49),(R Z5964 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3395,(R Z6740 u68 68),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3683,Z6934,(R u1 Z91 1)⟩,⟨(R u24 Z987 24),Z4720,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5403 u86 86),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u113 Z2744 113),Z6118,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3915,Z7107,(R u24 Z356 24)⟩,⟨(R Z1177 u88 88),(R Z4872 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2135,Z5661,Z2135,Z2135⟩,⟨(R u127 Z3050 127),Z6278,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4232,Z7246,(R u79 Z657 79)⟩,⟨Z1356,Z5168,Z1356,Z1356⟩,⟨Z2351,(R Z5816 u102 102),Z2351,Z2351⟩,⟨(R u127 Z3251 127),Z6560,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4496,Z7658,(R u15 Z768 15)⟩,⟨Z1520,(R Z5300 u120 120),Z1520,Z1520⟩,⟨(R u113 Z2537 113),(R Z5994 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3463,(R Z6768 u68 68),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3741,Z6980,(R u1 Z213 1)⟩,⟨Z1031,Z4772,Z1031,Z1031⟩,⟨(R Z1922 u102 102),Z5443,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6140,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z437 65),Z4018,Z7129,(R u65 Z437 65)⟩,⟨(R u24 Z1195 24),Z4900,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2171,(R Z5706 u120 120),Z2171,Z2171⟩,⟨(R u122 Z3112 122),Z6320,(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨Z702,(R Z4290 u86 86),Z7332,Z702⟩,⟨Z1393,(R Z5197 u86 86),Z1393,Z1393⟩,⟨Z2375,Z5842,Z2375,Z2375⟩,⟨(R u63 Z3268 63),Z6615,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z876,Z4546,Z7720,Z876⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5322 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2573 113),(R Z6024 u68 68),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3525,(R Z6815 u68 68),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3603,(R Z6846 u68 68),(R u65 Z24 65)⟩,⟨Z949,Z4626,Z7815,Z949⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5361 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2652,Z6066,Z2652,Z2652⟩⟩,⟨⟨Z273,Z3817,Z7025,Z273⟩,⟨Z1081,(R (R Z4796 u86 86) u120 120),Z1081,Z1081⟩,⟨(R u104 Z2007 104),(R Z5500 u120 120),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2932 49),Z6188,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4146,Z7186,(R u15 (R u12 Z518 12) 15)⟩,⟨(R u90 Z1268 90),(R Z5086 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 (R u12 Z2246 12) 44),Z5741,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R Z3199 u58 58),Z6458,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u15 Z732 15),Z4340,Z7451,(R u15 Z732 15)⟩,⟨Z1447,Z5236,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5871,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3325,(R Z6719 u68 68),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,Z6905,(R u1 Z43 1)⟩,⟨(R u24 Z975 24),(R Z4684 u120 120),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1783,(R (R Z5388 u86 86) u102 102),Z1783,Z1783⟩,⟨(R u49 Z2706 49),Z6093,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3874,Z7069,(R u15 Z320 15)⟩,⟨Z1101,Z4845,Z1101,Z1101⟩,⟨Z2109,(R Z5623 u102 102),Z2109,Z2109⟩,⟨(R u122 (R u90 Z3004 90) 122),Z6227,(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨Z618,Z4182,Z7229,Z618⟩,⟨(R u90 Z1328 90),Z5144,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2328,(R Z5800 u102 102),Z2328,Z2328⟩,⟨(R u122 Z3222 122),Z6520,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u79 Z755 79),Z4444,Z7594,(R u79 Z755 79)⟩,⟨Z1497,(R Z5278 u102 102),Z1497,Z1497⟩,⟨(R u113 Z2525 113),(R Z5972 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3417,(R Z6748 u68 68),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3697,Z6940,(R u65 Z127 65)⟩,⟨Z998,(R Z4728 u120 120),Z998,Z998⟩,⟨Z1873,(R Z5408 u86 86),Z1873,Z1873⟩,⟨Z2756,Z6123,Z2756,Z2756⟩⟩,⟨⟨(R Z375 u40 40),Z3984,Z7112,(R Z375 u40 40)⟩,⟨(R u24 Z1183 24),Z4883,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u44 Z2140 44),(R Z5678 u102 102),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3061 127),Z6286,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z669,(R Z4254 u86 86),Z7255,Z669⟩,⟨Z1366,Z5183,Z1366,Z1366⟩,⟨Z2357,Z5824,Z2357,Z2357⟩,⟨(R u127 Z3255 127),Z6570,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4504 u120 120),Z7683,(R u79 Z792 79)⟩,⟨(R u90 Z1527 90),(R Z5307 u120 120),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2541,(R Z5999 u68 68),Z2541,Z2541⟩,⟨Z3489,(R Z6782 u68 68),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3760,Z6986,(R u65 Z227 65)⟩,⟨Z1045,Z4777,Z1045,Z1045⟩,⟨Z1931,Z5457,Z1931,Z1931⟩,⟨Z2806,Z6154,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z449 65),Z4028,Z7135,(R u65 Z449 65)⟩,⟨(R u24 Z1199 24),(R Z5057 u86 86),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u122 Z2181 122),(R (R Z5722 u102 102) u120 120),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u63 Z3125 63),Z6343,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z708,(R Z4298 u86 86),Z7343,Z708⟩,⟨(R u12 Z1402 12),(R Z5202 u86 86),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2381,Z5849,Z2381,Z2381⟩,⟨(R u63 Z3272 63),Z6623,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z887,Z4552,Z7730,Z887⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5326 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2577 113),Z6034,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3547,(R Z6820 u68 68),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3561,(R Z6827 u68 68),(R u1 Z5 1)⟩,⟨(R Z913 u86 86),(R Z4598 u102 102),Z7745,(R Z913 u86 86)⟩,⟨(R u24 Z1617 24),(R Z5346 u86 86),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2610 49),Z6042,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3765,Z6993,(R u65 Z239 65)⟩,⟨Z1065,Z4783,Z1065,Z1065⟩,⟨Z1942,Z5462,Z1942,Z1942⟩,⟨(R u127 Z2847 127),Z6160,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u12 Z472 12),Z4044,Z7150,(R u12 Z472 12)⟩,⟨(R u24 Z1204 24),Z5069,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u44 Z2192 44),Z5728,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3152 127),Z6412,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z716,(R (R Z4304 u86 86) u120 120),Z7371,Z716⟩,⟨(R u90 Z1421 90),(R Z5207 u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2393,Z5856,Z2393,Z2393⟩,⟨(R u127 Z3294 127),Z6667,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3618,(R Z6879 u68 68),(R u65 Z30 65)⟩,⟨Z961,Z4648,Z961,Z961⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5367 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2672 u36 36),Z6071,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3829,Z7041,(R (R Z296 u86 86) u102 102)⟩,⟨Z1086,Z4806,Z1086,Z1086⟩,⟨(R u104 Z2065 104),(R Z5507 u120 120),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2952 113),Z6196,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4160,Z7193,(R u79 Z551 79)⟩,⟨(R u90 Z1317 90),Z5125,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z5749,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u122 Z3209 122),Z6471,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u79 Z744 79),Z4354,Z7484,(R u79 Z744 79)⟩,⟨Z1466,Z5254,Z1466,Z1466⟩,⟨(R Z2478 u40 40),(R Z5955 u68 68),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3353,(R Z6728 u68 68),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3665,Z6914,(R u65 Z68 65)⟩,⟨Z980,(R Z4700 u120 120),Z980,Z980⟩,⟨Z1791,(R (R Z5394 u86 86) u120 120),Z1791,Z1791⟩,⟨(R u113 Z2727 113),Z6103,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3880,Z7095,(R u79 Z340 79)⟩,⟨Z1141,Z4852,Z1141,Z1141⟩,⟨Z2116,Z5649,Z2116,Z2116⟩,⟨(R u122 (R u90 Z3009 90) 122),Z6250,(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4192 u86 86),Z7236,(R u15 Z630 15)⟩,⟨(R u122 (R u90 Z1333 90) 122),(R Z5158 u102 102),(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨Z2343,(R Z5807 u102 102),Z2343,Z2343⟩,⟨(R u63 Z3238 63),Z6539,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4470,Z7639,(R u15 Z761 15)⟩,⟨Z1504,Z5285,Z1504,Z1504⟩,⟨(R u113 Z2530 113),(R Z5983 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3451,(R Z6754 u68 68),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3725,Z6960,(R u12 Z146 12)⟩,⟨(R Z1018 u88 88),Z4757,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z1896,(R Z5414 u86 86),Z1896,Z1896⟩,⟨Z2775,Z6131,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z414 1),Z4000,Z7119,(R u1 Z414 1)⟩,⟨(R u24 Z1188 24),(R Z4891 u120 120),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u44 Z2149 44),Z5696,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u44 Z3091 44),Z6310,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z690,(R Z4270 u86 86),Z7270,Z690⟩,⟨Z1381,Z5189,Z1381,Z1381⟩,⟨Z2362,Z5833,Z2362,Z2362⟩,⟨(R u127 Z3260 127),Z6587,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4524,Z7694,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1536,Z5312,Z1536,Z1536⟩,⟨(R u49 Z2548 49),(R Z6014 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3498,(R Z6791 u68 68),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3578,(R Z6835 u68 68),(R u1 Z14 1)⟩,⟨Z926,(R Z4606 u102 102),Z7764,Z926⟩,⟨(R Z1653 u88 88),(R Z5351 u86 86),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2624 113),Z6054,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z261,Z3793,Z6999,Z261⟩,⟨(R Z1072 u86 86),(R Z4788 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z1950 u40 40),Z5490,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2855 u120 120),Z6170,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u90 Z495 90),Z4124,Z7168,(R u90 Z495 90)⟩,⟨Z1248,(R Z5073 u86 86),Z1248,Z1248⟩,⟨Z2231,Z5734,Z2231,Z2231⟩,⟨(R u127 Z3163 127),Z6440,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z720,(R Z4312 u86 86),Z7432,Z720⟩,⟨Z1427,Z5214,Z1427,Z1427⟩,⟨(R Z2398 u102 102),(R Z5860 u120 120),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R Z3316 u120 120),Z6696,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z6889,Z35⟩,⟨Z967,(R Z4664 u120 120),Z967,Z967⟩,⟨(R Z1734 u36 36),(R Z5371 u86 86),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u100 Z2683 100),Z6080,(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨Z300,Z3858,Z7045,Z300⟩,⟨(R u24 Z1090 24),Z4811,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2084,Z5601,Z2084,Z2084⟩,⟨(R u122 Z2994 122),Z6202,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R Z562 u76 76),Z4168,Z7199,(R Z562 u76 76)⟩,⟨(R u122 (R u90 Z1321 90) 122),Z5134,(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨Z2295,(R Z5789 u102 102),Z2295,Z2295⟩,⟨(R u122 Z3214 122),Z6480,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u79 Z748 79),Z4364,Z7578,(R u79 Z748 79)⟩,⟨Z1481,Z5260,Z1481,Z1481⟩,⟨(R u49 Z2509 49),(R Z5960 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3378,(R Z6736 u68 68),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3672,Z6928,(R Z87 u68 68)⟩,⟨Z984,(R Z4712 u120 120),Z984,Z984⟩,⟨Z1817,(R (R Z5400 u86 86) u120 120),Z1817,Z1817⟩,⟨(R u113 Z2738 113),Z6110,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3884,Z7101,(R u79 Z346 79)⟩,⟨Z1171,Z4857,Z1171,Z1171⟩,⟨Z2131,Z5656,Z2131,Z2131⟩,⟨Z3018,Z6262,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z647 79),Z4212,Z7242,(R u79 Z647 79)⟩,⟨Z1343,(R Z5163 u102 102),Z1343,Z1343⟩,⟨Z2348,(R Z5812 u102 102),Z2348,Z2348⟩,⟨(R u127 Z3248 127),Z6555,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z4488,Z7646,(R u15 (R u12 Z765 12) 15)⟩,⟨Z1514,(R Z5295 u120 120),Z1514,Z1514⟩,⟨(R u113 Z2534 113),(R Z5990 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3458,(R Z6764 u68 68),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3735,Z6974,(R u1 Z200 1)⟩,⟨(R (R Z1022 u68 68) u88 88),(R Z4768 u86 86),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨(R Z1918 u102 102),Z5432,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2779,Z6136,Z2779,Z2779⟩⟩,⟨⟨(R u1 Z426 1),Z4008,Z7125,(R u1 Z426 1)⟩,⟨(R u24 Z1192 24),(R Z4895 u120 120),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u122 Z2168 122),Z5703,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z3106,Z6315,Z3106,Z3106⟩⟩,⟨⟨Z695,(R (R Z4280 u86 86) u102 102),Z7296,Z695⟩,⟨Z1389,(R Z5193 u86 86),Z1389,Z1389⟩,⟨Z2366,Z5838,Z2366,Z2366⟩,⟨(R u63 Z3265 63),Z6596,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4540,Z7706,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u90 Z1545 90),(R (R Z5318 u86 86) u102 102),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2570 113),(R Z6019 u68 68),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3519,(R Z6810 u68 68),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,(R Z6842 u68 68),(R u65 Z21 65)⟩,⟨Z940,(R Z4620 u102 102),Z7806,Z940⟩,⟨(R Z1657 u88 88),(R Z5358 u86 86),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2635 113),Z6062,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z268,Z3800,Z7012,Z268⟩,⟨(R u24 Z1078 24),(R Z4793 u86 86),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2002 u40 40),Z5495,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2912,Z6184,Z2912,Z2912⟩⟩,⟨⟨(R u90 Z505 90),Z4138,Z7178,(R u90 Z505 90)⟩,⟨(R u90 Z1264 90),(R Z5081 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2238 u108 108),Z5738,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3177,Z6454,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z726 15),Z4326,Z7441,(R u15 Z726 15)⟩,⟨(R u90 Z1435 90),(R Z5219 u120 120),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5866 u120 120),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,(R Z6714 u68 68),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,Z6898,(R u1 Z39 1)⟩,⟨Z972,Z4678,Z972,Z972⟩,⟨(R u100 Z1753 100),(R (R Z5385 u86 86) u102 102),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2695 u120 120),Z6090,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u15 Z315 15),Z3866,Z7056,(R u15 Z315 15)⟩,⟨Z1094,(R Z4835 u120 120),Z1094,Z1094⟩,⟨Z2105,Z5607,Z2105,Z2105⟩,⟨(R u122 (R u90 Z3001 90) 122),Z6220,(R u122 (R u90 Z3001 90) 122),(R u122 (R u90 Z3001 90) 122)⟩⟩,⟨⟨(R u44 (R u12 Z583 12) 44),Z4176,Z7217,(R u44 (R u12 Z583 12) 44)⟩,⟨(R u90 Z1325 90),(R Z5139 u102 102),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2319,(R Z5795 u102 102),Z2319,Z2319⟩,⟨Z3219,Z6494,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z752 79),(R Z4434 u102 102),Z7589,(R u79 Z752 79)⟩,⟨Z1494,(R Z5265 u120 120),Z1494,Z1494⟩,⟨(R u49 Z2515 49),(R Z5966 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3399,(R Z6742 u68 68),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3684,Z6935,(R u1 Z92 1)⟩,⟨(R u24 Z988 24),(R Z4722 u120 120),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5404 u86 86),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u113 Z2745 113),Z6119,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3978,Z7108,(R u24 Z359 24)⟩,⟨(R Z1179 u88 88),(R (R Z4873 u102 102) u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2136,Z5662,Z2136,Z2136⟩,⟨(R u127 Z3051 127),Z6280,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4242 u120 120),Z7249,(R u79 Z658 79)⟩,⟨Z1362,Z5177,Z1362,Z1362⟩,⟨Z2352,Z5817,Z2352,Z2352⟩,⟨(R u127 Z3252 127),Z6562,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4498,Z7663,(R u79 Z786 79)⟩,⟨(R Z1521 u26 26),Z5301,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u113 Z2538 113),(R Z5995 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3465,(R Z6776 u68 68),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3756,Z6982,(R u65 Z221 65)⟩,⟨Z1032,Z4773,Z1032,Z1032⟩,⟨Z1923,(R Z5451 u120 120),Z1923,Z1923⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z6146,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4020,Z7131,(R u65 Z441 65)⟩,⟨(R u24 Z1196 24),(R Z4901 u120 120),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u122 Z2172 122),Z5707,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z3115,Z6327,Z3115,Z3115⟩⟩,⟨⟨Z704,(R Z4292 u86 86),Z7339,Z704⟩,⟨Z1394,(R (R Z5199 u86 86) u102 102),Z1394,Z1394⟩,⟨Z2377,Z5843,Z2377,Z2377⟩,⟨(R u63 Z3269 63),Z6618,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z877,Z4548,Z7721,Z877⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5323 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2574 113),Z6030,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3528,(R Z6816 u68 68),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R Z6853 u68 68),(R u65 Z25 65)⟩,⟨Z950,Z4628,Z7849,Z950⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5362 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2665,Z6067,Z2665,Z2665⟩⟩,⟨⟨Z275,Z3823,Z7032,Z275⟩,⟨Z1082,(R Z4797 u86 86),Z1082,Z1082⟩,⟨(R u104 Z2009 104),Z5502,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6190,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4148,Z7189,(R u15 (R u12 Z519 12) 15)⟩,⟨Z1273,Z5091,Z1273,Z1273⟩,⟨(R u44 Z2248 44),Z5743,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3200 u58 58),Z6459,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u15 Z734 15),Z4342,Z7462,(R u15 Z734 15)⟩,⟨Z1452,Z5243,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5872 u120 120),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3326,(R Z6720 u68 68),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3647,Z6906,(R u1 Z44 1)⟩,⟨(R u24 Z976 24),Z4686,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z1786 u36 36),(R (R Z5389 u86 86) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2707 49),Z6094,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3875,Z7070,(R u79 Z328 79)⟩,⟨Z1129,(R Z4846 u120 120),Z1129,Z1129⟩,⟨Z2110,Z5625,Z2110,Z2110⟩,⟨(R u122 Z3005 122),Z6234,(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨(R u15 Z619 15),Z4184,Z7230,(R u15 Z619 15)⟩,⟨(R u122 (R u90 Z1329 90) 122),(R Z5145 u120 120),(R u122 (R u90 Z1329 90) 122),(R u122 (R u90 Z1329 90) 122)⟩,⟨Z2329,(R Z5801 u102 102),Z2329,Z2329⟩,⟨Z3223,Z6524,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z757 79),Z4456,Z7633,(R u79 Z757 79)⟩,⟨Z1499,(R Z5281 u102 102),Z1499,Z1499⟩,⟨(R u113 Z2526 113),(R Z5978 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3418,(R Z6749 u68 68),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3699,Z6942,(R u65 Z128 65)⟩,⟨Z1000,Z4732,Z1000,Z1000⟩,⟨Z1875,(R (R Z5409 u86 86) u120 120),Z1875,Z1875⟩,⟨Z2767,Z6124,Z2767,Z2767⟩⟩,⟨⟨(R u104 Z383 104),(R Z3986 u86 86),Z7114,(R u104 Z383 104)⟩,⟨(R u24 Z1184 24),Z4885,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2141,(R Z5679 u102 102),Z2141,Z2141⟩,⟨(R u127 Z3062 127),Z6288,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z671,(R Z4262 u86 86),Z7263,Z671⟩,⟨Z1369,(R Z5184 u120 120),Z1369,Z1369⟩,⟨Z2358,Z5826,Z2358,Z2358⟩,⟨(R u127 Z3256 127),Z6571,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4508,Z7688,(R u79 Z793 79)⟩,⟨Z1529,Z5308,Z1529,Z1529⟩,⟨(R u49 Z2542 49),(R Z6000 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3491,(R Z6783 u68 68),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3761,Z6988,(R u65 Z232 65)⟩,⟨Z1046,Z4778,Z1046,Z1046⟩,⟨Z1932,Z5458,Z1932,Z1932⟩,⟨(R u63 Z2814 63),Z6155,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4032,Z7142,(R u65 Z450 65)⟩,⟨(R u24 Z1200 24),Z5058,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u122 Z2182 122),(R Z5723 u102 102),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u63 Z3127 63),Z6402,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z710,(R Z4300 u86 86),Z7345,Z710⟩,⟨(R u12 Z1404 12),(R Z5203 u86 86),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2384,(R Z5850 u120 120),Z2384,Z2384⟩,⟨(R u63 Z3273 63),Z6624,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z888 u26 26),(R Z4590 u102 102),Z7733,(R Z888 u26 26)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5340 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2594,Z6035,Z2594,Z2594⟩,⟨Z3553,(R Z6821 u68 68),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3572,(R Z6829 u68 68),(R u1 Z8 1)⟩,⟨Z917,(R Z4600 u102 102),Z7746,Z917⟩,⟨Z1629,(R Z5348 u86 86),Z1629,Z1629⟩,⟨(R u113 Z2621 113),Z6043,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z244,Z3767,Z6995,Z244⟩,⟨Z1069,(R Z4784 u86 86),Z1069,Z1069⟩,⟨Z1943,Z5463,Z1943,Z1943⟩,⟨(R u127 Z2849 127),Z6162,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4046,Z7159,(R Z484 u26 26)⟩,⟨(R u24 Z1205 24),(R Z5070 u120 120),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u44 Z2193 44),(R Z5729 u120 120),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3153 127),Z6414,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z717,(R Z4306 u86 86),Z7412,Z717⟩,⟨(R u90 Z1422 90),Z5210,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2395 u102 102),(R Z5857 u120 120),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3296 127),Z6668,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,(R Z6881 u68 68),(R u65 Z31 65)⟩,⟨Z964,Z4652,Z964,Z964⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5368 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2673 u36 36),Z6072,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3830,Z7042,(R (R Z297 u86 86) u102 102)⟩,⟨(R u24 Z1087 24),Z4807,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5587,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u113 Z2955 113),Z6198,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4162,Z7194,(R u79 Z555 79)⟩,⟨(R u122 (R u90 Z1318 90) 122),Z5127,(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨(R u44 (R u12 Z2258 12) 44),(R Z5750 u120 120),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3211,Z6472,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z745 79),Z4356,Z7486,(R u79 Z745 79)⟩,⟨Z1470,(R Z5255 u120 120),Z1470,Z1470⟩,⟨(R u104 Z2494 104),(R Z5956 u68 68),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3357,(R Z6729 u68 68),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3668,Z6915,(R u65 Z69 65)⟩,⟨(R u24 Z981 24),Z4704,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u100 Z1796 100),(R Z5395 u86 86),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2731 113),Z6104,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3881,Z7097,(R u79 Z341 79)⟩,⟨Z1142,Z4853,Z1142,Z1142⟩,⟨Z2121,(R Z5650 u120 120),Z2121,Z2121⟩,⟨(R u122 (R u90 Z3010 90) 122),Z6254,(R u122 (R u90 Z3010 90) 122),(R u122 (R u90 Z3010 90) 122)⟩⟩,⟨⟨(R u15 Z634 15),Z4194,Z7238,(R u15 Z634 15)⟩,⟨(R u122 (R u90 Z1334 90) 122),(R Z5159 u102 102),(R u122 (R u90 Z1334 90) 122),(R u122 (R u90 Z1334 90) 122)⟩,⟨Z2344,(R Z5809 u102 102),Z2344,Z2344⟩,⟨(R u63 Z3239 63),Z6540,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4472,Z7641,(R u15 Z762 15)⟩,⟨Z1508,(R Z5289 u120 120),Z1508,Z1508⟩,⟨(R u113 Z2531 113),(R Z5984 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3452,(R Z6760 u68 68),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3729,Z6969,(R u12 Z158 12)⟩,⟨(R (R Z1019 u68 68) u88 88),Z4764,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z1897,(R (R Z5415 u86 86) u120 120),Z1897,Z1897⟩,⟨Z2776,Z6132,Z2776,Z2776⟩⟩,⟨⟨(R u1 Z415 1),Z4002,Z7120,(R u1 Z415 1)⟩,⟨(R u24 Z1189 24),Z4892,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u44 Z2151 44),Z5698,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3093 u58 58),Z6311,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z691,(R Z4271 u86 86),Z7281,Z691⟩,⟨Z1382,(R Z5190 u120 120),Z1382,Z1382⟩,⟨Z2363,Z5834,Z2363,Z2363⟩,⟨(R u127 Z3261 127),Z6588,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4527,Z7695,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u90 Z1538 90),(R Z5314 u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2551 49),(R Z6015 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3500,(R Z6807 u68 68),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3579,(R Z6836 u68 68),(R u1 Z18 1)⟩,⟨Z934,(R Z4608 u102 102),Z7766,Z934⟩,⟨(R Z1654 u88 88),(R Z5352 u86 86),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2632 113),Z6055,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z262,Z3794,Z7001,Z262⟩,⟨(R Z1074 u86 86),(R (R Z4790 u86 86) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1977,(R Z5491 u120 120),Z1977,Z1977⟩,⟨Z2870,Z6172,Z2870,Z2870⟩⟩,⟨⟨(R u90 Z502 90),(R Z4126 u86 86),Z7170,(R u90 Z502 90)⟩,⟨(R Z1259 u26 26),(R Z5076 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2235,(R Z5735 u120 120),Z2235,Z2235⟩,⟨(R u127 Z3164 127),Z6443,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z721,Z4318,Z7434,Z721⟩,⟨Z1429,Z5216,Z1429,Z1429⟩,⟨(R Z2399 u102 102),Z5862,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3317,Z6703,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,Z6890,(R u1 Z36 1)⟩,⟨Z969,Z4668,Z969,Z969⟩,⟨(R Z1735 u36 36),(R Z5372 u86 86),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u100 Z2687 100),Z6086,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u15 Z308 15),Z3859,Z7047,(R u15 Z308 15)⟩,⟨(R u24 Z1091 24),Z4812,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2087,Z5604,Z2087,Z2087⟩,⟨(R u122 (R u90 Z2995 90) 122),Z6204,(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨(R u12 Z579 12),Z4172,Z7200,(R u12 Z579 12)⟩,⟨(R u90 Z1322 90),(R Z5135 u120 120),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2300,(R Z5790 u102 102),Z2300,Z2300⟩,⟨(R u122 Z3215 122),Z6483,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u79 Z749 79),Z4366,Z7579,(R u79 Z749 79)⟩,⟨Z1482,Z5262,Z1482,Z1482⟩,⟨(R u49 Z2510 49),(R Z5962 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3380,(R Z6737 u68 68),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3680,Z6929,Z88⟩,⟨Z985,Z4714,Z985,Z985⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5401 u86 86),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u113 Z2739 113),Z6112,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z353,Z3885,Z7103,Z353⟩,⟨Z1174,Z4858,Z1174,Z1174⟩,⟨Z2133,Z5659,Z2133,Z2133⟩,⟨(R u63 Z3025 63),Z6270,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4218 u102 102),Z7244,(R u79 Z648 79)⟩,⟨Z1345,(R Z5164 u102 102),Z1345,Z1345⟩,⟨Z2349,(R Z5813 u102 102),Z2349,Z2349⟩,⟨(R u127 Z3249 127),Z6556,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4490,Z7648,(R u15 Z766 15)⟩,⟨Z1515,Z5296,Z1515,Z1515⟩,⟨(R u113 Z2535 113),(R Z5991 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3460,(R Z6766 u68 68),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3738,Z6976,(R u1 Z201 1)⟩,⟨Z1023,Z4769,Z1023,Z1023⟩,⟨(R Z1919 u102 102),Z5436,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6138,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z429,(R Z4014 u102 102),Z7126,Z429⟩,⟨(R u24 Z1193 24),(R Z4898 u120 120),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2169,Z5704,Z2169,Z2169⟩,⟨(R u122 Z3108 122),Z6316,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨Z696,(R Z4282 u86 86),Z7305,Z696⟩,⟨Z1390,(R Z5195 u86 86),Z1390,Z1390⟩,⟨Z2367,Z5839,Z2367,Z2367⟩,⟨(R u63 Z3266 63),Z6607,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4542 u120 120),Z7708,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1550 u86 86),(R Z5319 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2571 113),(R Z6020 u68 68),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3521,(R Z6812 u68 68),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R Z6844 u68 68),(R u65 Z22 65)⟩,⟨Z941,Z4622,Z7812,Z941⟩,⟨Z1659,(R Z5359 u86 86),Z1659,Z1659⟩,⟨(R u113 Z2636 113),Z6063,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z270,Z3810,Z7013,Z270⟩,⟨(R u24 Z1079 24),(R Z4794 u86 86),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u104 Z2004 104),(R Z5496 u120 120),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2929 49),Z6186,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z507 u76 76),Z4140,Z7180,(R Z507 u76 76)⟩,⟨(R u90 Z1265 90),(R Z5084 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2240 u108 108),Z5739,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3197,Z6455,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z728 15),Z4328,Z7442,(R u15 Z728 15)⟩,⟨Z1438,Z5220,Z1438,Z1438⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5869 u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3323,(R Z6716 u68 68),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,Z6899,(R u1 Z41 1)⟩,⟨Z973,Z4680,Z973,Z973⟩,⟨(R Z1763 u102 102),(R (R Z5386 u86 86) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2700,Z6091,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z317 15),Z3868,Z7057,(R u15 Z317 15)⟩,⟨Z1095,Z4836,Z1095,Z1095⟩,⟨Z2107,(R Z5621 u102 102),Z2107,Z2107⟩,⟨(R u122 Z3002 122),Z6224,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R Z4178 u120 120),Z7227,(R u44 (R u12 Z585 12) 44)⟩,⟨(R u90 Z1326 90),Z5140,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2326,(R Z5797 u102 102),Z2326,Z2326⟩,⟨(R u122 Z3220 122),Z6495,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u79 Z753 79),Z4438,Z7591,(R u79 Z753 79)⟩,⟨Z1495,Z5266,Z1495,Z1495⟩,⟨(R u49 Z2518 49),(R Z5968 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3403,(R Z6745 u68 68),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3686,Z6936,(R u1 Z104 1)⟩,⟨(R u24 Z989 24),(R Z4724 u120 120),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u108 108),(R (R Z5405 u86 86) u120 120),(R (R u100 (R Z1868 u68 68) 100) u108 108),(R (R u100 (R Z1868 u68 68) 100) u108 108)⟩,⟨Z2750,Z6120,Z2750,Z2750⟩⟩,⟨⟨Z364,Z3980,Z7109,Z364⟩,⟨(R Z1180 u88 88),Z4877,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2137 44),(R Z5672 u102 102),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3056 127),Z6282,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4244 u120 120),Z7253,(R u79 Z659 79)⟩,⟨Z1363,Z5178,Z1363,Z1363⟩,⟨Z2354,Z5819,Z2354,Z2354⟩,⟨(R u127 Z3253 127),Z6563,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4500,Z7665,(R u79 Z787 79)⟩,⟨(R Z1523 u26 26),Z5303,(R Z1523 u26 26),(R Z1523 u26 26)⟩,⟨(R u113 Z2539 113),(R Z5996 u68 68),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3467,(R Z6777 u68 68),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3758,Z6983,(R u65 Z225 65)⟩,⟨Z1037,(R Z4775 u102 102),Z1037,Z1037⟩,⟨Z1929,(R Z5455 u102 102),Z1929,Z1929⟩,⟨(R (R Z2804 u86 86) u102 102),Z6147,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z446 65),Z4022,Z7133,(R u65 Z446 65)⟩,⟨(R u24 Z1197 24),(R Z4902 u120 120),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u122 Z2179 122),(R Z5717 u102 102),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R Z3122 u108 108),Z6328,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z705,(R Z4294 u86 86),Z7340,Z705⟩,⟨(R u12 Z1400 12),(R Z5200 u86 86),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2378,(R Z5847 u120 120),Z2378,Z2378⟩,⟨(R u63 Z3270 63),Z6619,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z885 u26 26),Z4550,Z7727,(R Z885 u26 26)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5324 u86 86) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6031,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3533,(R Z6818 u68 68),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R Z6860 u68 68),(R u65 Z27 65)⟩,⟨Z951,Z4636,Z951,Z951⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5364 u86 86) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2668 u36 36),Z6068,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z284,Z3826,Z7034,Z284⟩,⟨Z1083,(R Z4798 u86 86),Z1083,Z1083⟩,⟨Z2029,(R Z5503 u120 120),Z2029,Z2029⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6191,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4154 u102 102),Z7190,(R u15 Z525 15)⟩,⟨Z1287,(R Z5099 u120 120),Z1287,Z1287⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z5744 u120 120),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3201,Z6460,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z741 15),Z4344,Z7465,(R u15 Z741 15)⟩,⟨Z1454,(R Z5244 u120 120),Z1454,Z1454⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5887,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3327,(R Z6721 u68 68),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,Z6908,(R u1 Z45 1)⟩,⟨(R u24 Z977 24),Z4688,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z1787 u36 36),(R Z5390 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2717 49),Z6095,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3876,Z7071,(R u79 Z331 79)⟩,⟨(R u24 Z1130 24),Z4847,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2112,Z5628,Z2112,Z2112⟩,⟨(R u122 (R u90 Z3006 90) 122),Z6242,(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨(R u15 Z620 15),Z4188,Z7232,(R u15 Z620 15)⟩,⟨(R u122 (R u90 Z1330 90) 122),Z5146,(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨Z2330,(R Z5802 u102 102),Z2330,Z2330⟩,⟨Z3227,Z6535,Z3227,Z3227⟩⟩,⟨⟨Z758,(R Z4458 u120 120),Z7634,Z758⟩,⟨Z1500,(R (R Z5282 u102 102) u120 120),Z1500,Z1500⟩,⟨(R u113 Z2527 113),(R Z5979 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3420,(R Z6751 u68 68),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3703,Z6943,(R u65 Z129 65)⟩,⟨Z1005,Z4751,Z1005,Z1005⟩,⟨Z1892,(R Z5410 u86 86),Z1892,Z1892⟩,⟨Z2768,Z6126,Z2768,Z2768⟩⟩,⟨⟨(R u104 Z394 104),(R Z3988 u86 86),Z7115,(R u104 Z394 104)⟩,⟨(R u24 Z1185 24),(R Z4886 u120 120),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2143,Z5683,Z2143,Z2143⟩,⟨(R u127 Z3063 127),Z6298,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z676,(R Z4264 u86 86),Z7266,Z676⟩,⟨Z1371,Z5186,Z1371,Z1371⟩,⟨Z2359,Z5827,Z2359,Z2359⟩,⟨(R u127 Z3257 127),Z6572,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4512,Z7689,(R u79 Z794 79)⟩,⟨Z1530,Z5309,Z1530,Z1530⟩,⟨(R u49 Z2544 49),(R Z6006 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3493,(R Z6784 u68 68),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3762,Z6989,(R u65 Z233 65)⟩,⟨Z1048,Z4780,Z1048,Z1048⟩,⟨Z1933,Z5459,Z1933,Z1933⟩,⟨(R u63 Z2815 63),Z6156,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4036,Z7143,(R u65 Z452 65)⟩,⟨(R u24 Z1201 24),Z5062,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2184 u108 108),(R Z5724 u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3128 63),Z6409,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z712,(R (R Z4301 u86 86) u120 120),Z7349,Z712⟩,⟨(R u12 Z1411 12),(R Z5204 u86 86),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2386,Z5853,Z2386,Z2386⟩,⟨(R u63 Z3274 63),Z6659,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z889 u26 26),(R Z4592 u102 102),Z7739,(R Z889 u26 26)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5341 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2596 49),Z6036,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3555,(R Z6823 u68 68),Z3555,Z3555⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32402 ok32402)
