import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s33189 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277113) (lf 8560181066288524214332) (lf 90117)) (node (lf 10773096719422698307588) (lf 1080949679992307728) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 6241787981) (lf 9150449853951027707962) (lf 6241787981) (lf 6241787981)) (node (lf 62129722712141) (lf 8117513223126915891208) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 92368171745412) (lf 3342701) (lf 92368171745412) (lf 92368171745412)) (node (lf 4094009381) (lf 702645109854011416) (lf 4094009381) (lf 4094009381)) (node (lf 64327672045651) (lf 9150566962934502342742) (lf 64327672045651) (lf 64327672045651)) (node (lf 9224480056519836713138) (lf 9002902897670079692812) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 89620398833688) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 9150341751067296202780) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398294605) (lf 1062940778773078054) (lf 51133398294605) (lf 51133398294605)) (node (lf 16846315707) (lf 8707908119275567382548) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569877) (lf 1080971125435793466) (lf 51131384569877) (lf 51131384569877)) (node (lf 1135012671898730652) (lf 9298239969427482083368) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315693605) (lf 7674476113383164837896) (lf 7315693605) (lf 7315693605)) (node (lf 2105585) (lf 846770192461004842) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1335435) (lf 3342661) (lf 8560199086184591867974) (lf 1335435)) (node (lf 127004935774343) (lf 113254932512784) (lf 127004935774343) (lf 127004935774343)) (node (lf 114912858300615) (lf 8043708263219759530048) (lf 114912858300615) (lf 114912858300615)) (node (lf 138554573168874) (lf 9002677717688710758412) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 11476885643) (lf 3449251) (lf 11476885643) (lf 11476885643)) (node (lf 15973302414) (lf 1116976278525018136) (lf 15973302414) (lf 15973302414)) (node (lf 14832803989) (lf 945830694914506760) (lf 14832803989) (lf 14832803989)) (node (lf 16712114405) (lf 8707908114877520871436) (lf 16712114405) (lf 16712114405))) (node (node (lf 14295474325) (lf 107212853313564) (lf 14295474325) (lf 14295474325)) (node (lf 66524816023577) (lf 8855274910680699322396) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053766869) (lf 127550328922168) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852675792889672658288700) (lf 846766893926121508) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506840682637) (lf 117658683621452) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 954868679756480556) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 738665109437841416) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 1098976173398360114) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9463472261) (lf 3490127) (lf 7748569370736682729546) (lf 9463472261)) (node (lf 7046766629) (lf 927847081589604368) (lf 7046766629) (lf 7046766629)) (node (lf 5436465229) (lf 1117005965339246668) (lf 5436465229) (lf 5436465229)) (node (lf 8657969261) (lf 8707610877302113878028) (lf 8657969261) (lf 8657969261))) (node (node (lf 10470137994) (lf 3506559) (lf 10470137994) (lf 10470137994)) (node (lf 11289920815357025861650) (lf 7822284261949826400280) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1108003719927611542) (lf 945832893937762316) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712130743) (lf 9002812830075578630164) (lf 16712130743) (lf 16712130743))) (node (node (lf 7896026202252887867526) (lf 963862690173468712) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138001394393267) (lf 7896134290838605381660) (lf 138001394393267) (lf 138001394393267)) (node (lf 1712289) (lf 936859779543466058) (lf 1712289) (lf 1712289)) (node (lf 139104127525053) (lf 7674737337554715590692) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 778267) (lf 981901280086278228) (lf 778267) (lf 778267)) (node (lf 860231) (lf 1117005965339246636) (lf 860231) (lf 860231)) (node (lf 108807751488355205487820840) (lf 9002812823478508863496) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522845) (lf 990895278289027128) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208351879) (lf 3539291) (lf 9003002014245277368400) (lf 11208351879)) (node (lf 127554691580040) (lf 963886874261880848) (lf 127554691580040) (lf 127554691580040)) (node (lf 12470404365078758055954) (lf 1135043453861691468) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 1153054011597586640) (lf 1044912086343680012) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 82209907356971112272592904) (lf 116561319460880) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16443138197) (lf 8855364980474223640600) (lf 16443138197) (lf 16443138197)) (node (lf 121510733439179) (lf 1098959680724262932) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956283625) (lf 8707754996888236507156) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3959660571) (lf 138551552344108) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860077) (lf 819747496258879528) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990887) (lf 1044956066809110620) (lf 1990887) (lf 1990887)) (node (lf 2056431) (lf 8707854084876131860516) (lf 2056431) (lf 2056431))) (node (node (lf 4362346513) (lf 756688302966505488) (lf 4362346513) (lf 4362346513)) (node (lf 12175328519692063694858) (lf 9298023804341949300790) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7315742795) (lf 7453376393276635529224) (lf 7315742795) (lf 7315742795)) (node (lf 3162411) (lf 990906273405468728) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155659) (lf 3277117) (lf 8707800054874742849596) (lf 155659)) (node (lf 10773348923200854310916) (lf 864783491727163408) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6241755149) (lf 8043744288718243676218) (lf 6241755149) (lf 6241755149)) (node (lf 68726792233005) (lf 8560280116893024223240) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1138699) (lf 3457393) (lf 1138699) (lf 1138699)) (node (lf 7315365933) (lf 6715371531134182948888) (lf 7315365933) (lf 7315365933)) (node (lf 64327135158293) (lf 9150666044325327929434) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936103172250681428) (lf 8707773006888699510796) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10182981044251920580612) (lf 963877532842246168) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135252212596902) (lf 85767007600668) (lf 135252212596902) (lf 135252212596902)) (node (lf 51133398229021) (lf 936842187357421610) (lf 51133398229021) (lf 51133398229021)) (node (lf 9298289549712696230074) (lf 6936723459416915230756) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663780156267462668) (lf 954870336271843392) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581121) (lf 954863182198259756) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 9002641686692668473352) (lf 15906709733) (lf 15906709733)) (node (lf 3187075) (lf 7674692304856976687146) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 8707800060372300988486) (lf 7158066364012550996100)) (node (lf 1384489) (lf 136347495268368) (lf 1384489) (lf 1384489)) (node (lf 114912858267791) (lf 8043735284817523802176) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211023) (lf 7305649320498383061004) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 3020234769) (lf 819738700165857304) (lf 3020234769) (lf 3020234769)) (node (lf 1761367) (lf 1098953083654496264) (lf 1761367) (lf 1761367)) (node (lf 16980549845) (lf 6936714443421567451156) (lf 16980549845) (lf 16980549845))) (node (node (lf 3691192343) (lf 981891931620196380) (lf 3691192343) (lf 3691192343)) (node (lf 1531963) (lf 7600923335263932383260) (lf 1531963) (lf 1531963)) (node (lf 14832803997) (lf 909830485197799484) (lf 14832803997) (lf 14832803997)) (node (lf 139105067245789) (lf 990882084149461028) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121508719730829) (lf 131952334995532) (lf 121508719730829) (lf 121508719730829)) (node (lf 6912925767) (lf 1116998268757737516) (lf 6912925767) (lf 6912925767)) (node (lf 16040911047) (lf 8117306057544056471560) (lf 16040911047) (lf 16040911047)) (node (lf 3293461) (lf 9002902918560800620594) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074117765) (lf 3277139) (lf 9002947967751213940810) (lf 11074117765)) (node (lf 3825541129) (lf 1080969471201902608) (lf 3825541129) (lf 3825541129)) (node (lf 5436465169) (lf 1080980466318344268) (lf 5436465169) (lf 5436465169)) (node (lf 132507192107241) (lf 7674611223571009454092) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5301739535) (lf 92369915805712) (lf 5301739535) (lf 5301739535)) (node (lf 12550824083) (lf 9150449835259330035736) (lf 12550824083) (lf 12550824083)) (node (lf 2040023) (lf 1098955282677751820) (lf 2040023) (lf 2040023)) (node (lf 16577781943) (lf 936830091722686484) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330320810210796666888) (lf 105564055535660) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138001260109995) (lf 9298275991627431346204) (lf 138001260109995) (lf 138001260109995)) (node (lf 876645) (lf 1062960569982378058) (lf 876645) (lf 876645)) (node (lf 9445872513899808129212) (lf 8707755005684329529380) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319063) (lf 981902379597906006) (lf 1319063) (lf 1319063)) (node (lf 860241) (lf 1080981565829988396) (lf 860241) (lf 860241)) (node (lf 136905372803301) (lf 945830694041878536) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522847) (lf 909835981346619448) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13356032135) (lf 3342685) (lf 8707854110164899299410) (lf 13356032135)) (node (lf 10994736873683535806474) (lf 1135023662652096528) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 133605092925651) (lf 9298113889528636407886) (lf 133605092925651) (lf 133605092925651)) (node (lf 7852679219) (lf 7674692288364302270476) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422773267) (lf 131952334995472) (lf 3422773267) (lf 3422773267)) (node (lf 16443023509) (lf 8855392002071987912728) (lf 16443023509) (lf 16443023509)) (node (lf 121510733373595) (lf 936838888822538276) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410315284712) (lf 8707773011286746021908) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10537361547) (lf 107214598144054) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311901) (lf 864783492532666408) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925315) (lf 1098999263142862940) (lf 1925315) (lf 1925315)) (node (lf 8658067569) (lf 846767993437749286) (lf 8658067569) (lf 8658067569))) (node (node (lf 12953329817) (lf 83567984181264) (lf 12953329817) (lf 12953329817)) (node (lf 981897982089117834) (lf 1135007169977614390) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7181262891) (lf 8560181037701221892104) (lf 7181262891) (lf 7181262891)) (node (lf 3244337) (lf 990907372917112888) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 9002956967253887303740) (lf 1204357)) (node (lf 1368103) (lf 981877083783626768) (lf 1368103) (lf 1368103)) (node (lf 61028331806795) (lf 954868679756578880) (lf 61028331806795) (lf 61028331806795)) (node (lf 110016824881924623630434348) (lf 9003056017858387312648) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 5033385995) (lf 3195253) (lf 5033385995) (lf 5033385995)) (node (lf 59926403915789) (lf 8855193843688383250456) (lf 59926403915789) (lf 59926403915789)) (node (lf 7852433429) (lf 738665112055087112) (lf 7852433429) (lf 7852433429)) (node (lf 139104933028083) (lf 8560226075896518934540) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10268876947) (lf 1116999920173121560) (lf 10268876947) (lf 10268876947)) (node (lf 35737953558569) (lf 981870486713892892) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718556701) (lf 891810589130145842) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727732019261) (lf 6936741473815424745508) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 121506572230805) (lf 1080969474624847936) (lf 121506572230805) (lf 121506572230805)) (node (lf 140750441906336) (lf 1135007169977434156) (lf 140750441906336) (lf 140750441906336)) (node (lf 15906676901) (lf 7305577260705321746440) (lf 15906676901) (lf 15906676901)) (node (lf 3285391) (lf 7674737340853250474026) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 3162443) (lf 8707809067571555745862) (lf 2483101701)) (node (lf 3825541159) (lf 954863182198259728) (lf 3825541159) (lf 3825541159)) (node (lf 131405532717199) (lf 8855401031261475225664) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974511) (lf 8117306059743079727116) (lf 1974511) (lf 1974511))) (node (node (lf 42333143965709) (lf 3441021) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583670289) (lf 8855256894083166552088) (lf 7583670289) (lf 7583670289)) (node (lf 14430134471) (lf 765688908842614796) (lf 14430134471) (lf 14430134471)) (node (lf 8121147507) (lf 8117306064141126238228) (lf 8121147507) (lf 8121147507))) (node (node (lf 10268893319) (lf 92369915838504) (lf 10268893319) (lf 10268893319)) (node (lf 67624059232283) (lf 9298023790048298139676) (lf 67624059232283) (lf 67624059232283)) (node (lf 778331) (lf 1062952873400983612) (lf 778331) (lf 778331)) (node (lf 141304224719085) (lf 7305757420083579682852) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8117414157133615939724) (lf 138551552344140) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 118211393151111) (lf 117653516156972) (lf 118211393151111) (lf 118211393151111)) (node (lf 15503777959) (lf 8560036922513145774088) (lf 15503777959) (lf 15503777959)) (node (lf 3424537) (lf 9002947954557074407474) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 8707854105766852788298) (lf 2617319431)) (node (lf 92919941079177) (lf 116553870311440) (lf 92919941079177) (lf 92919941079177)) (node (lf 7583965201) (lf 1080981565829988428) (lf 7583965201) (lf 7583965201)) (node (lf 132507057856721) (lf 9002776796880513089548) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13892706443) (lf 107214597963792) (lf 13892706443) (lf 13892706443)) (node (lf 133603213631667) (lf 963853888912982040) (lf 133603213631667) (lf 133603213631667)) (node (lf 1745049) (lf 846758100181942292) (lf 1745049) (lf 1745049)) (node (lf 66528440393785) (lf 1062930883168108564) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10268893333) (lf 13086851116) (lf 10268893333) (lf 10268893333)) (node (lf 1126003273486450842) (lf 92364077367336) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 942187) (lf 1044949469739343952) (lf 942187) (lf 942187)) (node (lf 1007711) (lf 7748569349845961801764) (lf 1007711) (lf 1007711))) (node (node (lf 1237135) (lf 1080983768276009050) (lf 1237135) (lf 1237135)) (node (lf 1477237857751449608) (lf 1117024657037197356) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 1117024664621465828) (lf 1098953083654176776) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3260709) (lf 1044943972181000248) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1677860873) (lf 3195235) (lf 8707908158857985982556) (lf 1677860873)) (node (lf 1053944578863022218) (lf 1135024762163740688) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 133605361377491) (lf 9150566958536455831630) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846332147) (lf 8707709956493916209164) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013707411) (lf 878287699444989976) (lf 12013707411) (lf 12013707411)) (node (lf 134152365310100) (lf 8855419023669752184856) (lf 134152365310100) (lf 134152365310100)) (node (lf 138003407855771) (lf 1062939679261188132) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255332443) (lf 8707800032884510294036) (lf 8255332443) (lf 8255332443))) (node (node (lf 14698111123) (lf 981891933365026870) (lf 14698111123) (lf 14698111123)) (node (lf 139101174472891) (lf 9150449844055423057960) (lf 139101174472891) (lf 139101174472891)) (node (lf 8929278100447367282850) (lf 1099008059235991647) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969217) (lf 1062940778772758566) (lf 8657969217) (lf 8657969217))) (node (node (lf 319523) (lf 1080947480969019408) (lf 319523) (lf 319523)) (node (lf 5436448843) (lf 8043744286519220420662) (lf 5436448843) (lf 5436448843)) (node (lf 15906726059) (lf 8117477194329896861704) (lf 15906726059) (lf 15906726059)) (node (lf 3309875) (lf 1062970465587003448) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 9003056046445689634876) (lf 1204359)) (node (lf 11342766215) (lf 100059182366736) (lf 11342766215) (lf 11342766215)) (node (lf 100949364644900102929465414) (lf 1116998268757835840) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091621) (lf 6936642381429482881036) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 16040419471) (lf 83567984345112) (lf 16040419471) (lf 16040419471)) (node (lf 134705007206611) (lf 74773166489608) (lf 134705007206611) (lf 134705007206611)) (node (lf 16443662549) (lf 9002956940865608237068) (lf 16443662549) (lf 16443662549))) (node (node (lf 10537345173) (lf 878301993364799516) (lf 10537345173) (lf 10537345173)) (node (lf 66524279136297) (lf 8043600157037493141532) (lf 66524279136297) (lf 66524279136297)) (node (lf 12839492372788972978204) (lf 1062947375842844722) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 68727329235005) (lf 8560054952304818077732) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 88521223348365) (lf 113260637044812) (lf 88521223348365) (lf 88521223348365)) (node (lf 1728707) (lf 1116994970222805036) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 8707529810309797806088) (lf 7047274567) (lf 7047274567)) (node (lf 3244301) (lf 8707800044979138199594) (lf 3244301) (lf 3244301)))) (node (node (node (lf 106501) (lf 3342667) (lf 9003002008747719229510) (lf 106501)) (node (lf 57728185999399) (lf 864793387331960848) (lf 57728185999399) (lf 57728185999399)) (node (lf 1071971074416656526) (lf 9298276011418640646208) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1958119) (lf 747674507715854348) (lf 1958119) (lf 1958119))) (node (node (lf 81000834017453136196747268) (lf 3383707) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7583834129) (lf 8043618169236979400728) (lf 7583834129) (lf 7583834129)) (node (lf 14430036119) (lf 846753702135431180) (lf 14430036119) (lf 14430036119)) (node (lf 7986667575) (lf 9002758786880050085908) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 878307491728326696) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 1080949679992700956) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2105565) (lf 990900776048754758) (lf 2105565) (lf 2105565)) (node (lf 141304224653501) (lf 8117414159328276348964) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 270359) (lf 1080977173353726030) (lf 270359) (lf 270359)) (node (lf 1035941177349128326) (lf 954876376337989676) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047274537) (lf 8560054936911655288840) (lf 7047274537) (lf 7047274537)) (node (lf 3391773) (lf 9003001997752602951730) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 8560235120479169036368) (lf 9597689991)) (node (lf 92919873962120) (lf 136347495530512) (lf 92919873962120) (lf 92919873962120)) (node (lf 50033618231379) (lf 1117012562409111628) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153054011731837160) (lf 891789696731381772) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1140957193) (lf 10939367440) (lf 1140957193) (lf 1140957193)) (node (lf 12685041813) (lf 1134990677303197720) (lf 12685041813) (lf 12685041813)) (node (lf 1794139) (lf 945837291984273428) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259417144) (lf 9002857866071852417044) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10268876937) (lf 131948911886371) (lf 10268876937) (lf 10268876937)) (node (lf 35738222026797) (lf 1080956277062205480) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990885) (lf 990907373118521426) (lf 1990885) (lf 1990885)) (node (lf 2105595) (lf 8117513238520078680100) (lf 2105595) (lf 2105595))) (node (node (lf 2214830097) (lf 1117024662070427760) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519692063703115) (lf 7822284278442500816950) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1117024664621465768) (lf 8117414143935113560072) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3211559) (lf 990902974870536248) (lf 3211559) (lf 3211559)))) (node (node (node (lf 92919001325703) (lf 3211625) (lf 92919001325703) (lf 92919001325703)) (node (lf 7315234859) (lf 1135039055815114768) (lf 7315234859) (lf 7315234859)) (node (lf 8929206032956583854226) (lf 8855401042256591503444) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880243) (lf 7748524300655548481548) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013756563) (lf 878301993096364056) (lf 12013756563) (lf 12013756563)) (node (lf 31339772698647) (lf 756690502258327580) (lf 31339772698647) (lf 31339772698647)) (node (lf 1126020867820241050) (lf 936839988334166054) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 16980599019) (lf 9002956945263654748180) (lf 16980599019) (lf 16980599019))) (node (node (lf 8043618171440365453450) (lf 102265520750650) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559197) (lf 1134999473396219944) (lf 12953559197) (lf 12953559197)) (node (lf 860261) (lf 6272523563778688778248) (lf 860261) (lf 860261)) (node (lf 17249050817) (lf 8560226090190170095654) (lf 17249050817) (lf 17249050817))) (node (node (lf 1368227) (lf 864776894657298448) (lf 1368227) (lf 1368227)) (node (lf 5167996941) (lf 864793388137316410) (lf 5167996941) (lf 5167996941)) (node (lf 16846250155) (lf 8117504215927661133832) (lf 16846250155) (lf 16846250155)) (node (lf 3473719) (lf 1099008059235991608) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 8707755018878469062716) (lf 155653)) (node (lf 10773348923201055662114) (lf 1134992876326060048) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 7315529805) (lf 9298023806540972556346) (lf 7315529805) (lf 7315529805)) (node (lf 68727060930637) (lf 8560235080896750436360) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 756688309476966532) (lf 3285391) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3020201997) (lf 8855139800492854706200) (lf 3020201997) (lf 3020201997)) (node (lf 51132995624981) (lf 9298140915524447191126) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007157) (lf 7674755338759085572108) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 107212584878104) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968418983) (lf 9297915703657241051164) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605909) (lf 1098969576328912934) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250203) (lf 9003056024455457079316) (lf 16846250203) (lf 16846250203))) (node (node (lf 51131384569869) (lf 105564055633984) (lf 51131384569869) (lf 51131384569869)) (node (lf 532543) (lf 864791188308672556) (lf 532543) (lf 532543)) (node (lf 958565) (lf 8117197971152999383048) (lf 958565) (lf 958565)) (node (lf 17248952513) (lf 936842186350592042) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1597579) (lf 3162439) (lf 9002920943954426413126) (lf 1597579)) (node (lf 12282290311) (lf 116553870049296) (lf 12282290311) (lf 12282290311)) (node (lf 131405666967755) (lf 8855365002464456196160) (lf 131405666967755) (lf 131405666967755)) (node (lf 138554371817700) (lf 6272631652368769122316) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13624369291) (lf 3506553) (lf 13624369291) (lf 13624369291)) (node (lf 15973269646) (lf 1134990677302935576) (lf 15973269646) (lf 15973269646)) (node (lf 16443416725) (lf 990866691188293640) (lf 16443416725) (lf 16443416725)) (node (lf 16712114389) (lf 9003074034455920082956) (lf 16712114389) (lf 16712114389))) (node (node (lf 14295408773) (lf 927848736091652124) (lf 14295408773) (lf 14295408773)) (node (lf 66524279021593) (lf 9150422815860589019164) (lf 66524279021593) (lf 66524279021593)) (node (lf 121510733455517) (lf 129749620613176) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672121417788) (lf 891802890870915108) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103914386137229) (lf 117660831105100) (lf 103914386137229) (lf 103914386137229)) (node (lf 5839118407) (lf 963875879145439276) (lf 5839118407) (lf 5839118407)) (node (lf 16577798375) (lf 6936714436824497684488) (lf 16577798375) (lf 16577798375)) (node (lf 3490065) (lf 9002857882564526833714) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000343173) (lf 3162451) (lf 8117504252211544850506) (lf 10000343173)) (node (lf 31338833158153) (lf 954868679756480528) (lf 31338833158153) (lf 31338833158153)) (node (lf 62127843434573) (lf 1135020364117164108) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584194641) (lf 765688906225369100) (lf 7584194641) (lf 7584194641))) (node (node (lf 85771370446980) (lf 113262784528419) (lf 85771370446980) (lf 85771370446980)) (node (lf 12550856883) (lf 7896071238244798824472) (lf 12550856883) (lf 12550856883)) (node (lf 1761493) (lf 990868890211549196) (lf 1761493) (lf 1761493)) (node (lf 16577880279) (lf 846758097833099284) (lf 16577880279) (lf 16577880279))) (node (node (lf 1253401) (lf 963877533915988008) (lf 1253401) (lf 1253401)) (node (lf 103916399583387) (lf 8043708243428550230044) (lf 103916399583387) (lf 103916399583387)) (node (lf 2105505) (lf 945866978798223434) (lf 2105505) (lf 2105505)) (node (lf 9445872513900345131228) (lf 7748524313849688014884) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 778263) (lf 1080980471888609364) (lf 778263) (lf 778263)) (node (lf 581641) (lf 1135020364117164076) (lf 581641) (lf 581641)) (node (lf 136905372803303) (lf 891787497708126216) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359007) (lf 1044938474622779448) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355835527) (lf 3178845) (lf 8707908152260916215888) (lf 13355835527)) (node (lf 127554691563656) (lf 981901273039798288) (lf 127554691563656) (lf 127554691563656)) (node (lf 12470512451469814947858) (lf 7896161339924160348238) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 1990771) (lf 1062926485121597452) (lf 1990771) (lf 1990771))) (node (node (lf 1204243) (lf 117658683621392) (lf 1204243) (lf 1204243)) (node (lf 12684927125) (lf 9150512885654113337368) (lf 12684927125) (lf 12684927125)) (node (lf 138003542139091) (lf 747687704472633380) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249018101) (lf 9002902902068126203924) (lf 17249018101) (lf 17249018101))) (node (node (lf 6107144219) (lf 878304194132918326) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860061) (lf 7822239234749645635624) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 1062970465587003455) (lf 1892547) (lf 1892547)) (node (lf 2023663) (lf 8707908128071660404772) (lf 2023663) (lf 2023663))) (node (node (lf 10805813401) (lf 83565836697616) (lf 10805813401) (lf 10805813401)) (node (lf 129207314800843) (lf 954863182198439990) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742763) (lf 7674737322161552801800) (lf 7315742763) (lf 7315742763)) (node (lf 3326251) (lf 1044949469739221048) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 9518673074317735018500) (lf 3350935) (lf 9002947960054632546364) (lf 9518673074317735018500)) (node (lf 11342749829) (lf 92364077334544) (lf 11342749829) (lf 11342749829)) (node (lf 7315496973) (lf 8855419042361449857082) (lf 7315496973) (lf 7315496973)) (node (lf 110016824881924623630630988) (lf 8707854069482969071624) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 2885787659) (lf 3482023) (lf 2885787659) (lf 2885787659)) (node (lf 7315234829) (lf 7084306412609045069848) (lf 7315234829) (lf 7315234829)) (node (lf 7852499029) (lf 9298239996915272777818) (lf 7852499029) (lf 7852499029)) (node (lf 13724918087124272316500) (lf 9002920912068589207564) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10182981046450943836164) (lf 981891931351760920) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135252212596886) (lf 927827290380140572) (lf 135252212596886) (lf 135252212596886)) (node (lf 68725718605853) (lf 1044928579018416170) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 8560036937906308562980) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736230924) (lf 963877535526600768) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4362575929) (lf 963870381587218476) (lf 4362575929) (lf 4362575929)) (node (lf 16443580645) (lf 6051198663690790535176) (lf 16443580645) (lf 16443580645)) (node (lf 3195139) (lf 8560136020396645777450) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3342663) (lf 9002947965552190685254) (lf 1089541)) (node (lf 2751782949) (lf 138546786959376) (lf 2751782949) (lf 2751782949)) (node (lf 131405666967695) (lf 8855392024062220468288) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194347) (lf 7453223273088327909388) (lf 16175194347) (lf 16175194347))) (node (node (lf 15944059559941) (lf 3375485) (lf 15944059559941) (lf 15944059559941)) (node (lf 7583670313) (lf 7600878297068635340824) (lf 7583670313) (lf 7583670313)) (node (lf 12617996332616565440534) (lf 666609717040283660) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16443547861) (lf 7305649324896429572116) (lf 16443547861) (lf 16443547861))) (node (node (lf 5838675991) (lf 1080971123422527516) (lf 5838675991) (lf 5838675991)) (node (lf 33539064487979) (lf 7822284264148849655836) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353181) (lf 936852082962071612) (lf 16980353181) (lf 16980353181)) (node (lf 139105067245757) (lf 1044925280483213348) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6936696433977169445004) (lf 131954482479180) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5839052807) (lf 1135012667535654956) (lf 5839052807) (lf 5839052807)) (node (lf 16040911015) (lf 8560027915313891016712) (lf 16040911015) (lf 16040911015)) (node (lf 3326229) (lf 8707773027779420438578) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11074183301) (lf 3342675) (lf 8117513259410799607882) (lf 11074183301)) (node (lf 7046897705) (lf 1116998268757737488) (lf 7046897705) (lf 7046897705)) (node (lf 62127843434513) (lf 1117009263874179148) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192107217) (lf 8117333081340843999244) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5301723147) (lf 107213658325008) (lf 5301723147) (lf 5301723147)) (node (lf 16308986035) (lf 9298023787849274884120) (lf 16308986035) (lf 16308986035)) (node (lf 1761433) (lf 738671709124853780) (lf 1761433) (lf 1761433)) (node (lf 16577650871) (lf 945837291111645204) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330428900450345598996) (lf 107215269134380) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138001260044443) (lf 819747494782402600) (lf 138001260044443) (lf 138001260044443)) (node (lf 942181) (lf 1098989367538212938) (lf 942181) (lf 942181)) (node (lf 9335178535360133824700) (lf 9002902910864219226148) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1319055) (lf 1080981571400237142) (lf 1319055) (lf 1319055)) (node (lf 663561) (lf 1117010363385823276) (lf 663561) (lf 663561)) (node (lf 132506789388457) (lf 990866690986672136) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178789) (lf 936857579513495608) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 9003002015344788996178) (lf 7305658333200028598407)) (node (lf 90068884532266470469812234) (lf 981902372551442448) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 133605361361107) (lf 8043744299713359953998) (lf 133605361361107) (lf 133605361361107)) (node (lf 8255332403) (lf 7748479264659274694668) (lf 8255332403) (lf 8255332403))) (node (node (lf 5570453523) (lf 131954482479120) (lf 5570453523) (lf 5570453523)) (node (lf 103366039732372) (lf 9150539907251877609496) (lf 103366039732372) (lf 103366039732372)) (node (lf 138003542139035) (lf 945846088077295652) (lf 138003542139035) (lf 138003542139035)) (node (lf 2056315) (lf 9002920916466635718676) (lf 2056315) (lf 2056315))) (node (node (lf 12550643867) (lf 927848737836482614) (lf 12550643867) (lf 12550643867)) (node (lf 68723570745373) (lf 7600923341861002149928) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925283) (lf 1062977062656868415) (lf 1925283) (lf 1925283)) (node (lf 8658067521) (lf 891803990382542886) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319065) (lf 954846689523597328) (lf 1319065) (lf 1319065)) (node (lf 1053955576127045770) (lf 7896134305132256542774) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040960235) (lf 8707754990291166740488) (lf 16040960235) (lf 16040960235)) (node (lf 3162419) (lf 1044950569250865208) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 8560280145480326545468) (lf 1335429)) (node (lf 10847144904496058220550) (lf 1080956277062172688) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 61028331806791) (lf 963875879145537600) (lf 61028331806791) (lf 61028331806791)) (node (lf 110016824868412175078228012) (lf 9003074032256896827400) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5033517067) (lf 3277173) (lf 5033517067) (lf 5033517067)) (node (lf 59927477723149) (lf 9150341748868272947224) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832804051) (lf 747672311309844488) (lf 14832804051) (lf 14832804051)) (node (lf 16712114419) (lf 8707800028486463782924) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537312403) (lf 1135014318682636312) (lf 10537312403) (lf 10537312403)) (node (lf 35737953558553) (lf 1080949679992438812) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718491165) (lf 909824987639660594) (lf 68725718491165) (lf 68725718491165)) (node (lf 70926889558077) (lf 7305676355290286866468) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 103914386186381) (lf 1080971125838446656) (lf 103914386186381) (lf 103914386186381)) (node (lf 17181450400) (lf 864793387331960876) (lf 17181450400) (lf 17181450400)) (node (lf 16443547813) (lf 7748299118475156291592) (lf 16443547813) (lf 16443547813)) (node (lf 3293443) (lf 8560181056392919564330) (lf 3293443) (lf 3293443)))) (node (node (node (lf 73733) (lf 3195211) (lf 9002956972751445442630) (lf 73733)) (node (lf 2751782921) (lf 981884780365135888) (lf 2751782921) (lf 2751782921)) (node (lf 131405532684431) (lf 8855419045659984740416) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943823) (lf 8560027917512914272268) (lf 16040943823) (lf 16040943823))) (node (node (lf 42334217707533) (lf 3506557) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362412049) (lf 9150404799263056248856) (lf 4362412049) (lf 4362412049)) (node (lf 16577650899) (lf 801717705861644300) (lf 16577650899) (lf 16577650899)) (node (lf 8121147495) (lf 8560027921910960783380) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282175639) (lf 107213658357800) (lf 12282175639) (lf 12282175639)) (node (lf 67623924949035) (lf 927827290380402716) (lf 67623924949035) (lf 67623924949035)) (node (lf 778327) (lf 909835982755938374) (lf 778327) (lf 778327)) (node (lf 141304224719069) (lf 7453331372673524531236) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8117414155484147122316) (lf 954876383787122766) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127008023044231) (lf 131948912148524) (lf 127008023044231) (lf 127008023044231)) (node (lf 9076870068535266164902) (lf 6936741458422261956616) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473689) (lf 8707809056576439468082) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4764852231) (lf 3473751) (lf 9003002010946742485066) (lf 4764852231)) (node (lf 128104447402149) (lf 117653516156944) (lf 128104447402149) (lf 128104447402149)) (node (lf 16174948559) (lf 1117010363385823308) (lf 16174948559) (lf 16174948559)) (node (lf 141303419347153) (lf 7674647252368028483596) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1171591) (lf 107214866432016) (lf 1171591) (lf 1171591)) (node (lf 133603213598867) (lf 981868287690899480) (lf 133603213598867) (lf 133603213598867)) (node (lf 16711852185) (lf 891794096455729172) (lf 16711852185) (lf 16711852185)) (node (lf 66528306077753) (lf 1098959680723943444) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268893321) (lf 113262784528428) (lf 10268893321) (lf 10268893321)) (node (lf 1126003273486385306) (lf 927833887449907240) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 13060808272824844976162) (lf 1062963868517261392) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 974959) (lf 8117504231320823922724) (lf 974959) (lf 974959))) (node (node (lf 87971266216078) (lf 1080983770423492698) (lf 87971266216078) (lf 87971266216078)) (node (lf 50033081294923) (lf 1135039055815114796) (lf 50033081294923) (lf 50033081294923)) (node (lf 9150666052579048063144) (lf 7305757404690416893960) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3309861) (lf 1062958370958917688) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2751602697) (lf 3309923) (lf 9003056064037875679324) (lf 2751602697)) (node (lf 3020251173) (lf 1080983764853276688) (lf 3020251173) (lf 3020251173)) (node (lf 8929206034056162730178) (lf 9298140911126400680014) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443662547) (lf 9002857861673805905932) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161191059) (lf 878294296514854936) (lf 14161191059) (lf 14161191059)) (node (lf 1098981675118133396) (lf 9298140881439586730008) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 138003407790235) (lf 1062939679261450276) (lf 138003407790235) (lf 138003407790235)) (node (lf 8255266875) (lf 9002947938064399990804) (lf 8255266875) (lf 8255266875))) (node (node (lf 12550627467) (lf 1080971125167358006) (lf 12550627467) (lf 12550627467)) (node (lf 12685107357) (lf 9298023796645367906344) (lf 12685107357) (lf 12685107357)) (node (lf 1876069) (lf 5460866824533992112136) (lf 1876069) (lf 1876069)) (node (lf 17249050873) (lf 1098969576328593446) (lf 17249050873) (lf 17249050873))) (node (node (lf 352291) (lf 1116976278524854288) (lf 352291) (lf 352291)) (node (lf 59928820162635) (lf 8855401025763917086774) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943819) (lf 8560199052099731406856) (lf 16040943819) (lf 16040943819)) (node (lf 3326259) (lf 1098999263142838328) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 9003074060844199149628) (lf 1335431)) (node (lf 15503532199) (lf 102258474057744) (lf 15503532199) (lf 15503532199)) (node (lf 100948774286038799349235726) (lf 1135012667535753280) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135039063399416036) (lf 7453151215494289850380) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624254603) (lf 3375481) (lf 13624254603) (lf 13624254603)) (node (lf 16040386703) (lf 927825091356885016) (lf 16040386703) (lf 16040386703)) (node (lf 121510330785941) (lf 891787499385962504) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104933028069) (lf 8560280119092047478796) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10268876933) (lf 878304192388087836) (lf 10268876933) (lf 10268876933)) (node (lf 66524279136281) (lf 9150404801462079504412) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832853205) (lf 108858027065400) (lf 14832853205) (lf 14832853205)) (node (lf 68726792364093) (lf 8707628904894762926116) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914654638229) (lf 113262784528460) (lf 103914654638229) (lf 103914654638229)) (node (lf 696397) (lf 1135009369000722476) (lf 696397) (lf 696397)) (node (lf 7047274535) (lf 9002677715489687502856) (lf 7047274535) (lf 7047274535)) (node (lf 3293453) (lf 9002947950159027896362) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483200005) (lf 3359055) (lf 8707908146763358076998) (lf 2483200005)) (node (lf 57727112241161) (lf 963872580610506768) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071971074416623758) (lf 954876376337989708) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1958095) (lf 6936723446222775697420) (lf 1958095) (lf 1958095))) (node (node (lf 85771370446980) (lf 3408255) (lf 85771370446980) (lf 85771370446980)) (node (lf 1369155863667114024) (lf 8855274908481676066840) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 16577650839) (lf 891789698409218060) (lf 16577650839) (lf 16577650839)) (node (lf 16712130803) (lf 8707628896098669903892) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159239) (lf 927833893154439208) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 1116978477548535836) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810593) (lf 1044943972181205062) (lf 1810593) (lf 1810593)) (node (lf 139104664527069) (lf 8560136017098110894116) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 270351) (lf 1117005970372755534) (lf 270351) (lf 270351)) (node (lf 1035945575395639430) (lf 963883575726948396) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121098345) (lf 8707628889501600137224) (lf 8121098345) (lf 8121098345)) (node (lf 3440925) (lf 8707908135768241799218) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 8707809073069113884752) (lf 10134560903)) (node (lf 127554691580068) (lf 954876376337989648) (lf 127554691580068) (lf 127554691580068)) (node (lf 63228026216531) (lf 1135026961187029068) (lf 63228026216531) (lf 63228026216531)) (node (lf 1085498367919587536) (lf 909804095509299212) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5435957261) (lf 13086851088) (lf 5435957261) (lf 5435957261)) (node (lf 16443220147) (lf 7822347312344609701912) (lf 16443220147) (lf 16443220147)) (node (lf 51133398278219) (lf 990873288258060308) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554793) (lf 7748524305053594992660) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10805780617) (lf 131952334995500) (lf 10805780617) (lf 10805780617)) (node (lf 35738222026781) (lf 1116985074618040360) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876163) (lf 1044950569250971730) (lf 1876163) (lf 1876163)) (node (lf 2105591) (lf 8707809048879858073636) (lf 2105591) (lf 2105591))) (node (node (lf 4362346525) (lf 1135039060579942512) (lf 4362346525) (lf 4362346525)) (node (lf 12175256455500821782538) (lf 8043645207327418089526) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1117024664621449384) (lf 8560136001704948105224) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3227943) (lf 1044946171204288568) (lf 3227943) (lf 3227943)))) (node (node (node (lf 92919001325701) (lf 3178861) (lf 92919001325701) (lf 92919001325701)) (node (lf 33538124898341) (lf 702645107706527768) (lf 33538124898341) (lf 33538124898341)) (node (lf 8929206034056095482002) (lf 8855419056655101018196) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 8117459182130410602508) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161240211) (lf 878304192119652376) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 6715371533333206204444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126020867820175514) (lf 945847187588923430) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 16980599003) (lf 8560280123490093989908) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286173) (lf 107214866579514) (lf 1286173) (lf 1286173)) (node (lf 16980123837) (lf 7822347321140702724136) (lf 16980123837) (lf 16980123837)) (node (lf 7047258149) (lf 630578718380752904) (lf 7047258149) (lf 7047258149)) (node (lf 17249018097) (lf 8707800042780114944038) (lf 17249018097) (lf 17249018097))) (node (node (lf 1400995) (lf 85767007469584) (lf 1400995) (lf 1400995)) (node (lf 59929625469003) (lf 7600923351756606799930) (lf 59929625469003) (lf 59929625469003)) (node (lf 15772246187) (lf 8560226073697495678984) (lf 15772246187) (lf 15772246187)) (node (lf 3506487) (lf 7674737350748855124028) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 90119) (lf 3440955) (lf 8117504244514963456060) (lf 90119)) (node (lf 88255274378863047984037892) (lf 92361929850896) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436448781) (lf 963872580610654266) (lf 5436448781) (lf 5436448781)) (node (lf 68727060930605) (lf 8707809033486695284744) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 92369178402950) (lf 3375473) (lf 92369178402950) (lf 92369178402950)) (node (lf 7315234853) (lf 9150287705672744402968) (lf 7315234853) (lf 7315234853)) (node (lf 7852433491) (lf 9150666042126304673878) (lf 7852433491) (lf 7852433491)) (node (lf 68727597867093) (lf 8117477196528920117260) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182728842672787832836) (lf 927848735823216664) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135801968320663) (lf 819740897712635932) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398294557) (lf 891806191083634730) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846250171) (lf 9003074038853966594068) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736280084) (lf 107215269232704) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516155) (lf 100060658843692) (lf 516155) (lf 516155)) (node (lf 7852564517) (lf 8559919828922833928200) (lf 7852564517) (lf 7852564517)) (node (lf 2105537) (lf 1062942977796014122) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1335443) (lf 3211591) (lf 7748569368537659473990) (lf 1335443)) (node (lf 15503646887) (lf 117653515894800) (lf 15503646887) (lf 15503646887)) (node (lf 114912858300559) (lf 9298086860234290741312) (lf 114912858300559) (lf 114912858300559)) (node (lf 138554573168868) (lf 738667308461096972) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 13624500363) (lf 3539321) (lf 13624500363) (lf 13624500363)) (node (lf 130853293572238) (lf 6863008534118911098904) (lf 130853293572238) (lf 130853293572238)) (node (lf 134705007206549) (lf 1044909887320743944) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664461525) (lf 6272631656766815633428) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7822122132367603810436) (lf 954870333855924252) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11511308765289750265880) (lf 9297996768450533867548) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 139103053766813) (lf 134148203995192) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792886373586534460) (lf 909817289648832548) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506572181645) (lf 119857706909772) (lf 121506572181645) (lf 121506572181645)) (node (lf 6912860231) (lf 981890277923356716) (lf 6912860231) (lf 6912860231)) (node (lf 15638257863) (lf 7305649318299359805448) (lf 15638257863) (lf 15638257863)) (node (lf 3178773) (lf 8117459203021131530290) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074084997) (lf 3195219) (lf 8560226109981379395658) (lf 11074084997)) (node (lf 57728185999397) (lf 963875879145439248) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535523155985) (lf 963886874261880908) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584161873) (lf 6936741460621285212172) (lf 7584161873) (lf 7584161873))) (node (node (lf 10470137988) (lf 107212584452112) (lf 10470137988) (lf 10470137988)) (node (lf 12282388627) (lf 8043645190834743672856) (lf 12282388627) (lf 12282388627)) (node (lf 16711868629) (lf 1044912086343999500) (lf 16711868629) (lf 16711868629)) (node (lf 16577880247) (lf 891794094777892884) (lf 16577880247) (lf 16577880247))) (node (node (lf 18143619751945) (lf 981891932425502760) (lf 18143619751945) (lf 18143619751945)) (node (lf 138001394393259) (lf 8855364982673246896156) (lf 138001394393259) (lf 138001394393259)) (node (lf 140752254009504) (lf 990902975072010314) (lf 140752254009504) (lf 140752254009504)) (node (lf 9445872513900345131196) (lf 8117459195324550135844) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 86441664369572614215221262) (lf 1117009268907638868) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7047094343) (lf 1080980466318344236) (lf 7047094343) (lf 7047094343)) (node (lf 132506789404841) (lf 909801896486043656) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440927) (lf 1062952873400696888) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208417415) (lf 3244381) (lf 9003056057440805912656) (lf 11208417415)) (node (lf 1400875) (lf 1080980466318344208) (lf 1400875) (lf 1400875)) (node (lf 12470512453668838203410) (lf 8043735292514105196622) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 8255348851) (lf 7305757406889440149516) (lf 8255348851) (lf 8255348851))) (node (node (lf 3422724115) (lf 117660831105040) (lf 3422724115) (lf 3422724115)) (node (lf 16443220133) (lf 9298086838244058185752) (lf 16443220133) (lf 16443220133)) (node (lf 121510733439131) (lf 801730900001177636) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712114409) (lf 7748542319452104507412) (lf 16712114409) (lf 16712114409))) (node (node (lf 6107389979) (lf 878307492667850806) (lf 6107389979) (lf 6107389979)) (node (lf 35738221912093) (lf 8855256902879259574312) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892515) (lf 1062970465587028060) (lf 1892515) (lf 1892515)) (node (lf 140754267586798) (lf 9003074047650059616292) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 12953329821) (lf 819738698689216528) (lf 12953329821) (lf 12953329821)) (node (lf 120410416439435) (lf 963870381587398710) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255266891) (lf 7748524298456525225992) (lf 8255266891) (lf 8255266891)) (node (lf 3178801) (lf 1062963868517138488) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 8560235109484052758588) (lf 1106053)) (node (lf 15369314469) (lf 927833887449874448) (lf 15369314469) (lf 15369314469)) (node (lf 1695823) (lf 9298276008120105762874) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630956) (lf 9003001974662858768392) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5033271307) (lf 3506545) (lf 5033271307) (lf 5033271307)) (node (lf 33538124849165) (lf 756688305382555672) (lf 33538124849165) (lf 33538124849165)) (node (lf 6241820693) (lf 630578720997998600) (lf 6241820693) (lf 6241820693)) (node (lf 13724936101522781798484) (lf 7748569336651822268428) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10182981046451145187332) (lf 1080953530968047640) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 135252212498582) (lf 954848888547016732) (lf 135252212498582) (lf 135252212498582)) (node (lf 68725718556749) (lf 1062942977796333610) (lf 68725718556749) (lf 68725718556749)) (node (lf 68727732084829) (lf 8707610890496253411364) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 86322065875085) (lf 981891934036115520) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788228421268288241696) (lf 1080963973643681836) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638241445) (lf 666607515399782408) (lf 15638241445) (lf 15638241445)) (node (lf 3219847) (lf 8707709972986590625834) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3375433) (lf 8117513257211776352326) (lf 872488965)) (node (lf 31338833174565) (lf 864791188308672528) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405532717255) (lf 9150539929242110165056) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194343) (lf 7674584201973245181964) (lf 16175194343) (lf 16175194343))) (node (node (lf 24740152582149) (lf 3391869) (lf 24740152582149) (lf 24740152582149)) (node (lf 4362444817) (lf 7822239225953552613400) (lf 4362444817) (lf 4362444817)) (node (lf 12618104422856248672278) (lf 738667311078342668) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298276040563618513108) (lf 7674584206371291693076) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5838921751) (lf 1116999920441557020) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487963) (lf 8855301932278463594524) (lf 33539064487963) (lf 33539064487963)) (node (lf 139103053717661) (lf 990895278490615868) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067180253) (lf 1062939679261130788) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8117288054694580748428) (lf 136350381572172) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736550504854511622) (lf 113254932774956) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16577781959) (lf 8707601867903835865096) (lf 16577781959) (lf 16577781959)) (node (lf 3375385) (lf 9002920932959310135346) (lf 3375385) (lf 3375385)))) (node (node (node (lf 738671712145571973) (lf 3359063) (lf 8707809069770579001418) (lf 738671712145571973)) (node (lf 7046766601) (lf 1135012667535654928) (lf 7046766601) (lf 7046766601)) (node (lf 7583965261) (lf 1135023662652096588) (lf 7583965261) (lf 7583965261)) (node (lf 132507192074449) (lf 8560054939110678544396) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5301723143) (lf 10939105296) (lf 5301723143) (lf 5301723143)) (node (lf 16308920467) (lf 927825091357147160) (lf 16308920467) (lf 16308920467)) (node (lf 16711868569) (lf 747678908379611156) (lf 16711868569) (lf 16711868569)) (node (lf 9150697582724241866934) (lf 990873288056438804) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10330428900450345598984) (lf 5100634147) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 846779546229620890) (lf 837761893560320040) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 876647) (lf 945870277333106768) (lf 876647) (lf 876647)) (node (lf 9445872510601273245884) (lf 8117477209723059650596) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1269911) (lf 1117010368419266646) (lf 1269911) (lf 1269911)) (node (lf 860169) (lf 1080983764853276716) (lf 860169) (lf 860169)) (node (lf 136904835899561) (lf 1044909887320424456) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195173) (lf 945864778902454328) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3514795) (lf 9003056058540317540434) (lf 1122313)) (node (lf 12550758539) (lf 1080981565829988368) (lf 12550758539) (lf 12550758539)) (node (lf 120410819158163) (lf 9150548944137946316878) (lf 120410819158163) (lf 120410819158163)) (node (lf 7718199347) (lf 8117414146134136815628) (lf 7718199347) (lf 7718199347))) (node (node (lf 10134659219) (lf 136352529055760) (lf 10134659219) (lf 10134659219)) (node (lf 134153036513444) (lf 8043744270026546003992) (lf 134153036513444) (lf 134153036513444)) (node (lf 138003407855819) (lf 990882084351082532) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615707) (lf 7748569341049868779540) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698127515) (lf 954870335600754742) (lf 14698127515) (lf 14698127515)) (node (lf 11658900734477227884572) (lf 7822284270745919422504) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1990851) (lf 1062977062656868447) (lf 1990851) (lf 1990851)) (node (lf 8658034801) (lf 936839987327336486) (lf 8658034801) (lf 8658034801))) (node (node (lf 1581217) (lf 963853888912556048) (lf 1581217) (lf 1581217)) (node (lf 1053962173196812426) (lf 7896161326730020814902) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846266603) (lf 9002902895471056437256) (lf 16846266603) (lf 16846266603)) (node (lf 3195187) (lf 1098993765584617528) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 8707854098070271393852) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 1116985074618007568) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 61028197556295) (lf 981890277923455040) (lf 61028197556295) (lf 61028197556295)) (node (lf 110016824881924623227781164) (lf 6051198665889813790732) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 9597722763) (lf 3309941) (lf 9597722763) (lf 9597722763)) (node (lf 11476983951) (lf 819738698689380376) (lf 11476983951) (lf 11476983951)) (node (lf 16443416787) (lf 765686709819359240) (lf 16443416787) (lf 16443416787)) (node (lf 139104664576213) (lf 9002947933666353479692) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14295408787) (lf 89620667007004) (lf 14295408787) (lf 14295408787)) (node (lf 66524816023607) (lf 1116978477548273692) (lf 66524816023607) (lf 66524816023607)) (node (lf 12839492372788973043788) (lf 936846585403932722) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 68727329366109) (lf 7453250307880231714852) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506572230797) (lf 1116999922857476160) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630403) (lf 102259682132012) (lf 1630403) (lf 1630403)) (node (lf 1099008067021611172) (lf 8117233999950018412552) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3457287) (lf 7748569353144496685098) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1409392645) (lf 3244363) (lf 8560280150977884684358) (lf 1409392645)) (node (lf 7046766631) (lf 1080963973643681808) (lf 7046766631) (lf 7046766631)) (node (lf 1071971074416656582) (lf 9150666030031676768320) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1958123) (lf 8707601870102859120652) (lf 1958123) (lf 1958123))) (node (node (lf 42334217805837) (lf 3539325) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583834153) (lf 7084387477402337886232) (lf 7583834153) (lf 7583834153)) (node (lf 14430134423) (lf 76972189745164) (lf 14430134423) (lf 14430134423)) (node (lf 8121147479) (lf 8707601874500905631764) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429659287) (lf 819747502097350696) (lf 14429659287) (lf 14429659287)) (node (lf 67623924949019) (lf 954848888547278876) (lf 67623924949019) (lf 67623924949019)) (node (lf 778319) (lf 936857580520210502) (lf 778319) (lf 778319)) (node (lf 141304224719037) (lf 7674692301558441803812) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8117414157133615890572) (lf 963883583041880142) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1035945575865442498) (lf 136347495530540) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1908841) (lf 7305676339897124077576) (lf 1908841) (lf 1908841)) (node (lf 3490073) (lf 9002956961756329164850) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4765048839) (lf 3490135) (lf 9003074068540780544074) (lf 4765048839)) (node (lf 128104447402121) (lf 119852807847952) (lf 128104447402121) (lf 128104447402121)) (node (lf 16107839694) (lf 1135024762163740748) (lf 16107839694) (lf 16107839694)) (node (lf 141303419314385) (lf 9002812825677532119052) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 13892706439) (lf 105564055535632) (lf 13892706439) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 1080947480969445400) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2039961) (lf 909808494965243924) (lf 2039961) (lf 2039961)) (node (lf 13872528070710259515496) (lf 8560136008302017871892) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 88520954912905) (lf 116561319460908) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126002723126591642) (lf 954855485616783400) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1892581) (lf 1098992666072973375) (lf 1892581) (lf 1892581)) (node (lf 974943) (lf 8560226089090658467876) (lf 974943) (lf 974943))) (node (node (lf 1318945) (lf 1117012567442522202) (lf 1318945) (lf 1318945)) (node (lf 58829979623499) (lf 1135043453861691436) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080992019110461608) (lf 7674692286165279014920) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3326245) (lf 1098987168514752568) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2751668233) (lf 3342691) (lf 9003074078436385194076) (lf 2751668233)) (node (lf 4094009387) (lf 1117012562409111568) (lf 4094009387) (lf 4094009387)) (node (lf 8043744303020015894674) (lf 9298276019115222040654) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443662515) (lf 7453376395475658784780) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013723795) (lf 89620398571544) (lf 12013723795) (lf 12013723795)) (node (lf 134153036398740) (lf 9150666008041444212760) (lf 134153036398740) (lf 134153036398740)) (node (lf 1126020867820241098) (lf 1098968476817285156) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8255135803) (lf 8117513229723985657876) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111115) (lf 1116999922186387510) (lf 14698111115) (lf 14698111115)) (node (lf 16980091067) (lf 1080956277062467624) (lf 16980091067) (lf 16980091067)) (node (lf 7315726437) (lf 6051162634893771505672) (lf 7315726437) (lf 7315726437)) (node (lf 17249050865) (lf 8560136018197622521894) (lf 17249050865) (lf 17249050865))) (node (node (lf 417827) (lf 756690501989793808) (lf 417827) (lf 417827)) (node (lf 6241755211) (lf 8855419040162426601526) (lf 6241755211) (lf 6241755211)) (node (lf 16040943787) (lf 8707773004689676255240) (lf 16040943787) (lf 16040943787)) (node (lf 3359031) (lf 1062977062656868408) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597575) (lf 3260741) (lf 7748542346939895201862) (lf 1597575)) (node (lf 100616656707719) (lf 105557411594256) (lf 100616656707719) (lf 100616656707719)) (node (lf 100949364644900102929465358) (lf 7822347334334842257472) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135039063399416036) (lf 7674512144379207122956) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476787339) (lf 3408249) (lf 11476787339) (lf 11476787339)) (node (lf 11409866894) (lf 954846689523761176) (lf 11409866894) (lf 11409866894)) (node (lf 134704470319253) (lf 909801897895477256) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104933028053) (lf 8707854071681992327180) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14295441557) (lf 878307490923020316) (lf 14295441557) (lf 14295441557)) (node (lf 35737953443865) (lf 7084387479601361141788) (lf 35737953443865) (lf 35737953443865)) (node (lf 16980353243) (lf 111057050353720) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658419804) (lf 9002776810074652622884) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506840682645) (lf 116559171977292) (lf 121506840682645) (lf 121506840682645)) (node (lf 827469) (lf 105558217064492) (lf 827469) (lf 827469)) (node (lf 6912794663) (lf 6125057697579801018376) (lf 6912794663) (lf 6912794663)) (node (lf 3326221) (lf 8707908131370195288106) (lf 3326221) (lf 3326221)))) (node (node (node (lf 172037) (lf 3440975) (lf 9003056051943247773766) (lf 172037)) (node (lf 3825541157) (lf 1080966172666970128) (lf 3825541157) (lf 3825541157)) (node (lf 1071970524325265550) (lf 963883575726948428) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1974385) (lf 7674593209172499939340) (lf 1974385) (lf 1974385))) (node (node (lf 85771370446980) (lf 3441023) (lf 85771370446980) (lf 85771370446980)) (node (lf 1466419) (lf 864774696439644184) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 909804096918732812) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130791) (lf 9002776801278559600660) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642887) (lf 927848736896958504) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648939) (lf 1134992876326453276) (lf 103916399648939) (lf 103916399648939)) (node (lf 17248788689) (lf 1062958370959122502) (lf 17248788689) (lf 17248788689)) (node (lf 139104664527037) (lf 8707709969688055742500) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 778273) (lf 1135020368882270286) (lf 778273) (lf 778273)) (node (lf 8486466157489704943750) (lf 981897974504865836) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642281) (lf 8117369107938839773192) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473693) (lf 9003056040948131495986) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208302727) (lf 3440987) (lf 9002956978249003581520) (lf 11208302727)) (node (lf 1044928033423917192) (lf 963883575726948368) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 50033618214931) (lf 1117024657037197388) (lf 50033618214931) (lf 50033618214931)) (node (lf 1153054011731837136) (lf 936825693676175372) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 2214731785) (lf 113262784528400) (lf 2214731785) (lf 2214731785)) (node (lf 12013838485) (lf 7896134288639582126104) (lf 12013838485) (lf 12013838485)) (node (lf 104576584825608357357961242) (lf 1044916484390510612) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130805) (lf 8117459186528457113620) (lf 16712130805) (lf 16712130805))) (node (node (lf 720660063086346376) (lf 131954482479148) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 68723839311931) (lf 1134999473395957800) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876131) (lf 1062964968028889170) (lf 1876131) (lf 1876131)) (node (lf 2105583) (lf 9002956954059747770404) (lf 2105583) (lf 2105583))) (node (node (lf 2214797329) (lf 1135043458626453624) (lf 2214797329) (lf 2214797329)) (node (lf 12175328513094859710474) (lf 8855301946572114755638) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1925227) (lf 8707709954294892953608) (lf 1925227) (lf 1925227)) (node (lf 3260711) (lf 1062960569982206008) (lf 3260711) (lf 3260711)))) (node (node (node (lf 756688309476966532) (lf 3244397) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59927477723179) (lf 6715317487938654404632) (lf 59927477723179) (lf 59927477723179)) (node (lf 1744981) (lf 9150566961834990714964) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 8560181039900245147660) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161436819) (lf 864780748853870616) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 7084306414808068325404) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1126020317460381850) (lf 990883183862710310) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16980598971) (lf 8707854076080038838292) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537050976269) (lf 927848738104918074) (lf 33537050976269) (lf 33537050976269)) (node (lf 139101174472861) (lf 9150539916047970631720) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852630117) (lf 6936606350433440595976) (lf 7852630117) (lf 7852630117)) (node (lf 2105593) (lf 8707908129171172032550) (lf 2105593) (lf 2105593))) (node (node (lf 1466531) (lf 954848888546885648) (lf 1466531) (lf 1466531)) (node (lf 51132458688525) (lf 7822284280641524072506) (lf 51132458688525) (lf 51132458688525)) (node (lf 9224444023324234301610) (lf 8707800026287440527368) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522871) (lf 7748524327043827548220) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155655) (lf 3506491) (lf 8560226102284798001212) (lf 155655)) (node (lf 10773348921001831055364) (lf 819747494782369808) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7315628109) (lf 1116994970222952506) (lf 7315628109) (lf 7315628109)) (node (lf 62129722466349) (lf 9002956938666584981512) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 92369178402948) (lf 3441009) (lf 92369178402948) (lf 92369178402948)) (node (lf 4094009357) (lf 756688303235072024) (lf 4094009357) (lf 4094009357)) (node (lf 5704933397) (lf 9298239994716249522262) (lf 5704933397) (lf 5704933397)) (node (lf 13724936103172250681444) (lf 8560199054298754662412) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10182981046451145187346) (lf 963859940656201752) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 100617260679318) (lf 864776894657429532) (lf 100617260679318) (lf 100617260679318)) (node (lf 68725718605901) (lf 909820589593149482) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846119099) (lf 747687701855387684) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280076) (lf 927848738507571264) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516151) (lf 927841584031383596) (lf 516151) (lf 516151)) (node (lf 827429) (lf 8707493781512778776584) (lf 827429) (lf 827429)) (node (lf 3162371) (lf 7305757423382114566186) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3227975) (lf 8560226107782356140102) (lf 1597587)) (node (lf 8486322021408760414342) (lf 131948911886352) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405666967751) (lf 7896161332227578953792) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 6936714439023520940044) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362444841) (lf 7084369463003828371480) (lf 4362444841) (lf 4362444841)) (node (lf 1098999269653364884) (lf 1062924286098661384) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980549861) (lf 738671706507608084) (lf 16980549861) (lf 16980549861))) (node (node (lf 1237015) (lf 963877533110681628) (lf 1237015) (lf 1237015)) (node (lf 11511308769138242289688) (lf 864776895462899740) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 16980353237) (lf 891816086688284732) (lf 16980353237) (lf 16980353237)) (node (lf 139105067245805) (lf 936838887815708708) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121508719730837) (lf 119859854393420) (lf 121508719730837) (lf 121508719730837)) (node (lf 5302181895) (lf 1080969471201902636) (lf 5302181895) (lf 5302181895)) (node (lf 15638257831) (lf 7674584199774221926408) (lf 15638257831) (lf 15638257831)) (node (lf 3277077) (lf 8707755013380910923826) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3227987) (lf 8707800062571324244042) (lf 10000375941)) (node (lf 57727112224777) (lf 981890277923356688) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583965263) (lf 981901273039798348) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991999184976) (lf 7305676342096147333132) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1171471) (lf 107212852920336) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 8855301930079440338968) (lf 16308953267) (lf 16308953267)) (node (lf 14430150809) (lf 1062926485121916940) (lf 14430150809) (lf 14430150809)) (node (lf 16577781975) (lf 909808493555810324) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759285257) (lf 1080971124227833896) (lf 31337759285257) (lf 31337759285257)) (node (lf 102816351084699) (lf 8043744272225569259548) (lf 102816351084699) (lf 102816351084699)) (node (lf 843877) (lf 1044946171204460618) (lf 843877) (lf 843877)) (node (lf 9445872513900345000124) (lf 8560181053094384680996) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319067) (lf 1135023667417153620) (lf 1319067) (lf 1319067)) (node (lf 7047012361) (lf 1117009263874179116) (lf 7047012361) (lf 7047012361)) (node (lf 136904835915945) (lf 936823494652919816) (lf 136904835915945) (lf 136904835915945)) (node (lf 3490079) (lf 1098981670956531768) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355901063) (lf 3277149) (lf 9003074071839315427408) (lf 13355901063)) (node (lf 10994736881380184383522) (lf 1117009263874179088) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 12470512453668972421138) (lf 9150539936938691559502) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 7852679251) (lf 7453331359479384997900) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570207763) (lf 119859854393360) (lf 5570207763) (lf 5570207763)) (node (lf 16443220117) (lf 8043735262827291246616) (lf 16443220117) (lf 16443220117)) (node (lf 138003542139083) (lf 891802892548751396) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249018089) (lf 8117477200926966628372) (lf 17249018089) (lf 17249018089))) (node (node (lf 10537361555) (lf 100066497495094) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311917) (lf 9150404808059149271080) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990891) (lf 1098999263142838335) (lf 1990891) (lf 1990891)) (node (lf 8658067577) (lf 9002812839971183280166) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319069) (lf 864774695634010128) (lf 1319069) (lf 1319069)) (node (lf 1053962173398212802) (lf 1116992771199696950) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255266859) (lf 8117459179931387346952) (lf 8255266859) (lf 8255266859)) (node (lf 3211569) (lf 1098992666072973368) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 8707809062073997606972) (lf 1138821)) (node (lf 1026913085091496068) (lf 963862685005709328) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535523139655) (lf 927847081589702720) (lf 44535523139655) (lf 44535523139655)) (node (lf 110016382146554406048989228) (lf 8707908112678497615880) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 2885804043) (lf 3178869) (lf 2885804043) (lf 2885804043)) (node (lf 59927477723173) (lf 7822176175558769311768) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327672045589) (lf 666607518017028104) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936103172250566740) (lf 8117504218126684389388) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 86321931657363) (lf 1080971123154092056) (lf 86321931657363) (lf 86321931657363)) (node (lf 1107986125593821334) (lf 963856087935975452) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 51132995575837) (lf 1098971775352168490) (lf 51132995575837) (lf 51132995575837)) (node (lf 68727732084797) (lf 765702100364902436) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 103914386186389) (lf 1080969471201902627) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953551008) (lf 1116992771199516716) (lf 12953551008) (lf 12953551008)) (node (lf 16443613413) (lf 6936642379230459625480) (lf 16443613413) (lf 16443613413)) (node (lf 3227907) (lf 9002857878166480322602) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409359877) (lf 3424585) (lf 8560235114981610897478) (lf 1409359877)) (node (lf 22542605918217) (lf 100060658843664) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813078204559) (lf 8043744292016778559552) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194319) (lf 7748371178268217606156) (lf 16175194319) (lf 16175194319))) (node (node (lf 24740957921293) (lf 3416479) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583834157) (lf 8043600154838469885976) (lf 7583834157) (lf 7583834157)) (node (lf 12618104422856248573974) (lf 747674510333100044) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023543) (lf 7748371182666264117268) (lf 2023543) (lf 2023543))) (node (node (lf 10268893331) (lf 1135014318951071772) (lf 10268893331) (lf 10268893331)) (node (lf 67624059232307) (lf 9150449837458353291292) (lf 67624059232307) (lf 67624059232307)) (node (lf 1135028616763703452) (lf 1044938474623066172) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139105067180221) (lf 1098968476816965668) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8117414157133615939732) (lf 136352529055820) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 127008023109831) (lf 116553870311468) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 747672308692598792) (lf 16577781927) (lf 16577781927)) (node (lf 3408153) (lf 8707800049377184710706) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1006706695) (lf 3408215) (lf 8560280153176907939914) (lf 1006706695)) (node (lf 57728185999369) (lf 113254932774928) (lf 57728185999369) (lf 57728185999369)) (node (lf 5436448785) (lf 981902372551442508) (lf 5436448785) (lf 5436448785)) (node (lf 141303419347177) (lf 8707628891700623392780) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1171595) (lf 13086588944) (lf 1171595) (lf 1171595)) (node (lf 102816619585683) (lf 954846689524023320) (lf 102816619585683) (lf 102816619585683)) (node (lf 2040021) (lf 765693306889125908) (lf 2040021) (lf 2040021)) (node (lf 2039929) (lf 1044916484390191124) (lf 2039929) (lf 2039929))) (node (node (lf 84122774184073) (lf 10939367468) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126003273486450858) (lf 864783491727196200) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 942183) (lf 990906273606893648) (lf 942183) (lf 942183)) (node (lf 1056863) (lf 8707773020082839044132) (lf 1056863) (lf 1056863))) (node (node (lf 1269903) (lf 1135024766928781398) (lf 1269903) (lf 1269903)) (node (lf 7047094281) (lf 1117012562409111596) (lf 7047094281) (lf 7047094281)) (node (lf 136905372803241) (lf 1062924286098341896) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227941) (lf 990900775847247928) (lf 3227941) (lf 3227941)))) (node (node (node (lf 22541666230281) (lf 3162467) (lf 9003074072938827055186) (lf 22541666230281)) (node (lf 15772115115) (lf 1117010363385823248) (lf 15772115115) (lf 15772115115)) (node (lf 133604958691475) (lf 9298122896727891165262) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577896691) (lf 8560136003903971360780) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403094675) (lf 138551552344080) (lf 10403094675) (lf 10403094675)) (node (lf 134153036513428) (lf 8855401009271242670104) (lf 134153036513428) (lf 134153036513428)) (node (lf 120410684874907) (lf 1044925280483532836) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615675) (lf 8117504222524730900500) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627475) (lf 963877534855512118) (lf 12550627475) (lf 12550627475)) (node (lf 12953559227) (lf 8855301938875533361192) (lf 12953559227) (lf 12953559227)) (node (lf 1990819) (lf 1099005860212703327) (lf 1990819) (lf 1990819)) (node (lf 8658034753) (lf 1044926379994841126) (lf 8658034753) (lf 8658034753))) (node (node (lf 303139) (lf 981868287690473488) (lf 303139) (lf 303139)) (node (lf 8634058124478159274122) (lf 9150539923744552026166) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726091) (lf 7674755336560062316552) (lf 15906726091) (lf 15906726091)) (node (lf 3277107) (lf 1044956066809086008) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 8707908141265799938108) (lf 1138823)) (node (lf 12282306727) (lf 1134999473395925008) (lf 12282306727) (lf 12282306727)) (node (lf 61028197523471) (lf 1080969471202000960) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091627) (lf 666609714423037964) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10403029131) (lf 3342709) (lf 10403029131) (lf 10403029131)) (node (lf 16040419495) (lf 864774695634173976) (lf 16040419495) (lf 16040419495)) (node (lf 14295916693) (lf 801715506838388744) (lf 14295916693) (lf 14295916693)) (node (lf 16980549875) (lf 8707809035685718540300) (lf 16980549875) (lf 16980549875))) (node (node (lf 86321931657349) (lf 107212853051420) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772715033) (lf 7084369465202851627036) (lf 31339772715033) (lf 31339772715033)) (node (lf 12839352759550854397980) (lf 1044932977064927282) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 68727329366077) (lf 7674611236765148987428) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121508719730843) (lf 1135014321366990912) (lf 121508719730843) (lf 121508719730843)) (node (lf 1663171) (lf 1080966172666970156) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 8559955857719852957704) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 8560226092389193351210) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3260747) (lf 8707854103567829532742) (lf 2483134469)) (node (lf 31338833174537) (lf 1116992771199516688) (lf 31338833174537) (lf 31338833174537)) (node (lf 936862535504150670) (lf 9298239982621621616704) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16040911055) (lf 9002749775282748817420) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000834017446539126980612) (lf 3359103) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583637521) (lf 837753098675372056) (lf 7583637521) (lf 7583637521)) (node (lf 16577650887) (lf 846753699987947532) (lf 16577650887) (lf 16577650887)) (node (lf 8121147447) (lf 9002749779680795328532) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 878301994170105896) (lf 12282159251) (lf 12282159251)) (node (lf 94902964506261946789871642) (lf 963856087936237596) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1810641) (lf 945864779774967878) (lf 1810641) (lf 1810641)) (node (lf 141304224653533) (lf 7748479277853414228004) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 270363) (lf 981897981551394894) (lf 270363) (lf 270363)) (node (lf 963883583311200390) (lf 138546787221548) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121032807) (lf 7674611221371986198536) (lf 8121032807) (lf 8121032807)) (node (lf 3375389) (lf 8707854092572713254962) (lf 3375389) (lf 3375389)))) (node (node (node (lf 79187223900077411688054791) (lf 3539287) (lf 8117513262709334491216) (lf 79187223900077411688054791)) (node (lf 128104447385737) (lf 131948912148496) (lf 128104447385737) (lf 128104447385737)) (node (lf 1728595) (lf 1080983764853276748) (lf 1728595) (lf 1728595)) (node (lf 9445818464107210014928) (lf 846753699786588172) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1695887) (lf 107215269134352) (lf 1695887) (lf 1695887)) (node (lf 12685041829) (lf 1116976278525280280) (lf 12685041829) (lf 12685041829)) (node (lf 136353804877976) (lf 936830092729516052) (lf 136353804877976) (lf 136353804877976)) (node (lf 13872528070710259515448) (lf 8707709960891962720276) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10805780629) (lf 117660831105068) (lf 10805780629) (lf 10805780629)) (node (lf 1548349) (lf 963862685005742120) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 1098992666073096272) (lf 1925349) (lf 1925349)) (node (lf 115457138689183988937637950) (lf 8707800041680603316260) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 2214830105) (lf 1135026965952036954) (lf 2214830105) (lf 2214830105)) (node (lf 50032947060747) (lf 864791189114060854) (lf 50032947060747) (lf 50032947060747)) (node (lf 1117020816129425576) (lf 7748479262460251439112) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3162407) (lf 936859778536783928) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79790579942186610048679940) (lf 3457383) (lf 9003074085033454960744) (lf 79790579942186610048679940)) (node (lf 3020251149) (lf 1117024657037197328) (lf 3020251149) (lf 3020251149)) (node (lf 8929188018558074372242) (lf 8043744303011894837332) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 7674737324360576057356) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 107212584615960) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796967) (lf 9298239960631389061144) (lf 31339772796967) (lf 31339772796967)) (node (lf 990912328639266970) (lf 909818390569893926) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 16980599027) (lf 8707809040083765051412) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698373275) (lf 878307492936286266) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021021) (lf 1116985074618302504) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852597349) (lf 6124949611188743929864) (lf 7852597349) (lf 7852597349)) (node (lf 2105597) (lf 8707709970787567370278) (lf 2105597) (lf 2105597))) (node (node (lf 1351843) (lf 85764859985936) (lf 1351843) (lf 1351843)) (node (lf 7315497035) (lf 9150666024534118629430) (lf 7315497035) (lf 7315497035)) (node (lf 16846250187) (lf 7748569334452799012872) (lf 16846250187) (lf 16846250187)) (node (lf 3424567) (lf 1099005860212703288) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204363) (lf 3293509) (lf 8117477228414757322822) (lf 1204363)) (node (lf 127005875314855) (lf 5100634128) (lf 127005875314855) (lf 127005875314855)) (node (lf 100949364644900102929432590) (lf 7896134310629814681664) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 131957302051044) (lf 8707529812508821061644) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13624270987) (lf 3424633) (lf 13624270987) (lf 13624270987)) (node (lf 15973302438) (lf 1080947480969183256) (lf 15973302438) (lf 15973302438)) (node (lf 16443482325) (lf 936823495659749384) (lf 16443482325) (lf 16443482325)) (node (lf 16980582645) (lf 9003001976861882023948) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537312389) (lf 89620667269148) (lf 10537312389) (lf 10537312389)) (node (lf 66524816023593) (lf 837755297698627612) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832853149) (lf 120952655151160) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658419772) (lf 9002812838871671652388) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914654638221) (lf 116561319460940) (lf 103914654638221) (lf 103914654638221)) (node (lf 1459221260487196676) (lf 927847081589604396) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 108203214782563847118569510) (lf 6272631650169745866760) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3375377) (lf 1044932977064607794) (lf 3375377) (lf 3375377)))) (node (node (node (lf 303109) (lf 3457359) (lf 9003074066341757288518) (lf 303109)) (node (lf 2751766537) (lf 105558217064464) (lf 2751766537) (lf 2751766537)) (node (lf 1712209) (lf 981897974504865868) (lf 1712209) (lf 1712209)) (node (lf 7584194665) (lf 8560036924712169029644) (lf 7584194665) (lf 7584194665))) (node (node (lf 9463480452) (lf 3473791) (lf 9463480452) (lf 9463480452)) (node (lf 11289920813158002606098) (lf 7600923333064909127704) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 135804116164759) (lf 936825694683004940) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130775) (lf 7748434233061047418900) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429905047) (lf 954870334661230632) (lf 14429905047) (lf 14429905047)) (node (lf 103916399648923) (lf 7822347314543632957468) (lf 103916399648923) (lf 103916399648923)) (node (lf 2105553) (lf 1098987168514957382) (lf 2105553) (lf 2105553)) (node (lf 139104664395965) (lf 9002857874867945439268) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 221207) (lf 963886881576763476) (lf 221207) (lf 221207)) (node (lf 663623) (lf 1080977167783411756) (lf 663623) (lf 663623)) (node (lf 8121032745) (lf 8707664918298619166728) (lf 8121032745) (lf 8121032745)) (node (lf 3490077) (lf 9003074055346641010738) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355786375) (lf 3490139) (lf 8707854109065387671632) (lf 13355786375)) (node (lf 1044928033423917192) (lf 1080977167783411728) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12470512453668972429395) (lf 1135039055815114828) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 1153054011731804368) (lf 990868890009927692) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5435957257) (lf 116559171977232) (lf 5435957257) (lf 5435957257)) (node (lf 16443138213) (lf 8043708241229526974488) (lf 16443138213) (lf 16443138213)) (node (lf 104576584825608357357895706) (lf 1062930883168428052) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130793) (lf 8560181044298291658772) (lf 16712130793) (lf 16712130793))) (node (node (lf 1269787) (lf 136347495268387) (lf 1269787) (lf 1269787)) (node (lf 33539064438813) (lf 7084369471799921393704) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925351) (lf 1098993765584724050) (lf 1925351) (lf 1925351)) (node (lf 2056439) (lf 8560280132286187012132) (lf 2056439) (lf 2056439))) (node (node (lf 4362346521) (lf 702645106632753168) (lf 4362346521) (lf 4362346521)) (node (lf 12175328519691929477130) (lf 9150449851752004452406) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 8255283307) (lf 9002857859474782650376) (lf 8255283307) (lf 8255283307)) (node (lf 3309863) (lf 945870276460675128) (lf 3309863) (lf 3309863)))) (node (node (node (lf 83572078723204) (lf 3309933) (lf 83572078723204) (lf 83572078723204)) (node (lf 59926403964941) (lf 7084252369413516525592) (lf 59926403964941) (lf 59926403964941)) (node (lf 6241820755) (lf 8855419057754612645974) (lf 6241820755) (lf 6241820755)) (node (lf 16309182643) (lf 8707754992490189996044) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 878307490654584856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730988573316399126) (lf 756690504405811228) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810525) (lf 1044926379995160614) (lf 1810525) (lf 1810525)) (node (lf 16846315739) (lf 9003001981259928535060) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129237020685) (lf 981891933633462330) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980091037) (lf 9150666016837537234984) (lf 16980091037) (lf 16980091037)) (node (lf 893029) (lf 7305541231908302716936) (lf 893029) (lf 893029)) (node (lf 17249018049) (lf 9002812842170206535722) (lf 17249018049) (lf 17249018049))) (node (node (lf 1351717) (lf 963856087935844368) (lf 1351717) (lf 1351717)) (node (lf 59928551710733) (lf 8855301948771138011194) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941613) (lf 9002947931467330224136) (lf 1941613) (lf 1941613)) (node (lf 3211577) (lf 8117459208518689669180) (lf 3211577) (lf 3211577)))))))
set_option maxRecDepth 524288 in
private def p33189 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x106a20cc5350831107e29a841ea32709448c9519184a646425b3c25116cd456e0f6915aa2eb07e48ba4c0183f630028bec39922f945462f49150a2470e5c891512d8cfe44b2888c3972221438e2c090e2a1cf017c873511d872e447284cc52521310fbe1cb83ee87d30e5c1f443e7872e0f9a239c39908e5089e0fc822684e307ec138447b873211ea23ac39908e90eee1ca83ba85ab07f416a43bd872a0ef21dcc39507710ed61ca83b4876f0e541db43eb872e0faa1f6c39707d911e61cc8478a1070e5c84151af8b2244928b0c1fb22c10df60f2837c8f6322843d851ad844e16ac15051ab8ff6215643688548fef22843fb51a98c6219628d3c1e5072122563d48894a34b16bc2d386e8a347185c30c8570a34305d4855519f8eca0a6c0e9519d81a6033c014519b8d824666099830aa32f0aa41558a48a32b1bec292874688ef0e6423b519383ee01148ba8555018946460fb85a722560034113518f83b60d6c0b08184a31b16242eb47c1902e1f028c5c1650dea116426e518984de0d3a8c3c5a70bad4616316862b0ae1460e099830696bf059c014489f9142227a544d18316be2a2c18a8a8896bf0c8418d8b5ea3070c8c18c831f154d40462d385d29d170fdc2058e8a95673bfc243906a88ef19fc23b4a9395662a4a5cccb99165e2c8c1ac8b149db33b64243901088ef03f423b51819cd6121c70c4c01872e17ec2b84b9998022ea41ad8b9897bf071c0e6815c96cf011402e807c8fc7202c3f14ab395660c741898b6695672dc418b8bde95272acc5498311159145fe8b881e3039a06ba8bec0f308f145ee00a801d00f945e68b99174a2ef0b54014826d02e60d4a8bac05d044d45ce2d785ab0ec90afe0fa82bea2e3078c0ae4c0186be0d94600516f873203cc23b4f598dfa0d42758cf591d5e11fc7584f59891a121c7ac51038eea440a8b6c39908ed45ae0218159010545a61ca85a50771459e7408e8b081e3a528b2c6fd06a5458e0b581b0a2c317ec05282709c9f07941c74e459c9e391413c8e709c9f0a2413a8e4ea1170a1c845515f853e457631c86350ae1456e3c28392a2b345648ad83f71d39456e1fa91599d12101c742515781b6037c6bd51558ed21c828a9c039229d45460f9809304d5453e2bf839e903f21ac40f514d81ce00ec24490c3229742fc08447a990d61ea28a4c3230d151eae40587aaa28f38042428e0ca28b101c2048d86a287157c2b08708a283155c2ac8708a12716c4849513f8b12169c107513d8f0a44ee0f6839086fb0df43bc8390a2731dac1c651378fc21f2a89ac7eb0f4944ce10787730ec944c604982688fd7229c3f5512f8ae21a4430d512d81fa11ea17dc38705f544ae2c680c4a2530e5403180d70779449e2c6912580920312891c09b07d1448609c911f8052059c0e947b9915e1ee2107c6f90dee15c2062c1f7041d0306060800f0189447604d83eaa12707e4849511b8efe0e4a88cd11907f20fdc7495119a08e102c74151178bee0fac1f38021222b1bfc2b851138df614943a450a381ae428a888c09b07d9443e37f846b09f144366fe840b1b01442e20384091d254426747840b20bd441e02380ed0051441638291038c561d92880c7070ec906d60f68392836706cc0e381b4a1ff1244072810aa1fb0c7418b8bd6a1f715ec10347978f9a22a43cb50f98c62197287bc28f041143d637e8764a1e706a406150f18eea1d0a877c87d0f9d43b642688b90f5943ae3a08620a1d309041398204a1cf156c2aa83b8a1cb1c54247868ca1c707bc01b8291041143860d3852ea1bf178430750dd8bc609fc30750db817643660c6819903a5435e1a181d2a1ab206c43ec89910f9434e0cf80baa1a31c5c34650cf8d9604fc18548319062229c40c50cd8c7a1152865c831114e1f2a0aac017001e025403f814f82aa053c0e950c98b0600f4248839ea18f193c3248764a18b1224073810aa187161410450c1821642fe3e887a791061e9a36dc6db0dc21d9285ec12b0d6a42ee0a690b98db242de3da886d114542d6317865ca16718c415150b1870e04a435b82fd215f1b64856c7f51172226a855c6fb09f142a685482850506361a854cd75051636b2043c09901750216043800d010919862e886158dbe1b9c3b24611872e42a22a4c6150a92184232dc65b0eba1982854c5fb014a0faa761cec305ca3b4a853c2e505ae3b02852c705069d03b607780ed03a5428e31d84388e9b18ec21e474b8e961d643a650a18266057243cd09b03a520a63ef886b1051208e45388308f131e2441148498266074a3f0c8a70fc1209609a81d28f231e44424478d8f1a21e23f7c7910fdd1fb63c688248fb31f6445487eca13f184c3ebc831114e21ea3d0c8a90fb1189645387d6827b222c3d04139827204f401446218c4a155c310509d827604dc014509b826204bc01450998df6425e0b684f8a12b19742c4865ea12701a41135091900622e4455508f850a0a0c1398e4ea11b3d941458e36a1170a2c13b8f8ca11319143218ff4a10f07240e681b0a10b10241fc8fd8a10705a40b683eca103072c0e781b0a0ff122c23f8feca0fb41f47388409202941f620584071cd908160f78204a0f7269c22c89a2a0f31d646c5c16b06a135ce030806503a500d601a8d73005a00c470a4d73806a362c01b8d72806b00bc01a803b1ae9) (ReplayFast.packedGroup 6 0x4b1415f87f10fd61ea4447914902114b1618b83192587042444a868a8aeb15d431f860ea583022c05c52afa55e081a95fd1ab25194af601d8109217e081a95dc15904b14ae6258916ea56f12c495ac5a507754ace33680eb08c54ac610492af8d164ab643b87d0a55719a434552a98ce645f2953c3850dde21ba952c7f510194a8e8f08204a54307ec0fc829ea53f1e0c884529d88b20f4c280904aa5371dec2e786588cf319f433c47238dde1c8a166c2cd01fe19cc178529980760802352c0b103b2061a34ac6950d4a457294bc5f10c354a563ad87630cb14a4e35a812b095d4a460f4838e8f2f1e5c103528f82ee1c1c27c433982c21bbc19c523383da48ca946c6b9025a0bf2945c36b06c62e5a944cf3d047e3772943c16f04e14a161bc913ca39f0d8c8e75283a506093411f8f2aa50737341208da0a503427401482c50615441e04c81fb220d49fe18d81290d6e0bf293ec28b050a38ca93dc28b050a389293cce6305063cb293bcf6305063a8293ac13f098149ce35a86d6a4e3059c0d5526fa2b20fe4205905081ef03ec07b81d2a4db0a2c7b05103801e440a935c00d24d3005c061526782d6074a932c51f0a89498e0b58352a4c31d643808705212a15c2909c0712425497e10b82a4a47318ec06b843a8bb704b491c45d98bb215542ed525d808202ea028c0510429496e22a923d8c7648f292cc1d1061d495e038814ca4ab17e4138525388aa1512928c6ed0e45493e0a6924d8f6a1fea925d22b03094926021807ea48f442c03f524588f6129a921c12b00e20e8c064814d0f5a1d4e41d884d0ea6107a920d19d054548fe1cc839709ed48f606b82a2a47705ac0d752398d720bea91bd0a322c245328f3d1e7107948d60b881d2a4671e142a252318eb21d7427d922f839e10e2916c8b5030d48ae3df8806a39f058437791cf030d48a63d88794a44f22d439044dd82c61372911c217053e0a743b19222a44b085c151922383a20c328a6c0d7229947d60f391f4a443010c8858028a43f442c03e521d82da147c0d8521b82ee0d4290cc7bf102547163bb91c4a42f017401451f782c247da90ac16702d200a28fbc36323ed484e094814c8ea71d4c257521183a60c0415248818eb61d7c3a4479d8f3a2202907c6c30ec9483638083510cf319e43b2520b83ca48263c18390a40f1e343e652058eba0a8a901c0390171480602f807ea3ff1c141a951fd8df614743a451fb82c20d6c0c351f9905e0f428fbc6ef067547d63c08544a3e70a0c724480f9106203a8f8c25502b947be08b810f005147b612a8d80a3d7085c8f4c30d03a242ca8f3c851095d47963c29108a3c70a74151863504e147863ea8820a3bf07440ae44df8dea0f4c26f5197871a465c0a651dda13a0c328edc70709f947661d191d78d72475609684aea3a7011c05e42d38e0205bc1698354a37f180c3b4851302c61bb41e98723237e137a8e8c8590f6d473e39188b58f8222d28e6c1650dea0cea8e5c16509bd0b3e1678306a39304cc18651c7825605328e2c1e70a5615128e1c16d09f547062d883baa37f202c45951bda1de184a8ddc1770e0e13ea8dcc103030946de19d8265054146d62c585d6a36701048d8c09b018546b637d84faa32f1ed4409518b87460f428bcd10b010145de0b186ed08b213728a9c6310541453631d82a0a27f188c32c51398b1a461a898c791103944be3f187c6a22f07941c9510b80b2016c0e947c580161f122e9c5890ba544260f48392a207005c03e50ff8c5e197a87dc0870176033c14e50e98c620a7a872c1fd22ed436e02390daa1a7163c89750c383f246b2858c1f922f1055604b8154a14f07e48ce4a938afa4392544c31b216123068859108917f0a9c8cb48bd8a62462a45dc40b22a522e637c9102916f2a2454948af83f244fa456c383227122a60f7914c914f17a489848a18f0206d244cc03b2185224e0f790fa91170104869486d872e445a435c03d21fd217e0208080902f15ec87442ff85c6429a100c1ef0401099e0f9826684d707cc135426983e609a217ec38705f908560f88214842707c410942c1870e0bfa103c1ef040d080e0f78202841307bc10441f583ea0b021c6c3830719137e29884de883b14d420e47c3902e1f0a40ac81710291ff640b87fc838b21b40e247bf90da1efa420c86d1081202e436885e8f4721b43d147b590da1ed23eac80b0fa91e76405879c8fe7202c3f9400b90d6002a3cdc86b0f35167e445859e80af222c02b48899116222241fc88b107d21464508850905f22844174883915e22b242dc8af10b521be45c886e8f2722e43c9485991722162426c8b9109920ee45c883a900722e440147f591721fd243bc8831125219e44188669013220c404480191062002432c89910c920d644c88348fd322643f4479991321e623ffc8a90ffd1f9e45487e68f93229c3e44787914e1e1a421c8a710851d5e45f875690eb22ec3ab487391821d5a438c8bd0ead21be45b87568b3f21dc2cf455390e2154a3e4c86f0aa51f1e43a85528f8b21cc2a941c58f8e07123e1c7c903891e563e281c48f271f0c0e240578f2a015a005c79300151e3e3c7800a8f171e2c00547878f0e002a87bc1ef0afa43da19bc385066d0ce61c2833886770e1419d44dd8a621372256c533095912ae29984aa895f14cc257441b8a6a)) (q (ReplayFast.packedGroup 6 0x2dd43048b80a83b0f04732541b88464472a04cb5d28362d340e3816b07225022a0dc35d06c62d3c8d38af8a833017c1dc541797020d9c5b754158cd203940fa5413a8260a241438e34a827389c1458f3ca823109c873540f8562285c1b589f4a81b2dcc1b58afca81703949c7540996ba2be41b48b4ea80f0acc5d3540590de226c36b528b97a62e5c945835d234e2e9aa01c71717a54cb63b08297069d4b8e4fb8a1b06c628aa945cb1325162f4a1f9c3f325c549863b09260a4fb15dc99644ab825a12aa2dbc03f0b6d1e5601e8794a1ab0fdc86a5277a4fa49da909c1dd24254f7e2d093dea6b3161c9ac5327806e4c9a9fac03b040d4eb601c93aca72307bc9c853a780724e9a9aac57f26a9137e0b284dea2ef14148bb427f84fe4fd29f8c25527e14f663c18392827704ec9ec433986c60ce29eac497257149960f39264a43b079c90e51898e0a4622453c1f3114d22660f78898a55301149ea449d893a4aa2a00c28104e63e2a7c4c28104e63e229ffc587091a4d629fec63f16b14fee1e08dcca7f34a0c11e824b1b554fde02080bea7eb022c2f18268a7e713841f653f18b161b948c353ef8b42168c3b25353845a4d4a9f6c6b705f54fae12c858d04c14fa628f91f4a7cf026404a82a0a7cb158c2ad85d0a7c7019c1db53e1839a07240d653df8bd616242b853dd8b520ee29edc06303a54f6610e830ca7af01b437485931df709249414de98916124477d4de39bc60f2c6f44f4187820f247a05065a7ae0f041df9064a7af40f41e4902a9bf7166c1094de9879a0f0c8134de39bd237ec1e08de29bd30f241df8de8a7ab095c89553d383be052a8d5c4ad2356176a484c1f9072a16c41074907920e24242b849df83b607840ef89dea7a3219442353cf8c6615c29e6c545038e072c27d87610871112e064844b0c52107a9e5c6750d594f2605184e907d94d6601f9358a78f026413853c58eba1d843a153c38efe44229e0c351039a0c1a8dbc15f039e46da8fdc1db23f54e3e33482bea18300ec8608206a64b094404052bf89b64e3c99244aba57e12aa9dfc1a323a54abe02080868f2b121c9d645b98f2a12ba2dbc5470a9e16dc2dc92aea55b4ab41034109807604229dec5670ab2188a9ddc12101811a2e333868aa77300dc2bd8283048208129dbc5f104e1224e1228892a6af136c9ab53b58daa227c438479590a21e529d9c6690d194ec619190bca75f0fdc2f088470f2220d440e83df0002453a1fdc5e107f6136c1ec52fb8aaa4bea9d6c3f9073d4dd69ba8820a75702942fd83ee819b032c0668786a753227c36c52a3807e4a8c1cf53a788120e7a44ac8950d194e96185830d058e1e6610f85708f1f1e643c753a381e611d2896c39922594e862f783e6a73f017c1db539d895e4e6e1e386d8a7331c1c0bb8352a1ab17842bf90d4a72f07e40fb825aa38301a48e0539586ea3d6287ac77521e94e4e02a8212a64b02341fe9324a7230a4444c538f8aa21192971c08d0bc24b8a9c6c28d04114e2e19e8270a7131d049c253878df613d29c2c5f10c454e0e2f8861ea7031b1c2b8537f8bde0faa9bec5fb07d9481e9038204a19b17841ff9377219a183a9bdc08d07fe02da9bbc08d0bc24dda9bcc5371e714d969b282048f171e843c5537787fe0f729b9c1090d16118c0a193729ebf14dc7af53758f5604229b9c4a90d9e135a9b8c6a70e894dbe05180a506a549d63659274a6db155c2aa842107724dae00b83eaa13f02342f083ff213e0f729b4d131073d4d9e1158204a6cb1e843e6517d89c245f29b1c1f510d60d8c34653618ede4d7e1c687f30dad4d7644d86d8a6b71fac3e55359873e20843ea8208a6af03ac9ab52cb8b0e4b2a9abc66d08c94d561fb85e10c254d4e17b8324a6a300240fa534f8bde188a3f9c81511491f1e0fa87f30f8d2e6e1b48b9aa69b101c8a7534b834a03029a4c5570ace1ab289ac0e5007a042489a82bea68f169496d53458e2e0e2c1448baaa687189410953418bc6183a99fc01f267b004405f533b802e02fa934c04124d143561cf90d50c1d4ce601f82070fa61ea4085933782f6030299ad13108c54cce2b3855926631d0431151518b124542868c4890cce4342997c05f25ed4cb6369868aa6570564042532988421152993c29104094c9626d83dea5e743bc307487fa5e621fa991c05d25ed4bce3cd92f2a64319cc8b6531f81ce042298ec65d0ba14c6e1898a18a6331b942e853178a6e06ba98ac5892627194430f51518ca21742897c5e9225e4542988c31b06422e0a987c55f0c354c3617681a702494c2e2c786ad0ace186a984c555260f157c30f530581e20b52939c12b24e64c0e85b814aa6030c445f752ff8bde447297ec58f0e761ab297dc55f0c454be633980f3093a45b297bc04325eb056403f52f3811602da978cad725d74bac5f352ef8abe0faa976c855095d4bae189831b18314ba62078a4e93cb279418a89e6a19b103486652e78bde4442934d26900fd4b960d291b0a5c71f2c3e987cf10461e6c43e83dd016e112c30752e1811a1f4c3cd80b8a5bf108430852dd89c2444296dc4b125b3017c1dd52d7812617a41ef52d58022007c05e52d386c62e4a968c6730d594b3e07e867f05a94b362f7861aa59700fc10452c9986a0c6c5ee52c7828e278a962cba906262e3a8a4c66901ca) (ReplayFast.packedGroup 6 0x1ba25b2c491090a3aac8b78f428e271c4c5a941b9913622943fa881505fa06e41c64a93868602848f147f1868609c2389c3a316ad014e8ad871316ca2dd41808053174d03361c693a91021014e2c6859306ae1d743b1820d05c60b5c5ac86e917a21dbc5c8863b1fee3b3c7cf8bbf09222f14029838d03be032e2688a9e80a700f424890d512b2189c4098b7110821efc0728669092200f420e841900a6032c066800b0f4a206444787f1021622ec54991fb03e9414640a838c9f8747245ea4fbb83a2426c7bac09905393c962618a249e43072c0cf808705393c261d184ae97ab2a5c15c89e28de305340938129061a2e322efc5df0192038420e841f07fe02342cc860f10f6208c3e486f107bd2dd62c6859306021d743b18b650dd23fd45ba8bd125162e4618f8323174e442454f4b758b1a164c3b1875d0dd241dc2b9820d16e907961c981e501812dd63ae8763056e0e4c0e481e91fea0b8c16b8f011f760c2c01e849122922d2c5ad831b150d2dbe51182b917412d96389820d0eba16342c987630dd22f442df8b5896bb149c3a14b4d97522a8e15c8a288e2708348ad82b68e1f3a4c06c8dfc8b7b06a4060444381ee11ea1a9c3d320a10c062ad87610eba0d4c1808443051209e42de94131e763c84788858b01321d1414b82990e1e1c4c14482791e220a5c784823116e916f613c828905161d7489d85570ec21d8c2c9858d0e8a1ba47e18e6f1f164f1c14b8f7504621c3c551820d0b7a0c545b282c327812a8e1068b6e8e1f44ec5a644438eba0d4c180913b0ec22d742218ba70e1e0e2c795858b0e8a500c797470f8eba44ec5d387611e763c842c587451e7e2f4c3878b590b9a2f441908685153e2f1408e82f48e1f3c843ae913b174e092418e8da3153e056417a44438eba44ec2ab87610e1e110c2c5874515462eac1c5863b176e102c1fb8e25223a3c925c0c21706192a8e2c586030e2e469c79744438e1e1d7489d87611e560e2c22193711755110e795838b0eba44ec221470f8eba44ec3b087631e763c842c5874517021c3c5d585cd17aa0c541908b9115464cb610b91c89703162c5c08f3e96bb1d7489d87610ec6164c2c687450dd22d745d38bd317a24cb41c587171fed4cb62c68fc3063e4a2e1068b5896bb1d745ae51a787162e725aed13b16ba08343874b5d8c0608345ae519f8f364dea5bfcb7f143d3e765d58f8f857228aa7c0c6b70db13d361fb84071e993df602f91689ad70ab41548b6e9703190c79a871526f12dfe15c8b9c96e3100c5d942b7856e287415a8a0496bb2e7415a8b50856f0adc15c8b4e969b0abc302860718351c3e5ae82b71455110e3018b9c86030d4c2ad87610eba2d347c087452276110c7b18f2d07160c042e6870f04ea504c78d809905320a5c389d3eb00820bd417680f10052016c86d470f9eca2eac5d4871905ea1a147b084a117410c061a98b4d1f02110c796838b0eba44ec3b08745060209d478d82971e1a08c45c08b6e86033cb47b2838b0eba44ec3b087450ec62eac5a7871905ea0bb412482311ec236b478690b105860c045c98363160e06740c8919e888716341068ff507161d8c3ae86e920ee35ac6b6913b0ec21d143138f8f04ea3e7414b8f7d0c7608c45b58b7316e22dbc389870f0da22da43ab844316fd3e3e7fa838b0ec61d74374907717562ea45a7868506462e842688a969f03162c2c98f629ee31adc32386d9113e221a7b4c3c31e912e063ae82af05620aaca0791a714112dfe4448646969b405c2c68f3c86a716d41a9863f169a0a2413c8b7f0b263c84788824b052e096c5ba4b7f86a62d3413c82890c7e16d43b0875d0ec61d143748b811e7e3c8478886d304963dc45bf4b81841a16d43b1875d0dd209e4144863f22762e041258b6f16fe0c5419086d316ca2a447c78133052e0c325c0c279051218fc7c082971ed208d45c04b4d8c7e1d7489d85b5174e2d342c994091e424cb412d87610eba1a9c5e9928b06d20a5c9318b12a65b164c3ae913b174e502479085b50ec22d6411a92831e0e42c43ae86a725160b0c99654098b2616d41258b5904b61a845e88f73862a085c5c64b4d8c7e1d7489d8ba70b6a1d843b187450dd22f4c5e88b4d07164a2c38b83691e5e2c4c106926316b20a5c11a8f72969b18fc2df8b59041a3cfc3698f2086a71d7489d85b506a62d342c98f3d1e5a09d4125838b1e360a5c12d8b6f242f0ac45044b4d86a61d7489d85b50ec61ba45a68f3d1e5a3d9413a824b07161b4c78d8b711ee30a5c12d4b4d841a3dc413a87610eba1d1489d9217282e092c5a682971f09485e3ae913b055e0ac41558a089ee316d43b1875d0dd244ec80d8fc50da6092c10685bd96fe0abc5b843538eba44ec2da83531e7a3cb4125838b169e2e9c13186451eae50441e08f4886a708342da87630eba164c37487610e8a44eca1485bd06a62d345ac85bb16b52d3611a824b1ee10d4e2c985b50ec61d7437494290ec21d142ad829706a605cc0b79409049609346e78045242d16f69458b4d0b7a0ad45d44b4d969e2d741ae8b4ca853406c7e286d304962d6a715c40b07ee38aaa13c01700fd4dbe82a83f91d452dd62ab8b5916ea504c14482791e220fdc20193c71e664dbc79a54258c223d3aa11c3cd1b5950869fb8daca6df1d84211936f07d5507e04c80be9703))) (q (q (ReplayFast.packedGroup 6 0x422414d829700f218ec8cb80410452156c2b98b7104062d343e585bb062a1f848138f97173e0e8c8658ba324ba078c89048898082112c03f833300b2086402d825b21b6162c17a47f99ed2014c0ff87f9174e098c12c85b50b9a084410b8bd1171a1dbc35b831515122a7c2658bc9215e4a323fcc63b08aa18ec8cb8f690452014c0ff862704c609642da858b0b9a084414b821704322d348c58fbb27ba1db435b8a891b6e2f540ff85590ae6080c3e587e12196469c0ae82f1024e04bc15e82c105aa1fe4194888904ce178c32351a78232474a8cbc451088e28828c5c1ff04c609642da85cd042e2d343b68fbb15122f540f180c0a197229c044809b04d2178c8234db79f220f0c6db4fbb97060ae450c47e78fce1f3410243df874616ec81d41b782c648b4928418ba1960f7a0c4c189036e062a7bac6ed10e106fe0df81849ed3456c15b4f2181622d425acc281050a0a0c73842b78da20adc5ac9407144d1e861dc80d30539167e034863b27b90c063ae81e480a7014c180859f0f4208345c8863b052e096c7be8f75077e11547a643c581f20bc2180c30100a6167c3d0820d0082156c1e2825508961bcc7908fbb1ed1367615782b114850f1631d845507892d9615782b114950f1612d82971b3a017431d8555078a2d9283bc2791e1d0f161dc83c520ed3d7e0208f5f0082507c14e47a18b3e014c3ae87a10da144d619e82f0a25f092c1188f0aa1af1dbc85c459f80a6167c8ad86d127d60a5c1068b908b3f1d740f2859e99e3124417b86692269167e02990d727d6462c67885550b3e163414b912e99e316345b28297079633c28c5c20d04c542268448fe50c7e3f8a8a4c065044d36be8a48dcd046a36ba8a4c24d04663dba897ccf1078641da86bc6d100a53c36a118f6297232e4478650d595de0e8c57050b983be465a83bcf1304f23d227e1c09b017d3e7e53b82ad1869112e199804108960ccc020888b248d3d3e71a83f91e9d3dd67148f7385163d22368c6d1117e0abc90b4f6983a63d7e06780be9e9b3d5c1458e2c9e9705dc1aa4eb39e9a3d3c1fa8f609b3b3acc7b148859b3a08d46d543bd8c7622141de4f2f8d6e42e49094f0d9e3609dc71a4eb384f23c62755c0bf1c23033c7ba4d6b86f20302678cdad179709e46cf4b91851609e47114b65852e2d925c5c76f03be3d7a5b2cf5704f23c5a5aeca1314be110452b4a9383be0332509c2ad0892308a442d169001a3c823d1c7610eba2d72379c1cf15260a72378cded078238422f3c06709720eea1dec5e707791b466b588bf1425190630380b507a63a221dec63b077a44a400b86408bcf18ec25c93dd002e034c2f345df9bd23c0a0f8c4551bc5014e180805303e220f437986d100da0d5c3b18b7117a21dbc2ef85b504aa1bc454f91c9144e2e340f083150d6e0332378c76f03be0c841c688110f621bc22efc3570da21bcc5b88bd10ede0e0c03689590ae6189c12d8a2703c218ec10b8bbf171a14d422483150d6e3cb4795838d102620343d188410bbe21ba379c6d10eba1bcc3d0c39303d20212379cb590da21d7431d86f317a22e445e88b590bb216fc79546f3974e15643d0858b177e3df43798a9f099a134c4428bc88de70c7479183a30de51e863ae87630d421ba2368c5550f42098c12c85cd17a21b447b9883c8da3368436883cb0b3e3c9a3d0c7a1107b456c5d347a196b21d743d08bd11722176494147a18c7620f42c58bbf0ab215543d08a9f099a134c5e483b5110b2f141d18b651e9520f63ae876327ae4fe23d0c31d00ea3682379c4c917911b467598da08d573da46d646658c7645a400b80d30c83019c2f3d1e321ae0a722cfc42700d20ee22a9c0970897064c06141f1a2b607c2199c00f284d07c602983010ec60adc1148b710d5616d43798f2f066609545a6863b03e2190c22582b9062a154a225c06d152e2e7c50e8bcb089647e441e45539f8628620f8c76d0b163d9478686d10b163d942da863b03e20efc7be8f4883e318ec0f88cf319e215cc3138f570c8e50444428f4910de167402a866504261e842a985e70bca509478d43338602014c15b86ab0de63cbc7cf86410c8609642c585b50c76085c14b821922d20ccc2cf8eab062a2a545c383a309962e2a755ca97173e2f2e1d1895f89962e8a2cfc5591e96167c18a8a95099613445b28b888b3f2a5c26884cb16ca2dba199c25904222dc45d48aa1171e0e0c5e0853512be15cc31384cb17961ae409683a3095e3c4c7a5885310ae214441f859f0ffa21c420c82c10cca0ccc89746f38d5616d45b88f2f0de6190c755806d04aa1d8c5a6832106362e0c1868127027e2e8c35a882d0c762e7a416c3a3231612bc426882c9d572dc412c8eab06420c6c10b8b828de72dc42c585b5045215cc6788cf31eca3e7c12a8f0d0de641dc7a446f383e2189c3b183bf0b3a015486a876d06420c6c3688647042a2e0c44287a106120b0c4378b930de619942a950d58ec62ea4189863b171e2f0418683a3027e2f2a83bc05f0c7645a27cfc2591b5a0f0c1e58f491eae109c03491689e5f162c79686431e4e3cbc29b8f29278a1c547ce4f5fa4fe4a941c64eb387863c8a355cb710b2a0b9c3558b4d0b763d8c75986431eaa2dbc2468f5e9e872f1c1908ba09d572ea41898217171d2dd618a8a9496e31d743b186a10b9a) (ReplayFast.packedGroup 6 0x18eca0c864700a616442c4858f0ec63e7c3e382ad13e2297c9968a35062a056426584d104b629b45328211074612ac7ea84891d891f1e31d86270ec62b1c6118a49265a03242248bdd0d6e132c61883a3025a1e2e8f3841e815b014c8fc80ad066a0ab43238f8300da014c2c885890b1e3e7c3c587c721ae04a489b8a348f8f0d9c7ca8a788f1744dc1d3c32106262fda056c647066a3e0c02985910b12163c3ae8763015a1ba47cf40ad8c76308c5248a13045201b431387c7226e023e52480c90a6a07744c7814317ba023c1c3812924261eb43d987f510761e4c09e93ed083a107c074809101c20e9c85780ad0f151f1e18d825b042e2f72335cf411ea90cd63238ba71f06014c2c885890b1e15cc2aa8a270c76506419a8763153e4cb45c6863b177e1354335831517a119ae54f81590996096c5e48211074612ac7ea8f2311523b1219ac75d0ec61ba431d8bbf0c4e44dc19a45e582563dec1d2d0ed02990cd65d38bd106421dbc22480c90a6a07841c18959171a1adc09492130f5a1fd441d886f0f260bec20f841d0bca0cd4074866b074a1f1a443c3c11dc5191e15b80530b12163c3ae8763242e0abc32386e91699191e90b80530ee20abc31d85ff0c4e465c2dd8647110e227c8c58fbb248f0c547c0521780a616242c7875d0ec61ba431d80530b12188422a91c50182485c1588b65148228fc4fc85bb088e02d474852178182465c5ce8a1d169a2c1c2dd80b11d2147e62c4858f234f1d8c3ae86e8a31716442c49137842e096a7c1cf83056d3dee0958f7aa1970b0c9ca50b782524fb27ccc2bd27d93e5e27d84f502e245b27cac7610eba0d5c1b287470a5628027c8ca35055a2f727c1c0530b22162412e82190c764f740f8408f94922f740478ac69ef70e8c35a84ae9ef3220c44e4f718252052a43cc76d10f13db628e84fa9b4f14dc3a344198b7610623cbcda7079a3d5203bc79700ed390601f839e8ff31fe46fe4e0f81da05025afd135278d2d6635b831b0db114362868724911b03e40e948898d6e04a485d48418e361c5c7f940538aba014a387c59d07591ace1fb914e8b3305dc0b7847887a3053414dd0b70dad014e31d8052811f484c926927e80a7014c14d81ff011e0a14141855507a2115474943d1879642a4a0c83bf1cfd023e22a808e83df04fc186408f80a63da414d83d10b3217345e88a27177e11242aa82290ae61d8c047825528321acc0f793270f961f3c31287e91eda0aec1908315153e4cb45c641ef845239dc0f78e3c8d673dec81481efa31642ba047c0531ed20a6c1e88a27089208a40f785730c4e1c3c01f82050f961f3c3f4887d05761dbc047888927d5023e2f1808f0c19166622a85988c0335e472383c71c9916660298f69053618041e88a27177e11240ff884104b61554a0c82290ae60a5c10b8b8d111a4c9c3e587cf0f9a1f8431287e90f1a09fc35982bb1f0616647c8488d9cee0f0474848419ed2014c0ff82628c030f445138bbf089211543004599862a16642e046018aaa418c38794190c010f468ad83d0905f0f0c73f46b38aaa5064813827f1f2e0a5c8578f7888331db454443d188320f4484782970c760abc1588a4105060a1411485730aaa506442086250f96199601f820687a318ec20c82290ae61554a0c83d10cca0954359840b16fd1ace31d919706021acc1d383a5105e084e8c58212905f115471e46b38c76465c22a8e768ccb0f4431f8555083218eca0c9197060208a42b9882f0cca4c9c3e5862508aa3de435990268ccb18fc31d91970cc920be31f863b232e08a414b8e0e8ccb115474843d1883218ec8cb806d045215cc31386650b6a173412a8b4d0eda191c443882f07a2462c31d919706021acc22a8f7a908339043598e7e8f934d0c3e54757803201fa332c555083218eca0c919708aa1992359c3a7074a084a332d0630c030f04814441983fe1064142908f05062d64854829704ba0f2c1e18e931cfe150433244198c7608a42ab8573232e00fc10287cb0fc2106422a8b7f0c02446430883eb0112033c134888905391ac615c8a1e811f1f8429a88a704d2099c04783850dde107441f87570d621acc3e4441996be17345a6876d0b6a18ec8cb83010c4e191c446884108aa3a4c6fe870f143e0fe41e1841896bf18ec8cb822903fe15cc12e829716be18fc707c4551d223e5c9938db7a26e09fa5afc63b03fe097410c93dd08aa37f483183c720510c065cf82b914410a6e180829a96bb12147ca48898c760a5c10c93dd1b6d21e62dd8f70877b383c1e1903a853718ec22a855b00a63da414d8f99077a07fc140828504e6222403c8b5f0c762d7443c43bd84e60a1414081ff0c76115431d8b5d07793e6614d863b00a609cc14282811ed207fc2ad82af0562290422390cb111201e45af845510f301048048f9901320a644458878a19718ec520844708aa0ef62aa8dfd20123e6414b825d077a1fe61e19028853702a47b4805303fe189c3fc806d05362e9c51381e10c762efc064844901c21e7c41d841f07462f24265888885371fe47b4805303fe1d8c31d888900f24f74996845505352d7e020809716be497214dc63b232e01b411481ff0ae63eec14d825b0b6a17345a690cb062a3db48c5c03f26c9432e35b8b9f09962e8c096882c9edb3db47e590af8b3a4e4a14dcfbb04aa)) (q (ReplayFast.packedGroup 6 0x4574320863b184629241ef84c3066230c2320d31124950f7e318818922b630ac1cd8c1686a71a5c9e241898312002c8ad863100a63eec46a835301960cba1a9d15b00160abc1588b650c62014c46a8fbb22ba18ec52081890c6a290c1ef89f90a564ea49e286732132291c51f83e70c0e14041a9446b8c62032a1efc00b055e0ac452180530c6223547dd915d0eda18ec52082b70c6a1d843ae876303ae040c9d483df0e8a4f1428e85bd147e291c1f3864087bf0f7c3418675107a49cc5168a45042e479a234d3030db10f7e18d93111459062602986310fd2002c15882af22b618e431d8b6514822934302818909860c0452283b507bd06263b0800b22b60abc1588189149a014c31888d51f7645742358469147d11ae1b0911f147111a600582af0562290c52686050c76290429a80530c6223547dd915d16ca1db415b87610c4e1d8c28688ab2622447c51687251471115e1da903a8313014c31887e900160ac4157915b0c761d84313876316ca0adc7dd88d5148229344fc876d22ba14d4302836b0312367434c9311145a0e1c35b831b02523e64386838105961a04234846b148a115c523470da0361c3480a4f998a36291c8df8a3e8e1b1adc1c387610c4e1d8c285870d148e21c423587f71f321a020c4c76d0d0a062451f5279850a0a0c70f52518d0a20f2925c31b06422f72845c2791e2139168458e44a43749ec93c4ebb850a09cc75d511f86e6233285cc2d704c5362e1659394919b0b2c6c545238a4623324c8c2cb0d0123a647f831b12c9235646a88e9055a264246ac2af056223527ddcfbb13260ab44754fbb855e0ac446b4f9da51a1ae497687fa9f0316842ea4f7580360ee2784c73b0c4522b6088815c8fe7076c1b488ad0fe60bea5bfc1630f25256e09586b503be1dbc1b488ad21722044428889f2739107e29a84df0dea107a0dfc1d7037e0e324acc10303be0da428888ad037f204440987b10f7e06fa43ac4c3179120f609486b7116920ee165921a88af115c7ba4809820622d23f4c5eb0c391f7e0b5837305860d423eec1f903fa0c220dfc1bf02951f6e95386ef06c61ece4558720883f216c43a433986720d8c0b0924a883b3b341b6c5371d910c062d085d0819717ac30f40ab8c6e4f3a005c6310602002c06586310156133c5e840ab8c62289c31d8bbf0156130c5e4833183ba4942005c6310602289c0058bc485fb0b2c1a842fb8ece1a1436b400b8c7618c41808bbf0192014c4ad895d22ba5024313876305f62a7c00584c9179211243c5931117190bee31d8631177e03243138763265a132c5c68bc9053711243c5400b8c620c040058bd081570c8441e400b83ba18ec3188301177e032429a805312b625748ae8959281208a43138763089201c414d8b7f171a0e1c18d86b70252484c3d687b30fea20ec3c9813d05fa0bec20f841d01220384857805501d21f7c3ee87db001620243f480ab05761dbc86b886f06620db25bfc63112b625748ae876326210a6e3b3868526222e3418d86b70536484a50dc13f284a49d2180c301099e286a5b7c0150046030a5a6c0ed0249286e8ad8b6f07362dfa466c46b212d21e684d911e8f47500c26b432f8d2a1e8a180d4090c6218e431d80530c4e1d8c8cb85d122b60c045a685bb065e2f549968fbb09960ed443c8a1d144a0c541d18fd090f30ae4064878b17451c460968f08865f456c5a6876d0b7618ec180853500a618e431a88cd232e5024313876326224b147dd935d070e04a435b88791f0217fc451889b114a1ed43fa886f102a484c9f68a1d144a0af40ef8469071a2dbc1978711284e286c7ce89f7285305ac9ca535da6ba3deaa13c6b702520c840ef877107121d843ae810327a61ec43da881111460e3436b835706d21a0c3a28f9ca84b19fc1875423843201aaa0bc06d21794c4610b931088d31d843b184690d321a02a01c217280604fca0c830f11ee49d2a01c21704c11f66023812483eb1f640fa5311858e0c224a4c75d0ec6500a466c8cd057225244a58570a58b4c4496248f783fa0e6433f857091eb23d447b8570a82313545e8540f858e0c2aa04c6311ed1501e0208082a8071a4c37444578d7204b43b0876310a21fdc22b53f9858e46629f5c3c31e8d4f5e2208bb2a6bb1ad4426935ca7831124064878a88af12b42ed8457057a1a02466c8cf119a15c29d4c631272718d4029861e9df73bec9fc40538c62014a810cde1079a408281dc3a320754dee05a91faa6f305b40d6537186ba1bbc3428720a6cb1d7488452ed874604b4976478b825a1e2a633cc4b0882319a9a1c367064222b23c5c3a30d721e2a952c241045636c27e5cfe307823f2a785c0e7218109362618ba284670934119823f1e15423e9fb8b909b7709cc6dd450d8ece1a142864189816a0dac08181889723423c5c8528b80ba01fa941c5252385494603885e4916b4c0c36b47258d6e4a9a0c4c6090a26062445a8724a42f11242278baca3f30b0c86751e7827e0c3a8c5c379241543b61208eb69f0704b42564f1d8e8248ca787c06d04b938de78e82771c6d014e8ad80529c870dec310498f9d221b4c74a47c78f8e38941398e428f8f0a0c13b8f0e8c8f36041e68e9089570df4310405380a60ada19ac9f1055a2b1a056c545038e13e2029c0530b12163c3ae87630dd215547c18335015a) (q (ReplayFast.packedGroup 6 0x511621393dca8870bac39e82f0a6071924981543d8e821cec17a4e89a232100c7445159a2b2510ca1e8c18a8870c7c1918abca8835104201840b1cb951067f284051cc550e631d839728722642a1fc40908023972a1ec31d15ad50ee4e589d308b2270a8f3cb9d23ce2c22744c40507e23a22a1cc02122b950de050834701f205e2a1ac05f27b950ce0228f96a863010c5a6542f8b5210b4a0c542d873e50ae28a881b90ca206a8d0c3f51d0513be05184ef02f141b683684871e053d767578f5d1d6d3abe24284911d5d3e5e2c880c49b0b0c545b14d779f2e4dfc00f916d23412d866c282391aed2a365468b6906262d820dfc103037d509e5a78b5b062a2d2a5bbcb7716d20c545b05425969e2a1c1908b5aa81f12c407f5409879a35eaa01c48b073d35fe6bf83c11b0940f61e683c320794fb65908ba6a7af0fe479953cfa3424dfa703c48b08fe381a9d4c0f722d945665468b7706422da2765ced3090a3b2a442c31f06322e0a123c2f522b20bb2119c233254a2212117c247045e3dba7b1c57f0af23d8a9d2c49715253fb624884871fd94e769ce8d93090a366a9cec491090e381a7aec4871eb94d96023849b15254d76333868ca65b1a7c2eb53038b4216242ea4fe38d4e1a5c8c24dc79b8e0f347f15007a00e376c1e48dd4a00f0f341e59006a37b0a448de52ed8cce1a1a964c3c31c513e2633f8f88a58b160410352a7879a405a7a6cf4d050a3a4c1418f4ca4f72e440055273a32e4f5c5df526fa58a2a5a5a2cb45089a111c5994b45967211045a2524b83ee082c0144b75a58a2dd455051fb87923f2a542cc1918222c9c55e8c1717ae1db408181d7063620f24bac9751509479e1ad83651729470e1af8bf8981b03dc23a4b21981a2c4c1ac8b2092eb0c8453e48e991d225d28dfc4851de946e6106861e91f30c541908aa891d323e419088e8a2ff162430f515981e2049273ec3c31cf9435634f86e8981b0d941ad8b9696931f749d247998fba04fc0f7940f0f312c6e27d847a950b2c6c1898a8492eb25d44884b2396920d741b48b2296932d241ad8c0ca1231154832505187f23f5a81dc5210e8540d68ac840924dd40a629b865aa04f397406c8dc6a0370f4c741501580aa08527ddc51123713e7e03884510b7620b635a812b10590cbe19791f69f33149c3a34f958a3e470a7c8c0710a6e3652541c7610eba149c5414f8981fa11e2752c51d0e8537461e18dd09b7704648b84d8b82020bc22dcc6b9074604b42dc472585861c941a84c238d6e0c54066470f80aa1c3a51bc04100fd279651b89e506420c6c5164a37949627cc1898a3697e714a48fa4b7f838e151257bc36901992b86009802101792a96163868094fb29fc18a8a7c932b2ad418a8aa491f323a418a88f892eb2654189897495870fd42048e869577163c30d488d8d2e0b1c17640f581ea2232558c76f07192a4e079812495071aa43a340cd8ede033252fcab1062a2b1a1d3c3a72591291e3b78a9294831ad435b8bf2947b04ec9404a1b8b160c02509c5a9076928062c4830088df1d843b1856d0d0211bc01449918be60faa4add073078240e2486c5bb1c1223f61e190348377025c04a81d2811f023c0dd863100164d9436848d580c60ee244dcdbb1b591c4605081d2837718c40058711055e0ab453b8763011e1d74884932d146a1adc18a876f0c76297c02988d51f76457431c87610c4e0c0447e84cb14da0ed41d181bb07923f42388c75d011e4424005890d16ca1d8c318932d056228b435b876d0c76290431c80530602132c22385bb148a0ed41d18711204e213426885371136367481a848b0da92436047800b0c621d748848763265a3e44524863b1846032431384cb08921e2c61848fd86ca0d64500911f147906ee3c587110376414442b48ada13622b401447db8d6a1f6a45fc15b03a51e8e0f1811922fe06bc03d807902ce05a401481f703fa0baa392c1cd06151c3602380c30d2b007c09246419f123cd413a8f168a4730742208c1088af0c844ad43df8ec21d8c238899086a70c844ac433796fe1eb2197d0910e450c3e1bd913c85a30714403833683133a9413c8eb4811f002c029863122b6023c187890f121a2bd4563915d054e2a441a980cb15aa0cbc574818915620c541ef82d115050f7e3b7836503b6143c05a838d10261efc0c391fb02be362c55d43538c622434487915d0c762b8431c87610fd22bdc1a984c315aa43541da8609088240a429b90370a26141c541852315e10d4e3188ae907362b52187c08f22b618c431c863b0016014c15788ff11fa2b24180835301960cbc1874353957e16ec3f48acb0c0a0c3c261845715850c3e55e839b15810b462958352831318c418086350c7218ec3b187a2811f0f7c0c4915b0c6218ec00580530ec63e7c15b8fbb11aa4574320808f055a077c3b78a5f05a21a542618f9514da0e347bd885510250b4631881890016456c7cf808f055a29941cd8a56811f18c40058763056e014c46a8fbb22ba190445f86390c76189c6118a49142601c4198808f1862085c09f8a1b061e0ee416886d9802e034c8f143df80a618c40c4915b0c76002c3b18f9f056e3eec46a915d0c820f7c15681df14be29e49a1881110a2227c7bd8a6d0986299417d86b726223e421efc763001618c48ad81891f3e0adc02988d51f76) (ReplayFast.packedGroup 6 0xac1e4931d09ce0e5c1f5911d299a00842018405198e3314a6490c70a3a186aa68d3ef0ae1533e009802502491a560078694a993168c3618570a63b020c2f7931d07c6532420194cd8a6a130c28e84c91876532e6218685188153261e48d6d077e0f2c69e8f7d194d4c762f985ef299200ac1e48d6d0abe4c72a64c5f30bee157ca65863d079200ac0418531098614e426485d10eca100c25994c9188d532ea6585f30bde157c015931d887e14e4264931ca99717cc2f785f70792020c298843f098614e432b876518f612cca64c4851ab5531e258849309c24fcc2b38472a98b038c95e54c3809202eaa5fc8670a2d4bd62f785708bd3330497a8cbb191a158496d40938a6a14c404985e907c152f630f86230c5e1dd437d87650d864e0293ec66707e6210c447927ca7a312c469d460b8bc252d43eb860aa72300640925359885e235298fc7d521c500ae015808299c314d42988ce0a5eb330465593d5197545f624881068937126c8be45738a624bd21f9c5310a66199c22f402b8ae61554298853307e60f2c1e483bf194a34ec02f92d90962356c242866708be1e4440e802b0a66199c298848508be212c3d5814302b2337401e931e805728dc03f8cc5005610141cf52358a6214cc3338481246a4f4422f52358a621c542408514a2d7026c01443f38b120f2c1df9235297e16342ac85550a620fcc6488c9b007e33ac65093d50962323c1dd84912192006440e916d10ce124c97a8ca299d714c4299916a87e71634298853319d6339c01f83f31a6e45ae2428667297a453a1f9c03f0ab2155c2b9916b19760a44965935907e611f424584911a6634e48be8cd2a2d714c48b5914f103220744118867296a34cc96e8d3925eb1c5428a516b8916124469c8cd302b24d92675c58d0aaa4b6402f84b125ea33ac8b5849125ee33628b5c03f0aaa4b64258805f229e20843ea94c319824c9c9c8822922d63362a61c0412983132c03f52f580be15cc2988533090a199c22f8791103a0e7c864802b007e4bd466554bf8b1a16242b985550a6214cc69e8cf3194e4b6401f84b11aba1214333839f297b44c422f52358aba156c2ab8555080a100c1f88cc71a7a329c6a4911d085e010402f85e72222026c014923502b601fa041c083297a0f242018d6f0b1235c2a5ec08307960f241df84050802100c1f88ca91ade34fc6648d691ae2352c2d28f7d085a4b642f792e7096e139c3b290c70e6e186aa5ac5350a6217841ec4d5f848a4fd2670c08d07b5020ea5a8ce1007a0f2c1e483bf195235bc69f85a500be4b642588d5f090e52e43c8881d073e15cc2c38cf504ae01142eb84cd010552ee0bf8516a97314c429980e708c152de19088b4a96b52d41e58ca8a96b010c1df8d3f2403056490042bf8cda0afaa59c779227552c623f9358a6cf161c9b35325808a017499253b18d821d92037c1dd00de4ec2a57c63128954df6052937ca95b18c432f865d0b4a522c8a690a30be202941f68631212a300433c948729321b0c37f8680a94301a4a5054ab86fe1d2aa54c5c90b8615c2a53c6bf0dd15296624845114a139463c0862f0a8a072c21d4e379c6e0a0c1398e50a947004c01080bea7d73a6c1e08e7a9b4b36941e693eaa94316c41dc4da59b560f046d2549f89961b32a46c6312166523414f522b8abe155c2eb51d189be474435251f782c247dc91586a4a5631614958549d9dfa0fd4774549b802e033c11390b2a91f1844a4783eaa93319ec33b8764a92f1b0c3b2867b098152560679493868a4952a48d37f0c22523e06782a0a91b033c138548ba2d2169446a806921651f9e3f382ba83cb1e0c0f254898b4e089aa43c6710cde1d92a42c113023e4672a41c77b21f128ee538835d147552062c485d0a8ff1af435d8570a8fb1dfc88b547b8ef6468c35d86910dd151e6229862f28ef1e0432f525783ba495aa3ac3e5087951ce3b98742a8e300841f648958b0621ac3348894a8df0dcc9315121872a017c03d9120a8db17bc1f74a13876a284ca35c5ad0ec951a69f785d0a8c7518c2ec4dd19ba23f5208bd1c1054618ec509410f822e043c8ce81d302d247baa11d2a10052467402e82a2a0db41b424885dea17f08ac11e8f6ea0d701e4a11500d8a061164835471f8daa3de438f4dd7a01a0f346eb4105a17e0412a33c56d0ade0b3401454658ce611caa31c2590b4e17426cec5610ba130ae6ce8c2b05720ab45e24d9d9b3a290aa30c7710ede29de53b82ad17a1367653282af144530ae5d08d9d185530d65d48b6518693dd62b28f74a8bf158446a530f8aaa4c3aa2ec5030d0a2acaa2dc05f010151662fb83e6a8af17b430e54558ec21d6432c54538ec21d64a268658a8a31d843ac865ca89f17242e1820ea89b17142e5820ea897173ca24c77b0cbd04362c3848701ce4af2083c10d0006041aa23c5a50ba947ee11f932697f74f640e590b28aeb1784142857496532ca45fd836318493f2e7e591fb077e3f42868c57d21a13d8e2c38f62a6cb06949b24f6d8df63db2500c6491401233638088cca6231b1498850b7863642da41dc70710754c9e2c09326a7f31b149fc511f8e02447a941c6fb250507be36581eea83717cca0d532d8ec21d742d09303265a1d125bbcb772892511c60c544986220c7c5f3544786322f5a996c6a726594cd633380e72669))))) (q (q (q (ReplayFast.packedGroup 6 0x29ca274c435086e1d8c0e884c088e313d427b8761245d11a628883df82060f7a218c17723b50f7e0e081bd03860d8c234818481072d6485690b6805710c4299802b0106133c1ef84e908e21eeea6c8c4489d310fc19c853318aa113c538447181061df421f83df24ca1354267802b086214d42998471038e07240e5853b03da13ec27b875f0ec211dc21c830b15ba2d0460f8beb06262562238c08309aa00ac299847115a2113c4f644718056020c3be843f07be499434084e908e20d5c1c846818a662cdc22789fe89d300ac299847106d2304c2278a4488e3040c0e081bd03863eec234c7bb0f620f2c0a443df80560f7a19cc7770d01020e01580830a660ce41ef851d0a3611a4a6c80830a665372234cc5318aa1a1462243df8a6214cc9c08c4e867300ac2988533263a10c421f833924624f3219cd4e90057237c26484cb086200ac041843f06721ddc1ef847108d213a4340c51d16fe3db2274c5350a62269c61f89a5086a12dc1d7820f0ec911c646f83c9010612146ad83bf27a111a629a85310602280431793c5299a30fa1efc43101061004242840507e212446a28cbd19aa4d946a143398056237c26484310792020c29a843f06721d7429c878129aa17442d284350736532a19cc8df0992132c21883c90056020c29a8531037a10fc4718a6924ca11a46208ad7135a26bc59d8c610206144427487630ec202ac1ef84710d02301c15e833889d310d421c84b1075e073c37f84fc88d314d434289b115b2310c59e84e902062de4234831b17d204fc3658b490e0618cc3b24a6998b21a1462d48e38736237e53488e30a76130c46f93d92949237e26188e30a7210c42648a6d005614c421f844d089e237c3178c310a3a31ea46fc4c30a6210d41ca84b7075e298c46f87650dff1bfc381857094db14d461d844f14b529a647184c90996130c1e494df0a3a147c5368a6915ef1d540de8acf1822313457b8b3494d3130c26488e30792537c536851f0a3a132c3aa81bd089e290c4f58a6913fa2bde1908af698630f2401587610c5e1fa4a3484031ad929b6625844f14cd238e26184cb099210c46188535087e11342278a5b217615140e58a650c5e10e2218c3c9005610fc21888e3098648cc26584c914da31e464394df0a6a10fc226844f14b60e5ca7183e3217615140e388df14ca53442e2911509f142ee3c08a64990f10c447184c3099613241cd8c798056020c618849118f20e5c29a853115a62b3456b890107c61a1456c87770df652f43a14c79887e48cc1e4802b0a6a31e46208a59087e114462e8e510f0252b263cc3970a6a14c4234831b064245646078c1517ae0f8ca704c31887e48cc1e48c4b159e304419090bb00e22942536c3c9010629b4a6a8c1118962b3c19094e694db0f242008d6091c710fc1e494e9086248cca768a53072e00ac04187550a6206f4299844d089e30c42a281c703d6079ca6c8a6d14d6238c52289ed221e27fc2678e5107c615c453785a5064235842348181019930c63aa8531037a14cc3be87810eee321463f8c3118f2321c1f184d10c362bbc19080cd0e2e53aa529c5331826311426784d118a62b4419090bb00e2294aa76d4e908620e5c1e480830a6214cca6a94ed073626846278c5307c61df436f8a5308a2314431794a90dfe1d92a76c47d087e1b3c34284d703d615143c0877718aa113464354eb8e323592a74c5350a66297661e85330a6a113c52e54e7879642eaa72c32108d153461cb84ed08e25342a71c5d90bae169472854e18d961e62234c755037a070c3a78468a9bf132c261853118fa2b9c6148321217601c453144e980ea13a2a6ac48b1ac113a619190ba886310c4298853309d24c7698e8c4e89d3139c270843109fe00ac04185350a66146c29c851d0a3e5354274839b18c513a621884e909c2146c01594d7010613fc27385390a3a147ca6a853307c6537c317861b29c2113463c54e1880612146ae54df8a661d9436f94d929bb113c538868514dd53662278a60a9af0f241df8d3aa9ab0e5c29a8533187a26846228c55166e0f8c3428c5328fe1354568810329aa02ac3b254d5837a14cc34082bd05960ce460244e9886214c429994d509d2313aa6ad4d509d313a427384310a7614e4509842f085a51ac2f381d2a9ab10c49c0c5310a664c762278a6a886310c498e853b2702534e05183eca1771d540de81c30e9e42ea9f9c763085a13029c0d381096a4c740e9809f27e54e06218931d010614c49c084a122220f9ca698485188e10141df94cf1975534ea6a94cf897210bc0e95381810610c498e938098cb14d429884c318c94e06298911107da027c9c08cd91982124420284c3188d4e062c1848507e61e4440e9381080a00e41cf538183a612e41df8cba88634c741e4808309c2139c27494d307ca130c29d85390996132428f94d91ab612141f98791103a535c1cb802b299e537409c81d3085e10c42609497270153761e4804329b70f2c65254d9872e00aca6c94cf299251a43178764a9b3020c1cb802b29b65364248844f28d218bc3b288df29915366a6c9468a9b70e5c015808329b61244864899d10320efca64884307e634dc2168764a9b733642429469133a18bca648764a9b3100c2028cdf1956431c57094c8a9af33748648405079633148d98ca4a9ab0efc69b54d38106) (ReplayFast.packedGroup 6 0x1d540de877d0f021ddc3c292cd07be27fc265883d167a2ce45408b1f164e2cec2dd832106ba033241ec02b13fe19d4867802b0d0606f43a78a8514c2313456c8c6117d2040c190883c94c300ac3418751038206f43a7836914c2298c6258bf515ad298e3aa8c05148929865f18be706a62aa24ffc7550a66311462a8c53166e304c55b8c0527f22f9234cc699005527b621a8a7308711eee29c80ec885b4a6401d80e5229503b601589ed093e14cc07687bb085a114422784c9005627b424f80ed0a6210fc6238c490a3a27fa216c9ed0056127c0768531085a298a1e7c531099231f42658ae700561a0c3aa81bd03861d3c61483cf29bd10b6076842d14a12916567802b0d061d540de81c30e9e304457b83cf86420f3c1e8442d805627b428e84c901da10fc2268a45085a2992522c44d0c5e29924f6c0ed00561a0c3aa81bd03861d3c21f8545246607ac4f684c3099229144f58a6714860c8461f4a45887e15144f684c9098607ac91980ed147700ac3418755037a070c3a7844f159e30446258071147527b621f854503d648cc076802b0d061d5429881bd03861d3c29989ed14d630bc5768c77099e01c451d8c8093db10fc2a281eb038e48cc076802b0d061d540de81c30e9e14cc4f6844f188a304c5688071099e314c51dc32107a127b621f923300561a0c3aa81bd03861d3c2998a61148a27b4267849514de42ac947832114762fe2234c5310a6630bc1908aec81db11a421f80ed0d9e11f458c8c078a8a07ac26b4b19963203b401585310a6610fc28e873b189e42d42268c7e963300ac23e84690d9e2c64356866f0ce218ec3b24c05862a1fca5accbf506ae44f258cc0ed15df00ac2c5855503da4b64a6b4ab7982631541a98ad094eb14cc59b4a558ce219cc84b49ff8c5e10b6a43842d0d5922d62c786228d0305dc383835088d303b429988b508d21a041cd8c528d0303b40158533087e13543728ad1089a43fc577446981da00ac23e843f24ca050c26b86e529ae07b496c86370d0200ac36e89fb220214cc1cd8c5508d230124fdc6fb0ec9238e1b48bf491bf169496c48b581da14c42998c810a6203b4299843f00561b9487f814998fe113462740ed8a62052407684c913fd10b62c7858b0cad03b621680ed0396132c36780d5005622d41e583bf19364fc451b81ef1976346c1c980db13c922d621f814921fe237a216c0ed039610fc2a286cf029211f40158531086612dca43876525fa1ca4356858b0cae238a0f6c3c929b5052607681cb08fa00ac34187550ea207040de81c30e9e10fc216948724ca132c26485450a3a13fc97e86ad0b16195c45a843516f212dc88081ed029122d621794d68c671014663447190f64d02216c0ed005610cc21686e529ad10b60768433005618bc52a43df8802100c6b240ed81da11f421f84c916b20f7c2168b19087612dc2008632885b10fc21c840316f218bc3f48a7487bf00ac5ac83df099603b421f92650d061d543a881c1037a070c3a7842d087210dc31784b108e210c427f81ed916a07b459c845113f522d656c8ab715022b541b185bb22aa3de436a442d899211f45ac83df01da132c21f9265163210ec25b842d116a301c56c8a810a2218ca603c02b0d061d543a881c1037a070c3a781ed167a2c7c593832106ba2fe61e883cf148d22d691984e70ec907b63418103116a0c8418d8bf917d2306c0f690ce97f32fd41ab8363227a2fe25fac511244e3eea5acc0ed099210fc28e8b590671274608194b687bf03b4264843f24ca0f7c4e8851d16b315140e390ab09622d624e8c0ed087e49941ef802b08fa13244e88b19290e1ab42c7858b0cae100462e845114b12d6658c843a885b12dc216910093a303b421f926507be132458c843b096e2742569c58f13df521c35649d188fa18ce01594870d5a1d942c584e7079235821efc02b08fa1324265843f087210dc19c862f09624c2c238843109fe2d640a4cad7167631841ef8c0681db10fc5fa853113de03b421c84370c6618bc1ca84b1099228cc01584c91436132c298814916f211344e88570829314c40a485bb18ad052601586830eaa14c40de81c30e9e1b546ad83cb1146121c3da814915a531662dd8d2e81db0e5c4f7843f08fa00ac07684790962009421d80ab0b16535a618c58b0d5907b60f682db07212fd631b83af087503b6264843f163210ec1d780ec963300ac317842d14ab286ca6b40ed879210fc21d84b7099611f44f7802b07961d9452a8d5b194a121c23f8cdd1ac2010c29d94cf01da29a60c8812494ab17dc1cb858b14d127be0158c310d2600ac4f794870a6218bc519cc89089a31624f7c74f038606f42988755005619cc33a868314aa132ca43862f085a49d451988b513dd28ce62d831b17ea11445194a55805619cc52a813527e6521a52ac531005619d458c8a5498b7433c5578315158a22844f7c9ef08a22bc258cc5310206316c190831b219e2f6c88b8b1898b700ac3418755037a070c3a78c3f8dae228c3da83cb029930c621f84390992023a5bfc3970b1e4bd25bcc02b0b1e2d662018a7587e235220b8c171005129ce0e7842f09f929c618d8f2e94db48641c64a69a8e215c252acad3089e27ba4ffcc59089e29d2471c8e314e6113452a48e3889e114462b48df91be14c4226845114a9237e2988c57089e)) (q (ReplayFast.packedGroup 6 0x89c03082a095af10841dc4ad589c211e2568c21705450ff636091c8830f05841b18186836f142c0db40b9811a060c1fe80b8959f1624328861a959b122c9d34ac98ac215642eb4ac586de44ea4f9c9f315420ab48ad8ac8957f19e416a4ab98a6e06b255bc5590c352abe2c7861e955716441314a858cce039c9614a81867e0b5253ac585271929be23f8a6e9403095450082a294e70e9c57a4a6f8b0e4e9a535c1cd06a129963c1913a85fb1c0417e4a63a61e174a530c09d0e212976271847293073fb47654903930a260c01449019206240401449ed93da205215fc0eb26b60afa52dc4050816418a3c5c5ef07d9111e22386290f1529562e385cd0ae1294e4748985135e267c4d889691206077c3b39250948b383c0e94a3b947639741f88e5a94771014828478588061e12519cc1917ae0c6c55e49ff9f12127417647878f0e49ba4a7c1fb1722253a4fdc56b0aba186a4f6c5690ab6186a4e8c55f0aae1742471c7810c621d92466c6c106152296162830690b71d841a8484fa30a196241ec45323e9205674485372069203e2108f7c9013160497993268fe7467c3e947bb970a2e7418a8bb48f0f0e245ba4785918210142008e9c8eab1b948da47518bc6184a0f9c04b2255022e0f9808b0f0d1b5e04c93f68d331614956935c88cb039c244866708c919d633a8ec1090a3afa33ac491090e3ed2321c7c90409148e3c186588a37035ca5044dd82da079c28f81ae87bf140c45e43378a0a13720f6c1c90725070642d884e81db0cdc0a540ada30a197a015c43f0a661d3c0e181bd038214c429a87510eaa00ac34180ed015a31ac63284cb09922b7c63881ed168620241908c2124662d6489e873f18e507b629a80ad01da14c40f69285184107b6299853101da14d40568c6b099210fc8e28c7318e2132c56f81bd0642190c452881526862ef20bac5a5076902b605684c30a3502b60ba81ed01da00ac21f80ad03ce4714932816d14aa1d6427d86ad0aae447490e82e7035902b60ba81ed087e48cc076802b0d061d5429a81bd03861d3c05687770df60ce42a28397038e07ac27c86730a4619d41ef858f0e7a35dc9bf85ef0966008404d85710f0a27ec226862d168a143c66d817d198519d634a82e726fe1d22291cb33159a30ec60789d1188102b60ba81ed087e48cc076802b0d061d4429a81c1037a1d3c28d84cb015a0f7c34c40ad8b1e4c2c35687810ce219cc056451b81da53a20f6c0ed0a6a14cc2648a5c82eb03b4015817509921b94a6b939f03d905d628d853501da147c0ba8b3307362cfa0bac51b0a3e147436b84cb005614d43aa80ed02ea19d49e5852315b62b945718abf180a433c55545238056147428d874f038606f40e085350ea21d5434180ed0a3e1b5c26581750cea1ab427f87f3101e148c633836906421eea407c8e317ea0d5c41d8b288fe731a463a89d118491e1607685351476296a0bac6d7099600ac3a781bd038214d43a8868301da1fcc3c286ad0ace05d23f9cacd18762d6462141758c4603040ba46d7805614cc3a781bd038214d43a880ed0a7614e45a08c3d0f0a1ab436b8393183d19d6076802b0d061d4429a81c1037a1d3c28d86750f0b00ac2c7855701da2de488e81748daf31bc63186830a22238c1b48add09aa31b49fc87bb062a2faa34ccb330ceb303c6218acd11c630ea319c51d215505d6201863282e305d40b84543808245aa234c81b0a2d1136696848d19a10f9616f8350879f1bfc5bf84fa829348b439040ed829203b4015843f0f021ddc29c923107c62aec1ef80ed0f0a1e043be8533079e11f42618a5318a616ec62843cf829203b421f853924620f942a187850eee1e043be844d0eb200ac3418751038206f43a786ad0b160f3c265846929ae12c49478699148a19d462f8c1716720d4c56a469998c22b5c60c8c4b16462fd459d46758b7629146b0847f1ab511a601580ed0eb211340a4877d0f021ddc29c8543087e48c41f283cf0d5a162c0b694cf29ad0f3e356858b0a66314c6288c45079e29d40b6909725f245b499e81ac879f14cc62a85110b7635820a4c0ed0cea05243c28469079d191612a85d888d3130c2688468879f03b43c287770f02052433a86cf089a00ac29886ad0b1e162c29c83df15de132c1e787f3219e47e47c482db182a14c419089ed15e62bc41ae8c588c8700ac34187550e9e1b5a0a4c0ed0a6214cc3c081490c8603b43bb87810cea1b3c226802b0c8a130c356464580561a0c3aa8531037a070c3a7858b03da132c03683d115e1190e07687770cea1b3c226802b09861ab42c7858b0c8619146b6467581da1df429887811465113607685310d321df43c08a3300561a0c07686750d321df43bb8785101e132c298844d219e1fce3f98321062a2aba3f9cac506362f6a226c0ed0eee1df401586830cea1a643c2880f09860f3c3c085610ab2174426585390a621fcc619844d18291fce33985310fe6322c41e8af28fe71d543a786830dae229440a81bd15620d5c33985310fe60d9c1ae89ed119a2c424f6c5311572302c41ec5bb29ca356c2418d60901f1d6c3aa8531037a1d3c2998c83185e3204407935f0a6614c46178469062a46645f8480f8a6214cc1ab836906ba2d1c83c8c088f771c844078ab08d3303b421f87590eba00ac33989ed0f764a3c84b86990ab2) (ReplayFast.packedGroup 6 0x742ad80230ad2158c00a8395072e0e744788905098620f42948907121624041d4c3a307a6141c80f439d930a11f400e8015072a0e5c1cc807f0986179463f8923136a230c41e812100e2266c4db85071be238046f38d9507ae0f5422e845b07520eac01e839d0f89179623e8395072e01c44e783a30bca378463e8de707ea26ba4e7c4c3072e249c41e85291392268c1e985071be1179603881dd0bca24be19081269227320c00e8015072a0e5c1cc891313ba24bc41e81210a52275c25386830986273c64389db130a26f4477807f13620e8c0388c8987a63782643c6b50eda16ec36a88a310aa3dec62c89bc990705ec6418b6f136127b61cb89ec9907320c2618027003a008c00a89af1202268c22b812691f70e5c1cc88fa990705ec5b7c55b0ad20e5c3118b6f1029252e1ca83991295240e1ca83990d6a1adc48148ff869a0d3c0e388fe92ff1bbc376897e990303244c54c7f936614a44914c7d938a14a44964c7b804e00740118015120131e60ed8163030931d601f858707ea4da49ab4c738b0e1992638c6c1061111c62bc863f114e0fdc3f0847098df00fc636c4850d3131a6299853108cd319e367935298c7161c9514c5f8572049a535c77f2275265e4a183a31279183e2f083f70c1d264e1618309060e1d7c535498d8c52262e62c899a9313167480a4987878639da4c2c395072e18bc229843492ef147446b48fb921610c447d4127a2b6049a4b2d27512d1252e468927511c924e60e38390923b0fdc8214903923249d449348ff8eb20e4246bc39707324e1a3dbc9031249061e74f80d91c19049e09386311325049e62c898711ae0e5c1cc8993130a11140938977086226341e981871892252c1cb85371d05061e4c28399072e10c44c683d311ae11144a58c490f7a3a0a093c8d718b2261c4c284451326049c0c3899718be1edc48e883d131a0f4c624894b0f7b0e541cb90351cea19441e08e868f6f261446b801d004600541ca839702f602c405e839b206a262432884d111fe01fc0388d7e830f049c46b8c59130e26140118015072e1bbc3de891d017a0764058851306c6061c74287b707a6200c8db923f13191ef61ca8397107a26341e98507203e0e6c1d189890986262a093c8d7130a1ef44cb812703b2319c48e47bd930a149c631412789fe0e1462c8987088a032429a8395072e0e643778c67123a02c40b0836323ee061c13287b70f7a200c42c8793027a137c09380e1131a46dc14f84fd0ebe13044c5812d12ca085c039893898cf14a4631c39b1311061e0588186929702cc4a54c618242129a4c9c99311ae0ac44a54c5f930a235c0118015072e471419c891d017a2634058901a907b147c41e4c5d86c61c8a62dc4db1c05316631d8395072e035c21e4c5787323fa42428ff298ab07340e481ae98a718bc21a490391e2007400a88c700fe240a5fcc9bf01722fe2481c071120611fc2438d9497f30e6c49049038732364c2468e008173312405c483d82da48fa05cd1f5107a079c00e90870366420490e916325ee02e41cd8027003a008c00a89a7136225ec2818bf906ba48244814bf9872a3ffc1e18dd8817318f41ca839707321c2c5fc90351102269c4cd84c1134611641d18ffd205a39e4818901d1bca00b414985490f3a02e25fcc0230ad2192c13882a0937f24944df81c717f22384904898918a30ab44aa4bf99892156c2b4839717f2267a4dfcc49137d313e9ca86fd05c21d1a625c0d70e9931260118015017d26fe0f381b092db25b493a89be98871b0418581c9223531062aa85610b86213a3d9c6ed22ee1d9c34288590f6530fe0b38113035d30d61ae86ef236d30a689a82f497c73da4614909318122f8c4714c1b83c6499a5f1d09318122f8c61a85f9183530f67158f4e985330a47b4923d1efa30ee3c091a898372f8c61a8c1b183d30d68748c338a360a8260dd093027e306c1388349061530a67b48be31852157c2d685b1291a43d497d4c2f960e0acc4fb4c29a832453491e9093183e306c612c5f123f209c2610c1e326f1307e8e0923d273d306e007945a98331d942768c0a982b1cdc39687649827163c5bc432f86c60cba607c42126fd302ea4c8478981316b436592d897f3187c81a4bf18e5e4bea5f5cef3090e41725f4c35d0e452f9697d83b8967716b435f92d896532ca48978b3a97c718bca1a4bdb8bd617b43b24b4196820e4259bc631166d280e1b28a0296f345742b885f10541292e5258a15054e28a22cac6a10b292d9691e899116c90e9635c812b074a47525bac3f71fad2d96308829e8bfb027404f85fc8d371a4434d857096b3072c1504aa3a7ce497253bcc3514ee2d945514b51a47a18425a3c2790bc637ec002826894b7296c7508a5b08063a42056c77b01592d1615190b300a61fa25a1c08d016d2d060e582a2967f4f9c05f4b3d8b0615e47fb4b3b96523c1c11a8f2a9673196c0478623166f1dd432f4b3396a22e741598a1e9653090485f4b2394120c545034ac1a2b62b02195c75b0ec6197a135c32b26a209aa58cd3b7013a0a8a588c12b074a4a4a57bc07f008a096a57ac5f1278d2bce099914895e32bc4502807513c52bc60398071150d2bbe2708f8895db1c141aa4ae582b60cca273c5f709ce0fb2571c42129412b7e04f842507d12b762b085590ba12b6e273945895b3))) (q (q (ReplayFast.packedGroup 6 0x6fc35287bf11660ad44e3876718b90ad61cb8e890bfe0e541cc850d137a11148b384851d19052627f81610ada156c0a581850d5a0e74013801d004600541ca89b1133e236c3b383630d0a1c840ec88b117ea052444f89010996268c29b80db0d6a40ac1e086d4830f05ec2b6855b02960614356839d003a008c00a8399017a0ad41eb89b1133e236c2888685030e4bdc55943d7804600540bd80bd0ab615a41cb862320690ad60bd839507320734260818509fe13ac3b2862716de06141ce814b1362267c4d187670d0a14cc3ed41bf86b6049a0c2c9770bca06140df82b507ae052c4cf8505072a0e6420984cb134611641d185372059104e46d899f02f6009c00e8023002a01fc480812502063e421ebc2b5081a06fc05c818487ab1db41eb433782520c6c91492128173052c4cf89210a5611541bf80b8856b262c0dfc185037e316422a41bf837e17944c2814b024e0d6c1cd850902ca26cc8e888e0837f0e6c0a589250a560dfc4df41858bca1ddc0a58023002a0e541cb91c5056a151409381cb03d602f421b8337030a249449188c70a020f4c2229042830b48cc0a58509030a23844d980b1088a3a3a0c2c12706b614241ce856d0ab615a42b18185037e241c1ea8904837f1dbc0df4337873a1dbc0a58027003a008c00a899f12422404282835b037f0c840df42b5856a049c46d82ad12a10ad620f82b509fe47142f286f50a620e141ce814b072a0e5c1cc8c59024e0e243b78337125626e40c283d309be272ca1d880b0d6a4074820841310e50cde093841f09fe47142f2814b0ada008c00a83970c6202f4744874125fa305419b88c7055a245a19bc329004615a4138839d024e0e2462c856d0ac6076c1ad8185066e1b344098ab1063e488c26dc933055a232a0c2c12706b6076c1ce876f02ca0e541cc9275099623a41c688130f7e202c0c284df0206241220fc2b509fe47142f2814b1386267c49289851366137c43087c1024e4dec4aa42b589fe17941ce814b072a0e5c3b682b509b6107c3138629086a26ca26dc39d02960e541cc84da883f267c1c2841f18b226ca15ac39d0eda13fc8e285e50dea14c41c28395072e0e6415a892112061da4439841f1016248c45e84e9124d1da61ca83970c4e18a421a8922856b0ad409346eb8e8244f220bc4171d190cee3b683950732263443986b50d6e25944d142b5873a13fc8e285e502ca1bd40a5856d004600541cb81db06b602f43758e890e824bf419b880710260cec558826505720ad418a88cb2446234219bc35b0dea0e6419b46eb8572236a19bc7bf1016463c19b810109123b622f2c14b13820e6c4d3452188b23e0a26dc6b50d6e25b222dc395072e0e647728eed081e3b6a20bc4851d290f561cb839925390eae6f383c11c110e760a589c5073626ba0a5c14b11f6052c47684d112220e7422e89d5003a00541ca83970a4e130c4e6807f00e20e8c22d8de082c701c4468414b82960e7422e856d003a156c2b48563002a0e5c2688527098627244838163130a239403f89b5089201c44d183d31be237bc2048c490f79058e2b48563029613442ad856d0986241c4e585bb02c6007400a807e82c70e74268852709864f9422e839711ca0f540388df2829713440a583ab11e20e7422e890b004e00740118563002a0e541cb85271202142446280bd089e02c440a93eb22a23a3a0a5c3ab073a11741cc812b0d52058c49481d7082e1eb429384a7020224bc0a54417873a11740b1884d1ef631644db4163873a1aa409583ab0d6a14cc1ca83970a420ea409383830ede0c8486b814d16220d5c3d687b10fea1ddc2938a830e8e1bac37e887102c61e4c0638417087a25f41ad892282c7058c26d45218a421eb43da88a3109a4a4c35a81270ede0c849cd4521873a04ac09386a907320c849e981010a4e129a26dc15f02ca246c9ca90cb057a42dc48c445d8a42235a1d5c39d0a5a0e643548c608753075c0ee88c6873b13446418913073a007400a8395072e4f9403f87df075223c4463892b1bc616ec03885371c1237cc1fa892087531f7c00e801500fe130c6418913073a4f943b48395073220f4090852908ba136c25385e507561a0c1d4892d03ba23ac473890d0a0e236a496c395121e242c2dd890d276a141c4c647df8986244c641839d0ed211f41cc8c7d122224b4476812103ba0ea425347698ed21d9c4ec43a9907a0ea41ca83970fbe073c4bf8627087a26e448288dd136a26ec2dd8071125e42f24bfc83d08ba179426d83a90d0623ec1d593b512fe16ec475497f98b2049c15c89b891f731644dd48c38f3e03821d5c01d002a01fc9f2856d0ab615a42b183970d6a241c47289cb07aa0eaa3efc1e70046005405f81ac8f8b0dcc91d45e58706049a26dc5330a62272222ec6eb0dde1bb44bf87df11f6239c4e989d512e20f5e2dd8a708753007400a807f27ca0e541cc83a907aa0e8c1eb845b09b601c4475845d11d9136e1ca83991222243c22ec5bb121a136c817445b872a0e646f384db1bc90f5e47389d312163e7c4ea43d58ada156c2b48563072a0e6448389cd11ca272c4e480710b76316c48643a98ada156c2b48563072e0ea41d18907139a23944e583ab80e216ec6f943a9872a0e5c810439d872a0e5c4c2839d118e237441e85290986239c46d83a911c90e764c2856d004e) (ReplayFast.packedGroup 6 0x95c0ac930c874b008c1ca8dd1090a0ea20b1c0b900e6173c0b1401d817201cc2e7801d02c7133c4e1401d817201cc2e7847d09920e641cb801d004e15b416a8431057a25cc01189cb28761ae409691aa80e701cc0b18127054e233a0b1c0730566049a039c073003a251c49b88cb004602e40b188f303ba13244c28943132e0e92039c0b909aa105403988f2882b01d403888ca803b00740938163072a0e6493a8c59082901ce03988c4882b45ec0118395082a23cc4658997083d1056011839505662394462841511b91116a4982ec882b01d420a401d803a02e436091ea883f01c46e1401d82c6007400a807f11d6058c4878395073249d401180b9004e005426789c3075201c4a1d8dc3107a121c23f83bf024a107220ac3a31b85104e9fd8dc28823008c1ca83df87860f347e843a980460e541cc8fcd078637221cec6b90a410596333803f02c9008e09380b900460e7415684d511890e7601180b90ada156c2b4856309aa23d20b1c4d50171052e3bd85cf0dd105263b990d48047008c093831d09b5008e0a480b90046049c189814b073a058a0a5c0b90296252c26480b912de1b048f58c5f1395052e09380b90296234c4b186c123d60ae44c0414b824e077c1c18c59003a00540a1807f072a0e5c1d4896b11a2032422483a30296378407083f912d10ea605c8023073b085c07681d123c50d8e3ff87cc830f1d843a34185879a3e4a0b2c4852561052e0ef80b90f3e13244b7853302561e4c0b2816112e220f448c4149824e0c4c0a48399072e10c44b881430172007400a8395072e31644b584c902c625bc03f8969074632220a4c14901720e541cc9275024e0c741cb84310286052c20682c318e2085c4a2894322f6133c49f899700e211646f2414b824e0c7405c8c59127a085c1618c708293049c18e80b9058631c410b88ca81db1b0418640b9830e009c00e8023002a02e42658901072a0e6405c9275030a061c1ce814b029214ac4cf844512d2236c1d489210a620e1c094831b1902040c07641498172132c00e801500fe0d8c0c281870292052c013897b133e236c1eb8071024a0f7c23f81031b290f7e0138015024a1eda1b1c0b9099606140c38149029625ec4cf844506c60f5c490850508250f5e37e877706ee14aca1481e702d61d1c17081ae86c702e42658185030e0e541cb8399238a13a41ef899a8173061c1ca83990172268c1b183d713360e8c812844911b50f7e0c389210296267c013801d0046005448081250206116a1ebc0b9030e0d8c4c289ab11b60e741cc85bb08a24f9482c40b9830e262c05c8363830e052c1eb899e8173061c05c83a3134502e62068185030e052c1ca83990a6e40b44cf84450a0a02e20c2c18713620d8c0c2850308890d8e1ef84df0ada156c0a586ad082206141ce86850a020d8c20f84eb082a1d9c29a8187072a0e6439088ab10de1ad435b8965030e268a280cd670a6e3552275c395207214dc81543df824e14041ab8185073a1a142b6855b02961ab41ca836907be132c283853709d5141e1c4839d030a1a14208856d0ab6052c3568187073241742438a5287bf0da41ab8185073a1a141ef450186ae06141ce8685072a0e6493a812706d20f7e280853707bd14062b6855b02961ab41ca84eb97f24f944ad44df8dda11160c38149072e0e644bd8431134d107e0c2856d0ab6052c3568187073a0e5420f89b113361a144c293e520c9107e0c2856d0ab6052c356818702920e741ca8397073225ec4d8899b08621a144c289a727ca140c29b895a87bf06140c3839d07be0614208856d0ab6052c3568187073241741ebc3d720f510460c3814b133e0f5c20f802b087e15b42ad814b0d5a061c1ce8395072e0e644d889a70ece1a14376844508b2268c93a84e9099625a44cd8c7b070e1adc18d8411280911161ca8399077e40ca20fc56d0ab6052c3568397083e0e541df9022883f061c1ce83df8d0a26c21ebc18702920e5c1cc843112f50f4e1f88e8486c70e5c824853720a50cee4eb83d313790ad68428e5e837f1d7c3a3418787360616093814b18a223820a4c14b030e06fc15a833b037e061c15a814b02920e743b381850ab6008c2b48015072e0d8c31180bf20690d8e492883d1382141c3778363239621644558be9024d0d8e492883d13820f4c62c8c7e867718244aa42fb9d164dba15ac39b037f0e740c387670dde15b42ad814b030a1ab41c2839507320ad441e899f134e1a142988503037e49d44d186b5201a0f7c42e8859101614dc29c889f11560cec43986d50e3a26ac31385b50bfe195a0dfc14b133e061c15a839d107a269c4b486b7037e268c26585030ece31ec18d82fb113a220c9b88126856b052449041bf8a4207041ef4187830a052c4e3839b136105260bd856d0ab6052c0c286ad073a009c00a8399030e052429782b506c606fc4d3899f28ba1ecc09284cb13450ad60c282b4829306140a486ef056b06fc4d84187830e144c28789c6830f26c4288899e82930e5c1cc82b5030e1d7c0a484f4856b0e5c1cc87590a7213d20c3c187029248fa0dfc17b030a2dba0a4c17b0ada156c0a581850d5a0e740118015072a0e5c05e814913da26140df88e111de2374342853722ce0fe42029048837f06144f689850a6e02c427f81610ada156c0a581850d5a0e741cb8e890bfe)) (q (ReplayFast.packedGroup 6 0x167c6194941928211fc2458ef8928346fc77f48598b4e0e5c32788590ae21b143b2493f87d60fa42fb84f8927b16243ef94569053310c9d88679105124ee35689370cde19c432689398caa1d9249bcd9d0d59080e2c08202926b076c1ad8a6d231d110ea4c8442926723a41dc492f867a0a82496d0ef21bd24ae2b085590ba924a6411887d2199249e17e8570924b15e43ca4923803e09c2490c2f71311247e4118843257d246e01882430d3124662d385d4922f16149d949138af200f41cf4911a19200f49ba490f98e6161c8f08e40921b0c7c980490b802e0202483c5670ab2187a482c37f035d240e006933a920311e433986f70e8d230e3bb86fd073912be0ee88c283eb1ae42ed83a5095e19b40fa90ae91f7077c22d8c23025208442da8f0f09b51c9689b82172622082c106866510ba233a1d2c6b91f0509761d2872506161d6412e48f58082487a1f2c2e507c91a4e35086930ae123cea2585cf1292201a444c1df0ede2222478c19f010d23be57b808491db051c542446381ce121c23148eb8ea21f5c96b48e980ce4f6a473c1770e0e4a3c23b835091cb20f40d648e1917a06b246ed2e707da17dc3a448db81aa00a23f9c355052a074a2ccc5991eb1116614180d900621fcc8fd41b98ede116418a86b7037123662b888b90ba1230e064812b00e20e6446146e18b4e07e42c586e10db6521c414c5f90ae116a62d382550ba90e762d4946a815b167402a83ad105242ba012c0250739005600a80ac91af00545bc48d3802a304a34dc0150d35234600a8c40919f005492048cb802a29521e7c015079d150e00a85428dff005437f48c9802a5322427c015109d05c600a8170918f0054a1148c5802a514a45ec015242922c600a944c915f0054a2748ad802a51ea455c01528fd229600a9484821f005408748a3802a477244fc0152951227600a8fe2912f00545a44799802a1e62448c0152495220e00a8a3c90f3005445647a3802a1e8a055c015015521ce00a93de90e30054940486f802a47ba430c015220d217600a915c90b30054930483d802a4882409c015214d202e00a91a2900f00548c247ff802a43923fac01522bd1f7e00a88ae8fb7005489947c1802a434a107c015041d1efe00a909c8f7b005484d4139802a04e2014c015005115c600a85708f6f1edc13991f28f6f3c5c13b8e2c8f3f1e7c84647b3802a4f9c43c925c8f630a5c93d479f85060a1475147938cd24ac23c2c1fd03f231c23b4c1fd03f2460a3a9c47f18e91c8621f87848e3b1bec81d46f5807e4d9a376c0d320d508be11792a4840300fc100467b8cf6297236ac63115a103e607c8a808d4b00dc53a46a38b062b32343c57b1abd199609b88a48caf114c72846278132524a015c02b19ad17960158c9e8b6f00ac6a8456f8056353a2b6c02b19f115ae0158d148ad300ac6844563805633a22aec02b197d156e0158d528a4300ac6a0450d80563532283c02b1aad14060158d3489d7005400d919c88df15bc23744e9871225d226fc321148d136e19090d6845f090c117445d8636484a22dc313171511663b79246889304840d6443188a647121c8c1eb0a890e163bb91fc8603141463c429b805634aa12ec1c9072107060fc81fb21d1006e0fc81fb254248f4874829d0862006c0e081f70a5627eca51894e8383072c3ae9252804307dc2ae81f90aca09642ea401b83f200845b292a103f248f40fd90e9053a072c3ae801b24a500960e088bc80374a840fc923d03f643a414e80c70ec61f74218825d039e1d8427f81fd03f60d54012801b0042004c4cc891f12f223644d489670a6a05840ec829b1342132426589ad07aa240214dc1fd03f60d544bc8385133a15bc01284a9025a45b43e184fd10c222f44d2425d8c4e006c0fb855d03f2004c26784d109860c0403f823304ba250449d88c9053624d2218c55d03f248f40fd90e9254215bca1c843115c211642248e8888b315742b5861e889307e491e81fb21d24a843ae829d039614dc929443188aa47144fd94a31d11107e8458f3c882b389c13b8f1088231bec3a343a9896e0eea0f6c309060e1d6c0f643a58ebe1d6c1b7893906a10e661d18752872f169c12a9174872b12c48e043778dba1b8c3b2433b8136474a0aad2f702aa016c02c90da82c7192c3299486824f12342438fe8820b072c0e7852b06ee06ba05cc89900760412039c0150e021c14a5440278b12186a011c3c30782376a00ac0150046317c4674023802a0abc0934015802a257447582ad024d007673083c11cb1005605c8073002a008c00e870b02961d8c05c877b0ab615a489f402381721a8c01189c3073626aa011c0b90dc6007438580150ab615a431191a8803b005405c8c59003a25744a989610ef61a7ca53895712a20e8c1cd816308ba255200ec015017201cc01186cf073200740b1833b1fd6009c59e8ff7072a4bb2013c0b9004600541cb833b1fb6316434f8026872b08a4011888f112e18943ea90af0cca3dbc79582510822373219dc3c102c7005405c80730452008c367839507323f447e6857902c61a7c7ea86670d0e22443c683cd1b8617041ca802307323f34242859b0b6e3dac1288f2282c70e5401183971f923164013c33b136100760938977055a23ba00ac0b900e61b940118027002a0e6400e816308fa260c83f8c57074a) (q (ReplayFast.packedGroup 6 0x1d8c3ae8053011e17ac3f4869b0dd1234e9f393f6895750341b28367160510561409413082a17c44698589262612aa42cd4870cf20bca255c28109560a1c7168859079635d242cc28109560a1c71688d32826105400d89b90c6221644d649b98036198c4d6d23d1efa0efc71448d389560a1c1408e33138e234c14084ab050e38cca0984150be20f04714805f183e511497b84b1096e38547178487135a48f458c90e7139e11524d6c01b123e26ae4e182f4923f44f44f648d3850212ac14389cb1c651e562c788d313b21872255c281282610542f887950b124c4c1408795095648f479a891f1372368a48fcf7d13551e5614089bd05023cec1e08f3100be12ac91e83b709520a044d6841528264b7c7998f3b1c4e17c42bc92f709623aa479b80e7090e1e5440c8843123e251479c8a0d1e7d26b614089ac89570a0420a941300360a5c255866310b2368c32889b9850224961e58f348cc716242f88a5c89570a0479d89b905023cec25580690b62470425489bd0502504c20a85f1003626ec2b8866325be3ccc71392f725b63aa479b89252262118a4ddc281082a504c96f8e270b1e3cfc9eb92f725b63aa479b8eaf266a4322255c9bb05032714142828104e612ac7c682831ce2275491e86d71bba0f0c1e59003201216941dc85e711aa003436c80870a82499a4eac09900360a5414b807d1bba4a242d380990b0e0f0c80183950bce403c86d8ed7090e26d6073933880fb010412a805d24ba26d403e49c5850212ac142901704e63e3414189c51ce126d60f187b2932f026486d819900ca21823efc45b146912ae00d89d50be212ac31887df15ea265c2c4864f136a42cc4e9c1cf13a526d6327858915ea18c42f8801b0b4e15c4906816b0181265e4ea87df0956265c4da80c1283e011c4ee4a0d8b1e3c224eed0b31363073c4d849c38b1e29cc31149b593aa0a5414087df0132265c9fb8a3d0956006c01189c10b6226d40b188d2938340041e68dd2936b008c2c380c1283e05ec02389c1079a406476a89b52001270601185871b1e377c6e989b5892243041ca80e71bad26c60f39316932f27543ef82810dae401a3efc4ab0c6227542f882830502006c3ef948d216648f471d826d039e072c1159209136a16243278651132e48342b885a30b4a4404a3689b1141a0ab45b549b585020a0c3ef84ab2166073c91e89d50be252343188e6f1382194c90689c3003626d440588c3283926d631190e728391f7e255863113aa17c41418281003626d42c4864f0b4e15c4a4394991ce639ac311870b0fbe431c36283971afa00c411f8c6c90b3193c2c485f10b4e15c433c8651072e095442c85d704e2466c88149b585020a0c7378241095618c44ea85f1003627743858775166e29cc73989b50436202ca4c8c6f1cd526d625586190eea18c41418281003626d46be83c71cca47042d88909241e202a539c6190eea058c393899c93bb0a041418e6f13860a0414189d50be2277410c821b0af609041e08e6525ee4b6c8e08e191cd612a49fa86230f96163c42189451ce5297630e82970b4e29724dac281050626d251ec241047e376a255c9d50be20a0451e84ab247a115436b917f200d29b67fd83c31ba912ae4ea85f100360a5c25585890b4e297e30e8a5d8ba2295645587da895728f44ea8af501320a54255801b056e08641318041146e49743de8c1a947b27542f8917f1479294e04782a2948f4c0c3688779168128f614082831cde28f412d89dc947b27541418281052e28f47378589127a169c3304a3da27a277410d828305020f041e68e651afa470499192db230227b62618c2a93bb0a0c14083c1079a39945f18d7c93b7129c61549d98e62521a4ebc38f2966072c5a249d584e60a048a689d521d252847c383c1280219441df864093ab0a04139914d08aa19041e4940107960efc6d98f7d1f0d274e90685710b46273e87a8622939b09d41448f1a881f3ccc2078f3093970f2471649c989720eda20ac41504ea0a1c71149c7879a35d24e2c099079a4fdc6ee49c3879a35f24e0c281050639bc1e48e68937f4beca0c44ab8182482c25549bd9b460f3479d49bb87923cd24dcc3c11e6126de2c49382936b2f8ca0e49b394ca44ec3bf85d0917f054c45f49b19cce39942078e68935f237c2649480935b3cd41e48f3a93570efc79849a98bda19824d3c589260e17424d2c693234d268e0a989a1837602fa4cfc77b0dfa18644558765218e18b4456499da2e615c24cdcae5066626660a981d2932f006c2e285890c9e48342b8498d917a074a4c5c0f1005125ae37f896a930b287450c8315145126069368e3092ff04e4260497d8e5e4fba4bdc75b0ec619724bcc01901fe04bc51b43a7874e297c539497781da0c342d185d092eb1c6c38c906692e7002c15149718b0a4fd24b7c5810b0a3c124b6c0371685062e2f0818a889311241c0496b8bee0fba4b4c4f10ec90ff61fe85d70b4647224b3c34b04e116e606485b892cb1bfc27d496389aa1762039c0730ec925867128f2902fe3a9a0b9c17312bb05bc014495b86260c845f34957841a188a09bc13701fd25560e591de92a71dec2e791a892a316942f3410f826a078c087882502ba01ec45e494f8222046c275425d85860dbc12e494b8b12511a2dcc535070e16e24a3c5871c81251633384629287) (ReplayFast.packedGroup 6 0x27542f8915282c702ec2c88622820b02ec06e801b135a0adca59838e81bb24945728e4504ca02ec0b1841f0532173c04785c514ca094c954820b003642cc4678a85018e072c04e80d30cca041443c89e5055a0a045408a57137a01c406e8cb9196e27cc5538a7d132a0bdc17c816105a10a061568289050e2e641408d8700e22a9a167c8b10e910a6605d8163124a2b9420f8e4504a64aa4105801b15c20b3c4dd899715022dbc14c84c9022e2d0e1e18b4296df249405d816304a62b9400d820b2552391420f8ae1059e26ec15188cf013a04145b5cb4904e10b3e2af85a10b8e0b3c151891f1473072c0e8894f02b9265e05d8163124a2b9420f838b04a62b84954820b041a006c4dd8415132e2a1442e911f1471105600d820f08292d6631a885d223e09c25a4c5f90c292d0e801828b1cc9249605d816304a62d0c32485c50416006c87490b3119e02744924b438176058c129820b041a006c0658a02965b35ec1e18e5895cb02ec0b1825304163aaa566cb2d06be2ffa4cccae51331270614482871381268e88589a300fd2a0e54192a7079a2b321dec3bd079a0f046f54185968606146da4b4387820f0c6dc42758c461bdc2b841638176083400d83fb02c6180413a4a4f87720edc2af84b1168509d605d8275149e006c10683fb15c20a8c14f809d247a058c5a2c455138a2d947444b4384e20b2407f4a4f803608341fd820b267e233a13ac16304ea02ec1288a4f15ef2a04953828b079a39ba527c0bb02c609d4144828704a2270675083cd1b0d18063c0865884eb2bdc05d416382c6006c05d820d07f60a8c14f81cf1632082c46782c90be2293a0b1c9c101762bdc128821b02c6454c8a688d5004609d4143860082c702ec4e0821b003608342f8816316831dec3498b3d91561ba20b1c01b0176083410d829511ae27042f88b390ca6058c2f8801b0c46083c6d34b1182a2055c0e949c1803602ec10683fb04162704501438f871e274c5ac49c18176094458881f1a29a52840f8402380462702588c0bb041a4e0a4c7c98f1cb92c0ea048e6095ef082c00d840f167d2b861c7913b03964812566c2791f152a1600d8a850226233a565c01b13aa0a8c85989ac947328e41588c3706c22ffa51cca3906c22932563c7470ebe16cc1074ab197b630543114a8580360a8c46781cb24e126ee04782a301a60a7c04e81cb0176006c1058879112226ec332891f083d2a0e6ee82791b650b3e15188cf03a202741678270950337741458d7c94eb18447444a6b809243ea51aca35062629224cbc38b132e0ac45354a73882a1d7c0a44a6b965a0dac1af8c3717fe1bf420a4a5d9d1227164e282ad0562305a52bce3b05163dda529c0a326fd293e9ca8622947b26b4501c2a3119e073c14f89d316320b249ca49ad8c7226b24fcca6b14ca40424f6d1a72535277636086e893b72f8418d8aca93ab006c0e781cb114a06aa4e9c591252d272e318801b0c2e2cdc3ba89c305de19e42b885af044a43d455f49c7855a0aa40578afc937b0a2c06c8ddc937724944484997939626ea20fc41f05120a1c7314925a76e04160b78104866b24941578334924f25040a3939c924b279c1588ac6923f0e9c15889e48f6719e41818bdb0ae1107e72b828b1f89105634f87730e89103e02983fb811e252442e4281863629f41af8994820b09bc00d820d124d02ee1408415020a107c04c80bb05120fec9fb8da287f70a0420a8105083e02641fd80bb0512103c91e83c31e6216941da88d50992294a207d3f7137902ee20a8105083e0264140942105021054082841f0132103c1fd87b3247a0f0c7a485a522d223542f3800d0db2150493380ba8f674fdc78643fb882a103c082841f01320a0400d8295052e265c4e3891f1e7a00f43d985a700fa368c1e18f31072a179c57194a11e6e3ccc206848707ee453c40c882307f63ce44e680c08f670a0420a8105083e247c14b829500361ecc4de491f820a105420f8295132e271c14b840f01320a0400d8289124a169c03e8dad07863d241ca91c11eb612dc243891f0caa1d9406085f9278e05ac90683490ae2162c17949258502041420a841f052e0a5400d8f0d0f67010402e8a3702b61eca207c415020a107c04c93f7081d1e5e00c88c6881f0414140840f051224946d1440f9b5a0f2c7ab4105882a0a04207923d1c223d7c3cb89d5017e030432890e9216600340238af5020a2f946d24797881e105400d87970b12276c318864f21d242cc2f889d315e9276e3cb8589081e26dc4d8c0cb053d26ae0e781cb035d103e20a840f13b6030431893e7017e011c4d589b122a526ae20784150c624f9c05f8047003617c44d549db882a103c9c993e713ab188422a80bf0182079c295914d01ae011c62a926715e9273e25b8764881f105420789cf0c62234a4e7c40f082a4e4c46946418ebe1d64374440f882a1e5c2c485a713aa193c06089cf01ae0a5446a92ff081e19024eac7970b4e16249c9893d0cc11e5e140879707920f2c6d549cd834206540e944ab89560a9c15489ba883f0a044e6841e881f0a0420782751e2a367c78983f101be4ba2207cda31e66103c06f83f1149d273e318801b22a6235c57a816b2419272e1b38a02938f0a0475a82891d51271652b82af147d265e04c899723a526ee4fc836b149926e675889da935b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25548b08af50436235ca4c920f094e47043a685b913f207644eb49f9a73a0f3483645b981760d5c4cb89f903b30ab45958bfd17b2307461381d902c216e24fcc9fd14a202d459642f98eea46a42c885f1003618c439787650d922cdc1ba8261052a086c10c88d7241e150417c4943810e250c61d49d79486299c18a8a30939729644f48a3f08b628ba4a1c26307f716449c242cd855a30420f8ceb112820a0c4a14105a932129a043c2cd010e103c0f8801b01760b8c16b820d04160fec14f82a1043604144e2c18504f20ef2207c01b04a2103c14f49c1819e043a4dec2d306aa26ee382857093733a041e18d88935b157c2554087a2b6021a4adc049283d043e91e8b44810f0b3405d820b021e0dfc043837522c207c440a89c49287121c2488e98855f256c157492787f23ba2302ce1f07ee386a236c0ff11210abe18d8bd6821f02ec16682e5003608341fd820b05ae0b8c0f8810f04a248f437988cf0546007c00c81d1055e23bc07f8a4f08da14dc249906518561a1426a8a7688db0064477923d0c0a30ac23693ab283e250a302d23d09aa29dc3429090821f006c39282610422249c08786050512131c09a4605898a04d68e089ac821f02ec166801b04c2249c157872505ca0b8c0f88c2b0c0a2f7c4d691c1072a0a5410c82d705c6006c0878135070203fc13688908c0b0cd43028395135b14dc6f14605a73a260c0388147146a18141e68f00924f02ec16682610432006c10683fb041607c449389ad0416250c05281eb10f126b600d93e711e221e2493c2610422006c3928289099e26b4166801b04c20cd410d820d07f607c44938943072a30046f1853f293126b605d82cd00361c94130821105120cd414a8219041a0fec10593e711e2224407b84cf124f02ec17282e306ae30ac4938996925f48e49d542af925e0ab41578a78932f265c4cfc48d09223fca4cbcec3132b122c76648d3873a0ee23d8c7b11b2e0f0c76f47b1879a0f046c847959dba0f0c6ca41f1859a1ec42c8801b04160fec501879503e11ec600d804504a228f23cac2cd0b224e0a364c6c90d8a15c2166d15b05991b4e36b829e878b1bfc0b884fa83133aec0c442cd859a098c36988d31722096c10d821704321ec414a801b01761e5403d815902a6056c0e980a1292600a41bb83c48f2b02ec199807f2926004402183770f2a0bc44c9c2710ace0b52469c6d304c6096c10c84d5146d1e7e2fb87648da7098c166801b017629dc46992771722096c90d821704320a5448f86d300f61e7c0a9815b03a60d0c45e838122c21cfc4a1d0351389234e04788d304c524be52682b1186d1e5600d833d04de1a4c17844ab8ace1b32247d2791c2a0a2c75a42cda2b60b3412d8219042e086c00d89ad04c602ec25584d5003626b405d807f146e010c3be84cf21d6123c338c6930bda0dda247cc2b1c6e0bc4a538477137225041398283091e392a168c7b705a209cc14183c91c990b467a082d08957006c2f882950f2a249433884aa924b0ccc03f93b7008644d2417cf2b07823c8a3efce5d05063c9a166c25b042e086c1088263051201ec1088289003626b431080bb0e721cbc3b286710542073c0e884eb129e132c16686cc8ce30dd439c825d052a4edc0a7801f157e510a255c01b0be2097414a92970f2a053c2ac841f85e224bc16a801f276d0a2653b8335123e0a2214cd14d29423694139818485130a2414c841924fe04a452487fb0f6a495a20acb19053d0e3e2f8857085fb524451d42f9852a09749db81d3003e0502168cf1904ee38ca14cca2d05622f72144c0bb06ae0ab415787de850f1d941aa86790d9909761a180a1276d058e0e984bb028104160e781d109d6503c89440dd8e5e1ce43b240bb820a02ec06e81630b1a4aa48959125001a391412e8631053248f48b4828716862a02143c0bb01ba058c2c69125020a391412e8631053244ac006923d22d24aa41448287105e361a14cd12b0096163400d91872322169c370877b0d824ec420a82ef00e617e437f867d0e11097606e80bb02c616342ea85a715c21b420b1c01b0176037412e829902c6041457b801b0176037412e8299247a058c892855500a60a8c46a802284bb02ec9928163020a02ec06e801b1506008c034909323821b2c57b8049013221c20b1c0bb01ba006c0b1825d053301140628053119e0a0600c808084bb058c91e8289020a02ec06e89c1077a44942aa805311aa0a8a0b1c0bb264a058c0828631017627040248b3e82c702ec99281630512041405d80dd13820ef489290932942155c12e93c72299058e06e82b6820b041405d80dd1f2e0034a1981630ca20b4414c8281247a45a453683cb077e374a168c59113f2275a14cc28701ba02ec082816326063e5c025800d286646bc00d8281247a0a7c8598b1922d217c40e7895513260bf4596889f116d0a0632793031f2e012c2c8801b230e46442d386c10f664ec43ed8bdb00e60bbc37f86710e11058e08280dd017616442ea85a7148e4c3a082c10514ca041431880bb01ba3e5c007800d2866058c01190070ca60a0491e829f16320ee41ce86fd25f50a064a19093184a47020b1c1050c6202ec06e8f97009650cc8d7801b050e2c0c0b18acb053e42cc58c85f1095625544c9899f116d058e08280bb01ba3e5c02580110b2246bc4e584ab02c6) (ReplayFast.packedGroup 6 0x456c2e7881505160fee4f282ad1465058e04387810b9e023c2e280bb27ce4efc05f804904b2085c0b184cb12aa454c31387650d9a064ea438a4e82c71e0404385cf011e4f9c05f804904b2085c06080bb001a064c0cf933f277e456c2da835702c6062444d89f313ca0ab41b9837f156a2a9c55e83fb157e1bbc35b86090ece0bc4341871e82c7189c14a81630ec90a166d082851b9d0416a4381049273021c2e7808f0f02197422982592942291a14cc08705320f2c25b89391e991ce62e585c50ebe22c44ef83808ba7298c39c85d292fb028413845d394c625f42e9405380a63e02533c5c300e61f6c1c04a57810e449ca038188949f19e41784a4d9b7e0f0c7d34a498b06161c2bf8f649377162c39594688e030d5438089ba948f0a648544a4382a2030a51ecbdb0c3d28d62c49481261e1ce439794689463032c30a4a2f828e0432516c627052e185250bc6270c2906de0d1870c831306dc44d81470311284677083c31b31280e365888293f3173436f85c70fb618541c087058e021c1446549f185b6129a4efc765041b441410649db924a483a4ebc1150051271e380835485330f0c14c83c325920a1473f428b965a0a2c4e2cdcf07863f4a07fc0ff077e1eda4ccc78109aa023c32f49818eea0d043b2428393020a141418e9c91eb3b247ef8fe7219244c44a248e5a59e129a139c7071e9503fe07f82730506391a335cf410cd60efc7a3489b91363e141398f2c91370a1483b47978082154c47a40c38376030a361c77b11a21964029862b16811806047860086830e741dd86c310150be6a4c916c85a3234c5f883b8856323a41dd429985063dca13bc6b7180906de44d82851795021e8ad80bb010e09dc17c81b721d24c943188449010201045c8801122a6033c0e881cb039e2f8c16882990562006c29b88e507020d043cb429985f206dc13b90e9264a021c3188449010201045c880bb05620a6217cc08704ee0be48f2808485631dd44cc872f21610a6697d917484ef0a6405d837b04ee0be214cc2b104ef06dc8a690e92942021c4e28299235e061413b8304853306dc14c42b1836e0be431089c5053e0ac404749c5836e4534a5089c4937b072c4a790a0933318c400d89438c2e1dd430c872f0fe71b243b243418ebe0d04185479785861fca31ac29f0542018420745ab80c2089a158c01b2236072c14e82a10b5618d44d242ab85620aa415589f08893005c3cb41b7a2b606da182cd7f079a39f20dbc2f9036e30ea17cc087056d0ac64f082b1152107c6318801b0ef622ac3b241b7817617c404381b706ea1ce4397837b276e005c15b801b0c6218640f8948c836f456c97d86210176097404381b705f20dcc0f193b7019e2124a4d42f9836e17c431185590c4218c405d92fb04ba0e0419e83451286194c3b281eb09aa132c3668849052a460a0dbc5f10c46163c05d92fb0c42097404381b706e64edc57a948d019e526c25786530176079c0e98305027e14dc374844909ad06de04380850be2188c2c88efb0c42250c05d83810bfe021c1ab82f908a618444cc82ad13be1dac4fa8a0b016a06dc5088537237526660608b6914122bf45458513138e01c429b8d8292871884257c63128ed103e8b9822685f32dcc1568a1683e31d948b986c9044d03fe71482771e25021e8ad808701fe30ea0ecc49120e903fe04381d921d2086c8a980cf03a2073c318801b095e103c03d88c703e21dd440594990cf2056407f41f1895e021c31881d922a6033c207807b03e2072c0e780bb0702253c17c440f810e0764874821b095e103c8a980610c62006c05d89430eea1cf4405867925ee0bc24a1c08703b243a4257840f03e2454c03081cb039e453400d80bb0702229405d8381294228dc0d6853705a125062468940912325042488ab2895f021c0ec90e90436454c03080cf03a2073c318801b017642e4257877510160dfc0609499128603fc27588910099250e1718262895f02ec04381d922a607c406781cb039e006c1c088a51286082c31882f98f02197c05f8ab8850f036c06f8d7504e635e20f8c08703b2454c06781f1050e103c8474287810e07648a981cf03e246a43ac8355217202ea0f8c08703b243a410d9153019e18c44cc840f03e201ec46381cf0036253c16489bc83e3266404381d921d2085c10d840f0c6202ec1b98aa30f8e454c03080cf039e453400d807f2942010c4de82db06824dfc14394af0ef6529c21f853709f6133c7c481f105f20ab460e8c2716562b0460880b5095d0be652189eb062628c2143c9e5055a0b4432985370eca0a1c25984c303e20be24dec35505e2163c4924999810e0764874821b22a6018406781cf003602ec4a1859105ae26f44484943810e076414cc29921d124962f6820d8e0215c20ecc087041a1dd48d485f1017609740ec8925291a0a549db821913324edc007807e924b02ec1ba820c8f2f00343cb441fa41e1b1c2b8420d883e021c10693851875107e043841f187516e62b38270883f02ec12e913703b2021c31885b904b60a540a793850ab2163c20f45b9817607642f886230b1e096c10c8924859b0b3452843fb93b630e217ccbd915820c6c61641d9810e098c0ec830f0c620fec29141d9810e250c3ba91a904c602ec17c85910be2006c318872f0eca22ac364873d0e820b8c1ba837f04c2)) (q (ReplayFast.packedGroup 6 0x1f615792ea80a705040c4807d0176021c02985d30da21dfc1c981cb26060a820c4c08700a601f40c482550b1205044d84189810e02ec03e8053146a06242c48259127a28c20c4c14100a6021c129807d0b1226c20a0c053010e26dc03ed15b00f9043e364830a81ff1b248cc407d80a602ec0a082e300fa021c328810f01fe16242f881e50e5e4e12087c05301760504171807d010e19442e7810f22a643a43db8255042e1f1c143894f13c9043e05d805304ba0504171810f02b22c4414a8258821f021c2e780530c9205040c480bb05c609641088217003616242e285f10ae2043c328819b2472193ca4c948704ba01f41ab854523ea072439c949709f2135c9d5847d0c461c2c0c987df1476455c4e54193810e173c114805301760504171807d0ca227941fd80b3089e26e47168e8d007e1a620c4c4492491050602980870c92193c2c4801b017605040c480870326454c87481cb03a247c20c9c0bb010e062414185c500a619243278589003617c40c9857085074aa438f418980a6021c324864f0b12006c05d8189028305048a990e903a2034c2d3918729121ecc46641418c92193c2c485f103ca524c1a2800f082a050489585a7230e1b843d982f083cb193c2c481f127de46320c4c07d00a6021c328818903ca03fe8a6948b01fd079604385c50b9e014c324864f0ca2162400d80bb0be215c40cd810f020a135c2a281c9292d066e324864f0ca21624a4580d7246e276c08b4189810e171402986490c9e19442c4801b0176094c20a90b321d209bc0e58571021e15120b1c5890c45043e2b38589266101f604380530ca2193c05d85bd0a8a067c0604053810e043c029807d0da24f0c2ec407d80a64a7c0b18053021e006c04380bb0c6201f42e1877b0b9206245c886df0c2a0a0c533949315e60a540f18710831318c49f393bf059a0624516915280fb058c05d8087021e014c03e8b9103360a549158279162222fc0f2427981421fc20f2c087021e169c0298af303d605720cdc10f216602ec043805300fa253c05d8087021e48aca46837502c62e4419e8ac900a60bc42c584d10d5901f6318801b27ce4efc0c490b30b4e01f4579917101810626069885f12a9058e029810f010e02ec2c692a922560b8c4aa800f02c61b449e1836f2022478a0b1d2a905c644ac00789550c62454c85994930c2a44e2029d15b00a50506138948d0b4e526a029c053021e006c04380bb056e18c40a085c3010a058c5c88615292617e4a4d889f058e23342f38a4682c7050408782b70c62021c05d912b05ae003c14186152322524c46681d122a5050605d810f00a6058c043808521520adc31881410b6a0d5c03880751496282426f86b5141e291c14c948b08a651420b1c0bb021e021c16b92a90b1a0adc02985d7230e168c2d28279116e0a2a029c19b010e043c89380bb03ca1dfc1c9828505560a249df816303121b7c31380530ec90a2608780bb010e066c0f2877f07260a1415581cb002e02647088a5721860b64621428583961dfc00d85c90b8618c48a990b3105223c4006948883cb066c043810f224e02ec15b81410c6202149f393bf142e06220cdc087021e17640f2819a84f34964859419b8176021c0878085224e023c9f393bf0282062431382b724562b249e38343067a066c86784d70f0219749f784530a6e1d54253933f291e2c6a0cdc10f0282021c2da80bb06ae22dc142807100ea292c5048a0703be308a0b1c88b0f2d05060a082ad05522a2a0a0c9e7054e2782087c28909aa456c0a08279010e0a242e3819b09920ed40878255148d043e0b1827902820964199810e83370a2404386e70dbe1b940a08279172217342e3801b0176035c31d861513f21f6c1a294930bf21bfc3849161014219e43a682f10bce066c0e94279851209e4a3e80c084f3050405d80870512112c12c8163066a28b40c493bf0346133c34a4141a2b6006c04382890b9a02ec129827902c60a0c42e86f3262213242378017003e033c0a0829d03a602942a08a5c88df058c087428385460a7ca4a861484f302ec04382530de648f414485cd05c64aa42e3816300360d5c70882e5009229ac14182d7033e06a41b9833512661b64166885d16b211bc615899704f21244245879484f3123c75e82791e09123e0a3848d1c190b3650b829e85130a2426582cd011e021c05d848f0da609548e08a468da70b34047828902c647944e082a2891f4aa412982e308f7255415142cd8512023c0b1808708f6021c04793e701764efc4e882cd0b4e09542e889550b162d7c1504289a2b60a242478b91011e058c04380bb2436247c10b825905460ccc0e889d127160c1a247c08f010e094c15180d3247a45a40e8915b0b1a4aa4144816312ee247c1454289a2b6058c05d80870896023c23d82590422085c144447b84a60124a0f829e859b1b4c12c428386f229aa0b1c01b010e02ec2e785c50b96023c0b192a904aa1124859923d0de643a45fd81d1019e524c3c088e321f24fdc308921b0a6e205497b828312ca123c246847b09a20b3223dc0bb00fe00441fd86cb060e1b1423d89f109ad1bbe248891082c7021c05d81630dde24e438fc25305c6255485946ef82c6021c3c090f908a6522c52380870176094c85981d10dde0b5c18346ef8f0243e4229808704a643a430881632916) (ReplayFast.packedGroup 6 0xc4c616444386360c845ec43c5947a0f143df84430f7e012405f853701361c421e2c259078a27862219440878b1e0406083c524ca42d44f04a3d855a456c2da84d703de014c5ce8a1f15322ed45c28071111127a62598c18878b114c9158537223a1c42156ca3522b628f412c83c5055a110c416c0530f0e082c33289c8888714dc4fa42ad946a456c229843f0b6a110c03e81ef13d20ab4038805317622ed44168bac855b2a641568abc93d3296451f832113d1110e26180531762287c54c8bb506622eb21e2ca3522b628f412c85c50b9619343c0801b0182012429484c303ce048405f8017012e025404d83c5035e0b9422184a6948f014c3c34a3d8c9a114c9158537114628f4a478814947b48ac88e87c70e21115e5848b9d15322ed422b8bb6946b1e0487c4a33893e275a518c01b06d502ae21c80ab01aa0eea516ca7b06262c1250bca1713c521064208ff90e323fc2384c3490e11285e98d8a1c92ef25dc57f80af141528562f99110941f1f6c5ed8162933f0efc6f6489f98e203b433c81cd0392074444f85f9242105060a089ca92bb22dc874801b0be2257458c4995933e2654769428b85164f1a504c0af09d313a458b8a7f06362cba503c09f07d9029e18483070d9207442f780a693fb074405349f9943a28a419089e293eb27d4204840b1fe127d673184071cbd27ce7a18a9c8e2327cc203871093e73fc41fa8fdc93e3006c4ef875f24c527b6250849f05e91efea2087bf00923f0a4f3cb7705ba460a4f0d44122461efa4edd49908e5275ea438c3093970bb498282f4939318c444249c18e7618824dcc04b1f2d113e2279426936f456c6e788a308160fdc2038d7b1b8a372c060851f22450d8e600920d22c10c9e1938363040d02d64db80b5016627f24dbcb35015e2942384c5f90e1112fe25f93a8861b528418641e983d24822347c1fb0d1e1a4a4d8cb2314290c7e5e3831f174126968ab9026932f4fbc2b8430d83de0ed49f185ad061925de05a80b313e90a9631d82a492bb1b244ef42a581ae0a9211dd1ff0ae108de11d8b61049e08dc71f49398b4e2b62460c6c906111a3e2fa85f90db508ee7308d7b047638e2344d0cf2125152e347854b0d1110d602580c48247048c4eb4351894229a2055c0ab08690d3e1a7835104da25723cbc97707751c867a884871d590f4e39088c0854f0f4c49c8796851f0a9c147829105263cd21aac40506a925de8a1839c92834df4851493988124682496c72b27dd249e5908acd27d9247e35482f4922342cc15b4891928222423e0c72722e61f0215ad085056a0fd472d46058c0a102c493490d8be60f9a485c5f307d91e7e3b986e88be717cc3cf47dd93221f7223ac4e108e923e60058c1490db21b482248f1a762103a476c6c117b5177e2ef8de9091a41ca471c7731679235e21092ef283123463b98746919f48e453a486d87f23a423eec86d0ec913068a6916118950fee36087dc862f0fec2608b83062e2a5a1a1c03906850d1602f9444863b0d1418e8bd9062e2b02462c6dd0dc62f6c55d431186222a3245cc58f0e6228f2456c567156d228e0298b328fcf15ec12087e680e71dec039489b8b9e27b2017c489005d2226190888888e3014c23848958036235a15dc0530575221695088ce83830704462487f892222523ccc6cb0f311fd600d87f490f304cc6dd46f580a61bd2376c1310dd921c630c8617003615c2414c1e322411f9e02987e690170dd46274809852220223eec7dd10e11fc624a92d08017014c00547df97422d541598a228f8f014c225c44b28491efe3df840316e91efe7ee83f11fc90c664868bd9063230b23dbc00f12150c4687e8310821f043c0fc83068f2f0f4c82183f91d1d0f4e20083d28eff1f7445147399f9e0f0c6e5471f96fa36145b6471187ee3f621a2c345151d0c4655e831115510c7618e831115591bce3bd86e8869b0b241a646e18ace17e409cc2830ec901ae09c84b100d50f4e20283d28da718643ba880b041e483a34dc5cf272e0dac9cb87750d351b4632f86d10cb51a6e94a88d113da22e434d46d18c5a006c45646b587823fba33ed3bd002906263ba81f90311107e20f87648ba70fdc49644f181460fa2263c77b00a6002c32f44c1863a0c4454a435b86b62e6a1ccc7610e910536095814d07321eb2247c87f21b911e608d8111005111be3938622889f22145d48311171d112e2258ba9063a2a82225c31f06462a5a1fdcb4f150e0c4c5a5436b915a1af40a443678c5618b44d243658abe159c366910485630e74158436194aa4632053c1cd014e1efa1acc35906ca2c7a166c70705990d7e0b894d286ab0fc474340158ef60cac00a858f0dd10d165b6831316c50d0e01e8e14866b1b1c2d942cd89f613f4249916c858f50fc7f084051cbd04de162813680ef00c403b41d9891a0762157cb0115f60c5457e42ab9b8e0f2c1e48dcc85530e041618354854f3a4c7ab828d20110a3e716828f1cd1066e2aa85610d5900be01788ec8327064c0cd8b1d06c22cc214cc3eb1d110a2e2fc8764851301cc30a85f9278d0a1e47489c903a50a1609986cb24ea525c3b280fb039a131c26084f108f10a0e2d186cc83370d641b38b2483270d941b5835f1805062610f80ba828319f417640bb8c2e186410787f2810f07dc105887880fb4bc403e88f91579))) (q (q (ReplayFast.packedGroup 6 0x115c2e288710b9e163c3288bf30d59115e2e7845713db094c12b80ae88af0304029913b13da134426182a708ae2ec249dc03704090a06372893a80230044140445d88ba493485b43a99206163c22a8621261222e406583a908792b0e0298ac291f7287450c8a2911f6278a19ac3350da50bce72182b6855f0abc24887b084770bcc42c82d50476459497d4ac3985e2be255ec07114ad2aee5e285bb178d2ade8cb8441177d2ad600f82c9276d2ace25a93a88e1319e438487648b374b4c5d542158b360852554c581237a4c9a553c39d07751bc656186f089e7028c27987649547384c1e1903e954311dc1784a43808e290a1dec2fd00460abc9a283bc86971d941a5828a8c0f181c74e4a958b22187a279c4f307d9264e18a8b9e868f028407a834713252a4608b89b0951f101c6314a8d91ca0bba381c7031d42101c74d47038816102483844f5a51e4584138870309e926b60b49083135a242a545c3650ae12a162018d86950736fc2038dbc9503101c1fb8ee694ff002c5684a7d842e48f2534c00b0ec900965d18b83174a00945c9432b8182011c19548f991f222424f5d28d249a471a436d1530b560a7a1aac35510d9262e4c5889e902f1f5440b49c394d227aa4c5c7b301fd231645586f28eb71a5454990ab0f151c96462930a846b08d45a3435181de0d42370c7771f3118de00d8724866b18dc19a438f83fa262a1b0c1fb071d07d609681f486834c0c1b0406b8eb60d02006c00d00d507e60fc89c28beb17d437040bb8eea02ea00ac0150cb526ee39a89ba8f6707f43d9493b8b1624ea46ec09b11b90f3e2c783ce85970b2c1a74a7997563e3c5e949fd8d9227f2536c8bd036129ae5c081d124bd29a606f80db1b050c7e18f91e693fb27f418546b1973a1ac45d9494192820a92533c00b053d10463bb851d082107be10b81ee94c70a3413d8e4894bb13ac42e82a094b312149ae43798eb60de252bce07228d294609988978d92225a21bc439086e18dc1dd49c78eee083c7cc429d8fea0a740e789c6949f3ffc1e090128eaf00443ab4a418d6e04a41e84a3fa09e0f0480f49679bc20f046f947a1a29a1e8208bc11701a6035c1db42d38fea0b4c4f847a192ce52842aa87a09463130c9224a0f8e4e1cc4a3449f189d60a724f5ce8f01b237e24f3c5371121277e57489eb05722b024d8d14d26fa312a0c8c1910bed259e8a694a10fea517c14e492389d60a82488c09f26fd236e06888da887710ec068878a830f1d740c341bf8eb606fa480ca4117ee1ae464243afa79e4e8219ac3af066906767d683f91ca906460ce819103a52326a4c916e8e3f465448046f19d360fe482745f7801a4e42277c0fb09dd14be9cc852e886b00e471643798ebe1d8c20f43598bee4472195c19913410c661b39448855f40f437842ad8142259a0f4c5f90692248c55f40af815e135415640af855a02bc08c82ad015e255421a81e904c224420f4c37903d108ce17c8890816b0c6438f40af815e030421a82ad0036277c19586190c2e227c26581eb09a20abc2298261046602d45bb839b0e3d0cae21a80af065610d4814432b8eea006ca2a8659113a43c218fc35923862c9a166c017276d08de0bb868105920b32057c43504c20ab494f80c1055e132c0f5878109a2114c05a823323524bec1da8305122226f4057423384c20bf448880d3076d02d61308233046e36bc4f3839b016a0c7a157c43504c20ab494f832b0556472446440af889e26c405782ae93cf2ddc4f390a093bf4a7c15649b788420bf2496c92d0ea9269622983b492bb2244499c05306392326029844e8da3083c3a2467d91d2074c49980d1005110d621a86d1055a082c33e81111391230e0f590a0859f1dd4167467d855a25544b944358da21634156843512aa19f244fc6c923911b4615686d10222046c4e446d1855a255412c867da53e24422a4cb5d1f350c765c48bc7062a2e8211dd20d04750c462a490ef04050ab618882ad113e28c415683110cfa09848ad864b0f02227c18e86d10dd20c5e3608053062d1b4697d801b0b1e1b744ef84148cfb0ab444f867d0f021b4233ec2ad113e0c4400d867c913f0ab4130889e86a72e7454c8b09176e2ebc1a98bb4913f0c748ad87c6905b0ef4205830488270ed41db855f26d50f7e26483b6863b0c4415682ab05fa114c325915b04c2244420a88d511864bea188c2ad18750bf61ef8412855b0ab417e82590b9e456c41642ad855a0bf412c85c50b9e162432486510f02006c18889a500a6287c1638a3b0bde058c29384d711922ac2188c5890c9219443c080c1267e0c444ad8bf3238a47d40d481a50ace30c426b89f105de07bc55f42fd85fa006c15687810c92170c36f8589141d0bf617e82ad22b616243248781116e25742d191e885fb0ab48ad86490ca20c7417e40d582ea0eec00b80d50f1610e218ec31d055a162432486510f0203048fa86df15610c76156915b063a192432882fc863b48ac1568651062303048e2816285fb228c91e82fc855b1e048ad82ad0b9e133c4db8a350c9a0c4444f93b086230c741cd8310933f267c2428df7077e37924cfc99f1bfd227e00d889e936f0ab42e78a3f08a626dc0298af0947f520c15643c59d1a121c70e42cf80360b3a156c3c5055a456c26b81ef148d25ce0298972947b07bc26b47bf97de) (ReplayFast.packedGroup 6 0x299a32dc0c103da029c7df82e3034a3e8c7dc874b0e364a141b7c05314f10bce0f68fa1014e3efc024912b1f7a0b2e125877881ff03fc6e041f1a552196a0f6c049017e256c04a9152814f029c53d8e5481ff27b41e68fbc814f014c05381f11f4203fc7d1838b0596287447f830f250a4b8a07fc00b014e07c47d082e305fe09e46e0881b12aa0a82053c0a713720bcc17740a783e202a42c881f706de03fc022943304a2029a07fc00b03da0dbc0f885911f4207dc6e080d9143a0e2c7d182e305fe250c40d80ff10f22f7c2f682a883db0dbc7d0929f14ca07b417f8b67103637021b7d15b06dd206e06c92c686df0dbc3bd81f100163e8414f82a1232646940e580cf00c23704113808701b2285a1b7cfa1089e2614165c0d91b8209e6128829c83e33e842f8805303e2255c1658279013a007c7d0805303e2082c36a89c9061e1a6c128898501b23702165c5f11f42014c8dc81f084f33e8402981f10be246e49db8fa100a607c410585f10b2207dc14e82510436085c10c82531b8215c44928b4101b20b2c1b7898483e317c42c881f71f2e26e400782ef276e524c13c836f272a18740f8844f01fe112a3ffcec1122619d41e092db1f511f061e48fb08f3b028c4cd477980a64ff23a4c41f154d1c063bc8775056d06166b9948882d3002c32c8053015203049f380bf27ee011c0b493b7054206140e8917115e105a6029800b0cb20304054893102d605a43a492fb277a155c2f8886d0e021ecc3fa474980164f9c005865f0cb202fc02393f7267e46bc060805303ce05a49de86230b1e14dc17887c5276e0b540c2887915e10616029800b0cb20a848a689110f42259c0c28305114e46bc3f08da50f96080238fc58b0dca127c1eb8c308da302349aa879d240514ae3b987c111c512e600d87730b8e173436843d78e661ca4a438996826f1b3423981368697461c0d7c085015d061e1cc8631238a05a40c385410eee14ac1bf81b3035e22040e7834b22a50e660c3852b07320dfc0d943998a5605a41bf839907ae061c8e287770a8206bc440834b22990a969e382a488632a04a4e43d788aa4712110c6a904410ea62a080411345063e3a1818f0df21bdc465416986fe05a2152c279035905a60c391c50a8214ac0d98c55035e05a49fb82a50c2e268402482f503f202ba1bec0530ffd0a968e284550347061c8e285410a560dfc0d781cf0366315421881a30752268402482f48363312c152863b139e47020d1c187238a150429585ef210624120c3c187238a068c2f790830a8214ac1be92ff03610df60d18431120e061c8e284250862068c5578187238a068c2f790830242150429581d3156642641be81b186fe06c21d8cab303a5068e3bb83b1034612741bf91128347061c3bb852b21320f5c0d188dc87af42640c391c50a821ddc295837f036222040b4890a8767206c1cf43b18a5652aa1bed2e703461d2a1bcc25b0109063e3208742830f14ac08c837f0242061c0c7874b04431a7c26b418f823204840c3837f238a14ac26b869f11a2190437c9314830f14ac1bf818f030e006c08f91c50a8230fc22a88db087a12e41d8832b14d9061e3b1818711720e620c7d28306fe47142a0852b187e1c7c21881c106fa063a0e0c30d24e9063e264837f0a56048408c8777031e1d2411081c1116d08863a4839911021d2c388801b28aa22c4451418f86fe006c8e28119031e1ddc32586170c320de41eb876515c205020c7c37f031e0ba48e285410eee14ac0d881870e8e06fc37e828b1459063e02582e903ee47143bb852b031e22f43a581870e8e06fc5ed89b90b22083c98a91b904422b1c21880af07664e7a38fc7770a56125c24e871e95cb00dc970893a95c3128c393841f06ee135a4e5d2c10f3a1d42278d12309e206b23c1c78323511ffe3c382fc8693272c17682c906921ffa25fc4bf03a52b0e39d8ad2956b1dd42c587270c2e19244ec89969163162c3b288b113dd274e022825728b511ae31d90a326fa0a82169c45321690a762c8829d08d6105214ec59105a6011455a82d706ea02bc4e9829c956b0b4c1058045015e2b8415b42d38b220b4c2f88ab50c62187a55ac59105a617c47cb888502de2ad49ca895694f70124a0f80490b224cfc2358922945b01249f382a11246530c0e5837f187d27de108923c922b24540a6c14d09a229ea48acb0d07362c2244bc2170daa19944de807b09d5213630b8619112d1eb636092248dd3050c042412b8256495a0a6cac322b62c1c0a1800b122a05341908a2d162a085c360877d262231c43b28a6b058617e413888cb06661ba416f825e829b2b945878ac313ee456c583812b0016495c3d6884d05722c4c08b814d289648e458a8f7b161505368ad8b0713ee2b9458782b9162601c40ef843f08a62c2c064814c9587456c5614ae595ca132458a4ae595ca2c4c8ad8b07057227da572c78115ca114c29b88a101822c240058b0706422ba48d4949105692ba619080c1161219444fa4ae593ee01c43c0800b0cbe16d40da8b071586222458286cb24492abe2f78aae868700fc1a147e98fd226a4013497f8d7e25fa38ec6a90e392476203891c926f162c49b43998eba0e6256cc58914aa520256bc5a515ad2b46021928a959b11fc4a34acb891a101c48744578b9e171432786510036163c43886ad16fe)) (q (ReplayFast.packedGroup 6 0x2ac0298ac50586075451d82a989961e1a0e4c8a10701065e0e3819705e20cfc1c98380829b4ccc06a40ab81aa27b4324864f00a602ac9998858815703544f685cf0b8a162432486510c9e0d84055858900a605343a08a331562287c9de82f1057a488c5da8b850d9a117425484b3153223d488487ba829b006c1cc82f4815703542e285890c921944327801b0ae22ac450f85ef242e02ac25b8c5281ab173c2e285890c921944327801b0722035426b86d3269e19448fa80c10ca21924327801b0b8a47d42e7839101aa135c3699233054e014c1a940dd8b1209d206ac6510c9e15140e581c7246647d41c885cf0c9216d426180d5029a0d5c0ea843901ba07243578a011386014c15444398ca2193c2a291f52466071c261814d277a0752154ca2913c6137c50e41d58b9e17142c4864f003615c443882a917b5053632785c50b12192400d81d5290e271c9de40d58036173c3f4875f01aa05349de81d58ca2193c2a281cb0b8a162444a414d8c861b8206ac5c5029a130c328864f0a8a071c2c48649003617bc2b8910f01a905363f484c30ca2193c2a281c7246647d42e785c50b12053415441c9a77604120a6c4c30fd2206c32886490c9e15140e584390ebe071c27d83570d5e07240ea923323ea0e442e785b5003621340a680530f0e2ea45d18a9706622e7a0a6c053029a1e1c0668bb50a122f3a40dc6510c9e15140e38357039248cc8fa83910b9e17142c4801b055221344f6805311f50aa63af93bd270a0aa436647e98036193c32487650b121fa23ffd15b0f0d1fa62e282748b57074418585aa8fb3382c1e1903683e307c4057479b8f3603023e0c7c120fe3fca3e0d07f090a3fa23cdc01b03320634452811305ba0b8c023879b10c2002c491479b9ae61b6442d88848f07026c46b477990823f1c7e087151f891d2e2b88675843e227a322ca3700ba0de2321c58f156a283a309c1590eae28dc3ec85d380b6016486c4585a6ca06940cf45758b124c3c3f445239436162c339880683574f1c4be81aa89b31e1c15a4387870e0e0c5c144b98a56186a087c5f90bce1f6c37f8709021d10ee25c8a7287331cec24f8a0d277a4bec2f5867125f9035606a843b274109d62f682748613094c48c427f848628ba134c58b263108b638c854a833b17648c380ae816f16140188243040d029e6048308801b003405b8dc0801b029c021800d1f620efc9008fa8814f029c17840b7801a0f2c7d84037845a4fd2006c19d1ece029c78f800d0f961bd2006c00d1f5a029c78f80371f7e16040ce8f670456014c3f08625108642bc7d492df08423dfc01f85e304fe09a472a80050012448c32184d90826153c254846709623ed2006c0371f7e0fdc0538f1f033a3d9c37a80b71caa006c01b8fbf033a3d9c0538f1f0456014c3e587d30f9e1f84312881f10fa229c85785751efe3ea47de80990b4a148c1cc91690a6e0ed47dc8acd1f6a23540064399806e3efc0538f1f0f9e21f4029819d1ece08ac3e58c630b0217843098823081a0f6428183988a47026402092af11be3df45f1805f085220a403f40b7806e3efc0538f1f0b0206747b3822b00a64c9c3e589290f9d02262c080530ba61bd201bc19d1ece00dc0448651014e3c7c37a87cb0c4a08ac8578fa904b2252a01bc089014e3c7c0ce8f670dea1f2c31287e1006e08ac0298041283e3dfc85788a71f52203c7d64089814e3c7c0ce8f670dea1f2c312822b1f7a0f346e0825b17c642bc7d44037806e39542048398806f029c78f8e55006e06747b380530c8a1bd43e9879b016e148c0448b648c8b029c78f819d1ece03646e086f50fa6207c115805318c611f43228fb50cea29bc0ac92f71f721a2602c805b032119160538f1f033a3d9c37a87d30f36161c11580530c8a480c572808916ca3eb2322c0a71e3e06747b380d91b8208ac0298c6302f60bfc760848d073314dc7dc42ff808605649d242f381820e64310419d85e63ef43e082f31f7a029c78f824100a608041e08fa90b621f4c40f82ff15c61e8436b819d26461ffa17fc2f31f7a029c1e08fa900d216c41dd82630d110bce17f8e5505e6370406c80a71e3e08fc02982010fa61e6c29183cb1f620f0c7d4806915ad148e72a80a71e3e3eb40ce896c85e70bfc72a85a700a6029c78f825500ba0e5c5f182f31f52161c291893b0fa6207c1df8081002219148c68fb1008618c432a8fbf1176433c23e82f90ce9148e0538f1f047a3e8217fc52307863ea417f80a70f4202646c593bf1d81148e6e0847b84aa017442f42ff814e0bb2179c397233602120cfc157148503fe360879e814f03fc1798dc1014e3efc0cf8e5508163e8406c824914150bce17992a91f790bce0538fbf05e603fc1658fa085e74aa407f80a71f7e067c72a840b1f4207dc17980850d864a548cc8b7685e7029c3c140ff833e395417980a71f7e102c7d089ed01fe094444d929500a6002c18485230f750bce0cf8e5505e64aa46e080d904a6002c0298fa10e960b8c17f847b10351d2e0298fa11f460e2c89e8a1c85e7067c72a8fa1014e3efc7de863f00a6289c06c8dc104a20bcc8c18b8d22b62e9c32dc31528210bce005844911dd067e02480a71f7e3e840f680c105e6196c76082ef0aa6067c3a5825304a235cc7de8dc100a6002c31f814727ce021c54f474b92b6) (q (ReplayFast.packedGroup 6 0xb2e36088828553197c06a865c847b173c1b3423b92ee24547908a0484671bf41ba83e50e8d068e25b8116831712c408b4169a2fe098a07bc5f103f6162406a8649068207942d386fd082903d678e913c81bf078c47040db80a61f7a062c5870af23d52046c2f508f2492202dc777182a1512016c8ef04c100861788c29259d003611e80211e0a003420385371dfd0036016800d1b36016c75b80c5011a3ae2062c05b1d6e00346cd83cd1e06163410881f7005a0f0c77185a50baa17442d2800b0cc21c1436c923d22d102361e68f0301131634184405b80b63bac0068d9b0066008478283cd07863c0c77185a50a6e3bfc029808904863b4a044c5e10afe081463187cb0f9e208c43e93551122140c25883d9081a0ed202dc00d1b3600b41e193291dc5003602d8e21008200347e18eea801b016c7108041003614dc77f82331d6e0aa4771805f146e056c0a981bb005208ec21480f701ea3be43a9800c80b708cc75b80211e0a15fc29b8eff05960234775853700423c141198eb7052202247818c630782224477184b108424e7a010c0c501121624005805b005a00842ba80db0b4e09647b440db841e1982062c05b018a096c0168f030016014c1e08ee323820e5425b86210f3e305447c84a7157503160628f0317c6221a062c33f1e0502ae31084550346030202dc2331b3629ec71080d91da609240298a0501561644016825300b6002c132829e81573c0c119833e811b0ffc0469327031617841ff829115ca142c554402d866a366c06d83351b36031471080d9005a014c0558f050c7a05a475e80df1d6e11641e583c31dd63bcc96f8ee281bf014c0628e21066a366c06c89ed01be28120b4c40b0afe123a062c34502d23adc024858d13da03120b4c3351b3608fc02980ab12de00c410287cf10fa3c1431e83cb0c1e3bcc77583cd07863c0c771890315ad02ae05580df866a366c1248ed281570cd46cd80ab1c42014c1a98a0501be3bcc328865302d10d4e06a83459e060cd419fc3cd1b3502ae19a8d9b0156036e1e68f02815702a405586511de6014c06d8a04866b0cd41548ee2866b0cd411ec23d1de50cd65f1833508a6528219ac0890466096a165c0891e0608cc87642a981120f0478142858136006c02091b300b21ef44e6423d87960f246cd80891e0508ee0448f0309964e7c4434233808a0224781823b047a3e5c1198f04847b08ec0448f031da608f426a915b00a629dc2dd8ba7062a18dc5c6423d84a2022411e8f0284e7017c477423d91de017c443423b81124c9414e8c3a84670b2c7694081808a002c2248080811308ec0448ef317c608ca11dc0891de608ac7be8233877e3b8a115c25524790226115822904ae095475b8eb90dea1f2c312823b046608ac12b8eb704aa3ae437a87cb1046022400d805f068a203c7be85a5146e3bac2068e21011a4ddc1fc83dd1e0a17742c48a5e846708ac12b8eb704aa3ae437a87cb0c4a08a426a82331e0a45442d2823ba15e3b8a119c15b02a608ac03c807b04ae3adc12a8eb90dea1f4c40f87cb0c4a3b4c114801b0466388429b81bb1dfe00a42038acd1df24adc07e8ee312420032119c22b04ae3adc12a8eb90dea1f4c40f88bb099611f411582571d6e095475c86f50f961894769822911be3b8c4f3898908ee0bdc006422b8112084e2ec81c989aa0212044c63d0caa19443268f050112072412a847b072e4c9400880851c423adc769840b00a608f4631880908fa17742f185e11d7a3bac14a88bf27920a1411941c98ca23c140448ee31d720724008857f04263adc02289c88427167402a80530456084a0e4c59d00aa014c11482571d6e1f2410040898ca23c1431e89d317c6203c75b82551dd6022475c419780823f0a0a5c42125fd016e9c18ebc80b328dc934805900b627320a0c1cf210610da082c5270209047600d8334820b03540e4864b020a1cbc39386fd023a096c0c48140823b041437b86fd0e4e1cbc30c801b041e1d7c0e4864b0c2e03540a582510b66017c477874b023a2a320a5c1050e5e006c30c86170392192c37e8727041e22840a580d5015e06242d88a8d023a0df2082c6a9020a006c3ba86170c320724325874705c6065c14e41058392192c3ba80d504c6096c8b98871264604120e4c6170c32052c06a8b388297006c455869d0295065e3a0872f020a26720a6c1870181035606a814d015614a4060414d815603544f6934b0b7a173c2e285890c92193c00d8ac3029a135c3698ab101824cfc31186cb032a17c411d414d815619249f380d5015605340d089ed2696173c2e285890c92193c0cb8ab1017e0104850949e832f4d2c2de8858829b0304055c0d5015612844f685cf0b8a1624324864f0036053433c80f106c221c45588275032e0b54a3782d90a5d065e36583032576135a0a6c5cf0c92193c06a80ab09422b0c4f685c50b12006c0a6857106c221c40cb82ed034e07220cbd0a504e643820a6c5cf0c92193c06a80ab09422b0c4f6814d05d902ae4f686490c9e02ac42c80ab13da115c17a40ab8c9e192406a89ed0b9e1d0451982f10c9e173c06a85890c920534328801b0b8a15c42f780ab1562014c0cb911714760cfc15486cc867f03542c49389244507562208a20832f03543a086510c9e006c0a685c50b12173c4f68649146615c42f781970392) (ReplayFast.packedGroup 6 0xd6c25540b582da009c22a8631026e037c29f85370232132c26a84d103c60a8485980b50266212460d813104ba2bd40d94131826e009c22a863103c6134426a84cb023214dc29f80df02da0a8485980b50266306c42491a9245625f205ac4550c62456c2788131030e02d48d48185230e2b240b59141027102d60c38ad313ce02d43e28af5050f0ad402b416d804e115409b81e3099614fc29b811909aa006c36a915302da1e8c3e282a482db155c2b385f10bea213a09bc119004e14dc0f181cf035a07441d49170826330344ed842b0c62115206fc027023214dc61080df09ba13440b6853f09960ea499f895505f213e4313838281bf1d84a0d8f94804f04640f1802702a6037c28f84371841037e013815303c610dc0989285056e04c40c3802700f6046403c86210036037c29c8153091e073c26884cb09aa0a1c2af856700ae20542f9809f026e00a2143c621140e0502013c057065e0bec09884d5050e061c4e88027025e205491c83e6865f04c426a828709a2061c49b8119076206a44aa82f5065e25ca1d8c2fb0262135414384d115ba132c2398119030e24dc919889118550bee26882870262135456e811903c6147c0b692650eb213e44aa83b0850f04bc6f14131825e04c46f1878109aa061c0ae922b02c643e20aec0d521f104c63c084d503c6266422e93e923ea061c3db82fb24560fb40b18140825f078c265812f0a72061c28f8537238225040984141902a015a098c3b7076a284c0b59142825f132c0f18131025e073c21483b6825f132c09884130a7e0464268818703c605040e9828711d204bc21382f909ee1f143cb4141823207340f181310a7e132c0c3816b02da1e5c02f815c8263046426581e30262054c02f92d9273e157c0a081ad086f01044d0413183c615143ac8119099613440ae895517be04c42f393e127c6157c2b08437156613e488842fb808206548bc40b98c0a30f405c82fa891f006c03d80790a490ede47483b688bb023c15444438a6e0ad221fc5f906ed106e5c4831315390f5681a805687a3102c02b43a38eca1bec48643878036190a1c2c541050d0e0e00582a086d31e1c50489e486b718e4150433797522a5c5d383d517050cb63ba831f8df64fba164cac9186109be15e82ee83271234221415f8326057a106d28d0ff621543da91d7078e471a0f0c2b3145507769cc8385243a057e48a835b0b3504f690385c081d31d7c10640c983ae3dc2048c29f0eea43d458c91a880af002c24780c90f5a032402980571532002c247801b170a02442e7869b295e254c97d843f01c21afc5d88053143e07748ad9479173a2eb4189924281c319c437940c98122014c5da848f01c2032431b8b848193014c02b8a9902522ed435b915b173a0c843b7838301c2287c0ee848f28f218045d68535019201c422e833709b60f4415e815f06ae0cb43418b951eb246244ab82ec81c3014c02b8a99143e07742da807101c2456c5ce40e180a6015c54c848f0ede0c8444490bd170a07bc5d84091a2b6137a02bc48f0a36015c12c82170422140c13185cf01aa4a7c0298b850f76132c1698bb11f3a2eb202bc48f059205ec28d850304de035412d8211226e01b494f8053129a287c5ce8387170a07842579479099610fc5d68bb10a6a032435c83a323b204b44298857027a20fc02b87fd0f86038420d82c1012203a401c878f24050b26296826f091e01ec28d850301aa096c06781d1039e086c03c801b05920c7c43842c98036123c29680cf09a2140c13780d5095e01ec28d825b0436035c46a84eb052a073c03c929f00a62e745db8915175e0da4288852f07020b2423c8aed03f20bc2297c537149d14b600d848f0a0609bc8a9807b0a3601e40ac88bf02e250dc12e82ea84df123c281895304de0954300452583c6263218fc47928cd09be28d848f04b6140c2e585c50b6a42cc06781d1039e43a44a9807b00f24a7c00d8053143e2e745da941f03c2225c23c9467170a15c4611826f06ae275418f451b8a06123c4f6851b04a20a744a986008a371354247850313da098410b929f00a61eec17e94792941140e8f284df80a61ac2247d15b11450cde0ee833688b34fbc8b9826086b3506c210841306b212dc29f876488271084209424b82b645e2124cb2904520204124824b1b5d09261248db1046236ba124c2491b5d115e2498ad4869f0d3c82383f520bd08d63f086250469043e2c685a504a602242cf91c10a36461c8498655096e454c08786148887122c00644418cce12240739372887301e403d8172865f094c8934315865e110c556831515810cbe3df8aea838b161c01c8db7040901de0a3807682c312c4990408b8962124c23a801f298d013e0b08723239e0cbc459808b009e071220ac4910b0603943349362881b4584340892e87ff1c5c2be85e30ea221ec135c7e10fd619a413543e5809246c21eec57d09161c543464399a28a1f642058d82872f160442588430faa223c104860926b901de95e800700ed0e4e29685251f110b2e3c282ca86fb15fc30743538ed229421a7c40312390d363628aa483d31d640f442cf81aa0b3a184c77706110b4e3c082d281a30344a3a416f82de0d320fac1f525190d164f482f886831cd449641fb83f6198a19fc01b14b907a63b081e8846f20ec11b433580360d3a184c6fb1d49))))) (q (q (q (ReplayFast.packedGroup 6 0xe5c675418581a2024c2ae80010ab601542988049030a068428683f3037a4ebc01592e50a4106862f280330afa06540e1839f1032208c09c81a083870fdc0d0c3e50a4106560bd81a5035200ac14d871710fe15ac1c9849315de31341fb8520830b024c2ae804903ee034402a80010ab615f42988185005606f428681c302f606840ca81a922160a6c38b887f0ad603f40148543013214842b483f704fa23aa0e1c05707ee46cc29041bd809214c41f98843275e223c29090d1013643cc14d418581261e6c2ae40d180aa00042ad80930aba15bc06884070ae6219c40e89472192158c3cd802a81a3122c02a409381260154000855b01a215bc38a837081a3024c02a80010ab6034428684930386158c0de802b01e6061429084750962140487187cb07861e242f280ad02b2492402e856c8387024c02a80010ab6070c0dec0d10a1a124c2be80a90a6214cc20590c909220cbc40c881d09c22bbc3c487eb10ee31dc2b584b10996502c9558501037a2b9a0e1c09300aa00042ad80d10a1a124c2be8535005603cc171829b05261c5c84f852115de11d42b584b108160ffc206856881a300e4068409387a2024a0dec31b037a070c3a780ad151249fc1e3924e830b14d49bb931f107103462058cea815b14d4299870e812701542c18001012634f40688d5d049e352417d848b0159034600080d100a9024e02a800101263574068c48507e61e4440e86a30159024e00083c3194e024c056c5371ac9024e00080550a621a8c204848b103a219c28b817b02fe0bfc66f400181a20c7c056855d00aa03440498cab0002122c00240018aba0004002c5371985000629a85310a660fd40008819103a1e24411884310ce0f6c1ec83f30a2a00142a68cc10e160eb40f28cba80030fd42c185350a62251c1cf8cad00020b8c1ed8cb9106e1c64433818481a303442908055015a32f40498cd506b60ea629b8d4486b714c435184090916206440e884310ce0fcc28b8d4302f60d6c69983c305fe32721adc37109161a8c40c884307e6350c38581e5a77a4f52049c0d1015a0154298832f0126079424885371a8a1a8c204838483cb015405680d101260ea42bb81e481270ea41978cbd06b61f4441b8093196217c4029835f11321644656435b878232ec298879108ca33041d8864b0ca6014c02b835b07ea330c2718765073a12f44d243b18a621e442328cc110ce1fbc3d3887709220f0465d8621120e1c2c0c28cc321d632e420a8cb301fa124c258916c87530cbc1d483b119890ea624883a90762351a1c2c38510390ec63288589262a4c2406589a88753160c17d438582fe52fa197c55d0a42160c0f2c49105f5058e6a380931a150346056805501a215742f781630b6e079438583710ade1cb439b874100360a6c1978485070a143448384e1293218bc1f3432f8bde0f04280832f0fa21a941e685630bca1644a17805f0e9107962f781e50ade188c9de85910ac60e141e08501065e1f449dc438589221214015849b0a190cbe3c883f3065d079629886a30812122c1b88821103a1c643ea88670536145c0bf802b05c64ee42b141638bde058c2f7870b06e215bc39681e522fd0dc629886a30812122ca1540d181a24df456f838281a317bc1af936d0016014c29983850c421bec29f853708221d941d4842501a228945e482b917460dc426040d18016034437d853f0eca14dc25984f507050ea629a8533177612cc1d743858bde014c29a853308a614dc2a08a211776294c1f58911104a074c261812f153612d455e8bb886bf002c02985350a66187c311865300360d6c37d841f08a62eea1adc5350a62114c5de432f8116143217dc3f919c220c49d642f38aba10242b741e581aa0792127c4b1082508fe11f8c91049e33ba11fc245048632920c2c53107ea1452056c0ad05e505ae245849119b502b602980ad08a64bfc02a85350a6214cc0608bbd17764a0c26184c917862ee43428bc0815b02ac2b48053015a148404988390fc6229a056d2e727d20302055c2f300a62bd429a85310156030422992ff030a2ef2055c00b0be21e04257909501ee188a02ac50702d635c402a8ca90156194405641858e0e3e52055c50702d635c40c280ab199108c656d853d11a5061618f8d4b00aa32a41188184815b0f346b74055865e141c0b58d7100aa0bec6b7823f1a9602b467a803f0dae343c049881710710cbe664823f1a960c7e1fc805685f7169432889ae847f0154118c16b1ae2141c051cc0f0842027c0518384815b015402f850702d635c40fb8045047e352c2f78c0f08420d7c04f838480ab34fc02a8cf51a4a4c9429a85331a0608c4056423f80ae0fe41fa8cc91ad2016401380c080ab34fc0b58d710a0e14d4299823f1ade162432885a91a0601542ce83ad10561f5437a423f878234fa0c2c3c31a7d05b61fb94b50fae0df20b5c50700ae101c29b8d6882730fdca5a413780a608fc102413191ae04be04f879c81bf48ac564801b1862162c99683d6816b19442c485ef259a115421284230eee1e7456c831f0f15009e9428027016a078c265853f01be14dc097811909aa04c40d681cf026e26b43a641378232009c29b813103c606b40e793e1016a114c461848f056d04c60f18131026606ec9fb8878826304bc05a802709aa132c29f80df01ae312c9be9111142a) (ReplayFast.packedGroup 6 0x465181c519da164c372819d13da17442d28370838b08c466d8587038a347c12193f4838b08c466d817d04fa05ac3e58843078652e469c824f1ab105f60be848d090e35640e28d3903ee0f046b041f782fa12342438d59038a34e4000867302d614fc23e827d000a1b941408187070e0a34179882b0faa438c67683c303ee0b9416f8ca30a4616640228257068a13bc125875685e700041e180ad19464fc467e417d8462000466d847f19b2071466983c119ba05f443182918f120f0c0568c8f27e233320e2c27d049e05aa0bec0010462336c002840908fa09f40b585310dca0a0438583870a320a340be844d05ca0d041ba8ccb0452458414881c5199d0ac63728651070e15d214dc487297105f6118800502fa060c66d428d8462337c2468d64846308c413ec16b000a015c1fc8409075108c613e828d0462015a146c00109460a32149c5350a6214cc2298c6a851b00040b585ef0526163c146867322de1274276801b083e201c06542938b1e1cc4329861a851b000413e828d0bde163c1d78622851b05ac0008453155d09f629b816a8463001420584091ac905ae002816b07a2156a0b5c16b051a14320b5c23104fa006c000873b0b1e00ac2528673093a0bec96884e302d616da146c23105260a6c000802b05c215ac00285310a6603ac336846710961f541748563051a4b2a149c00105ce00aa13ec2f300ad08c600280390a6208c42ad840b04fa15bc2468385269909f614985b707821404000827d0a1a12640b084b101f619ec29c853b05610a4e000827d0a1a126400282310ab6102c2bf86730072162c37292d10e161ca4399873f27de006c14d857102fa0a4c4e586d10ad217ec290423185fe16dc000858f04fa143411883870fe10bfe13e850d000a14c42bc82fb05e615bc246817f08d24e9a17dc0010b1e1cec24c92d107820f3428085e50dc6017c258867b154d09f60028001090e52e43c8881d1176156c2c7827d0e76015c1fc8521259a17bc00d82fb0b6e0f341e085e50a0204bca17805f09ce14e43a442fb8e76127c32786490dca2b4a13ec4872972211c43280050a620bcca5d856e84631b940004185a5a214320b5c8730db504c624194b8821f162c32a86db27de175a049c42100be08c203ac2e9000100de33680eb18d1001602b8005198e101c01b8cc2800b015c1cd8005021e024c655800125f212c465d84a30aba0a0403a410f800a024c655800125f212c465d818705fe0f0c646400580ae00042c780931956128c2ae8533000a32f42f78537021e1c9c39883af0036108c3f9841f13b21d945f682e116fe16bc6598caf05ee32d2087c5ef116a0002002c55d07ea0012049c09308fa00040878819108652e424a8cc0821f024c23e803d0262330c9a68cc70002043c65e85ef0b1e0d7c2ae41558bde0e1c56741318126127c000410f812600041c9849f1985024e2ae8001006e330c0498cc505021b943858387198e0346298848d007a15fc203942c8127024c1e08cba8127024c1e68c8c812700dc6618533091a024c4898819108652e466084b11889024e2ae83f5026232f203ac3c1198901562f686da806f14dc2ae400180ea00dc0c280d10126000402a848b090a05ac6b28cc31ab21e6c676810f0f96208c1e18139063d043e05b8d1e80eb00dc0c2800100aa160c01982fb00ea1e6c197815504fa0cec6a483f5073e043c41087d5016d0cee0238fc282ab061401b803305f601d402380011aca06547e18d44821f0154000827d1a4501d60c28037006601540aa80750786210c19d83f301a2000402a810f04fa35741278d4907270fd402b410f81a200046b28d59032a093c6a24075830a00dc01982fb00aa160c036801b01a200043d287cb10320f341cf83c300ea0cbc19d83971aca35840ca810f072635121cbc037006601b400d80d10002015413e83f51ada35240878393815e4ca219dc00100aa34e413e8d3c865f000402a8ced04fa33ca03ac97100ea4cdc08341558002015466d827d19bd00de0c28055072600dc245848502d6328c6ac92f70ba60bfa01bc3930036061400080371aca328c0aa8cdb0f3633b401f81951a8a026c19d818d0332044c41e4155800206146b2803d032a065c6a240378726000402a8155007a09f4653800100aa00f413e832f1ada11ec68080410b06348c1cb8d3d015a20ac3ea8037255233ca1cbc05f2982237a197c04100aa00f413e801b01a200041e08d3d00be01fc0a1815302b606ec691802924fa038c6ae86ef049e0e5a0aac39300020554197879b06b6337a197c00100aa33cc6658c91065e4bdc991886300be338c3c480ad19cd05560008055007e09f466f8155194d0e5e1fa8d48872701540c280930002331c6618c8d080e122c91a857305f6218c01e803f0f1232b49928caf015a17a21b8c3c31a7109f62c1827c86b7101c02b432f880e15ca18fcd45049e34e217dc0550b06024c0008cc7198609f620383b30ae507966518407194d070e3f680ac837b34741c58d28834300cc01e8c8e80b3016401391b2832b04e441886b2830b14dc068c09300aa15740688185090a143424885850055061606880550002156c2be80930aba14c40c28563007e06842868195073e206441181390a4213842498c46832b0684286819507ee148496e856725aa115a0d0c03f07e6)) (q (ReplayFast.packedGroup 6 0x6c2e180dc800b12c44d240038b16521c2b84001800214dc0024001803200ac00180010b16169437285d10eaa15bc29c845c803300dc01580030b4a00043aa82290b161b942e880d509fe00142ad805308ba2a3c3ba847d08fe0612002c02b000600042c585a50dca006c002801900721bfc84b80c0807300ac00180010b16169437285d10eaa193432a801b052612dc26188b0806f00ac00180010b16169437285d10eaa27b406a856319e614dc1ad8cec8007000401580030a0200e469e803719ce0b9403a8d2719a6025c05540378006140405580030056140401b810b1a6d00de001802b0a0200e469e840700022b3440c8843053600dc66982e11a2100ae001802b00ce34ea015c02b00ce16da015c099005601b402480010a6a14dc05380671ac234846ad823f04fe11fc66e84a3007a351c2108ae304be2dea01ec02b1a4209fc66e80010ea600f2053c02b0092029a04cc02b00920264053c3cd19dd0266015806d01320e541174099805602641e68d208133000404c80a3892a058204cc02b01e603f463987d1079a200466e8d17072a00640a38c6719fd006629b80010ce612542588161049e11cc00c80fb235a066c1dd4067879a00ae0018005005632640338d1a8057012400180010056326c2f28c91047e14dc6518c730fa6207c0518947159a11f42468ca10132323a051c5e50006326c29b8ca3000a07941fa814b1939026633992b88057001402080990092000c00080a30a02158c02f92f700561a1c3e588430536143424a84b102c24e7c07d90a3085e22fc03f40a38006001400080a3014e055466940a78132012400180a319ce001402c86870fa61ea4053848d015714dc69c40a78092001402080bd02f6041c0a186448147019c00240998092000c0028d3b0b6e3294677853700be01042c3945b1ac24bdc03f801b00b208a466e814300521234a62404980920f34024800500020b940018d3b0b6e34bc690807519ba051c29b8d61091a060404b81071ada1e940a580ab1046058a04bc71b01a101260018005009234ec0338ca48093001400180970092326c2f28c93072a01d46508ae30342323c2438c9d032a29ec6534097800a084404b91af04c201260028049017d025e10880010b260014172804900a6025c04c912505be0984051813116ca02b2051c0530422000c69e8d231a623464053805f0716028a098c0530c7e05b2056c211000634cc68e81bd1a26029c02f80a385ee01fc9488b82812f000c0028053012e15a46828d0d192a1e0c31f816d1a0d025e0018005012e34f4653806780b2019a04bc2110492001400082e5046a18fc23887e5057606f404d8b6480cf019c013925c80cf017c51b4055802e006c8e980670032011c0c681990cf900260048055003621ca004c9fb261e002202ac3870e4e1b6a004c8730b16520402a8570800700040048003092a028c098803905021c2c1e18537012e02b40f28c9d0afe04e40b588330386324a05fc059017d05ae00086e50b164fc42d38c9d0ba218f43054131800a025409840a380060024051810b02630f041e18ca48217000424a8281029a0012056c00907820f0c6528039194d028e0cb800480070024001800500020f041e18d5b194200e49f880411aba33ec0568827106a04e47e18d42812f001404ad3f700b3025404b899a80130004004858b078216da004c0030a1a0f0c2f28009104e20d41e085b70002125400286e525a20e1c2ad8139032e1482004c001015a0f040514003800611fc243847d001200dc42588450faa1fb40854009878604c402c87cb10460f0400440598216209c41a83c100b104c60028c8f2696328a02cc00102d6002600280090056337466d803900b2337c09c8cd4807b0b8468b40098c260012001c003103220843c488430faa52e40854003800214d42988533007a52e401b846108be002400180070aa2153c1d683c1078620ac41387d5106a0f84098816b991e0b8464b4131800a04c40158cdd19aa00e402c8cdf269a336a098c00102b2021417482e1045231cc672403d909621143ea87ed007a042e1e080ad000a0004085813127e233340aac4a30c2504c666e932319fd042e05683c31926323c08583c11949042e00085e50b161b9401c82e9230e329c6488229007e4b1201ec8450fda02b41e1884b0faa00041e0803d0bca3294649858b0dca00e42d39187194e174411489ed0afe4fd4648403d878221143f680ad000200f4051c56d27e216da01ec03d078221143f680ad10961f5400280a319fe4c9402e8cef10be161c11493f4814702b4002847b007234040ca934d19ee0164179403985620002002c16b0a6e05f413e816b000a0004298819d081200e4085817f0a2e218c4338843103a04c445d891302ea028c69d86e502a905d613e816b1a7a093c6ae410b82d614fc13e82310002334c2108f75038a323c1e68cdd0b161b942d281750ba2175c26184b70c9a22c201cc00504fa08c40b58001078200e466e86e502aa337c45d8291103100e60028409007214d4298853302fe145c431886910ce1e243d5881d274e151c1d68007021506760be827d02d600140ce81c51a720f046b082f300361e2405a8819117635920e2c16b0a7e09f4000842100be51149cf90e707be234ca4384c318ca1bec356419d994606741e68d60833b) (q (ReplayFast.packedGroup 6 0xec02993ff080208a42e7808f00f202bc00081070b9603542e287f90caa05ac0ae810d02860b4c0b1403b801a01e4057810701aa00ec77e8e0b1fe209fc83483950fb100ee0068053045208043e7887d0b0e173c0478079015e000408385c50c7a0df400b813108fa318c201803b0f2a3bbc5718ee6807708a400680530b9e023c00085c50b0e08043e7887d002e04c423e8079020e02bc31e837d0b961fc44da904b1dea38047f483cb20ae2b8c0ab4017803618f4385877500061774306400180a6035403c89ed000200ec00b80570742101c355401781aa0b4c3c0810713da172c2e28057080e3acc00b8f488077000408389ed0b9603542e2878105a6015c759803b1e8a005e00b83b4807727b40838079078636a2002c3c31e89000611482010fa6207c000800d0076015445d809b028608a4631810700f2172c2e780d50b8a006c3c082d3004e0e4426581eb076a19348508795000a10b496a80610cf22a2c16a4017896e45a400b87dc8137173c0b080d500f20b4c0a7406195060f0c7d240558736015a01dc193151d001673d83c30731000606a810700f2172c2e28001000a3bf470583cb20be1f6432a803b07aa2b5c2098421002e05d201dc0d50b8a01541699168800b000411482010fa6207c01f800501f61a8c200800d006b041c03c85cb01aa171470f84311422026c778400d820e01e403080ae800b000406a89ed1492041c03c85cb0b9e1714114801b001a023c002847d08fe41bc3c08168800b384c10087d3103e318c9d383cb15460fd4751906700aa2b5c82a4001845208043e888770fa61ea4083807901aa076463180050002100420483f5006a419c0718ea2806b0fd4200803b006a3eac7d78fb3049e293201ac86b0a26245a000c2010fa221dc3e987a90f961fac01f8e0b1ac641d47db841510d61e4c48b940b282a039421681d70ece04a40004005845208043e888770fa61ea43e58843007e03544f68a49020e172c2e280dd0f0200d40029075088241a201ac01b01fa23dc31580f8800b08a406a810703b2318c1fa84090b9e03740028781020227b403c803508ba038c01d8e0500e2288a071caa306b24152002c0dd0452035408381d918c6040410087d30f5227b452480790b961714002840108120fd4071803502da2a8c8339055013726942108655013605d625b87dc82db00ec8be8e0502f60f0c93582d3077240c2071c8f70c56038a002c7d91c1641d41e588a920be001483440dd8202172c2e28107094e23dc315867f01fa27b403c85cf00361e042618a310dfe1d9406e828281c7006c95e80e30f0203e20b5c01b0fe212540c392d501f104c62e7813082d303cc07c40b985e20dcc55f403b807602e207cc34505f2302c4b284b312d100d671a8e1f1d4600d474b80b992e21f4c3d487cb10861a64232850b218901e603c85cf02c101e604a81690996171406a85cb0caa19340b4807b00f2016412b815905e219e444b82f501f222fc0b580e30286014c00d8571253e173c0b6828302f617cc05c805682db006c2e285cb0ae2173c1b2828311b20e020b5c01b0cf215c40148abf01d217f20b4c33304aa035429b809516ca0f520b1c5cf04aa053c0b0c78108b9053e057821701aa173c12a8053294214dc02b87ff029d057670283c32061055e1e1827f2059053e39c84071389042e0a785cf01aa14dc8ad810a829f14dc0a7825501aa0f544aa861122a5053e2e7808f00c214dc04b406181aa173c0a78061253e134402b89f50736014c10b831c82a30f4c02b4061829e05440ab81bb0036067c86d806110dd053e2e7814f008e023c59f414f8b9e03548ad878108ba14dc085c05713ea014c10b878681bf4eec38640978f020aa202cc10b00b2299406a80df093e4fc404a805307aa015c0978b5105a60fa40ee907c80b3042c06a80df0946125424f86e500b2456c2688097148e037c24f810b01aa1254251805927e21344169833305b60c1c0e6893f07a9016600d804100b2154c445910b00520b6c4bc410b8dca162c06f84d10695037e9f886e50b16037c995875515920d2c3db8011059218b42d1832d07fa056c1a090f505aa0bac013804502f245e206fc6e50f02037c08589d681bf041c06a82d31efa4fc437282cf05b60574337897b029e0884259816101bd05762e2801b0dca162c34b88d8820f1e0429b815c81bf037c08341618dca194444082db061e4fc432b814f0442070418a8155873601f20a7d18309960a0a09cc2bf0405042e2e7808e81bf006c44e877501aa037c08582ce81bf1cfc06f410b8dca162c4f782e706fe03044fa870b13da08a431e921b02160c444b041078dca023c08382e71da1041e02986e5020e042c098c78113ad042e0c38914820f3fc40bd817f0182398a06fc49f0dca037c3998537055103ee2c1940281bb0c0c12c40d18362115205fd05b1eae3f94778827f1bf9013e00d885c8003000402740bd8e6a1cac3b240ad84b64c8c13140ab829e05a2053c1e3035a4f840e7848f17bd02663b9818e812f27d402b407581aa269a033c09d276d01262d78227059a18d201ed3090b12520401cc2750c2900de748863f1d2500ae24a9320803300ac00c801b0dca0c62015c64b0032163c1bb85ed08dd006600c89030ca2192c53d80950c821dec13188f1015d006626386490c2a) (ReplayFast.packedGroup 6 0x85c05982110b6a014c53b80bf1512046c07140ff8ebe0b6418540fd8002072207dc03f086903e606b846a8167014c0598a1881c7014c5ea8a9e81a302e45b540bf8ede1db45d340b397060ae45c640b180021802003c7eb0c4a0bdc11c938f000e0852031c49309624e8c27293d50ac2179c95b80631622064204dc26300021b942c59462811b14ec0e940618942018203ac4b1225a23dc96783b505ae0f8c11b406f8b1a169406a404d816202cc48a40358e5a013403a800100690136037943d04f2016c375804d0e6e1cec1308a47294e04d2037c05b030e1bac026801b0e6e1cb403780dd04c2291c34d81490a564e0c0d185ef01a2378a037d249094217da026c7410e76013403785890b22023406e406f813601ba046c33300360de410e808c80df01bc026874100361cdc39687f3017e46e444640bf8d9204ec4398571043e00b2037c04d030e1d0400d87370e5a1cec30c8617020a1fcc4038799111a0d3410580be809b01343a0873b00de038c07b825b04c6087497b82f481ef162406a40e38e6e1cec07f88ed0b120d4a037c04d0b22006c39b806f1316026e2f8922280df16442f5835280b71cdc396809b00b61624071405b8a6e149c0c387370e5a3f2c155839d25b2506429d84cb096e016c5ed862f0866187ca18806e81371cec04d879f01ee14dc59d82aa8137006c39680350c92026a01ac0350c2903de29b8fca8013002456e8691115903a62af855701a903968a193ee81c74fbc06a40e180ae014c55b40dd8b122aaa06ac5d70002174205fca9308ee0bba05dd0090e2a401205cc7050c2902d6120857b027902a626984cd22d9024e70e840b1de10156131800280930154024836c80ab015470b8ecd0812015a02acecd00923b24049805707ea3b1c0a58ec500aa0f0c6c640939d9a0d6c768404987960f246c68ecf00a601241df822917c63b12048c5a50071015602a8ecf01220f2476440919d9e015c04a8e1707f210247638ecd01260f04762406f8b2250f202ac01b00a6015411480491d92015c20e80b507ea3b1a024c049077e0fc420084051d8a3b1c7668e170b4a4d641424055810a2f8c76283bf1d9219444b1404d803615542af867480930f241df8ecf1d8a16944e9934700723a9c4c18c62807309a400087548007456c005801b056e00e4024870100aa013491580030ca201ba001c003021e169c37e948c80df061c2298537061203041f383d480ab012438082b70036002c32c86170c32015405d82250d92024202ac04d0092014c22782b70e02002c32c8057029a061c00d80550da6045c037917505f901be08b8053247a092403740558e02002c32c8617029a014c0c38055247a024412486c70b5a01be389823b1cb1015684991730dfa1cb4260948f056901360248701056e006c005809b06d61962024c05501b6133c02a804909a2036a024c0530896036c01c82b7009228145ad8a8708a6130c5a9833116ad01260298af10896036c02485bf009a1d9c0548a1d152e01bc12640a98ece16fc02982b313c6077c85e8f24809b014c0f08baa8093014c52582b3175100e615b8a3500720adc024804d166d012697d803900920ada01cc2b70036002ca2485c90b8600e4a4140738532015a026c61901ee461c56487f48093463425740199d12015a00aca7500ad00365e08a9b06422e7a002c00d000a18dc8c58a47002a006c00285590ace15845a04015802a01240c392fa802b0014024801b002a192c070800d0ef6013436086dd00e616441b0820b00320cfc0b3889503962ae2039c26305ea1d5c05c404d800a0034024801b009a1bcc35e86bb015a16444528894809b001400682e904b62b441314049800a006c361400d800a006c00686c3001a1dec002801b035e0d9c02688ed17b617b42f8946f0091013600680052316013418b86f2809b001400684c703f206ba00bd05f0e2e4182002c001001a000404280af0b4e006c36f80a90c62006c0008085015e169c2e4877b27621bfc36f8005030e01cc33c87b30e120b1419f94510542005c4ea82d7009901ce00086df003601cc3bd93b10b92001404280af0b4e061c46685ab054217e49e393e1270a14dca2840a98c6224e4a4d861500e64952002c001000a00368c587c6800b000404280af0b4e0014318893929361a3c0f9861503d21112002c11f0002021405785a70226204c3bd85c90036061c36081f30dca18c400689230eca029437f870905da069c9c2800507a9026e4578614811f2c445a6407986ea08cc48f406182b21a2201dcb49119500d63ae876317b645fa00bc01912a61dec00d84cf01824cfca3e80350b86172432686150dca1bfc00b8c0b1246011c4f380da806b1dec00c91a8802f006c3af80e90515003611183fa800b1dec00d863123520a24150400181aa01e40838001015e015c1e982d30215000602b800101aa27b40028079020e3d8405784011d663d5c57186aa800b000403c80af020e27b406a835b1b52015c2018eb31ea62b8c00240018b9e014c04780010b8a08a42c382010f9e21f401d800d151e005c23e8130801b00ec2e7800d00a6023c0548001020e172c06a85c500c200d477b87f10eea05aa01ac00d2962100401a4061807601e4057800d00a6041c4f680d527fe10041fa8061072a528405f84210e2237d413f904c80c3)))) (q (q (ReplayFast.packedGroup 6 0x416001800128f101ae00d8619027218bc03580af00d224244c0406b827218bc3ba86190036017c0018001020a01ac4c0836b182a242408e8453180d04e63ba801b294202bc7be805f000602541b592f705a2041403588d327ba0c349cf8a650e5a1c9c1d184b112ba0a1a054c085002202a209bd025090a40aa05fc771017e2ea209ac82d00ad04c63888056802f25d400b412b82723a3202cc5e300b1037e0cf80de824f125c8d394a711910396136847901c3002461440c796a20062053c5370e05024608c80a6803b27d416382b50bde4c5404889f5056a027415a82c70842031c00f80cb08120072065c6b51f9d031e22982c6813b04bc9bf4091856a0b1c04880af15c60bf2048c9b708a9016613d826a8073049c02440098dca002402c82e50b16007ca314009812200e42d085650dca03a42b0871f013a016400480c58182054204ec0390b4e044492d40918dca00e40c385a10aca03a42b0871f018a06cc04e809109ba079c88887c5087a03943c0853f0012038409840c58946061c0cd409d807216842b286e501d2158438f81d121020cac4d540598072169c02c80ae809f2dc402740978df21bdc465864080f70274052843c80e7000400fc21304aa025c0f5815300f601cc00f8a6113e101ce04b84d501d2095404a803d00e5025e12a8095007a0ccc115845516ca0062039d23d08aa01ca01ec01b0b12032c01e406180c24bda014d2390052010e001801b0f0204d404b4029826e00a46f18003018e010c14b8295003603140a9815b00f622fc53092870229031606281371bc6031c02e92f700063f2c02980290086085c10d915b00360ccc3c382710d2630a2063c0c504b6000a062c029026e378c992829d119e015a014cde300524c94533402980a6378c01481591f9619ac09b83430286000c114915b00b649cc96580c50fa2200409586cf099a0c9c19283830572031c5108447144904ae02d9223130a04ac31484cb01660ae49e08ba282572e1c4c98bc080533f2c0148fcb0006456c9118a468053000c911915b00a600a40598a17057204ac31493c109922e8a09bc0951bc504d611e845c82630d3c02b412b80a60ae45cf41218bf20ab2085d3211541040e31f80c881d74a6c05840d18b4a03da064c05300b501b6542910c80b700a4001805b019e29fa02dc0030192082c02d8bd10052000c8ad8ba700da2a7c19081df017e18dc0f782170b6a2f24a0b82588193016c5e880290006456c5d3806d153e0c8400d8a031792289c53f833101ae2efa036c003001629fc06789bd042e01ec33288c680b700a4001800b0f5900b634a8013059500a65c6915b174e00a454f865b22b62e9c0148a9f005a24545c6810f0006134426584d5178a2f2408b8bd112025184376827717a61ddc036800306ae249c37e8a6900b619bc14186cd08b2086c03d825b05be0cd2036c12d03b60e349b0881110a21fdc25680eb0902122449a4029805a24548ad8ba7171a006c0a1831300da2f1408180490192256434a85f700262a4c1c787af17a600a43dc80ef0c664e545e68927060101b648a887522b62e9c0ed84cf17a22e9c3b78313144e29c4198820d13ee2efa016d15b144e2e9c5c68027153e0c4c0ef818717a61dac0f3800b005a2f440368bc50a5204843e28b9702620e3422d880d0422200c5338c3504ca042c8b091cd0bf213ec5e6406da2b62e9c0138a9f0626077c0c38bd30ed61a140388a40805b289c5c68027153e456c5d38313003600b4036821109922f2494687fb0f6a04aa036c0030016098453382a3019e0342016d15b174e2e340138a9f0626077c001800b003611240368a670546033c068802d000501b60368a9f171a084426489eb179103ae2ed83a501d607d2098c389124e2e5c0c3835d17a5016e3a2805b0e8d04a606082a6823f0b6c472411ba28a046a05dc0bb2015046e6c1840b1c1504560148219110904460008002808717c40214031806204da055c1cf0155043e114800282170a940d5410786961762035c75f00d5037633b84be8157071c1a3404d85860c1a012c621004a061c009800b0156248c96a81150006299c10b914d0706013402980571222091c34f873b09b102ae001800b002617c430f890722fe1a9c31b80dd08920d22026c0030016004c00d8111129e248c44285f1043211e405080aa804b002c0098591004a04449c18922804b16449c1879b004a013402b8a3b00ae1e6c221404d804a002c4dc859105d2012c00d85ef009a188c2f7818700b604143ba81bf09e61d6a026c5ef00160e0c533861d229a248c0e780cf0436016c10783ef01e613e2012c00b00a626e42c882dd05d2006c01285ef009a299c30e9223043629543c3404d8bde002c02985910036000446287871182062431140258f36014c4dc859105ba0ba4025801b004a001400081070c2e42940af863700ae00143cd80530036285c3c3804d11e6399c1fa85371cd900963cd800b00a60ba4025801b01c60e0c533914d0432488c49189d5039e033c129821b01661e1c08a80f302de24541898641174213f41dc8ba512fe1414012410793fa23143c3410187a64b3415340478efa2772021c5fb0031004e021804b0006098c12c85a70002002c0238013001e04042e680d10c2a453449e896b0281040600180430096098c000915b04b2) (ReplayFast.packedGroup 6 0xc600d8170805f006c452402b80361f6a013c0230e49007e042801500361df400486dd003e0014013858f17b612e2013c015010a007c26491c1000a1d5c01586dd0a6e009c020877d066611541ea890b251e1302013c015010a01fc02e801f8012096a00ac045002a01fc02f808504ae00a4002932524b500560409325003e0254533923d04f214dc00a401f800a025402991e501024aa40ac932500b6299c13c83d50996134426a937d22c230ac53b88e70b760b942ef400f91be470412d40058086114c00280570f0213540118027001e010400f8814804f0014229805702a61e0426a80270a82008c0618815025e007e1f5899101d21962002c005010a0004199853708a61e0401186590c8a26441ea4005810a0004199853708a6456c3c0801b0046011499292950cb21dfc4c88131000a49a440a823d00f9005e5f5848509223bb2008c0170175001e0038e95006600242574007800e36043418033004600bc716858700220f34748801f0fa61f4440f8877128e0f0c88c83d31cee022c4a885a5023a4d6436780e92792023200fc02f1c5a161c0184011800e36043418033082e02bc1e183951ced001e3418033004600bc716858701f6001c00080fd265600445648e1d02a2007c3d387d11e9a082200fc02f1c5a00cc0118491003e04240738e8d09262b5400c40079cba00bc7168e91131e001a019c0330d9e00dc01f8be31b0200bc71685871cba014474a80b70fa221dc0c5811c80a32f8c0048646807f00dc01986cf005e38b473b802900a6002474a892b078605946c080a91d1900de01b8e77045200bc716858701f6014c01f4037806600bc00f8117098a12c426689df082e00240888646806700bc716858701f6014c0198e77006e08a401fc2050f9618948578e3d1cee0f0c8f68028806f1764014403380662f8c2ec86468067014c0178e2d0b0e03ec00f8229040a1f2c4218117095212c4746803304b6191c02e92f7021a3872019ce8d005e00240688e95082e01644a292b31c3a0b64729402f805e191c0198251006e008c0f84037806609440178e9102060a747494033805e191c014804528b500be019932500123a540198d81005e3a341e18e7700d24ada019c03300123a52019c58d006600dc6c083c31cee16944a880ed01a900de2c6825707fa0212019ce3d00664aa46c04033803e39740198e1d19e2394c2c6802f1d1a0f0c73b85a500e900be72e80331c3a160c01786cf016900ce01b8d8100123a54019841709163a3c0318986806716340198253230e0224373802321f100ce0048e950b0600dc6c08033103a21dc1e18e7700de1b3c955809c806700dc05780091d2a160c6c080330b1a007c1cf83c31cee169403786e70dbe00fc17189b3020900fe74483d326b217cc25093c91622277a01bc2572655007e01b8051003e1b3c0a1803f05d2263c2c68106807f007c01b86cf028600fc6c08647016b01bc4c3403f84ae00fa028ce1d00a202d4004801f028639740a3803f1b0102d600f80371cba263c0a382571b0101463748d81028e397200fc003003e38b407d80371cba0c840048e910b761f9a00fc037131e000400f80371cba3a544c78e2d0b0e03ec19182070fa221dc3e5862506361b3c0a18d81028e38740288e3d0b4e02d407b8e92816b004c0298e2d0bfe01640a881a705b24e940958e5280a3000474a80511312165c2a78e7701ee2b7474993d507ba3a3420b8e8f1236243c25086030c122f1202cce931cd21c5c14780fb1c5a43dc3e7887d26aa3a0c2c387d110ee296474687d30f521f2c3f5801b02a2002c2498aef1ca6105402c8e1d1c92004c07980a5022900de0808009018e050c01f80530202002474880c702860f0473b8111265e387472e8e2d00123a441228c630af203ec10283c11cee1f2c4218379072a470474684a901ce3c2c23184610a9e142405a8e8f0c7a270401b411180123a441e08e7700be0de41ca92f7078904060638143020201cc04241019d22031c0a18e5d000e38b401fd32504e600a2003ce950b0600fc449824507821f2c3e987d10f9a39dc40f88770f1a04741ca92db096238f42aa85610b2e001c9ea85c11ca6387431e847709224324249854b0e160402063c1431b02031c72e81471c3a0444323411d9d2a3a3420b868a8223397471680091d2a02dc3e888770b0e044472982ed255611f424584171d1e03cc0d380130249044672e8e2d00123a5405b87d110ee0b6473481111d1e122c116411180123a5472e8e2d016e1f4443b87cf10fa0b6408885891cd2000c000811d14c600d494b411d8942002474a8e5d1c5a02dc3e888770f9e21f416c811103fa0594746867f13fe11dc43984e3096614e43b241119cd238b4749828f0e2e05942a593551d1a11f42458e8313fe138474740c79b0239740a38e1d0c8e012c8958d811cba051c70e86470002094c08880c714cd0446171913d020b0b8c012409d85ba394a035c6210047008c229811100d600a2011c06b0046000c00080288047008c3288537013a025403580570de204141e08a3f07f239ea082c6f108120fd41e08e748123007402b402380d6000c000810504c607b418282fd00a614dc0488915023a05fc0c187b105c6008a08ec3ab079a23f2082c06b000600046f1409181220012035c105294202bc082806b137d)) (q (ReplayFast.packedGroup 6 0xb7c2364007855e0054003401b86ae09ba009d31100250016029805b002a285c2288037003614dc002401f803e005417e4005800a1c8200fc005105d006e0028eb0800f001404682f0800b000c00881ff000a001c04d82f08027013c360803b14d5001e001800503fe098c00481ff0026004416d8053000e006c00f8d6b0016000c2d38211042e00c42e686df00be00ac1c081a90016084410b803100be4b3c08f88910111007e0ff800500a9006e0ff800504b2000a003c01b021e001402b802313c207fc524805307360f341e580070a6e021c8ad8815003e00a2003c0070126036403b4023814201b200fc425004500160088004801f016c03c808f013e01d42dd8888800b0004087806903fe00640358f63012a0d0c10387cb0fc2000c3ab805322b6001400786370f0e278400f400f80a6016c0519088800b456c0298757003201ac3be84c9099e003c2ca810b05ea0bc40128041067a0ca42ee914d04ce001403985490111007e03e802c801f007c007402d821e243c29b8038804b0094178400f8992003c0014025a34e1df40238abe80270bd4008c00b0002000c0098025002200b49dd870d27ce044c0314011802200960128002805b456c03c80010006004c0298009004600bc06980cf274a49240218089005a295c0388a170f81008e0058003070600fc151802304220f54018805f22c1009601280ac805b004c34a802d008a135a012c2e305d20054029801922b600f41088003004a094c31b83bd009600c201ec0150006098491e803c8097132408b403d810e012a008c53700c2004201bc41b012d00d695a8641154d00c602d809f011e106403c4029814e296a00ec949009d006e0358019803214dc000801b227a00d40c380c10122015c0298031073627ca00dc01b22b61cbc39e8001003a00a412e8037003215040e980310eee29a400582a3007e037425d8065148a279a01bc37500cd00a60408018803b00c4044401b8002007400d8031030e0dec01b8a3d005100de34f805d000500760c3805701820072014c0c1126613a404c807d0f0e0da42878606803700dc014801b06f6061c060805d00a600043c38090803700a434f809d05ce00f40248777045206d41728051011e16ec00d40519fde3fd45658f2a807b1ddc3959173006e06d434f803112661cac00c8777010e18eca4387650d9a132c0aa4029806e00a434f872b013a1ddc20790b12126061c935813480530c2401b8059005100de0188019006e04fc09984d723821a7ca3986fd0982021a01bc03706160b6c3bb874301fe00c41848f89042e456c18582db1122036a01bc6c10d96000426b80318a4e00643bb84c3010e00c4548817700a100a6043801980ae014c02d8187003200a407c80c101ea4e840948741006a022c1aa85bb011d006601b806f030e030400c4037830e0312014c0290eee14742a2830900121a7c38e81c700f618ca014c7770a3a15140e386fb007a029434b8037070e0e7401440a586721ddc28e8545039610441ba9161070501ee60384b1005100f619c85ef0eee14742a281c70c661a7c26484cf007a11dc03d812705e1028e02986370f0d028629b811a801f003c0144081a29a021a037c51d01020fa406b806e8037006c064405b8036016a03cc01b00f1027e00d80b280eb006c03a409d803626ea04cc01b074d023e00d8a768113006c615408780361152040c09f00df4df41c140118036014c025803d0012000c00080c900de4eec0db80df04b2061c0d28e4f06de00443bc821708a2285a037c01b0002000c0098053009600f4004815109420d4403781a704b24e9404387a122b630ac8a692730101021e2508295010d01be00c800b0006004c03780f112460294031406f80120bb2025c01b007a1e6c025858d011244ac17182dd00de1b9c36f85c70032299c0058a6902420d8a037c01b011201bc00c840d14cd021e0d3853b011d01ce90b81d5143d00e602489950072123405180ca80d301cc0014005800a115201ac0030d3e1dcc21d80690e8e135401a4023804607ea042c63d017d01ee0118a9480f300040714059a12626c2028c80b00f100960118024807f29fc0014031822e1302000c0010046000c26a80b0800300c43d0914d00020212018c4d50006000431b81eb0996134408b807f0dda086c14a803100a2054c45f803f14c201642dc86cc80a3000c00084cb022e1bb40f5800b04c6021c03d8084807f135400180010c6e002c00a88bf00b202ac4be82eb05e202f49a44021887e00fa00dc0030016008c0754001a2b6014c00180010b6a002c04c838314fe0a8c13280b3042209541298219001200c45ef801b22c20bc415e802103d213f430a82f514ee0d5c35b81b917262e948e688050fee0b04096895e80370264001838300160a8c10c8253003500c6009811916220284077803100a205e204cca3909aa000c0058255053e033c12b80e904e20384001825504ae4aea04bd15b1741023623b8f5c8117008c4d3408588aa00a201ec0230079020609b83c3133d01fe12d801504c1005e4f3801680db01b4202910c80eb0cdc50e401b80360392034c01b012d018e00d811480bf006c05c403b803600ea02ec01b0131016600d843880a3006c0b940458036280a021c01b0245010600d8b3c807f006c349403780360f3a019c01b0dfd) (q (ReplayFast.packedGroup 3 0x27c00780750d6e020c0a2801b0199003601f821724460744067804d04e1002e0038005001200442e385cd0dbe1b9c0058a6900661324267808913b6260a003c05300b6001c4fc8787011e01e415c8a7d03de2e8c7cf800c800f0014004801100a6016c2e385cd0dbe1b9c0058a69002600cc50b84510992133c4ed80170111001603f82110c6e00140038015003201fc10d805300b600742678021004e45340439088800f18dc03f8211000e00560298030800f001403f82190efa132401a801e800b01fc10d82190c6e00440298787003a133c2648037022e001c3508377004200cc1509465039e0744067800504c6) (ReplayFast.packedGroup 1 0x22b6000c0008005000e002c03c808f00a6016c0428011009200242da80e9001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33189 : (runProg 6 (evenMask 217) (s33189,get4 s33189 0) p33189).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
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
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [30] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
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
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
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
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h34 h36 h72 h86 h87 h88 h90 h92 h98 h100 h102 h108 h112
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s33189 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3585,Z7702,(R u1 Z4 1)⟩,⟨(R Z885 u26 26),(R Z4765 u72 72),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u34 Z1935 34),Z5661,(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨Z2756,Z6870,Z2756,Z2756⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3817,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u24 Z1087 24),(R Z4912 u102 102),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2142,Z5855,Z2142,Z2142⟩,⟨Z2961,Z7008,Z2961,Z2961⟩⟩,⟨⟨Z459,(R Z4086 u102 102),Z459,Z459⟩,⟨Z1381,Z5071,Z1381,Z1381⟩,⟨Z2353,Z6287,Z2353,Z2353⟩,⟨(R u127 Z3163 127),Z7170,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z690,Z4504,Z690,Z690⟩,⟨(R Z1550 u86 86),Z5311,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2548 49),Z6724,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7423 u92 92),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,Z7773,(R u65 Z29 65)⟩,⟨Z953,(R (R Z4791 u72 72) u86 86),Z953,Z953⟩,⟨Z2004,Z5727,Z2004,Z2004⟩,⟨(R (R Z2803 u86 86) u102 102),Z6900,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3861,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R Z4950 u86 86),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨(R u108 Z2175 108),Z6007,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u90 Z3006 90),Z7034,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4156 u102 102),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1413,Z5135,Z1413,Z1413⟩,⟨Z2380,(R Z6483 u92 92),Z2380,Z2380⟩,⟨Z3200,(R Z7227 u92 92),Z3200,Z3200⟩⟩,⟨⟨Z712,(R Z4598 u102 102),Z712,Z712⟩,⟨Z1765,(R Z5366 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2621 113),(R Z6752 u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3395,(R Z7577 u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3686,Z7797,(R u65 Z62 65)⟩,⟨(R u24 Z983 24),(R Z4851 u72 72),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u36 Z2031 36),(R Z5794 u102 102),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u24 Z2874 24),Z6930,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z3885,(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨(R Z1260 u26 26),Z5005,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2241 u111 111),Z6079,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3051 127),Z7106,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z562,Z4230,Z562,Z562⟩,⟨Z1480,Z5166,Z1480,Z1480⟩,⟨(R u112 (R u108 Z2498 108) 112),Z6603,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨Z3223,Z7258,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z734 15),Z4656,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 (R u34 Z1821 34) 36),(R Z5395 u86 86),(R u36 (R u34 Z1821 34) 36),(R u36 (R u34 Z1821 34) 36)⟩,⟨Z2669,Z6817,Z2669,Z2669⟩,⟨Z3458,(R Z7639 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3741,Z7829,(R u65 Z126 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z4883 u72 72),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R Z2105 u33 33),(R Z5816 u102 102),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R Z2911 u88 88),(R Z6979 u92 92),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z375,(R Z4024 u72 72),Z375,Z375⟩,⟨(R u90 Z1324 90),Z5033,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2326,Z6167,Z2326,Z2326⟩,⟨Z3108,Z7143,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z621 15),(R Z4312 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1509,(R Z5238 u102 102),Z1509,Z1509⟩,⟨(R u113 Z2531 113),Z6691,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3254 127),Z7288,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4734 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1897 u33 33),Z5607,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u49 Z2706 49),Z6848,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3517,(R Z7669 u92 92),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3602,Z7716,(R u1 Z12 1)⟩,⟨(R Z889 u26 26),(R Z4773 u72 72),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u34 Z1942 34),Z5693,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2773,Z6878,Z2773,Z2773⟩⟩,⟨⟨Z194,Z3829,Z194,Z194⟩,⟨(R u24 Z1091 24),Z4924,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2146,Z5866,Z2146,Z2146⟩,⟨(R Z2988 u26 26),Z7014,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z483 u26 26),Z4100,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1389 u92 92) u95 95),(R (R Z5079 u86 86) u102 102),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2357,Z6323,Z2357,Z2357⟩,⟨Z3175,Z7177,Z3175,Z3175⟩⟩,⟨⟨Z696,Z4528,Z696,Z696⟩,⟨Z1606,(R Z5345 u86 86),Z1606,Z1606⟩,⟨(R u113 Z2568 113),Z6730,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3318,Z7437,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,Z7780,(R u65 Z34 65)⟩,⟨Z970,(R (R Z4797 u72 72) u86 86),Z970,Z970⟩,⟨Z2010,Z5733,Z2010,Z2010⟩,⟨(R u63 Z2814 63),Z6908,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,⟨(R u24 Z1194 24),(R Z4982 u102 102),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2189,Z6027,Z2189,Z2189⟩,⟨(R u90 Z3010 90),Z7042,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z518 15),Z4172,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1447,Z5140,Z1447,Z1447⟩,⟨(R u112 Z2387 112),Z6503,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3209,(R Z7234 u92 92),Z3209,Z3209⟩⟩,⟨⟨Z717,(R Z4610 u102 102),Z717,Z717⟩,⟨(R u36 Z1773 36),(R Z5371 u86 86),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2632 113),Z6760,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3418,Z7604,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3703,Z7802,(R u65 Z67 65)⟩,⟨(R u24 Z987 24),(R Z4856 u72 72),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u36 Z2037 36),(R Z5799 u102 102),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2886,Z6939,Z2886,Z2886⟩⟩,⟨⟨(R u15 Z309 15),(R Z3982 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1267 90),Z5010,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u112 (R u108 Z2274 108) 112),Z6099,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨(R u127 Z3062 127),(R Z7111 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4270 u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1491,Z5192,Z1491,Z1491⟩,⟨(R u49 Z2510 49),Z6623,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3227,Z7263,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z743 79),Z4676,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 (R u34 Z1830 34) 36),(R Z5405 u86 86),(R u36 (R u34 Z1830 34) 36),(R u36 (R u34 Z1830 34) 36)⟩,⟨Z2684,(R Z6823 u92 92),Z2684,Z2684⟩,⟨Z3467,(R Z7652 u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3749,Z7838,(R u65 Z130 65)⟩,⟨(R Z1046 u23 23),(R Z4888 u72 72),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2112,Z5822,Z2112,Z2112⟩,⟨(R u49 Z2921 49),Z6985,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4038 u72 72),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1334 90),Z5039,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2330,Z6207,Z2330,Z2330⟩,⟨(R Z3119 u92 92),Z7150,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4436 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1516,(R Z5259 u102 102),Z1516,Z1516⟩,⟨(R u113 Z2535 113),Z6699,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3266 63),(R Z7332 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z790 79),(R (R Z4742 u72 72) u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1919 u102 102),(R Z5624 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2719 49),Z6853,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3547,(R Z7674 u92 92),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,Z7722,(R u65 Z21 65)⟩,⟨Z917,(R Z4779 u72 72),Z917,Z917⟩,⟨Z1980,(R Z5718 u102 102),Z1980,Z1980⟩,⟨Z2777,Z6882,Z2777,Z2777⟩⟩,⟨⟨(R u1 Z212 1),Z3843,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1095,Z4934,Z1095,Z1095⟩,⟨(R u34 Z2156 34),Z5963,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2992,Z7019,Z2992,Z2992⟩⟩,⟨⟨(R u90 Z488 90),Z4116,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1399,(R Z5083 u86 86),Z1399,Z1399⟩,⟨Z2367,Z6415,Z2367,Z2367⟩,⟨Z3186,Z7191,Z3186,Z3186⟩⟩,⟨⟨Z704,Z4542,Z704,Z704⟩,⟨(R (R Z1656 u88 88) u95 95),(R Z5351 u86 86),(R (R Z1656 u88 88) u95 95),(R (R Z1656 u88 88) u95 95)⟩,⟨(R u113 Z2574 113),Z6739,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3324,Z7454,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,Z7785,(R u1 Z38 1)⟩,⟨(R u24 Z975 24),(R Z4831 u72 72),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2019,Z5740,Z2019,Z2019⟩,⟨(R u127 (R u87 Z2841 87) 127),Z6913,(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩⟩,⟨⟨Z262,Z3876,Z262,Z262⟩,⟨(R u24 Z1198 24),Z4988,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u108 Z2217 108),Z6043,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3019 63),Z7049,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4190 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1457,Z5147,Z1457,Z1457⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6527,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3214,Z7239,Z3214,Z3214⟩⟩,⟨⟨Z721,(R Z4620 u102 102),Z721,Z721⟩,⟨Z1809,(R (R Z5384 u86 86) u102 102),Z1809,Z1809⟩,⟨(R u113 Z2636 113),Z6776,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3434,Z7617,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,Z7813,(R u1 Z91 1)⟩,⟨Z999,(R (R Z4869 u72 72) u102 102),Z999,Z999⟩,⟨(R u36 Z2049 36),(R Z5804 u102 102),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2897,Z6945,Z2897,Z2897⟩⟩,⟨⟨(R u79 Z341 79),(R Z4000 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1274,(R Z5023 u102 102),Z1274,Z1274⟩,⟨(R u112 (R u108 Z2281 108) 112),Z6127,(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,⟨Z3075,(R Z7116 u92 92),Z3075,Z3075⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4280 u86 86) u102 102),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1496 u95 95),(R (R Z5199 u86 86) u102 102),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2518 49),Z6643,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3239 63),Z7272,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4698,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z5415 u86 86),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R Z2694 u100 100),(R Z6828 u92 92),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3493,(R Z7657 u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3767,Z7849,(R u36 Z159 36)⟩,⟨(R Z1074 u86 86),(R Z4893 u72 72),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2121,Z5830,Z2121,Z2121⟩,⟨(R u113 Z2943 113),Z6990,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4052,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u90 Z1338 90) u92 92),Z5048,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2340,Z6225,Z2340,Z2340⟩,⟨(R u63 Z3136 63),Z7156,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4452,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1530,Z5266,Z1530,Z1530⟩,⟨(R u113 Z2540 113),Z6711,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3273 63),(R Z7341 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4748 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u34 Z1925 34),Z5638,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u113 Z2733 113),Z6859,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3560,(R Z7683 u92 92),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,Z7731,(R u65 Z25 65)⟩,⟨(R u87 Z949 87),(R (R Z4786 u72 72) u86 86),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨Z1998,(R Z5723 u102 102),Z1998,Z1998⟩,⟨Z2790,Z6890,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1171 87),(R (R Z4943 u86 86) u102 102),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨Z2168,(R Z5983 u92 92),Z2168,Z2168⟩,⟨(R u90 Z3001 90),Z7026,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u90 Z497 90),Z4140,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1403,Z5122,Z1403,Z1403⟩,⟨(R Z2372 u48 48),Z6443,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3196,Z7199,Z3196,Z3196⟩⟩,⟨⟨Z708,(R Z4590 u102 102),Z708,Z708⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5361 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2597 49),Z6746,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3375,Z7472,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3670,Z7793,(R u34 (R u1 Z42 1) 34)⟩,⟨Z979,(R Z4838 u72 72),Z979,Z979⟩,⟨(R Z2027 u111 111),Z5752,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u127 (R u87 Z2850 87) 127),(R Z6920 u92 92),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨Z272,Z3881,Z272,Z272⟩,⟨(R u24 Z1202 24),Z4997,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u108 Z2224 108),Z6059,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3037 63),Z7067,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4212,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1470,(R Z5162 u102 102),Z1470,Z1470⟩,⟨(R u112 (R u108 Z2492 108) 112),Z6587,(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,⟨Z3218,Z7244,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z727 15),Z4640,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1814 u100 100),(R Z5390 u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u36 Z2657 36),Z6790,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3452,Z7629,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,Z7820,(R u65 Z115 65)⟩,⟨(R (R Z1017 u88 88) u92 92),(R (R Z4874 u72 72) u102 102),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2084,(R Z5809 u102 102),Z2084,Z2084⟩,⟨(R Z2907 u88 88),(R Z6973 u92 92),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4014 u72 72) u102 102),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u90 Z1320 90),(R Z5028 u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2295,Z6147,Z2295,Z2295⟩,⟨(R Z3096 u44 44),Z7127,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4301 u86 86),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1502,(R Z5205 u86 86),Z1502,Z1502⟩,⟨(R u113 Z2527 113),Z6659,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3248 127),Z7279,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4724,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1892 u33 33),Z5601,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R Z2698 u100 100),Z6835,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3500,(R Z7663 u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z175,Z3794,Z175,Z175⟩,⟨(R u24 Z1080 24),(R Z4902 u72 72),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2134,Z5840,Z2134,Z2134⟩,⟨(R u113 Z2953 113),Z7003,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4072,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1349,(R Z5057 u86 86),Z1349,Z1349⟩,⟨(R Z2344 u111 111),Z6267,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3152 127),Z7162,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z669,(R Z4478 u102 102),Z669,Z669⟩,⟨(R u90 Z1538 90),(R Z5284 u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6716,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u127 Z3294 127),Z7380,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4757 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u34 Z1931 34),(R Z5654 u102 102),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u113 Z2744 113),Z6865,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3577,(R Z7687 u92 92),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,Z7703,(R u1 Z5 1)⟩,⟨(R Z886 u26 26),(R Z4767 u72 72),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u34 Z1936 34),Z5662,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨Z2767,Z6871,Z2767,Z2767⟩⟩,⟨⟨(R Z191 u100 100),Z3823,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u24 Z1088 24),Z4918,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2143,Z5856,Z2143,Z2143⟩,⟨Z2965,Z7009,Z2965,Z2965⟩⟩,⟨⟨Z472,(R Z4088 u102 102),Z472,Z472⟩,⟨Z1382,Z5072,Z1382,Z1382⟩,⟨Z2354,Z6291,Z2354,Z2354⟩,⟨(R u127 Z3164 127),Z7171,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z691,(R Z4518 u102 102),Z691,Z691⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5341 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6727,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R u127 Z3299 127),(R Z7427 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,Z7775,(R u65 Z30 65)⟩,⟨(R u87 Z960 87),(R (R Z4792 u72 72) u86 86),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z2006,Z5729,Z2006,Z2006⟩,⟨(R (R Z2804 u86 86) u102 102),Z6902,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3863,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R Z4951 u86 86),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨(R u108 Z2178 108),Z6015,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u90 Z3007 90),Z7036,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u90 Z505 90),Z4160,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1414,Z5136,Z1414,Z1414⟩,⟨Z2381,(R Z6487 u92 92),Z2381,Z2381⟩,⟨Z3201,(R Z7229 u92 92),Z3201,Z3201⟩⟩,⟨⟨Z714,(R Z4600 u102 102),Z714,Z714⟩,⟨(R u36 Z1770 36),(R Z5367 u86 86),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2622 113),Z6753,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3397,Z7587,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3697,Z7799,(R u65 Z63 65)⟩,⟨Z984,(R Z4852 u72 72),Z984,Z984⟩,⟨Z2033,(R Z5795 u102 102),Z2033,Z2033⟩,⟨(R u24 Z2875 24),(R Z6934 u92 92),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3942,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u90 Z1262 90),Z5006,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u112 (R u108 Z2269 108) 112),Z6087,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨(R u127 Z3056 127),(R Z7107 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z565,Z4232,Z565,Z565⟩,⟨Z1481,Z5167,Z1481,Z1481⟩,⟨(R u112 (R u108 Z2499 108) 112),Z6607,(R u112 (R u108 Z2499 108) 112),(R u112 (R u108 Z2499 108) 112)⟩,⟨Z3224,Z7259,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z737 15),Z4664,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 (R u34 Z1822 34) 36),(R Z5396 u86 86),(R u36 (R u34 Z1822 34) 36),(R u36 (R u34 Z1822 34) 36)⟩,⟨Z2678,(R Z6820 u92 92),Z2678,Z2678⟩,⟨Z3460,(R Z7640 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3742,Z7830,(R u65 Z127 65)⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z4884 u72 72),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R Z2107 u33 33),Z5817,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2912,(R Z6980 u92 92),Z2912,Z2912⟩⟩,⟨⟨Z406,(R Z4026 u72 72),Z406,Z406⟩,⟨(R u90 Z1331 90),Z5034,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2327,Z6171,Z2327,Z2327⟩,⟨(R u108 Z3109 108),Z7144,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z622 15),Z4424,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1510,Z5240,Z1510,Z1510⟩,⟨(R u113 Z2532 113),Z6693,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3257 127),Z7290,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z785 79),(R (R Z4735 u72 72) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1911,(R Z5618 u102 102),Z1911,Z1911⟩,⟨(R u49 Z2707 49),Z6849,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3525,(R Z7670 u92 92),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3613,Z7717,(R (R u1 Z18 1) u33 33)⟩,⟨(R u90 Z904 90),(R (R Z4775 u72 72) u102 102),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u34 Z1943 34),Z5699,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2774,Z6879,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z200 1),Z3830,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1092 24),Z4926,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u34 Z2153 34),Z5867,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R Z2989 u26 26),Z7015,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z484 u26 26),Z4104,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5080 u86 86),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2358,Z6339,Z2358,Z2358⟩,⟨Z3177,Z7185,Z3177,Z3177⟩⟩,⟨⟨Z697,Z4532,Z697,Z697⟩,⟨(R u24 Z1617 24),(R Z5346 u86 86),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2569 113),Z6731,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3319,Z7441,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z7781,Z35⟩,⟨(R u24 Z971 24),(R (R Z4798 u72 72) u86 86),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2013,Z5735,Z2013,Z2013⟩,⟨(R u127 Z2834 127),Z6909,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z258,Z3873,Z258,Z258⟩,⟨(R u24 Z1195 24),Z4983,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R Z2211 u44 44),Z6031,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u90 Z3011 90),Z7044,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z519 15),Z4180,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1452,Z5141,Z1452,Z1452⟩,⟨(R u112 Z2390 112),Z6507,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3210,(R Z7235 u92 92),Z3210,Z3210⟩⟩,⟨⟨Z718,(R Z4612 u102 102),Z718,Z718⟩,⟨(R u36 Z1774 36),(R Z5372 u86 86),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2633 113),Z6761,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3420,Z7610,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3706,Z7804,(R u65 Z69 65)⟩,⟨(R u24 Z988 24),(R Z4857 u72 72),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2040,(R Z5800 u102 102),Z2040,Z2040⟩,⟨Z2888,Z6942,Z2888,Z2888⟩⟩,⟨⟨(R u15 Z315 15),(R Z3984 u72 72),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1268 90),Z5011,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u112 (R u108 Z2275 108) 112),Z6103,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨(R u127 Z3063 127),(R Z7112 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4272 u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1493,(R Z5195 u86 86),Z1493,Z1493⟩,⟨(R u49 Z2511 49),Z6627,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3228,Z7264,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z744 79),Z4684,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 (R u34 Z1831 34) 36),(R Z5406 u86 86),(R u36 (R u34 Z1831 34) 36),(R u36 (R u34 Z1831 34) 36)⟩,⟨Z2686,(R Z6825 u92 92),Z2686,Z2686⟩,⟨Z3488,(R Z7653 u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z139,Z3756,Z7839,Z139⟩,⟨Z1048,(R Z4889 u72 72),Z1048,Z1048⟩,⟨Z2115,Z5823,Z2115,Z2115⟩,⟨(R u49 Z2930 49),Z6986,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4040 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R u90 Z1335 90) u92 92),Z5040,(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2331,Z6211,Z2331,Z2331⟩,⟨Z3124,Z7151,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z647 79),Z4440,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1520,Z5260,Z1520,Z1520⟩,⟨(R u113 Z2536 113),Z6701,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3268 63),(R Z7334 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R Z4744 u72 72),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R Z1920 u102 102),Z5626,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2727 113),Z6854,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3553,(R Z7675 u92 92),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,Z7727,(R u65 Z22 65)⟩,⟨(R Z940 u23 23),(R Z4781 u72 72),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1983,(R Z5719 u102 102),Z1983,Z1983⟩,⟨Z2778,Z6883,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z213 1),Z3847,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1096,Z4935,Z1096,Z1096⟩,⟨(R u108 Z2163 108),Z5967,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u90 Z2995 90),Z7020,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u90 Z491 90),Z4120,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1400,(R Z5085 u86 86),Z1400,Z1400⟩,⟨Z2368,Z6419,Z2368,Z2368⟩,⟨Z3190,Z7193,Z3190,Z3190⟩⟩,⟨⟨Z705,Z4544,Z705,Z705⟩,⟨(R (R (R Z1657 u88 88) u92 92) u95 95),(R Z5352 u86 86),(R (R (R Z1657 u88 88) u92 92) u95 95),(R (R (R Z1657 u88 88) u92 92) u95 95)⟩,⟨(R u113 Z2576 113),Z6742,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3325,Z7458,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3663,Z7786,(R u34 (R u1 Z39 1) 34)⟩,⟨(R u24 Z976 24),(R Z4833 u72 72),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2022,Z5744,Z2022,Z2022⟩,⟨(R u127 Z2846 127),Z6914,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z263,Z3878,Z263,Z263⟩,⟨(R u24 Z1199 24),Z4989,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u108 Z2218 108),Z6051,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3023 63),Z7050,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4192 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1465,(R Z5157 u102 102),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6571,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3215,Z7240,Z3215,Z3215⟩⟩,⟨⟨Z722,Z4624,Z722,Z722⟩,⟨Z1811,(R (R Z5387 u86 86) u102 102),Z1811,Z1811⟩,⟨Z2645,Z6782,Z2645,Z2645⟩,⟨Z3436,Z7621,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3721,Z7814,(R u1 Z101 1)⟩,⟨Z1000,(R (R Z4870 u72 72) u102 102),Z1000,Z1000⟩,⟨(R u112 Z2064 112),(R Z5805 u102 102),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2899,Z6964,Z2899,Z2899⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R Z4004 u72 72),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1280,(R Z5024 u102 102),Z1280,Z1280⟩,⟨(R u108 Z2284 108),Z6135,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3086,(R Z7117 u92 92),Z3086,Z3086⟩⟩,⟨⟨(R u108 Z600 108),(R Z4284 u86 86),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1497 u95 95),(R Z5200 u86 86),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6647,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u63 Z3241 63),Z7274,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4700,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1873,(R Z5416 u86 86),Z1873,Z1873⟩,⟨Z2695,Z6830,Z2695,Z2695⟩,⟨Z3495,(R Z7658 u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3773,Z7850,(R u36 Z160 36)⟩,⟨(R u24 Z1077 24),(R Z4895 u72 72),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2130,Z5831,Z2130,Z2130⟩,⟨(R u113 Z2946 113),Z6991,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4056,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1339 90),Z5050,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2341,Z6227,Z2341,Z2341⟩,⟨(R u63 Z3139 63),Z7157,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4460,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1532 90),Z5267,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2541,Z6713,Z2541,Z2541⟩,⟨(R u127 Z3291 127),(R Z7342 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4749 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1927,Z5640,Z1927,Z1927⟩,⟨(R u113 Z2738 113),Z6860,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3561,(R Z7684 u92 92),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,Z7732,(R u65 Z26 65)⟩,⟨(R u87 Z950 87),(R (R Z4787 u72 72) u86 86),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1999,(R Z5724 u102 102),Z1999,Z1999⟩,⟨(R Z2800 u102 102),Z6893,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3858,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1174 87),(R Z4944 u86 86),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2169,Z5995,Z2169,Z2169⟩,⟨Z3002,Z7031,Z3002,Z3002⟩⟩,⟨⟨(R u90 Z499 90),Z4144,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1404,Z5125,Z1404,Z1404⟩,⟨(R u112 Z2375 112),(R Z6459 u92 92),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3197,Z7200,Z3197,Z3197⟩⟩,⟨⟨Z709,(R Z4592 u102 102),Z709,Z709⟩,⟨(R u36 (R u34 Z1723 34) 36),(R Z5362 u86 86),(R u36 (R u34 Z1723 34) 36),(R u36 (R u34 Z1723 34) 36)⟩,⟨(R u49 Z2598 49),Z6747,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3378,Z7473,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,Z7794,(R u1 Z43 1)⟩,⟨Z980,(R Z4843 u72 72),Z980,Z980⟩,⟨(R Z2028 u111 111),(R Z5789 u102 102),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u127 (R u87 Z2852 87) 127),Z6921,(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3882,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u24 (R Z1204 u23 23) 24),Z4999,(R u24 (R Z1204 u23 23) 24),(R u24 (R Z1204 u23 23) 24)⟩,⟨(R u108 Z2225 108),Z6067,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3045 127),Z7080,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4222,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1471,(R Z5163 u102 102),Z1471,Z1471⟩,⟨(R u112 (R u108 Z2493 108) 112),Z6591,(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,⟨Z3220,Z7245,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z728 15),Z4644,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1815 u100 100),(R Z5391 u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u36 Z2664 36),Z6791,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3454,Z7630,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,Z7821,(R u65 Z116 65)⟩,⟨(R (R Z1018 u88 88) u92 92),(R Z4876 u72 72),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2095,(R Z5810 u102 102),Z2095,Z2095⟩,⟨(R Z2908 u88 88),(R Z6974 u92 92),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4016 u72 72) u102 102),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u90 Z1321 90),Z5029,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2300,Z6155,Z2300,Z2300⟩,⟨Z3099,Z7139,Z3099,Z3099⟩⟩,⟨⟨(R u108 Z609 108),(R Z4302 u86 86),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1503,(R Z5206 u86 86),Z1503,Z1503⟩,⟨(R u113 Z2528 113),Z6663,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3249 127),Z7281,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4728,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1893 u33 33),Z5603,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R Z2699 u100 100),Z6836,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3501,(R Z7664 u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z181,Z3810,Z181,Z181⟩,⟨Z1081,(R Z4905 u86 86),Z1081,Z1081⟩,⟨Z2135,Z5844,Z2135,Z2135⟩,⟨(R u113 Z2955 113),Z7005,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4076,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1364,Z5060,Z1364,Z1364⟩,⟨(R Z2345 u111 111),Z6271,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3153 127),Z7167,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z671,(R Z4480 u102 102),Z671,Z671⟩,⟨(R u90 Z1539 90),Z5285,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2545 49),(R Z6719 u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3295 127),Z7381,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4759 u72 72) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1932,Z5655,Z1932,Z1932⟩,⟨(R u113 Z2745 113),Z6866,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3578,Z7698,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3593,Z7714,(R u1 Z8 1)⟩,⟨Z887,(R (R Z4768 u72 72) u86 86),Z887,Z887⟩,⟨(R u34 Z1937 34),(R Z5674 u102 102),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2768,Z6872,Z2768,Z2768⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z3826,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨(R u24 Z1089 24),Z4919,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u34 Z2144 34),Z5860,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2977,Z7012,Z2977,Z2977⟩⟩,⟨⟨(R Z480 u26 26),Z4092,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1387,(R Z5075 u86 86),Z1387,Z1387⟩,⟨Z2355,Z6315,Z2355,Z2355⟩,⟨(R u127 Z3165 127),Z7172,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z694,(R Z4520 u102 102),Z694,Z694⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5343 u86 86) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2550 49),Z6728,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7432 u92 92),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,Z7776,(R u65 Z31 65)⟩,⟨(R u87 Z961 87),(R (R Z4793 u72 72) u86 86),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2007,Z5731,Z2007,Z2007⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6905 u92 92),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3864,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u87 Z1181 87) u95 95),Z4979,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2181,Z6019,Z2181,Z2181⟩,⟨Z3008,Z7038,Z3008,Z3008⟩⟩,⟨⟨Z507,Z4164,Z507,Z507⟩,⟨(R Z1418 u26 26),Z5137,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2384,(R Z6491 u92 92),Z2384,Z2384⟩,⟨Z3203,(R Z7230 u92 92),Z3203,Z3203⟩⟩,⟨⟨Z715,(R Z4602 u102 102),Z715,Z715⟩,⟨(R u36 Z1771 36),(R Z5368 u86 86),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2623 113),Z6755,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3412,Z7601,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3699,Z7800,(R u65 Z64 65)⟩,⟨Z985,(R Z4853 u72 72),Z985,Z985⟩,⟨Z2034,(R Z5796 u102 102),Z2034,Z2034⟩,⟨(R u24 Z2878 24),Z6935,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R Z3976 u72 72),(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R u90 Z1264 90),Z5007,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2271 108),Z6091,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3057 127),(R Z7109 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z576,Z4236,Z576,Z576⟩,⟨Z1482,Z5169,Z1482,Z1482⟩,⟨(R u112 (R Z2504 u111 111) 112),Z6615,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3225,Z7261,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z741 15),Z4668,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1824 36),(R Z5400 u86 86),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2680,(R Z6821 u92 92),Z2680,Z2680⟩,⟨Z3463,(R Z7641 u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3745,Z7831,(R u65 Z128 65)⟩,⟨Z1023,(R Z4886 u72 72),Z1023,Z1023⟩,⟨(R Z2108 u33 33),Z5818,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u49 Z2917 49),Z6983,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4028 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1332 90),Z5035,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2328,Z6183,Z2328,Z2328⟩,⟨(R u108 Z3111 108),Z7146,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z634 15),Z4428,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1514,Z5244,Z1514,Z1514⟩,⟨(R u113 Z2533 113),Z6695,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),Z7292,(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4738 u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1912,(R Z5619 u102 102),Z1912,Z1912⟩,⟨(R u49 Z2717 49),Z6850,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3545,(R Z7671 u92 92),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,Z7720,(R u65 Z19 65)⟩,⟨(R u90 Z905 90),(R Z4776 u72 72),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1977,Z5707,Z1977,Z1977⟩,⟨Z2775,Z6880,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z201 1),Z3831,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1093,(R Z4928 u102 102),Z1093,Z1093⟩,⟨(R u34 Z2154 34),Z5955,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R Z2990 u26 26),Z7016,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z485 u26 26),Z4110,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5081 u86 86),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2365,Z6343,Z2365,Z2365⟩,⟨Z3183,Z7186,Z3183,Z3183⟩⟩,⟨⟨Z702,Z4536,Z702,Z702⟩,⟨Z1629,(R Z5349 u86 86),Z1629,Z1629⟩,⟨(R u113 Z2571 113),(R Z6736 u92 92),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3320,Z7442,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3652,Z7783,(R u1 Z36 1)⟩,⟨Z972,(R Z4827 u72 72),Z972,Z972⟩,⟨Z2015,Z5736,Z2015,Z2015⟩,⟨(R u127 Z2837 127),Z6910,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z259,Z3874,Z259,Z259⟩,⟨(R u24 Z1196 24),Z4984,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R Z2212 u44 44),Z6035,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3012,Z7046,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z531 15),Z4184,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1453,Z5145,Z1453,Z1453⟩,⟨Z2393,Z6519,Z2393,Z2393⟩,⟨Z3211,(R Z7236 u92 92),Z3211,Z3211⟩⟩,⟨⟨Z719,(R Z4614 u102 102),Z719,Z719⟩,⟨(R Z1791 u33 33),(R (R Z5382 u86 86) u102 102),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2634 113),Z6762,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3432,Z7611,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3716,Z7806,(R Z87 u98 98)⟩,⟨(R u24 Z989 24),(R Z4858 u72 72),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u36 Z2042 36),(R Z5801 u102 102),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2891,Z6943,Z2891,Z2891⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z3986 u72 72) u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1271 90),(R Z5021 u102 102),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u108 Z2278 108),Z6107,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3068,(R Z7114 u92 92),Z3068,Z3068⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4277 u86 86) u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1494 u95 95),(R Z5196 u86 86),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2514 49),Z6631,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3229,Z7268,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z747 79),Z4688,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 (R u34 Z1834 34) 36),(R Z5409 u86 86),(R u36 (R u34 Z1834 34) 36),(R u36 (R u34 Z1834 34) 36)⟩,⟨Z2688,(R Z6826 u92 92),Z2688,Z2688⟩,⟨Z3489,(R Z7654 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3763,Z7841,Z141⟩,⟨(R u87 Z1063 87),(R Z4891 u72 72),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2116,Z5826,Z2116,Z2116⟩,⟨(R u49 Z2932 49),Z6988,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4044 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u90 Z1336 90) u92 92),Z5042,(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨Z2338,Z6219,Z2338,Z2338⟩,⟨(R u63 Z3127 63),Z7152,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4444,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1525 u26 26),Z5261,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2537 113),Z6703,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3269 63),(R Z7336 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z4745 u72 72),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z1922 u102 102),Z5632,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2731 113),Z6855,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3555,(R Z7677 u92 92),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,Z7728,(R u65 Z23 65)⟩,⟨Z941,(R Z4782 u72 72),Z941,Z941⟩,⟨Z1989,(R Z5720 u102 102),Z1989,Z1989⟩,⟨Z2779,Z6884,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z221 65),Z3848,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1167 87),(R Z4939 u86 86),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R u108 Z2165 108),Z5971,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2997,Z7021,Z2997,Z2997⟩⟩,⟨⟨(R u90 Z495 90),(R Z4126 u86 86),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1401,(R Z5086 u86 86),Z1401,Z1401⟩,⟨(R Z2369 u48 48),Z6423,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3194,Z7194,Z3194,Z3194⟩⟩,⟨⟨Z706,Z4548,Z706,Z706⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5354 u86 86) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2593 u98 98),Z6744,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3345,Z7468,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,Z7791,(R u1 Z40 1)⟩,⟨(R u24 Z977 24),(R Z4835 u72 72),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z2024 u111 111),Z5750,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u127 (R u87 Z2847 87) 127),Z6915,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨Z267,Z3879,Z267,Z267⟩,⟨(R u24 Z1200 24),Z4991,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u108 Z2219 108),(R Z6055 u92 92),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3024 63),Z7051,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4202,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1466,(R Z5158 u102 102),Z1466,Z1466⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6575,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3216,Z7241,Z3216,Z3216⟩⟩,⟨⟨Z723,Z4628,Z723,Z723⟩,⟨(R Z1812 u100 100),(R (R Z5388 u86 86) u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2647,Z6784,Z2647,Z2647⟩,⟨Z3437,Z7622,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3722,Z7817,(R u1 Z104 1)⟩,⟨Z1006,(R (R Z4871 u72 72) u102 102),Z1006,Z1006⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R Z5806 u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨Z2902,Z6970,Z2902,Z2902⟩⟩,⟨⟨(R u79 Z344 79),(R Z4006 u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1287,(R Z5026 u102 102),Z1287,Z1287⟩,⟨(R u112 (R u108 Z2287 108) 112),Z6139,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨(R Z3092 u44 44),Z7125,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z602,(R Z4288 u86 86),Z602,Z602⟩,⟨(R Z1499 u95 95),(R Z5201 u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2525 113),Z6649,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3242 63),Z7275,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z758,Z4704,Z758,Z758⟩,⟨Z1879,(R Z5417 u86 86),Z1879,Z1879⟩,⟨(R Z2696 u100 100),Z6832,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3496,(R Z7659 u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3774,Z7851,(R u36 Z161 36)⟩,⟨(R u24 Z1078 24),(R Z4896 u72 72),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2131,Z5837,Z2131,Z2131⟩,⟨(R u113 Z2947 113),Z7001,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4058 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u90 Z1340 90) u92 92),Z5054,(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨(R Z2342 u111 111),Z6231,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3140 63),Z7159,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4464,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1533 90),(R Z5282 u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2542 49),Z6714,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3292 127),Z7350,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4751 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u34 Z1929 34),Z5644,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u113 Z2739 113),Z6861,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3572,(R Z7685 u92 92),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3637,Z7770,(R u65 Z27 65)⟩,⟨Z951,(R (R Z4788 u72 72) u86 86),Z951,Z951⟩,⟨Z2001,Z5725,Z2001,Z2001⟩,⟨(R Z2801 u86 86),Z6894,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z232 65),Z3859,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R Z4945 u86 86),(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2172,Z5999,Z2172,Z2172⟩,⟨Z3003,Z7032,Z3003,Z3003⟩⟩,⟨⟨(R u90 Z501 90),Z4148,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1411,Z5127,Z1411,Z1411⟩,⟨(R u112 Z2377 112),(R Z6463 u92 92),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3198,Z7201,Z3198,Z3198⟩⟩,⟨⟨Z710,(R Z4594 u102 102),Z710,Z710⟩,⟨(R u36 (R u34 Z1724 34) 36),(R (R Z5364 u86 86) u102 102),(R u36 (R u34 Z1724 34) 36),(R u36 (R u34 Z1724 34) 36)⟩,⟨(R u49 Z2610 49),Z6748,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3380,Z7486,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3683,Z7795,(R u34 (R u1 Z44 1) 34)⟩,⟨(R u24 Z981 24),(R Z4846 u72 72),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R Z2029 u111 111),(R Z5790 u102 102),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2859,Z6925,Z2859,Z2859⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3883,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1235,(R Z5003 u102 102),Z1235,Z1235⟩,⟨Z2229,Z6071,Z2229,Z2229⟩,⟨(R u127 Z3049 127),Z7081,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4224,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1478,(R Z5164 u102 102),Z1478,Z1478⟩,⟨(R u112 Z2494 112),Z6595,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3221,Z7246,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z730 15),Z4648,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1817,(R Z5392 u86 86),Z1817,Z1817⟩,⟨Z2665,Z6814,Z2665,Z2665⟩,⟨Z3455,Z7631,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3737,Z7822,(R u65 Z117 65)⟩,⟨(R Z1019 u88 88),(R Z4877 u72 72),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2096,(R Z5814 u102 102),Z2096,Z2096⟩,⟨(R Z2909 u88 88),(R Z6975 u92 92),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u24 Z370 24),(R Z4020 u72 72),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R u90 Z1322 90),Z5030,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2318,Z6159,Z2318,Z2318⟩,⟨(R u108 Z3100 108),Z7141,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4304 u86 86),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1504,(R Z5207 u86 86),Z1504,Z1504⟩,⟨(R u113 Z2529 113),Z6667,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3250 127),Z7282,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4732,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1894 u33 33),Z5605,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2700,Z6837,Z2700,Z2700⟩,⟨Z3503,(R Z7665 u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3813,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1085,Z4908,Z1085,Z1085⟩,⟨Z2136,Z5845,Z2136,Z2136⟩,⟨(R u113 Z2956 113),Z7006,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4078,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1366,Z5062,Z1366,Z1366⟩,⟨(R Z2347 u111 111),Z6279,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3154 127),Z7168,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z688,Z4484,Z688,Z688⟩,⟨Z1542,Z5296,Z1542,Z1542⟩,⟨(R u49 Z2546 49),Z6720,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7395,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4761 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1933,Z5656,Z1933,Z1933⟩,⟨Z2750,Z6867,Z2750,Z2750⟩,⟨Z3579,Z7699,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3595,Z7715,(R u1 Z9 1)⟩,⟨(R Z888 u26 26),(R Z4771 u72 72),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u34 Z1941 34),(R Z5678 u102 102),(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨Z2769,Z6873,Z2769,Z2769⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z3828,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨(R u24 Z1090 24),(R Z4921 u86 86),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u34 Z2145 34),Z5861,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R Z2987 u26 26),Z7013,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z482 u26 26),Z4098,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5077 u86 86),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2356,Z6319,Z2356,Z2356⟩,⟨(R u127 Z3166 127),(R Z7176 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z695,Z4524,Z695,Z695⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5344 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6729,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3317,Z7435,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,Z7779,(R u65 Z32 65)⟩,⟨Z967,(R (R Z4796 u72 72) u86 86),Z967,Z967⟩,⟨Z2009,Z5732,Z2009,Z2009⟩,⟨Z2806,Z6906,Z2806,Z2806⟩⟩,⟨⟨Z244,Z3866,Z244,Z244⟩,⟨(R u24 Z1193 24),Z4980,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R Z2187 u98 98),Z6023,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u90 Z3009 90),(R Z7041 u92 92),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z512,Z4168,Z512,Z512⟩,⟨(R Z1420 u26 26),(R Z5139 u102 102),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u112 Z2386 112),Z6499,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3208,(R Z7231 u92 92),Z3208,Z3208⟩⟩,⟨⟨Z716,(R Z4604 u102 102),Z716,Z716⟩,⟨(R u36 Z1772 36),(R Z5370 u86 86),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2624 113),Z6757,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3417,Z7603,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3701,Z7801,(R u65 Z66 65)⟩,⟨Z986,(R Z4854 u72 72),Z986,Z986⟩,⟨(R u36 Z2036 36),(R Z5797 u102 102),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2880,Z6937,Z2880,Z2880⟩⟩,⟨⟨Z300,(R Z3980 u72 72),Z300,Z300⟩,⟨(R u90 Z1265 90),Z5009,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 Z2272 108),Z6095,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3061 127),(R Z7110 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z579,Z4244,Z579,Z579⟩,⟨Z1490,Z5178,Z1490,Z1490⟩,⟨(R u49 Z2509 49),Z6619,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3226,Z7262,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z742 79),Z4672,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1828 36),(R Z5401 u86 86),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2682,(R Z6822 u92 92),Z2682,Z2682⟩,⟨Z3465,(R Z7642 u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3746,Z7832,(R u65 Z129 65)⟩,⟨(R Z1045 u23 23),(R Z4887 u72 72),(R Z1045 u23 23),(R Z1045 u23 23)⟩,⟨(R Z2109 u33 33),Z5821,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u49 Z2920 49),Z6984,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4032 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1333 90),Z5037,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2329,Z6199,Z2329,Z2329⟩,⟨(R u108 Z3114 108),Z7148,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4434 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1515,Z5245,Z1515,Z1515⟩,⟨(R u113 Z2534 113),Z6697,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3265 63),Z7331,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4740 u72 72),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1918 u102 102),(R Z5623 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2718 49),Z6852,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3546,(R Z7672 u92 92),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,Z7721,(R u65 Z20 65)⟩,⟨(R Z913 u86 86),(R Z4778 u72 72),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1978,(R Z5717 u102 102),Z1978,Z1978⟩,⟨Z2776,Z6881,Z2776,Z2776⟩⟩,⟨⟨(R u1 Z206 1),Z3842,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1094,Z4930,Z1094,Z1094⟩,⟨Z2155,Z5959,Z2155,Z2155⟩,⟨(R Z2991 u26 26),Z7018,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z486,Z4112,Z486,Z486⟩,⟨(R Z1393 u95 95),(R Z5082 u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2366,Z6347,Z2366,Z2366⟩,⟨Z3184,(R Z7190 u92 92),Z3184,Z3184⟩⟩,⟨⟨Z703,Z4541,Z703,Z703⟩,⟨(R (R (R Z1653 u88 88) u92 92) u95 95),(R Z5350 u86 86),(R (R (R Z1653 u88 88) u92 92) u95 95),(R (R (R Z1653 u88 88) u92 92) u95 95)⟩,⟨(R u113 Z2572 113),Z6737,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3321,Z7443,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3654,Z7784,(R u1 Z37 1)⟩,⟨Z973,(R (R Z4829 u72 72) u102 102),Z973,Z973⟩,⟨Z2016,Z5738,Z2016,Z2016⟩,⟨(R u127 Z2840 127),Z6911,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z261,Z3875,Z261,Z261⟩,⟨(R u24 Z1197 24),Z4986,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R Z2214 u44 44),Z6039,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3018,Z7047,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z539 79),Z4188,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1454,Z5146,Z1454,Z1454⟩,⟨(R Z2399 u102 102),Z6523,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3212,(R Z7237 u92 92),Z3212,Z3212⟩⟩,⟨⟨Z720,(R Z4616 u102 102),Z720,Z720⟩,⟨Z1808,(R (R Z5383 u86 86) u102 102),Z1808,Z1808⟩,⟨(R u113 Z2635 113),(R Z6767 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3433,Z7616,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3718,Z7812,(R u1 Z89 1)⟩,⟨Z990,(R (R Z4868 u72 72) u102 102),Z990,Z990⟩,⟨(R u36 Z2043 36),(R Z5802 u102 102),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2896,Z6944,Z2896,Z2896⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R (R Z3988 u72 72) u86 86),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1273,(R Z5022 u102 102),Z1273,Z1273⟩,⟨(R u112 (R u108 Z2280 108) 112),Z6111,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3071,(R Z7115 u92 92),Z3071,Z3071⟩⟩,⟨⟨Z593,(R (R Z4278 u86 86) u102 102),Z593,Z593⟩,⟨(R Z1495 u95 95),(R Z5197 u86 86),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2515 49),Z6639,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3235 63),Z7270,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4692,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1837 36),(R Z5410 u86 86),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2691,(R Z6827 u92 92),Z2691,Z2691⟩,⟨Z3491,(R Z7656 u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z158,Z3765,Z7842,Z158⟩,⟨(R u87 Z1064 87),(R Z4892 u72 72),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2119,Z5827,Z2119,Z2119⟩,⟨(R u113 Z2940 113),Z6989,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4048 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5044,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2339,Z6223,Z2339,Z2339⟩,⟨(R u63 Z3128 63),Z7154,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4448,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1527 90),Z5265,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2538 113),Z6707,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3271 63),(R Z7340 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4746 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1923,Z5636,Z1923,Z1923⟩,⟨(R u113 Z2732 113),Z6856,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3559,(R Z7682 u92 92),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,Z7730,(R u65 Z24 65)⟩,⟨(R u87 Z948 87),(R Z4783 u72 72),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1996,(R Z5722 u102 102),Z1996,Z1996⟩,⟨Z2781,(R Z6889 u92 92),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z225 65),Z3849,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1168 87),(R Z4941 u86 86),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨(R u108 Z2166 108),Z5979,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u90 Z2998 90),Z7025,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z496,(R Z4128 u86 86),Z496,Z496⟩,⟨Z1402,Z5116,Z1402,Z1402⟩,⟨(R Z2370 u48 48),Z6439,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3195,Z7195,Z3195,Z3195⟩⟩,⟨⟨Z707,Z4552,Z707,Z707⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5360 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,Z6745,Z2594,Z2594⟩,⟨Z3352,Z7471,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3666,Z7792,(R u1 Z41 1)⟩,⟨Z978,(R Z4836 u72 72),Z978,Z978⟩,⟨(R Z2025 u111 111),Z5751,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u127 Z2849 127),Z6916,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z270,Z3880,Z270,Z270⟩,⟨(R u24 Z1201 24),(R Z4993 u102 102),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u108 Z2223 108),Z6057,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3025 63),Z7052,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4204,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1468,(R Z5159 u102 102),Z1468,Z1468⟩,⟨(R u112 (R u108 Z2491 108) 112),Z6579,(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,⟨Z3217,Z7242,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z726 15),Z4632,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1813 u100 100),(R (R Z5389 u86 86) u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2655 36),Z6786,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3451,Z7628,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z113,Z3724,Z7819,Z113⟩,⟨Z1012,(R (R Z4873 u72 72) u102 102),Z1012,Z1012⟩,⟨Z2083,(R Z5808 u102 102),Z2083,Z2083⟩,⟨Z2906,(R Z6971 u92 92),Z2906,Z2906⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R Z4008 u72 72),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨(R u90 Z1319 90),(R Z5027 u102 102),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6143,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R Z3094 u44 44),Z7126,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4292 u86 86),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1500,(R Z5202 u86 86),Z1500,Z1500⟩,⟨(R u113 Z2526 113),Z6651,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3247 63),Z7276,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4708,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1880,(R Z5599 u102 102),Z1880,Z1880⟩,⟨(R Z2697 u100 100),Z6833,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3498,(R Z7660 u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z162,Z3789,Z7852,Z162⟩,⟨(R u24 Z1079 24),(R Z4901 u72 72),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2133,Z5838,Z2133,Z2133⟩,⟨(R u113 Z2952 113),Z7002,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4060 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1343,Z5055,Z1343,Z1343⟩,⟨(R Z2343 u111 111),Z6263,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3151 127),Z7161,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4472,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1536,(R Z5283 u102 102),Z1536,Z1536⟩,⟨(R u49 Z2543 49),Z6715,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7351,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4752 u72 72) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u34 Z1930 34),Z5650,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u113 Z2743 113),Z6863,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3575,(R Z7686 u92 92),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3639,Z7772,(R u65 Z28 65)⟩,⟨Z952,(R (R (R Z4790 u72 72) u86 86) u102 102),Z952,Z952⟩,⟨Z2002,Z5726,Z2002,Z2002⟩,⟨(R (R Z2802 u86 86) u102 102),Z6899,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3860,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R Z4949 u86 86),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨(R u108 Z2174 108),Z6003,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u90 Z3004 90),Z7033,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4154 u102 102),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1412,(R Z5129 u102 102),Z1412,Z1412⟩,⟨(R u112 Z2378 112),(R Z6479 u92 92),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3199,Z7226,Z3199,Z3199⟩⟩,⟨⟨Z711,(R Z4596 u102 102),Z711,Z711⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z5365 u86 86),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨Z2619,Z6749,Z2619,Z2619⟩,⟨Z3392,(R Z7575 u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3684,Z7796,(R u34 (R u1 Z45 1) 34)⟩,⟨(R u24 Z982 24),(R (R Z4850 u72 72) u102 102),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2030,(R Z5791 u102 102),Z2030,Z2030⟩,⟨(R u24 Z2872 24),Z6929,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3884,(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R Z1259 u26 26),Z5004,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2231,Z6075,Z2231,Z2231⟩,⟨(R u127 Z3050 127),Z7101,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4228,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1479,Z5165,Z1479,Z1479⟩,⟨(R u112 (R u108 Z2497 108) 112),Z6599,(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,⟨Z3222,Z7247,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z731 15),Z4652,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 (R u34 Z1819 34) 36),(R Z5394 u86 86),(R u36 (R u34 Z1819 34) 36),(R u36 (R u34 Z1819 34) 36)⟩,⟨(R u36 Z2667 36),Z6816,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3456,Z7632,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,Z7828,(R u65 Z118 65)⟩,⟨(R Z1020 u92 92),(R Z4880 u72 72),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R Z2104 u33 33),(R Z5815 u102 102),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z2910 u88 88),(R Z6978 u92 92),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4022 u72 72),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u90 Z1323 90),Z5031,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2319,Z6163,Z2319,Z2319⟩,⟨(R u108 Z3105 108),Z7142,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z618,(R Z4305 u86 86),Z618,Z618⟩,⟨Z1508,Z5236,Z1508,Z1508⟩,⟨(R u113 Z2530 113),Z6671,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3253 127),Z7287,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4733 u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1896 u33 33),Z5606,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u49 Z2705 49),Z6838,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3505,(R Z7667 u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3816,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1086,Z4910,Z1086,Z1086⟩,⟨(R u34 Z2141 34),Z5854,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u113 Z2958 113),Z7007,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z455,Z4080,Z455,Z455⟩,⟨Z1367,(R Z5064 u102 102),Z1367,Z1367⟩,⟨Z2348,Z6283,Z2348,Z2348⟩,⟨(R u127 Z3162 127),Z7169,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z689,Z4496,Z689,Z689⟩,⟨(R u90 Z1545 90),Z5310,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6722,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R u127 Z3297 127),Z7422,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z864,(R Z4762 u72 72),Z864,Z864⟩,⟨Z1934,Z5660,Z1934,Z1934⟩,⟨Z2753,Z6868,Z2753,Z2753⟩,⟨Z3582,Z7701,Z3582,Z3582⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33189 ok33189)
