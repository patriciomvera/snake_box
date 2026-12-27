import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s30333 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 120953259130928) (lf 57349)) (node (lf 8117414157133615890572) (lf 1116998268757737488) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 581699) (lf 1004384090159480844) (lf 581699) (lf 581699)) (node (lf 13577380161132323242032) (lf 74773770403848) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1188963496369373188) (lf 107215269134352) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 127005875314855) (lf 119857237147676) (lf 127005875314855) (lf 127005875314855)) (node (lf 120410953375891) (lf 846766894127480868) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980599019) (lf 6936777489418304241676) (lf 16980599019) (lf 16980599019))) (node (node (lf 3422773267) (lf 1116999921649516590) (lf 3422773267) (lf 3422773267)) (node (lf 3288719377) (lf 95665028595758) (lf 3288719377) (lf 3288719377)) (node (lf 68725987057755) (lf 122610042732592) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050873) (lf 8707628904894762926116) (lf 17249050873) (lf 17249050873))) (node (node (lf 119307817394325) (lf 1117010368419266646) (lf 119307817394325) (lf 119307817394325)) (node (lf 1531963) (lf 9150566962934502342742) (lf 1531963) (lf 1531963)) (node (lf 7449944167) (lf 122608834904134) (lf 7449944167) (lf 7449944167)) (node (lf 3326259) (lf 828755793683021866) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1335431) (lf 3211631) (lf 1062950674377506872) (lf 1335431)) (node (lf 1237135) (lf 702645111196188696) (lf 1237135) (lf 1237135)) (node (lf 12027736550504384708614) (lf 891817738975625228) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8389599347) (lf 6124985642184786214924) (lf 8389599347) (lf 8389599347))) (node (node (lf 2885804043) (lf 878297595049787416) (lf 2885804043) (lf 2885804043)) (node (lf 101166412513416) (lf 1116978477548699676) (lf 101166412513416) (lf 101166412513416)) (node (lf 65426915254343) (lf 1062954526426628132) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389500989) (lf 846753702739410956) (lf 8389500989) (lf 8389500989))) (node (node (lf 1243006692703223812) (lf 1597552) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 133603213598867) (lf 12885819456) (lf 133603213598867) (lf 133603213598867)) (node (lf 16980353181) (lf 1062972119552196658) (lf 16980353181) (lf 16980353181)) (node (lf 3293449) (lf 6936804524210208047140) (lf 3293449) (lf 3293449))) (node (node (lf 6107144219) (lf 1135043458626453624) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150620029082) (lf 122606687084582) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13282196226605860044900) (lf 1062972121699680338) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3547567) (lf 8707709972986590625834) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3424633) (lf 103361072889916) (lf 4630814725)) (node (lf 6510092321) (lf 117657945423896) (lf 6510092321) (lf 6510092321)) (node (lf 15772377291) (lf 1004392886789505044) (lf 15772377291) (lf 15772377291)) (node (lf 16577880279) (lf 7969732107153134878732) (lf 16577880279) (lf 16577880279))) (node (node (lf 1140957189) (lf 10940022812) (lf 1140957189) (lf 1140957189)) (node (lf 4093992997) (lf 100066833334326) (lf 4093992997) (lf 4093992997)) (node (lf 9076798001593970114710) (lf 1004418176765280294) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056879) (lf 6936723450620822208532) (lf 1056879) (lf 1056879))) (node (node (lf 5838921751) (lf 864793393975787578) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669491) (lf 917600) (lf 135802102669491) (lf 135802102669491)) (node (lf 876647) (lf 1004413780195098684) (lf 876647) (lf 876647)) (node (lf 3490073) (lf 8707755005684329529380) (lf 3490073) (lf 3490073))) (node (node (lf 51129237069837) (lf 1116978477548142608) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100906021021) (lf 666607518017028104) (lf 139100906021021) (lf 139100906021021)) (node (lf 16846266603) (lf 6051162634893771505672) (lf 16846266603) (lf 16846266603)) (node (lf 3293515) (lf 891813885987192880) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4765048839) (lf 3506559) (lf 129749620686916) (lf 4765048839)) (node (lf 125905424130181) (lf 9150566928849641881624) (lf 125905424130181) (lf 125905424130181)) (node (lf 12322920488879339945998) (lf 990873288258060308) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 113643749955258445145505848) (lf 7305676342096147333132) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 26939175854093) (lf 105564391891008) (lf 26939175854093) (lf 26939175854093)) (node (lf 1433647) (lf 138549740404848) (lf 1433647) (lf 1433647)) (node (lf 16711884953) (lf 1062972119015325738) (lf 16711884953) (lf 16711884953)) (node (lf 2023647) (lf 8707691946493453205524) (lf 2023647) (lf 2023647))) (node (node (lf 31337759285257) (lf 1116999922857476160) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719529) (lf 963875879816708160) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990851) (lf 120952655151172) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 91266444820518) (lf 3309861) (lf 3309861))) (node (node (lf 121508719730843) (lf 1116988373152940048) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564847) (lf 74773166587912) (lf 1564847) (lf 1564847)) (node (lf 138554371817700) (lf 6936714436824497684488) (lf 138554371817700) (lf 138554371817700)) (node (lf 3342681) (lf 115454224400432) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 90119) (lf 3309923) (lf 7969822200036403380274) (lf 90119)) (node (lf 778267) (lf 117654187327504) (lf 778267) (lf 778267)) (node (lf 1663171) (lf 1004393985764278284) (lf 1663171) (lf 1663171)) (node (lf 942163) (lf 7969822176946659196936) (lf 942163) (lf 942163))) (node (node (lf 10268778631) (lf 117660831105040) (lf 10268778631) (lf 10268778631)) (node (lf 8486322024707362447522) (lf 138548935098396) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14832787605) (lf 122606552907812) (lf 14832787605) (lf 14832787605)) (node (lf 16846315707) (lf 6936804511016068513804) (lf 16846315707) (lf 16846315707))) (node (node (lf 10403094675) (lf 13087801408) (lf 10403094675) (lf 10403094675)) (node (lf 62125695688721) (lf 12214599734) (lf 62125695688721) (lf 62125695688721)) (node (lf 1567320846489067610) (lf 14966128688) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3162371) (lf 90164517273636) (lf 3162371) (lf 3162371))) (node (node (lf 101715631349897) (lf 119859854573658) (lf 101715631349897) (lf 101715631349897)) (node (lf 67623924949019) (lf 119854284406874) (lf 67623924949019) (lf 67623924949019)) (node (lf 7449927719) (lf 1004418179181199434) (lf 7449927719) (lf 7449927719)) (node (lf 3522871) (lf 972870983906361386) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597587) (lf 3441009) (lf 8707773031077955321912) (lf 1597587)) (node (lf 1826959) (lf 963862689435271192) (lf 1826959) (lf 1826959)) (node (lf 1777863) (lf 945832893937762316) (lf 1777863) (lf 1777863)) (node (lf 204517485199460) (lf 7969660049559096819724) (lf 204517485199460) (lf 204517485199460))) (node (node (lf 9597722763) (lf 864780748853870616) (lf 9597722763) (lf 9597722763)) (node (lf 90068884532267569981440010) (lf 11678318638) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 103367511432038939215151174) (lf 1004396186532397094) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139105067180221) (lf 1062926485121695756) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10268876947) (lf 16644595832) (lf 10268876947) (lf 10268876947)) (node (lf 1089973376418857106) (lf 917582) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 778327) (lf 1004411580903374904) (lf 778327) (lf 778327)) (node (lf 3375377) (lf 846766894463025188) (lf 3375377) (lf 3375377))) (node (node (lf 10537361547) (lf 864774695634010128) (lf 10537361547) (lf 10537361547)) (node (lf 4362575931) (lf 14965833791) (lf 4362575931) (lf 4362575931)) (node (lf 1621361844068098148) (lf 122610042863704) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3260741) (lf 1062942977796407338) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 8707755018878469062716) (lf 10000375941)) (node (lf 105563922071704) (lf 136349643374616) (lf 105563922071704) (lf 105563922071704)) (node (lf 1941707) (lf 105013292957716) (lf 1941707) (lf 1941707)) (node (lf 16577650871) (lf 6272640659568023879692) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537246853) (lf 864780749122306076) (lf 10537246853) (lf 10537246853)) (node (lf 7315365931) (lf 119858042454094) (lf 7315365931) (lf 7315365931)) (node (lf 66526426882073) (lf 122606687420454) (lf 66526426882073) (lf 66526426882073)) (node (lf 909407) (lf 801722100888240148) (lf 909407) (lf 909407))) (node (node (lf 14429659287) (lf 107214866743354) (lf 14429659287) (lf 14429659287)) (node (lf 135801968418983) (lf 16912449648) (lf 135801968418983) (lf 135801968418983)) (node (lf 106994141370981130044981282) (lf 122608163815484) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440925) (lf 8707854084876131860516) (lf 3440925) (lf 3440925))) (node (node (lf 33537050976269) (lf 105564391079952) (lf 33537050976269) (lf 33537050976269)) (node (lf 1135012671898730652) (lf 1004392885984198664) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16846250187) (lf 6936606350433440595976) (lf 16846250187) (lf 16846250187)) (node (lf 3539279) (lf 990893079265738800) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13355786375) (lf 13087014947) (lf 13355786375) (lf 13355786375)) (node (lf 1026913085091496068) (lf 1116976278525575192) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 50033618214931) (lf 1062972117538930708) (lf 50033618214931) (lf 50033618214931)) (node (lf 140754200477880) (lf 8707628891700623392780) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 26940249612297) (lf 119859855032410) (lf 26940249612297) (lf 26940249612297)) (node (lf 91277957943850287122169870) (lf 105564793733166) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 67626206978123) (lf 105015708942384) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445859000902036996286) (lf 6272640672762163413028) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 48932092846089) (lf 10939662414) (lf 48932092846089) (lf 48932092846089)) (node (lf 136901614297257) (lf 105560633245760) (lf 136901614297257) (lf 136901614297257)) (node (lf 860261) (lf 14966128708) (lf 860261) (lf 860261)) (node (lf 3309863) (lf 8707691956389057855526) (lf 3309863) (lf 3309863))) (node (node (lf 103914654638221) (lf 14362001424) (lf 103914654638221) (lf 103914654638221)) (node (lf 96718788228421268288176160) (lf 1004413776705437704) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7449960527) (lf 6936723444023752441864) (lf 7449960527) (lf 7449960527)) (node (lf 3490139) (lf 129749620391984) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228009) (lf 1062947375842623538) (lf 77978150488493595035746308)) (node (lf 1319063) (lf 7516979216) (lf 1319063) (lf 1319063)) (node (lf 1459221259480481796) (lf 122604942131212) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255332403) (lf 8117414143935113560072) (lf 8255332403) (lf 8255332403))) (node (node (lf 11342520453) (lf 13087014928) (lf 11342520453) (lf 11342520453)) (node (lf 101716168335525) (lf 9150449837458353291292) (lf 101716168335525) (lf 101716168335525)) (node (lf 120960776290452) (lf 1004418176631062564) (lf 120960776290452) (lf 120960776290452)) (node (lf 2072701) (lf 828739304229896204) (lf 2072701) (lf 2072701))) (node (node (lf 14161207443) (lf 14362894422) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446929) (lf 105565599039546) (lf 62126769446929) (lf 62126769446929)) (node (lf 1810651) (lf 1004403883919212594) (lf 1810651) (lf 1810651)) (node (lf 3252619) (lf 990882084149395492) (lf 3252619) (lf 3252619))) (node (node (lf 7969714099905612644488) (lf 13087146080) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103916399648923) (lf 9298276025712291807322) (lf 103916399648923) (lf 103916399648923)) (node (lf 16040911047) (lf 1004423676739420234) (lf 16040911047) (lf 16040911047)) (node (lf 3506491) (lf 6936804527508742930474) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409359877) (lf 3539313) (lf 972878681561825336) (lf 1409359877)) (node (lf 2214830097) (lf 1134999475275661336) (lf 2214830097) (lf 2214830097)) (node (lf 14497136776) (lf 990868890211549196) (lf 14497136776) (lf 14497136776)) (node (lf 8121147447) (lf 6272631652368769122316) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476787339) (lf 963877532842246168) (lf 11476787339) (lf 11476787339)) (node (lf 1053944579064422562) (lf 12483625018) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 135804250415255) (lf 1004400584578973734) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304224522429) (lf 972854492306014220) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10268876933) (lf 864791194952532022) (lf 10268876933) (lf 10268876933)) (node (lf 65424633258023) (lf 14362083414) (lf 65424633258023) (lf 65424633258023)) (node (lf 70925010313249) (lf 1004421476508172344) (lf 70925010313249) (lf 70925010313249)) (node (lf 3522833) (lf 8117414159328276348964) (lf 3522833) (lf 3522833))) (node (node (lf 14698111123) (lf 1116976278524854288) (lf 14698111123) (lf 14698111123)) (node (lf 8389107771) (lf 122610042732607) (lf 8389107771) (lf 8389107771)) (node (lf 7315742763) (lf 120953259155548) (lf 7315742763) (lf 7315742763)) (node (lf 3211591) (lf 909824986230177840) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 3416479) (lf 972880880585080892) (lf 1105927)) (node (lf 352291) (lf 864774698855563288) (lf 352291) (lf 352291)) (node (lf 1941725) (lf 105013293121556) (lf 1941725) (lf 1941725)) (node (lf 8121147449) (lf 7305658327697637818380) (lf 8121147449) (lf 8121147449))) (node (node (lf 5301739535) (lf 981891931620196380) (lf 5301739535) (lf 5301739535)) (node (lf 7315267621) (lf 117659019247702) (lf 7315267621) (lf 7315267621)) (node (lf 1549304248486510616) (lf 122606955397162) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2105583) (lf 891794094777827348) (lf 2105583) (lf 2105583))) (node (node (lf 14429642887) (lf 107215269249088) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651925142) (lf 9150566945342316298294) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876163) (lf 122608834625604) (lf 1876163) (lf 1876163)) (node (lf 3408159) (lf 8707628905994274553894) (lf 3408159) (lf 3408159))) (node (node (lf 85835946946058649289785356) (lf 11275206672) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564735) (lf 74771018940424) (lf 1564735) (lf 1564735)) (node (lf 68727060930667) (lf 630578721601978376) (lf 68727060930667) (lf 68727060930667)) (node (lf 3277139) (lf 891816085010481200) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355901063) (lf 11275624464) (lf 13355901063) (lf 13355901063)) (node (lf 10847144912193109418018) (lf 92369446633500) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12470512453668770955282) (lf 1004396186398179364) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 140754200232120) (lf 76970377740300) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 10035244966473436872712) (lf 13087604848) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 131403384971407) (lf 138550143057966) (lf 131403384971407) (lf 131403384971407)) (node (lf 104576584825608357357961242) (lf 122608163455024) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067553) (lf 765702099828031524) (lf 8658067553) (lf 8658067553))) (node (node (lf 84628054252200188107194376) (lf 138546787237955) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 136902151184537) (lf 9298276011418640646208) (lf 136902151184537) (lf 136902151184537)) (node (lf 7315693637) (lf 909835982755938374) (lf 7315693637) (lf 7315693637)) (node (lf 3457327) (lf 846767996390572070) (lf 3457327) (lf 3457327))) (node (node (lf 121506572181645) (lf 16912449552) (lf 121506572181645) (lf 121506572181645)) (node (lf 141300197728417) (lf 105012488110088) (lf 141300197728417) (lf 141300197728417)) (node (lf 16040911023) (lf 6936741458422261956616) (lf 16040911023) (lf 16040911023)) (node (lf 3277149) (lf 1062958370958917680) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1335429) (lf 3506539) (lf 8117414170323392626744) (lf 1335429)) (node (lf 1269911) (lf 1135043453861691408) (lf 1269911) (lf 1269911)) (node (lf 47834057990151) (lf 860290892316508172) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846315731) (lf 8707754990291166740488) (lf 16846315731) (lf 16846315731))) (node (node (lf 1006739467) (lf 136352529055760) (lf 1006739467) (lf 1006739467)) (node (lf 828755251310133384) (lf 963856089681149980) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1761367) (lf 990882084351082532) (lf 1761367) (lf 1761367)) (node (lf 8658067565) (lf 7453331359479384997900) (lf 8658067565) (lf 8658067565))) (node (node (lf 7748434236364146507923) (lf 1597536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11289920813158002606098) (lf 12885540928) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 139103053766813) (lf 972882534818578482) (lf 139103053766813) (lf 139103053766813)) (node (lf 3326211) (lf 7305712384087305895972) (lf 3326211) (lf 3326211))) (node (node (lf 7969822190145161560200) (lf 138551552344160) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 102816351084699) (lf 1135043453861691504) (lf 102816351084699) (lf 102816351084699)) (node (lf 15503777959) (lf 972892981051457618) (lf 15503777959) (lf 15503777959)) (node (lf 3408193) (lf 828755796904312874) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483134469) (lf 3309941) (lf 891816085010546748) (lf 2483134469)) (node (lf 4362346521) (lf 100065759117336) (lf 4362346521) (lf 4362346521)) (node (lf 12175328519692063694914) (lf 1062954524816015372) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16712130803) (lf 6936714439023520940044) (lf 16712130803) (lf 16712130803))) (node (node (lf 7453250302387237781643) (lf 107212585173016) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288686629) (lf 1376352) (lf 3288686629) (lf 3288686629)) (node (lf 9076798002144061571270) (lf 105014501081126) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153060609606779068) (lf 738671705970737172) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 3691192343) (lf 100066497790006) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407855638) (lf 14630518874) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 843877) (lf 1062954527768805432) (lf 843877) (lf 843877)) (node (lf 3326229) (lf 945846087204765732) (lf 3326229) (lf 3326229))) (node (node (lf 8043618171440365453450) (lf 864776894657298448) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311901) (lf 129757338239039) (lf 68723839311901) (lf 68723839311901)) (node (lf 8255266859) (lf 129755190755432) (lf 8255266859) (lf 8255266859)) (node (lf 3162443) (lf 97863514603568) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4764803079) (lf 3383707) (lf 1062958370958917700) (lf 4764803079)) (node (lf 1400995) (lf 1116976278525296664) (lf 1400995) (lf 1400995)) (node (lf 129757137682572) (lf 1004418175557320724) (lf 129757137682572) (lf 129757137682572)) (node (lf 8121032761) (lf 765688905688498188) (lf 8121032761) (lf 8121032761))) (node (node (lf 11745222795) (lf 107212853608476) (lf 11745222795) (lf 11745222795)) (node (lf 4093943821) (lf 11275206752) (lf 4093943821) (lf 4093943821)) (node (lf 14564384921) (lf 972882534281707562) (lf 14564384921) (lf 14564384921)) (node (lf 2056431) (lf 81370840170516) (lf 2056431) (lf 2056431))) (node (node (lf 13745439023113) (lf 105564055797824) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558553) (lf 1116994970223247418) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892547) (lf 115461539381316) (lf 1892547) (lf 1892547)) (node (lf 3522847) (lf 91264028901414) (lf 3522847) (lf 3522847))) (node (node (lf 103914386186389) (lf 864786790262095888) (lf 103914386186389) (lf 103914386186389)) (node (lf 516143) (lf 860288693024784392) (lf 516143) (lf 516143)) (node (lf 8389533805) (lf 6936642379230459625480) (lf 8389533805) (lf 8389533805)) (node (lf 3490135) (lf 103361072824368) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13745036271623) (lf 107214597963792) (lf 13745036271623) (lf 13745036271623)) (node (lf 100617059377319) (lf 102265050841116) (lf 100617059377319) (lf 100617059377319)) (node (lf 16309248211) (lf 860285396368900132) (lf 16309248211) (lf 16309248211)) (node (lf 8255332411) (lf 972854491231944716) (lf 8255332411) (lf 8255332411))) (node (node (lf 1812111379) (lf 13087653934) (lf 1812111379) (lf 1812111379)) (node (lf 1071961176664260750) (lf 864786792409727022) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956933029675162) (lf 108864469516336) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034753) (lf 765702101170208804) (lf 8658034753) (lf 8658034753))) (node (node (lf 101715094462601) (lf 117658683834454) (lf 101715094462601) (lf 101715094462601)) (node (lf 1116998273120780440) (lf 7516979278) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6778560549) (lf 990900776048754758) (lf 6778560549) (lf 6778560549)) (node (lf 3162419) (lf 8707836071577133973542) (lf 3162419) (lf 3162419))) (node (node (lf 8117288054694580748428) (lf 1135009369000722448) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1153027620231151776) (lf 1062924286098661384) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 70926084186217) (lf 846751500763267080) (lf 70926084186217) (lf 70926084186217)) (node (lf 3440993) (lf 1062964968028782640) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 90117) (lf 3162467) (lf 1062970465587003440) (lf 90117)) (node (lf 270351) (lf 1135012667535654928) (lf 270351) (lf 270351)) (node (lf 614467) (lf 860277698176778252) (lf 614467) (lf 614467)) (node (lf 13577380161132323209264) (lf 1062924286098276360) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 1188963496839159814) (lf 10939383824) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 100617059360903) (lf 10469769244) (lf 100617059360903) (lf 100617059360903)) (node (lf 8929206034056095482002) (lf 860290893927120932) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599003) (lf 7305712370893166362636) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570256915) (lf 12483584058) (lf 5570256915) (lf 5570256915)) (node (lf 7583703087) (lf 1116988373153480750) (lf 7583703087) (lf 7583703087)) (node (lf 53332555816989) (lf 120959097602096) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050817) (lf 801730896981262372) (lf 17249050817) (lf 17249050817))) (node (node (lf 101715094446217) (lf 1135024766928781398) (lf 101715094446217) (lf 101715094446217)) (node (lf 33539064487979) (lf 117655261151318) (lf 33539064487979) (lf 33539064487979)) (node (lf 7986815079) (lf 1062958376529264710) (lf 7986815079) (lf 7986815079)) (node (lf 3359031) (lf 846770192460939306) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204363) (lf 3285391) (lf 7969885253729721565240) (lf 1204363)) (node (lf 1564823) (lf 702645112269930520) (lf 1564823) (lf 1564823)) (node (lf 15503909063) (lf 1004411577950584844) (lf 15503909063) (lf 15503909063)) (node (lf 1675407239156744292) (lf 666609713886167052) (lf 1675407239156744292) (lf 1675407239156744292))) (node (node (lf 5033287691) (lf 10939990040) (lf 5033287691) (lf 5033287691)) (node (lf 101166412497032) (lf 1116978477548830748) (lf 101166412497032) (lf 101166412497032)) (node (lf 48934106488855) (lf 1062939679261450276) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389369917) (lf 8707709956493916209164) (lf 8389369917) (lf 8389369917))) (node (node (lf 1243008891726479364) (lf 16643981347) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 837769598262853778) (lf 136352327729216) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1826911) (lf 105015709040696) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 7969822192339821985828) (lf 3326217) (lf 3326217))) (node (node (lf 3959644179) (lf 702645106632753168) (lf 3959644179) (lf 3959644179)) (node (lf 9224227824150619963546) (lf 14965792816) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1621357445551800420) (lf 990910671653404760) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3178821) (lf 909820588183814186) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 1062952873400762428) (lf 9463472261)) (node (lf 10805813401) (lf 119856968712216) (lf 10805813401) (lf 10805813401)) (node (lf 14698504331) (lf 860278798225293332) (lf 14698504331) (lf 14698504331)) (node (lf 16577880247) (lf 8117306059743079727116) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946296333) (lf 13087506460) (lf 1946296333) (lf 1946296333)) (node (lf 2885984269) (lf 105564391473216) (lf 2885984269) (lf 2885984269)) (node (lf 1777753) (lf 1004421475300212774) (lf 1777753) (lf 1777753)) (node (lf 1056863) (lf 8707610881700160389140) (lf 1056863) (lf 1056863))) (node (node (lf 10268893331) (lf 102265520767034) (lf 10268893331) (lf 10268893331)) (node (lf 101717107859607) (lf 16643981408) (lf 101717107859607) (lf 101717107859607)) (node (lf 942183) (lf 1004418178241675324) (lf 942183) (lf 942183)) (node (lf 3522841) (lf 7748542328248197529636) (lf 3522841) (lf 3522841))) (node (node (lf 18143888187405) (lf 1134992876326060048) (lf 18143888187405) (lf 18143888187405)) (node (lf 139101174472861) (lf 1004384089891045384) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906726091) (lf 6272523563778688778248) (lf 15906726091) (lf 15906726091)) (node (lf 3359055) (lf 909828284765110320) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9597689991) (lf 3539327) (lf 1062968266563846232) (lf 9597689991)) (node (lf 92370051022980) (lf 9298140881439586730008) (lf 92370051022980) (lf 92370051022980)) (node (lf 12322920488879339913230) (lf 1004423673115541524) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 136905775325369) (lf 7748398199865981878284) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 26939175854089) (lf 11275624526) (lf 26939175854089) (lf 26939175854089)) (node (lf 26941189349415) (lf 1135043456814514296) (lf 26941189349415) (lf 26941189349415)) (node (lf 1794139) (lf 105015306240048) (lf 1794139) (lf 1794139)) (node (lf 2023615) (lf 8707709960891962720276) (lf 2023615) (lf 2023615))) (node (node (lf 48929945329673) (lf 1135012670153392192) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288719513) (lf 963875880890449984) (lf 106115288719513) (lf 106115288719513)) (node (lf 8929278100447367282850) (lf 122610311200836) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326245) (lf 1062940778772693030) (lf 3326245) (lf 3326245))) (node (node (lf 88521223348365) (lf 1135002771930857488) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 122604673859592) (lf 1581121) (lf 1581121)) (node (lf 1957999) (lf 738665110243147784) (lf 1957999) (lf 1957999)) (node (lf 3359067) (lf 118753161936944) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 155655) (lf 3342691) (lf 8707691962986127622194) (lf 155655)) (node (lf 778255) (lf 117655261069328) (lf 778255) (lf 778255)) (node (lf 1728707) (lf 860280996711710732) (lf 1728707) (lf 1728707)) (node (lf 942131) (lf 8707691939896383438856) (lf 942131) (lf 942131))) (node (node (lf 11342520455) (lf 119857706909712) (lf 11342520455) (lf 11342520455)) (node (lf 8486285992611741450374) (lf 9150422815860589019164) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14832836757) (lf 891817740586237988) (lf 14832836757) (lf 14832836757)) (node (lf 16846250203) (lf 828739301813977100) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013707411) (lf 639011) (lf 12013707411) (lf 12013707411)) (node (lf 4362477585) (lf 12214730806) (lf 4362477585) (lf 4362477585)) (node (lf 1567305453124927516) (lf 129749620351024) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 3187075) (lf 909817289648767012) (lf 3187075) (lf 3187075))) (node (node (lf 119309428072601) (lf 1117012567442522202) (lf 119309428072601) (lf 119309428072601)) (node (lf 94905178124558541550665754) (lf 1117012562409160794) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7986798663) (lf 972888583004946506) (lf 7986798663) (lf 7986798663)) (node (lf 3359035) (lf 990885382684278826) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 7969939296925250109496) (lf 7158066364012550996100)) (node (lf 8191210140627507527822) (lf 92369178066968) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630345) (lf 1004418175020449804) (lf 1630345) (lf 1630345)) (node (lf 204517485248612) (lf 666609717644263436) (lf 204517485248612) (lf 204517485248612))) (node (node (lf 10403029131) (lf 878307490654584856) (lf 10403029131) (lf 10403029131)) (node (lf 102816082649227) (lf 864786797241565230) (lf 102816082649227) (lf 102816082649227)) (node (lf 103367511432038939215151126) (lf 105014500917286) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139105067049149) (lf 7748524300655548481548) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10537312403) (lf 16912769148) (lf 10537312403) (lf 10537312403)) (node (lf 8929061901273685835922) (lf 16643981390) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778319) (lf 1004413779926663224) (lf 778319) (lf 778319)) (node (lf 3408145) (lf 7305757420083579682852) (lf 3408145) (lf 3408145))) (node (node (lf 12550643867) (lf 963853888912556048) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026781) (lf 122608834625599) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925227) (lf 1062968272133914712) (lf 1925227) (lf 1925227)) (node (lf 3293509) (lf 828760191729549360) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 7748542341442337062972) (lf 11074117765)) (node (lf 1335331) (lf 138548666662936) (lf 1335331) (lf 1335331)) (node (lf 1663117) (lf 122605479002132) (lf 1663117) (lf 1663117)) (node (lf 9150697582724241866934) (lf 747674507178983436) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85771370446980) (lf 89620667285532) (lf 85771370446980) (lf 85771370446980)) (node (lf 7315218445) (lf 11275206734) (lf 7315218445) (lf 7315218445)) (node (lf 66526963769369) (lf 1062954526560845862) (lf 66526963769369) (lf 66526963769369)) (node (lf 115457138689183988937637950) (lf 828743699055116308) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12282159251) (lf 102265521045562) (lf 12282159251) (lf 12282159251)) (node (lf 135801968320663) (lf 138555109113976) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892581) (lf 1062972120223285308) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 1062939679261524004) (lf 3490077) (lf 3490077))) (node (node (lf 51129237020685) (lf 117659019165712) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135012671898730652) (lf 1004393985495842824) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16846250155) (lf 630578719186059272) (lf 16846250155) (lf 16846250155)) (node (lf 3162451) (lf 101162049536048) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208351879) (lf 107212584452112) (lf 11208351879) (lf 11208351879)) (node (lf 125355399856260) (lf 1134990677303492632) (lf 125355399856260) (lf 125355399856260)) (node (lf 63228026183699) (lf 860278799299035172) (lf 63228026183699) (lf 63228026183699)) (node (lf 1153058410315055288) (lf 801717702841729036) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10035172900632860393480) (lf 11275206691) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 91277957943850287122137102) (lf 11677728814) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51133398212635) (lf 122607894986800) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105473) (lf 747687701318516772) (lf 2105473) (lf 2105473))) (node (node (lf 84626873552489231146975240) (lf 13087146062) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136901614297241) (lf 1135012667535917120) (lf 136901614297241) (lf 136901614297241)) (node (lf 7047258181) (lf 129755190755396) (lf 7047258181) (lf 7047258181)) (node (lf 3326247) (lf 846767993974652966) (lf 3326247) (lf 3326247))) (node (node (lf 121506840682637) (lf 786448) (lf 121506840682637) (lf 121506840682637)) (node (lf 96718788228421268019740704) (lf 1004418174752014344) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7449731119) (lf 8707610875103090622472) (lf 7449731119) (lf 7449731119)) (node (lf 3539291) (lf 972886377069330480) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1106053) (lf 3260777) (lf 846777889579302968) (lf 1106053)) (node (lf 1319055) (lf 136347495694352) (lf 1319055) (lf 1319055)) (node (lf 1459221259480481796) (lf 1004400582834143244) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7718199347) (lf 846751503716155400) (lf 7718199347) (lf 7718199347))) (node (node (lf 11342651529) (lf 10939662352) (lf 11342651529) (lf 11342651529)) (node (lf 92919941079177) (lf 963856087936253980) (lf 92919941079177) (lf 92919941079177)) (node (lf 14497235092) (lf 972882533879054372) (lf 14497235092) (lf 14497235092)) (node (lf 8389615725) (lf 8707691942095406694412) (lf 8389615725) (lf 8389615725))) (node (node (lf 12013756563) (lf 14631067738) (lf 12013756563) (lf 12013756563)) (node (lf 11216124835161333678096) (lf 12483035194) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16980353243) (lf 105015306387506) (lf 16980353243) (lf 16980353243)) (node (lf 3285391) (lf 90166933192740) (lf 3285391) (lf 3285391))) (node (node (lf 7969822190145161576596) (lf 136350381572192) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 138001394393267) (lf 136347495825504) (lf 138001394393267) (lf 138001394393267)) (node (lf 16040911015) (lf 111057654505546) (lf 16040911015) (lf 16040911015)) (node (lf 3522875) (lf 828755794488393770) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483101701) (lf 3178869) (lf 8707836081472738623544) (lf 2483101701)) (node (lf 4362346525) (lf 95667712540696) (lf 4362346525) (lf 4362346525)) (node (lf 1663051) (lf 1004423672578670604) (lf 1663051) (lf 1663051)) (node (lf 7986798647) (lf 738667307924226060) (lf 7986798647) (lf 7986798647))) (node (node (lf 13624270987) (lf 981891931351760920) (lf 13624270987) (lf 13624270987)) (node (lf 1053937981793255562) (lf 12886278208) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 135804116164807) (lf 1004403883113906214) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104127525053) (lf 8707836057283482812428) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10537312389) (lf 878307492667850806) (lf 10537312389) (lf 10537312389)) (node (lf 65424633258007) (lf 14362214486) (lf 65424633258007) (lf 65424633258007)) (node (lf 106390194929471084095537184) (lf 1004423675531460664) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3178773) (lf 846766896878944292) (lf 3178773) (lf 3178773))) (node (node (lf 12550627467) (lf 1134990677302771728) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860061) (lf 118760074371160) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449960523) (lf 122610311299164) (lf 7449960523) (lf 7449960523)) (node (lf 3260743) (lf 945853783786012720) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1006706695) (lf 3506557) (lf 8707836083671761879100) (lf 1006706695)) (node (lf 417827) (lf 9298023787849274884120) (lf 417827) (lf 417827)) (node (lf 1810573) (lf 122605479165972) (lf 1810573) (lf 1810573)) (node (lf 66528440295513) (lf 7969741114352389636108) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5301723147) (lf 89620667432988) (lf 5301723147) (lf 5301723147)) (node (lf 4094042125) (lf 1117010366607327318) (lf 4094042125) (lf 4094042125)) (node (lf 1777879) (lf 105014769516586) (lf 1777879) (lf 1777879)) (node (lf 2105567) (lf 945837291111579668) (lf 2105567) (lf 2105567))) (node (node (lf 14429905047) (lf 963875884313002048) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651826838) (lf 9150449853951027707962) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876131) (lf 111063492804676) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 801731996492890150) (lf 3440927) (lf 3440927))) (node (node (lf 85837127663781805736280084) (lf 136350717116432) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 532543) (lf 105012487651336) (lf 532543) (lf 532543)) (node (lf 7584194667) (lf 8707493781512778776584) (lf 7584194667) (lf 7584194667)) (node (lf 3359063) (lf 945859281344233520) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13356032135) (lf 13087604752) (lf 13356032135) (lf 13356032135)) (node (lf 10847144907794593103878) (lf 1116985077034582044) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698602707) (lf 90164181729316) (lf 14698602707) (lf 14698602707)) (node (lf 2056315) (lf 891789696731316236) (lf 2056315) (lf 2056315))) (node (node (lf 10035244966473436856328) (lf 138549740724348) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 131403384938639) (lf 7084369475098456277038) (lf 131403384938639) (lf 131403384938639)) (node (lf 104576584825608357357895706) (lf 12818350128) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067521) (lf 6567806592340562624548) (lf 8658067521) (lf 8658067521))) (node (node (lf 84122774184073) (lf 138551552344142) (lf 84122774184073) (lf 84122774184073)) (node (lf 136901614182553) (lf 117654187327566) (lf 136901614182553) (lf 136901614182553)) (node (lf 7315693605) (lf 1004413780866187334) (lf 7315693605) (lf 7315693605)) (node (lf 3506479) (lf 8707709970787567370278) (lf 3506479) (lf 3506479))) (node (node (lf 121508719730837) (lf 864791188308672528) (lf 121508719730837) (lf 121508719730837)) (node (lf 869299194305118368) (lf 74773770788872) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 131407344877742) (lf 8707628889501600137224) (lf 131407344877742) (lf 131407344877742)) (node (lf 3318163) (lf 111057654333488) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 846777891995222072) (lf 1597573)) (node (lf 1269903) (lf 85772107743256) (lf 1269903) (lf 1269903)) (node (lf 12027736550504854511682) (lf 105012756250636) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846315699) (lf 8707836055084459556872) (lf 16846315699) (lf 16846315699))) (node (node (lf 1812045835) (lf 138549404860432) (lf 1812045835) (lf 1812045835)) (node (lf 101166412513444) (lf 981870488190664732) (lf 101166412513444) (lf 101166412513444)) (node (lf 48934106587207) (lf 1004423674189283364) (lf 48934106587207) (lf 48934106587207)) (node (lf 8658067549) (lf 7748479264659274694668) (lf 8658067549) (lf 8658067549))) (node (node (lf 1220629) (lf 917539) (lf 1220629) (lf 1220629)) (node (lf 11289920815357025861650) (lf 117660629778496) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 2072797) (lf 1004421476105519154) (lf 2072797) (lf 2072797)) (node (lf 3350935) (lf 7748434241857140441124) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 136352529055856) (lf 1269787) (lf 1269787)) (node (lf 138001260044443) (lf 122604673818632) (lf 138001260044443) (lf 138001260044443)) (node (lf 1108016365720617126) (lf 1004421478253002834) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3473729) (lf 8707691958588081111082) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 909830483788464188) (lf 4630618117)) (node (lf 6509830169) (lf 102264782405656) (lf 6509830169) (lf 6509830169)) (node (lf 12175256455500754599946) (lf 1062926485121916940) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16712130791) (lf 738667309266403340) (lf 16712130791) (lf 16712130791))) (node (node (lf 1155085) (lf 1116999920173121560) (lf 1155085) (lf 1155085)) (node (lf 4094042155) (lf 1376368) (lf 4094042155) (lf 4094042155)) (node (lf 8191327264458147414166) (lf 122606687125542) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872513899808129212) (lf 6936714443421567451156) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 5838675991) (lf 107214598438966) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123407757334) (lf 14630649946) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 876645) (lf 1062972119954849848) (lf 876645) (lf 876645)) (node (lf 3375385) (lf 90166933356580) (lf 3375385) (lf 3375385))) (node (node (lf 1286173) (lf 981870486713761808) (lf 1286173) (lf 1286173)) (node (lf 8389107741) (lf 860264503768612872) (lf 8389107741) (lf 8389107741)) (node (lf 7181262891) (lf 129749620686943) (lf 7181262891) (lf 7181262891)) (node (lf 3195211) (lf 1062947375842476080) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2617368583) (lf 3408255) (lf 118754235842628) (lf 2617368583)) (node (lf 1466531) (lf 963853890657894424) (lf 1466531) (lf 1466531)) (node (lf 61028197556295) (lf 972882532805312532) (lf 61028197556295) (lf 61028197556295)) (node (lf 8120901689) (lf 6789167508031340363788) (lf 8120901689) (lf 8120901689))) (node (node (lf 11745222791) (lf 1116999920441557020) (lf 11745222791) (lf 11745222791)) (node (lf 7315365925) (lf 136350717116512) (lf 7315365925) (lf 7315365925)) (node (lf 2040025) (lf 1004423674591936554) (lf 2040025) (lf 2040025)) (node (lf 2056415) (lf 1062930883168043028) (lf 2056415) (lf 2056415))) (node (node (lf 48929945346069) (lf 107215269396544) (lf 48929945346069) (lf 48929945346069)) (node (lf 66524816023607) (lf 1135009369001164858) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990891) (lf 122609640030276) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 891803990382477350) (lf 3178789) (lf 3178789))) (node (node (lf 121506572230805) (lf 963865983540641808) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581247) (lf 1004403881100640264) (lf 1581247) (lf 1581247)) (node (lf 13429788193594314408036) (lf 8117233999950018412552) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3539287) (lf 1062952873400696880) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13745036271621) (lf 102265520603152) (lf 13745036271621) (lf 13745036271621)) (node (lf 96218610196615) (lf 105563585773596) (lf 96218610196615) (lf 96218610196615)) (node (lf 14698569875) (lf 1004400584444756004) (lf 14698569875) (lf 14698569875)) (node (lf 8255266907) (lf 990868890009862156) (lf 8255266907) (lf 8255266907))) (node (node (lf 3422724115) (lf 107214061289518) (lf 3422724115) (lf 3422724115)) (node (lf 1071961176664227982) (lf 9150449847353957941294) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956933029609626) (lf 122608834625584) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657969249) (lf 7305676355290286866468) (lf 8657969249) (lf 8657969249))) (node (node (lf 119309428007063) (lf 117660831318102) (lf 119309428007063) (lf 119309428007063)) (node (lf 1116994424628641944) (lf 136347495694414) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 15906676901) (lf 1004423676470984774) (lf 15906676901) (lf 15906676901)) (node (lf 3195187) (lf 8707854085975643488294) (lf 3195187) (lf 3195187))) (node (node (lf 8117414157133615939732) (lf 963875879145439248) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1153027620231119008) (lf 1062972116733624328) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 62129722695729) (lf 74771354484744) (lf 62129722695729) (lf 62129722695729)) (node (lf 3473761) (lf 990910671452045360) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 155653) (lf 3195235) (lf 129749620686896) (lf 155653)) (node (lf 221207) (lf 6443089936) (lf 221207) (lf 221207)) (node (lf 680003) (lf 1004392886252634124) (lf 680003) (lf 680003)) (node (lf 1990771) (lf 7748434226463977652232) (lf 1990771) (lf 1990771))) (node (node (lf 1188963496839159812) (lf 13086867472) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 127005875364007) (lf 10469900316) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832836819) (lf 846766896274964516) (lf 14832836819) (lf 14832836819)) (node (lf 16980598971) (lf 7748434228663000907788) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570453523) (lf 13087752250) (lf 5570453523) (lf 5570453523)) (node (lf 35737416622097) (lf 1135002771931398190) (lf 35737416622097) (lf 35737416622097)) (node (lf 68725718605853) (lf 122610311200816) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249018049) (lf 828752495148138532) (lf 17249018049) (lf 17249018049))) (node (node (lf 119307280490633) (lf 119859854442586) (lf 119307280490633) (lf 119307280490633)) (node (lf 32439015923739) (lf 1117010363386036310) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047274567) (lf 1062958370959122502) (lf 7047274567) (lf 7047274567)) (node (lf 3424567) (lf 93463052156970) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335435) (lf 3375473) (lf 8707755016679445807160) (lf 1335435)) (node (lf 1826967) (lf 9297861658262689251352) (lf 1826967) (lf 1826967)) (node (lf 14430036103) (lf 909804096918732812) (lf 14430036103) (lf 14430036103)) (node (lf 204517485248626) (lf 6789068428839538032652) (lf 204517485248626) (lf 204517485248626))) (node (node (lf 2885902347) (lf 13087473688) (lf 2885902347) (lf 2885902347)) (node (lf 1400875) (lf 1134992876326748188) (lf 1400875) (lf 1400875)) (node (lf 65426781003847) (lf 1062972118612672548) (lf 65426781003847) (lf 65426781003847)) (node (lf 68726792364093) (lf 972854491232108556) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1243008891927830532) (lf 16644333688) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1089973376620322978) (lf 138551351017536) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 794719) (lf 122607895085112) (lf 794719) (lf 794719)) (node (lf 3195149) (lf 828752498369429540) (lf 3195149) (lf 3195149))) (node (node (lf 6107389979) (lf 92369177477136) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 122607895044152) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1621361843598311524) (lf 1004423677678944344) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3195205) (lf 1062942977796112426) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 3506553) (lf 7453376421863937851452) (lf 10000343173)) (node (lf 12953329821) (lf 10201333784) (lf 12953329821) (lf 12953329821)) (node (lf 1053962173196812426) (lf 1004393986301149204) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577781975) (lf 738667311682322444) (lf 16577781975) (lf 16577781975))) (node (node (lf 9887580933094851559428) (lf 819744752848519196) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7315218469) (lf 1116998271979421760) (lf 7315218469) (lf 7315218469)) (node (lf 66526963769431) (lf 1004423674323501094) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007727) (lf 765693303735009300) (lf 1007727) (lf 1007727))) (node (node (lf 10268893319) (lf 963877535123947578) (lf 10268893319) (lf 10268893319)) (node (lf 135802102669479) (lf 16912449632) (lf 135802102669479) (lf 135802102669479)) (node (lf 942187) (lf 972882535489667132) (lf 942187) (lf 942187)) (node (lf 3375389) (lf 972867686445547556) (lf 3375389) (lf 3375389))) (node (node (lf 51129505521685) (lf 95668786282512) (lf 51129505521685) (lf 51129505521685)) (node (lf 105565801365660) (lf 860277697908342792) (lf 105565801365660) (lf 105565801365660)) (node (lf 15906726059) (lf 630578717843881992) (lf 15906726059) (lf 15906726059)) (node (lf 3457359) (lf 945857082320945200) (lf 3457359) (lf 3457359)))) (node (node (node (lf 10134560903) (lf 11275624515) (lf 10134560903) (lf 10134560903)) (node (lf 125355601207458) (lf 83570400690200) (lf 125355601207458) (lf 125355601207458)) (node (lf 1728595) (lf 122605479460884) (lf 1728595) (lf 1728595)) (node (lf 141303956054201) (lf 7969759128750899150860) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 18143082815497) (lf 117660831776854) (lf 18143082815497) (lf 18143082815497)) (node (lf 25841409253391) (lf 100067235512366) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133398278219) (lf 122607492284464) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958111) (lf 1062930883168206868) (lf 1958111) (lf 1958111))) (node (node (lf 48932092846101) (lf 117660831105102) (lf 48932092846101) (lf 48932092846101)) (node (lf 136902151184567) (lf 9298122889031309770816) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876069) (lf 12818645060) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 6936804525309719674918) (lf 3162407) (lf 3162407))) (node (node (lf 103914654638229) (lf 12214255632) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738222010417) (lf 891817738707189768) (lf 35738222010417) (lf 35738222010417)) (node (lf 7584211023) (lf 8707601867903835865096) (lf 7584211023) (lf 7584211023)) (node (lf 3391835) (lf 120952453627952) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155659) (lf 3178857) (lf 891810587452407858) (lf 155659)) (node (lf 86441664369572614215221262) (lf 1117010363385823248) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 178127595151426) (lf 1004396184787566604) (lf 178127595151426) (lf 178127595151426)) (node (lf 7986896979) (lf 846751501300236296) (lf 7986896979) (lf 7986896979))) (node (node (lf 92919001325701) (lf 119859854393360) (lf 92919001325701) (lf 92919001325701)) (node (lf 8486322021408760414342) (lf 864776896805077020) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14765719762) (lf 1004411579561197604) (lf 14765719762) (lf 14765719762)) (node (lf 16846119099) (lf 7305739392490930634764) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161191059) (lf 1597518) (lf 14161191059) (lf 14161191059)) (node (lf 7583834161) (lf 136351656640566) (lf 7583834161) (lf 7583834161)) (node (lf 1567320846287716380) (lf 129755190755376) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3195139) (lf 945846087204601892) (lf 3195139) (lf 3195139))) (node (node (lf 119309428007049) (lf 1135026965952036954) (lf 119309428007049) (lf 119309428007049)) (node (lf 94905178124558541550600218) (lf 1117012562409291866) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7986798631) (lf 972888576562495562) (lf 7986798631) (lf 7986798631)) (node (lf 3391803) (lf 93465468076074) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 3482023) (lf 8707809059874974351416) (lf 1089541)) (node (lf 1318945) (lf 92369178198040) (lf 1318945) (lf 1318945)) (node (lf 14564253833) (lf 972882532268441612) (lf 14564253833) (lf 14564253833)) (node (lf 2023543) (lf 8707529812508821061644) (lf 2023543) (lf 2023543))) (node (node (lf 11476770955) (lf 107212584894488) (lf 11476770955) (lf 11476770955)) (node (lf 129205167055019) (lf 95668786823214) (lf 129205167055019) (lf 129205167055019)) (node (lf 103367511432038939215052822) (lf 122606686961702) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141304224653533) (lf 8707754992490189996044) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 86321931657349) (lf 16913031292) (lf 86321931657349) (lf 86321931657349)) (node (lf 1499191) (lf 16912449614) (lf 1499191) (lf 1499191)) (node (lf 1827035) (lf 1004418177973239864) (lf 1827035) (lf 1827035)) (node (lf 3457297) (lf 7453331372673524531236) (lf 3457297) (lf 3457297))) (node (node (lf 14698127515) (lf 83569326358544) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311931) (lf 122609103093823) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449976939) (lf 1062968266563772504) (lf 7449976939) (lf 7449976939)) (node (lf 3342661) (lf 846774590507466800) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074183301) (lf 3375485) (lf 8707809062073997606972) (lf 11074183301)) (node (lf 303139) (lf 819738702581776408) (lf 303139) (lf 303139)) (node (lf 15906611403) (lf 1004400583371014164) (lf 15906611403) (lf 15906611403)) (node (lf 2039929) (lf 6789149493632830849036) (lf 2039929) (lf 2039929))) (node (node (lf 1171471) (lf 107212853329948) (lf 1171471) (lf 1171471)) (node (lf 4094042149) (lf 136350717116494) (lf 4094042149) (lf 4094042149)) (node (lf 1549304248956297302) (lf 1062972118746890278) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2105595) (lf 846758097833033748) (lf 2105595) (lf 2105595))) (node (node (lf 14429642899) (lf 107214866874426) (lf 14429642899) (lf 14429642899)) (node (lf 7010591510958326464662) (lf 864791191529979958) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925349) (lf 108864469516356) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 765703199339659302) (lf 3522845) (lf 3522845))) (node (node (lf 51131384569877) (lf 119858042454032) (lf 51131384569877) (lf 51131384569877)) (node (lf 138551150198940) (lf 860280996443275272) (lf 138551150198940) (lf 138551150198940)) (node (lf 15772246187) (lf 7969624018563054534664) (lf 15772246187) (lf 15772246187)) (node (lf 3195219) (lf 1062950674377408560) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13355835527) (lf 89620666875920) (lf 13355835527) (lf 13355835527)) (node (lf 1368103) (lf 9298275989428408090648) (lf 1368103) (lf 1368103)) (node (lf 12470512453668972421186) (lf 1004393987374891044) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 136905708208312) (lf 828739301008605196) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10035244958226898321416) (lf 11275624560) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 96218744414351) (lf 11677859886) (lf 96218744414351) (lf 96218744414351)) (node (lf 67626206978075) (lf 105015977410608) (lf 67626206978075) (lf 67626206978075)) (node (lf 8658067577) (lf 6936723459416915230756) (lf 8658067577) (lf 8658067577))) (node (node (lf 84628054252200188107210772) (lf 136352529055822) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 106115288604825) (lf 1116998268758130752) (lf 106115288604825) (lf 106115288604825)) (node (lf 7047258149) (lf 129749620613188) (lf 7047258149) (lf 7047258149)) (node (lf 3162411) (lf 7453331373773036159014) (lf 3162411) (lf 3162411))) (node (node (lf 121508719763613) (lf 917520) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557171361) (lf 1004421473286946824) (lf 106115557171361) (lf 106115557171361)) (node (lf 110620845065368920025317422) (lf 765686706665242632) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3178845) (lf 990900775847247920) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 7305757431078695960632) (lf 1138821)) (node (lf 1564833) (lf 136347495825424) (lf 1564833) (lf 1564833)) (node (lf 1459221259480481796) (lf 860288693293219852) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577880275) (lf 8707709954294892953608) (lf 16577880275) (lf 16577880275))) (node (node (lf 756688309476966532) (lf 13087146000) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 101716168335497) (lf 85768350056476) (lf 101716168335497) (lf 101716168335497)) (node (lf 14765670548) (lf 972867685841567780) (lf 14765670548) (lf 14765670548)) (node (lf 8389615709) (lf 846753700323491852) (lf 8389615709) (lf 8389615709))) (node (node (lf 14161240211) (lf 14631329882) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 136351925076026) (lf 1466419) (lf 1466419)) (node (lf 14832853149) (lf 122607492431922) (lf 14832853149) (lf 14832853149)) (node (lf 3293443) (lf 1062939679261065252) (lf 3293443) (lf 3293443))) (node (node (lf 7969822186296669536392) (lf 136352529055840) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103916399583387) (lf 138546787516512) (lf 103916399583387) (lf 103916399583387)) (node (lf 16577781959) (lf 122609103339594) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 7305739408983605051434) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3195253) (lf 8707854095871248138296) (lf 4630585349)) (node (lf 6509830173) (lf 7084333434206809341976) (lf 6509830173) (lf 6509830173)) (node (lf 58829979639883) (lf 105012756545548) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986667575) (lf 6567779557548658819084) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476885643) (lf 107212585041944) (lf 11476885643) (lf 11476885643)) (node (lf 1053944578863022218) (lf 1376334) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 118211661586583) (lf 860290894061338662) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609606910172) (lf 1062926485121990668) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 702645114753925252) (lf 963870386754863158) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 65424633159703) (lf 136353804124246) (lf 65424633159703) (lf 65424633159703)) (node (lf 12987084341976450695200) (lf 105015709335608) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3277077) (lf 8707709969688055742500) (lf 3277077) (lf 3277077))) (node (node (lf 14698111115) (lf 92369445945360) (lf 14698111115) (lf 14698111115)) (node (lf 4362575901) (lf 122610311200831) (lf 4362575901) (lf 4362575901)) (node (lf 7449960491) (lf 1062970465587028060) (lf 7449960491) (lf 7449960491)) (node (lf 3293511) (lf 972875381952888880) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1543577607) (lf 3539325) (lf 990895279094595644) (lf 1543577607)) (node (lf 1351843) (lf 83569326800920) (lf 1351843) (lf 1351843)) (node (lf 1941645) (lf 1004411578487455764) (lf 1941645) (lf 1941645)) (node (lf 8658034793) (lf 8117315066942334484492) (lf 8658034793) (lf 8658034793))) (node (node (lf 5301723143) (lf 107212853477404) (lf 5301723143) (lf 5301723143)) (node (lf 7315365937) (lf 1135024765116842070) (lf 7315365937) (lf 7315365937)) (node (lf 16711885015) (lf 122606955561002) (lf 16711885015) (lf 16711885015)) (node (lf 2105535) (lf 972858889278455828) (lf 2105535) (lf 2105535))) (node (node (lf 7896026202252887867526) (lf 963877535526600768) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 9298023806540972556346) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925351) (lf 111057050353732) (lf 1925351) (lf 1925351)) (node (lf 3473695) (lf 828753594659766310) (lf 3473695) (lf 3473695))) (node (node (lf 85837127663781805736280076) (lf 138549740404752) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516155) (lf 122604673695752) (lf 516155) (lf 516155)) (node (lf 8389501035) (lf 6051198663690790535176) (lf 8389501035) (lf 8389501035)) (node (lf 3424599) (lf 972880879511109680) (lf 3424599) (lf 3424599)))) (node (node (node (lf 7305658333200028598407) (lf 1335312) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10847144912192639614982) (lf 95667980976156) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16309215443) (lf 105014366699556) (lf 16309215443) (lf 16309215443)) (node (lf 8389615707) (lf 909804095509233676) (lf 8389615707) (lf 8389615707))) (node (node (lf 1204243) (lf 138551552704636) (lf 1204243) (lf 1204243)) (node (lf 855780147877691534) (lf 9297996778346138517550) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956933029675210) (lf 6375899184) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658034801) (lf 6789167521225479897124) (lf 8658034801) (lf 8658034801))) (node (node (lf 101715094462613) (lf 981902379597906006) (lf 101715094462613) (lf 101715094462613)) (node (lf 864792845495894168) (lf 1117010363385823310) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 827461) (lf 1004418178912763974) (lf 827461) (lf 827461)) (node (lf 3522863) (lf 1062940778772856870) (lf 3522863) (lf 3522863))) (node (node (lf 121508719730829) (lf 100063074762768) (lf 121508719730829) (lf 121508719730829)) (node (lf 1153027620231151800) (lf 122604674154504) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 62129856946281) (lf 801715503818473480) (lf 62129856946281) (lf 62129856946281)) (node (lf 3375457) (lf 1062960569982206000) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138823) (lf 3244397) (lf 8707709980683172020280) (lf 1138823)) (node (lf 1564827) (lf 7084252369413516525592) (lf 1564827) (lf 1564827)) (node (lf 12027664488512300269574) (lf 76972189843468) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16309182643) (lf 1062924286098735112) (lf 16309182643) (lf 16309182643))) (node (node (lf 2885787659) (lf 138551552344080) (lf 2885787659) (lf 2885787659)) (node (lf 92919873962120) (lf 9150566931048665137180) (lf 92919873962120) (lf 92919873962120)) (node (lf 65426915254355) (lf 105014367158308) (lf 65426915254355) (lf 65426915254355)) (node (lf 70926889492573) (lf 7969840193544191967244) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10182728842672787832836) (lf 1335408) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 102816619585683) (lf 119859653066816) (lf 102816619585683) (lf 102816619585683)) (node (lf 1810589) (lf 1004423675128807474) (lf 1810589) (lf 1810589)) (node (lf 3178761) (lf 801730900605157412) (lf 3178761) (lf 3178761))) (node (node (lf 1946378251) (lf 138549404860528) (lf 1946378251) (lf 1946378251)) (node (lf 7010609527555859234970) (lf 122605479125012) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 66528037642343) (lf 1004423677276291154) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506497) (lf 846770192997908522) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483200005) (lf 3277175) (lf 945859281344299068) (lf 2483200005)) (node (lf 4362346513) (lf 105563317338136) (lf 4362346513) (lf 4362346513)) (node (lf 12175328513094792527882) (lf 1062972117002059788) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16712130775) (lf 7305649320498383061004) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140957195) (lf 1135014318682636312) (lf 1140957195) (lf 1140957195)) (node (lf 3288686605) (lf 16644374648) (lf 3288686605) (lf 3288686605)) (node (lf 9076798002144061571222) (lf 1004411579695415334) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1139548160517701820) (lf 8707601874500905631764) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3691175955) (lf 1116992774085738550) (lf 3691175955) (lf 3691175955)) (node (lf 101717107957927) (lf 136354072559706) (lf 101717107957927) (lf 101717107957927)) (node (lf 942181) (lf 105015977476156) (lf 942181) (lf 942181)) (node (lf 3424537) (lf 1062939679261229092) (lf 3424537) (lf 3424537))) (node (node (lf 15944730714125) (lf 85768349646864) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557187741) (lf 1004379691844468744) (lf 106115557187741) (lf 106115557187741)) (node (lf 109412288176133265261412394) (lf 129757338239080) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3244363) (lf 846777889042399280) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4764852231) (lf 3441023) (lf 1062968266563715140) (lf 4764852231)) (node (lf 1351717) (lf 981868288093667352) (lf 1351717) (lf 1351717)) (node (lf 43435743043599) (lf 972858889748545556) (lf 43435743043599) (lf 43435743043599)) (node (lf 70926621024345) (lf 6936741460621285212172) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 95667109314694) (lf 1135014318951071772) (lf 95667109314694) (lf 95667109314694)) (node (lf 7315169293) (lf 138549740404832) (lf 7315169293) (lf 7315169293)) (node (lf 1777817) (lf 105014769811498) (lf 1777817) (lf 1777817)) (node (lf 2056383) (lf 6936804515414115024916) (lf 2056383) (lf 2056383))) (node (node (lf 48929945346057) (lf 105564055928896) (lf 48929945346057) (lf 48929945346057)) (node (lf 66524279136281) (lf 105560633098304) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925315) (lf 122610042732612) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 972868784883105830) (lf 3195173) (lf 3195173))) (node (node (lf 103914386186381) (lf 95663954444304) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564859) (lf 1004406080123928584) (lf 1564859) (lf 1564859)) (node (lf 16980484331) (lf 8707529810309797806088) (lf 16980484331) (lf 16980484331)) (node (lf 3211609) (lf 108856349327408) (lf 3211609) (lf 3211609)))) (node (node (node (lf 9739988966106397196292) (lf 107214866432016) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005338443943) (lf 10469621788) (lf 127005338443943) (lf 127005338443943)) (node (lf 16309182611) (lf 860288694903832612) (lf 16309182611) (lf 16309182611)) (node (lf 8255135803) (lf 76972793659404) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570207763) (lf 963877534318641198) (lf 5570207763) (lf 5570207763)) (node (lf 8781505959233624260750) (lf 963865985285799982) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956382669815962) (lf 122609103093808) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657969217) (lf 7969759141945038684196) (lf 8657969217) (lf 8657969217))) (node (node (lf 88520954912905) (lf 1117010363385823267) (lf 88520954912905) (lf 88520954912905)) (node (lf 9150449853405433495704) (lf 981902372954128470) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 15839568036) (lf 108864469794886) (lf 15839568036) (lf 15839568036)) (node (lf 3277107) (lf 1062940778773151782) (lf 3277107) (lf 3277107))) (node (node (lf 8117414157133615939724) (lf 105559559241744) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1597507) (lf 860268902083624972) (lf 1597507) (lf 1597507)) (node (lf 70926084153393) (lf 891787497708060680) (lf 70926084153393) (lf 70926084153393)) (node (lf 3490145) (lf 118754235842608) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 286725) (lf 3260771) (lf 7305739413381651562546) (lf 286725)) (node (lf 221199) (lf 136347495546896) (lf 221199) (lf 221199)) (node (lf 1630403) (lf 860278797688422412) (lf 1630403) (lf 1630403)) (node (lf 1007731) (lf 6936804508817045258248) (lf 1007731) (lf 1007731))) (node (node (lf 92919001325703) (lf 117658683621392) (lf 92919001325703) (lf 92919001325703)) (node (lf 6715398561535624495238) (lf 136349911810076) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14564352149) (lf 105014366863396) (lf 14564352149) (lf 14564352149)) (node (lf 16846315739) (lf 801717706465624076) (lf 16846315739) (lf 16846315739))) (node (node (lf 10134659219) (lf 12886237248) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446959) (lf 105565330604086) (lf 62126769446959) (lf 62126769446959)) (node (lf 68725987057693) (lf 12818645040) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304157634752) (lf 846766893926055972) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 119309428007061) (lf 119857707090010) (lf 119309428007061) (lf 119309428007061)) (node (lf 67623924949035) (lf 1135024762163953750) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047274535) (lf 1062972120894373958) (lf 7047274535) (lf 7047274535)) (node (lf 3506487) (lf 891806189405732906) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1597579) (lf 3408241) (lf 7969903268128231079992) (lf 1597579)) (node (lf 1564815) (lf 11275534360) (lf 1564815) (lf 1564815)) (node (lf 1035945575395639430) (lf 1004413776973873164) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 204517216764004) (lf 6936642381429482881036) (lf 204517216764004) (lf 204517216764004))) (node (node (lf 5033517067) (lf 878301993096364056) (lf 5033517067) (lf 5033517067)) (node (lf 3959808043) (lf 9298275991627431346204) (lf 3959808043) (lf 3959808043)) (node (lf 47834326425623) (lf 860280998456541222) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852675792889672121417788) (lf 76972793823244) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86321931657363) (lf 16643981379) (lf 86321931657363) (lf 86321931657363)) (node (lf 1089971177395601554) (lf 786510) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 778331) (lf 891817741928415288) (lf 778331) (lf 778331)) (node (lf 3326221) (lf 8707691955289546227748) (lf 3326221) (lf 3326221))) (node (node (lf 10537361555) (lf 10200743952) (lf 10537361555) (lf 10537361555)) (node (lf 1548349) (lf 122608163479612) (lf 1548349) (lf 1548349)) (node (lf 1621361844068098150) (lf 118760074444888) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3227973) (lf 8707836073776157229098) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074084997) (lf 3539321) (lf 7748524327043827548220) (lf 11074084997)) (node (lf 12953329817) (lf 10201464856) (lf 12953329817) (lf 12953329817)) (node (lf 1810635) (lf 1004396185324437524) (lf 1810635) (lf 1810635)) (node (lf 16577781943) (lf 8707601870102859120652) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537246859) (lf 837759151358033948) (lf 10537246859) (lf 10537246859)) (node (lf 4093992973) (lf 1135012670488936512) (lf 4093992973) (lf 4093992973)) (node (lf 53332287348761) (lf 105014501376038) (lf 53332287348761) (lf 53332287348761)) (node (lf 1007679) (lf 8707628896098669903892) (lf 1007679) (lf 1007679))) (node (node (lf 12282175639) (lf 102265520914490) (lf 12282175639) (lf 12282175639)) (node (lf 100617327796375) (lf 16643981424) (lf 100617327796375) (lf 100617327796375)) (node (lf 876579) (lf 1004423675799896124) (lf 876579) (lf 876579)) (node (lf 3391773) (lf 8707836070477622345764) (lf 3391773) (lf 3391773))) (node (node (lf 51129505521677) (lf 1376272) (lf 51129505521677) (lf 51129505521677)) (node (lf 138551351550138) (lf 738665112055087112) (lf 138551351550138) (lf 138551351550138)) (node (lf 16040943787) (lf 6789032397843495747592) (lf 16040943787) (lf 16040943787)) (node (lf 3490127) (lf 972878680487821360) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11208302727) (lf 107215269134371) (lf 11208302727) (lf 11208302727)) (node (lf 1026913085091496068) (lf 1134990677303361560) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 63228026216531) (lf 1062930883168428052) (lf 63228026216531) (lf 63228026216531)) (node (lf 140754200477912) (lf 765688909446594572) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 26939175837705) (lf 119858043052122) (lf 26939175837705) (lf 26939175837705)) (node (lf 61026049777679) (lf 102266258800686) (lf 61026049777679) (lf 61026049777679)) (node (lf 51133398278171) (lf 101159298072624) (lf 51133398278171) (lf 51133398278171)) (node (lf 1958079) (lf 1062930883168501780) (lf 1958079) (lf 1958079))) (node (node (lf 48930482233353) (lf 13087014990) (lf 48930482233353) (lf 48930482233353)) (node (lf 101717107875993) (lf 981890279399964736) (lf 101717107875993) (lf 101717107875993)) (node (lf 7315726437) (lf 6980100164) (lf 7315726437) (lf 7315726437)) (node (lf 3211559) (lf 7969822193439333613606) (lf 3211559) (lf 3211559))) (node (node (lf 121506840682645) (lf 12885426192) (lf 121506840682645) (lf 121506840682645)) (node (lf 96718788228421268288241696) (lf 1004411577682149384) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584210991) (lf 747672308155727880) (lf 7584210991) (lf 7584210991)) (node (lf 3440987) (lf 6979878960) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286739) (lf 3211625) (lf 945853783786160178) (lf 286739)) (node (lf 1319067) (lf 1117012562409111568) (lf 1319067) (lf 1319067)) (node (lf 178125514752004) (lf 105012756086796) (lf 178125514752004) (lf 178125514752004)) (node (lf 7986896947) (lf 7453331357280361742344) (lf 7986896947) (lf 7986896947))) (node (node (lf 10268778629) (lf 10939531280) (lf 10268778629) (lf 10268778629)) (node (lf 8486322024707295297670) (lf 864776897878818844) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120960776290452) (lf 1004413778584485924) (lf 120960776290452) (lf 120960776290452)) (node (lf 9298289549712696230074) (lf 7969822179145682452492) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013723795) (lf 14362001443) (lf 12013723795) (lf 12013723795)) (node (lf 7583703057) (lf 138550679928886) (lf 7583703057) (lf 7583703057)) (node (lf 1567320846489067548) (lf 129757338239024) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 3219847) (lf 972867685371478052) (lf 3219847) (lf 3219847))) (node (node (lf 6789122479188201341064) (lf 10939662432) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916399648939) (lf 1135026961187209306) (lf 103916399648939) (lf 103916399648939)) (node (lf 6912794663) (lf 990902975072010314) (lf 6912794663) (lf 6912794663)) (node (lf 3440955) (lf 1062942977795948586) (lf 3440955) (lf 3440955)))) (node (node (node (lf 872488965) (lf 3506545) (lf 8117540271112959230008) (lf 872488965)) (node (lf 2214830105) (lf 1116985076766146584) (lf 2214830105) (lf 2214830105)) (node (lf 1777801) (lf 1004421473555382284) (lf 1777801) (lf 1777801)) (node (lf 8121147479) (lf 6125057699778824273932) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624254603) (lf 963859940656201752) (lf 13624254603) (lf 13624254603)) (node (lf 837765199679471754) (lf 12215189558) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 135804250415315) (lf 860285396503117862) (lf 135804250415315) (lf 135804250415315)) (node (lf 141304224653501) (lf 945832894541742092) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10537345173) (lf 837769597188259894) (lf 10537345173) (lf 10537345173)) (node (lf 31339772796967) (lf 119861129461846) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827031) (lf 972882535221231672) (lf 1827031) (lf 1827031)) (node (lf 3490065) (lf 7969840206738331500580) (lf 3490065) (lf 3490065))) (node (node (lf 12550627475) (lf 83570400100368) (lf 12550627475) (lf 12550627475)) (node (lf 4094124061) (lf 122609640030271) (lf 4094124061) (lf 4094124061)) (node (lf 7315742795) (lf 1062972122102333528) (lf 7315742795) (lf 7315742795)) (node (lf 3162439) (lf 97861098684464) (lf 3162439) (lf 3162439)))) (node (node (node (lf 738671712145571973) (lf 3391869) (lf 8117540273311982485564) (lf 738671712145571973)) (node (lf 319523) (lf 864774697781821464) (lf 319523) (lf 319523)) (node (lf 15906463885) (lf 1004403881905946644) (lf 15906463885) (lf 15906463885)) (node (lf 8121147497) (lf 6936723446222775697420) (lf 8121147497) (lf 8121147497))) (node (node (lf 3154255887) (lf 963877533110681628) (lf 3154255887) (lf 3154255887)) (node (lf 3288637453) (lf 138549740404814) (lf 3288637453) (lf 3288637453)) (node (lf 1549291054346977304) (lf 105014769352746) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 2105591) (lf 81368424251412) (lf 2105591) (lf 2105591))) (node (node (lf 12282159239) (lf 105564055650368) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925158) (lf 963870383332311094) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990885) (lf 108858027065412) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 6936741474914936373286) (lf 3359007) (lf 3359007))) (node (node (lf 51131384569869) (lf 11275075600) (lf 51131384569869) (lf 51131384569869)) (node (lf 138551351550108) (lf 1004396184519131144) (lf 138551351550108) (lf 138551351550108)) (node (lf 1941613) (lf 8117197971152999383048) (lf 1941613) (lf 1941613)) (node (lf 3227987) (lf 103358656905264) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11208417415) (lf 107212852920336) (lf 11208417415) (lf 11208417415)) (node (lf 56628540137479) (lf 11275567132) (lf 56628540137479) (lf 56628540137479)) (node (lf 12470512451469747699730) (lf 860280998322323492) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1153058410315055288) (lf 846753699786522636) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10035244966473436872716) (lf 11275206723) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 131403384971431) (lf 136351119769646) (lf 131403384971431) (lf 131403384971431)) (node (lf 67626072694859) (lf 103360468844592) (lf 67626072694859) (lf 67626072694859)) (node (lf 8658067569) (lf 8707610890496253411364) (lf 8658067569) (lf 8658067569))) (node (node (lf 84628054252200188107210760) (lf 138549404860494) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 136902151184553) (lf 1135012667536048192) (lf 136902151184553) (lf 136902151184553)) (node (lf 893029) (lf 129757338239044) (lf 893029) (lf 893029)) (node (lf 3359023) (lf 8117414160427787976742) (lf 3359023) (lf 3359023))) (node (node (lf 103914386137229) (lf 16643981328) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197728441) (lf 1004423672310235144) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040943791) (lf 6789167505832317108232) (lf 16040943791) (lf 16040943791)) (node (lf 3244381) (lf 108858631045168) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 7969840217733447778360) (lf 1204357)) (node (lf 1826977) (lf 138546787516432) (lf 1826977) (lf 1826977)) (node (lf 1630279) (lf 846753699987947532) (lf 1630279) (lf 1630279)) (node (lf 16577880243) (lf 1062924286098440200) (lf 16577880243) (lf 16577880243))) (node (node (lf 1138699) (lf 136350381572112) (lf 1138699) (lf 1138699)) (node (lf 101716168319113) (lf 1116978477548552220) (lf 101716168319113) (lf 101716168319113)) (node (lf 14765719700) (lf 1004421475165995044) (lf 14765719700) (lf 14765719700)) (node (lf 68727732019293) (lf 7305757406889440149516) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14161436819) (lf 1335392) (lf 14161436819) (lf 14161436819)) (node (lf 63225878437907) (lf 138550948364346) (lf 63225878437907) (lf 63225878437907)) (node (lf 16980353243) (lf 1004411580500721714) (lf 16980353243) (lf 16980353243)) (node (lf 3318163) (lf 6936777502612443775012) (lf 3318163) (lf 3318163))) (node (node (lf 7969822190145161576584) (lf 138549404860512) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138001394393259) (lf 1135043453861691488) (lf 138001394393259) (lf 138001394393259)) (node (lf 16577781927) (lf 1062972121162809418) (lf 16577781927) (lf 16577781927)) (node (lf 3375425) (lf 7969822195638356869162) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 3277173) (lf 1062950674377801784) (lf 1409392645)) (node (lf 2214797329) (lf 7895990173451506008088) (lf 2214797329) (lf 2214797329)) (node (lf 58829979607051) (lf 122604942589964) (lf 58829979607051) (lf 58829979607051)) (node (lf 113038991888536552793096246) (lf 6789140486433576091660) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 13624500363) (lf 89620399128600) (lf 13624500363) (lf 13624500363)) (node (lf 8633913991695749628042) (lf 14631108698) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 135804116066455) (lf 1004406082137194534) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153060609606910140) (lf 6272631656766815633428) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1237015) (lf 107214598307894) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 138552827412566) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12987084341976450662432) (lf 122607895380024) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3293461) (lf 891802890871013412) (lf 3293461) (lf 3293461))) (node (node (lf 14698373275) (lf 10469212176) (lf 14698373275) (lf 14698373275)) (node (lf 8389140541) (lf 14966128703) (lf 8389140541) (lf 8389140541)) (node (lf 8255266891) (lf 1062972122370768988) (lf 8255266891) (lf 8255266891)) (node (lf 3342663) (lf 990889780730806320) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 1062952873401057340) (lf 2617319431)) (node (lf 1368227) (lf 83570400542744) (lf 1368227) (lf 1368227)) (node (lf 15906611341) (lf 1004413777510744084) (lf 15906611341) (lf 15906611341)) (node (lf 8121032793) (lf 8707610877302113878028) (lf 8121032793) (lf 8121032793))) (node (node (lf 5301985295) (lf 89620667564060) (lf 5301985295) (lf 5301985295)) (node (lf 7315267597) (lf 119858042634330) (lf 7315267597) (lf 7315267597)) (node (lf 14564384921) (lf 891817740988891178) (lf 14564384921) (lf 14564384921)) (node (lf 2056439) (lf 990873288056373268) (lf 2056439) (lf 2056439))) (node (node (lf 1253401) (lf 981891934036115520) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 1135009369001033786) (lf 1515577) (lf 1515577)) (node (lf 1990887) (lf 122609103093828) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 846767993437683750) (lf 3490079) (lf 3490079))) (node (node (lf 86322065875085) (lf 11677319184) (lf 86322065875085) (lf 86322065875085)) (node (lf 516151) (lf 1004400582565707784) (lf 516151) (lf 516151)) (node (lf 7584194661) (lf 666607514862911496) (lf 7584194661) (lf 7584194661)) (node (lf 3473751) (lf 990895278289027120) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1122313) (lf 1597456) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 100066027552796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430134419) (lf 122606552743972) (lf 14430134419) (lf 14430134419)) (node (lf 8389615675) (lf 945832893065068556) (lf 8389615675) (lf 8389615675))) (node (node (lf 1543675923) (lf 11678277678) (lf 1543675923) (lf 1543675923)) (node (lf 1071961176664260774) (lf 7896071250339426730030) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8191345281055680184474) (lf 14965833776) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034785) (lf 6936741473815424745508) (lf 8658034785) (lf 8658034785))) (node (node (lf 119307280507029) (lf 117660831187030) (lf 119307280507029) (lf 119307280507029)) (node (lf 1116998273120780456) (lf 119853210615886) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 827429) (lf 1004421477447696454) (lf 827429) (lf 827429)) (node (lf 3326257) (lf 8707755006783841157158) (lf 3326257) (lf 3326257))) (node (node (lf 6936696433977169445004) (lf 1116994970222805008) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9445602264933595545760) (lf 1062954524547579912) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 62129856913457) (lf 828737101985349640) (lf 62129856913457) (lf 62129856913457)) (node (lf 3408225) (lf 115455700910128) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 972878680487919672) (lf 1204359)) (node (lf 1826971) (lf 8043483061248158040088) (lf 1826971) (lf 1826971)) (node (lf 12027736546106338197510) (lf 122604942295052) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1126035163082014898) (lf 6051198665889813790732) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 5033271307) (lf 878287699444989976) (lf 5033271307) (lf 5033271307)) (node (lf 828755251310133384) (lf 85769423945756) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48934106587159) (lf 122606553202724) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389501021) (lf 8117414146134136815628) (lf 8389501021) (lf 8389501021))) (node (node (lf 1243008891927830546) (lf 917571) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 133603213631667) (lf 12885688384) (lf 133603213631667) (lf 133603213631667)) (node (lf 16980353181) (lf 122607492726834) (lf 16980353181) (lf 16980353181)) (node (lf 3211529) (lf 8707664933691781955620) (lf 3211529) (lf 3211529))) (node (node (lf 3959660571) (lf 138551552344176) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029098) (lf 122606552866852) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13282196226605860044900) (lf 122609640210514) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522881) (lf 846770195413827626) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 3375481) (lf 990895278289092668) (lf 4630683653)) (node (lf 6509830161) (lf 10201186328) (lf 6509830161) (lf 6509830161)) (node (lf 12175328519691862294538) (lf 860277698713649172) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16712130743) (lf 7748371178268217606156) (lf 16712130743) (lf 16712130743))) (node (node (lf 1946263563) (lf 107213659275292) (lf 1946263563) (lf 1946263563)) (node (lf 7315267627) (lf 16912810108) (lf 7315267627) (lf 7315267627)) (node (lf 9076798002144061472918) (lf 1004413778718703654) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153060608667254972) (lf 747678905225494548) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 5838659603) (lf 1116999922186387510) (lf 5838659603) (lf 5838659603)) (node (lf 101717107957911) (lf 138553095848026) (lf 101717107957911) (lf 101717107957911)) (node (lf 827459) (lf 891816085010505788) (lf 827459) (lf 827459)) (node (lf 3473689) (lf 7453376408669798318116) (lf 3473689) (lf 3473689))) (node (node (lf 51129237069845) (lf 85769423388688) (lf 51129237069845) (lf 51129237069845)) (node (lf 139101174472891) (lf 860268901815189512) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040960235) (lf 5460866824533992112136) (lf 16040960235) (lf 16040960235)) (node (lf 3260747) (lf 101159633616944) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4764917767) (lf 3473791) (lf 1062970465587003460) (lf 4764917767)) (node (lf 1315106069256880132) (lf 981868289167409176) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 61028197556239) (lf 1004421474092253204) (lf 61028197556239) (lf 61028197556239)) (node (lf 66527500640313) (lf 765688907030675468) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9346855575561) (lf 102265857007674) (lf 9346855575561) (lf 9346855575561)) (node (lf 7315365901) (lf 136350717116528) (lf 7315365901) (lf 7315365901)) (node (lf 16711884953) (lf 122606955855914) (lf 16711884953) (lf 16711884953)) (node (lf 2023663) (lf 7969822183543728963604) (lf 2023663) (lf 2023663))) (node (node (lf 18143619751945) (lf 107215269527616) (lf 18143619751945) (lf 18143619751945)) (node (lf 66524816023577) (lf 1116998268757852224) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925283) (lf 120959097602116) (lf 1925283) (lf 1925283)) (node (lf 3260709) (lf 990883183661023270) (lf 3260709) (lf 3260709))) (node (node (lf 121506572230797) (lf 95665028186128) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564855) (lf 105012487815176) (lf 1564855) (lf 1564855)) (node (lf 16980484325) (lf 738665108900970504) (lf 16980484325) (lf 16980484325)) (node (lf 3277145) (lf 111055641018416) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1188959098322862084) (lf 105564055535632) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 100616656707719) (lf 117658213859356) (lf 100616656707719) (lf 100616656707719)) (node (lf 133605361377491) (lf 1004403882979688484) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599027) (lf 1062926485121531916) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570224147) (lf 107214061436974) (lf 5570224147) (lf 5570224147)) (node (lf 4362477615) (lf 9298140893534214635566) (lf 4362477615) (lf 4362477615)) (node (lf 1810525) (lf 122609640030256) (lf 1810525) (lf 1810525)) (node (lf 8657838145) (lf 765702103586127908) (lf 8657838145) (lf 8657838145))) (node (node (lf 101715631349909) (lf 1117010366271782998) (lf 101715631349909) (lf 101715631349909)) (node (lf 1116998273120665752) (lf 981902374027870294) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1892455) (lf 108858631249990) (lf 1892455) (lf 1892455)) (node (lf 3309875) (lf 801734195516145706) (lf 3309875) (lf 3309875))) (node (node (lf 8117414155484147122316) (lf 105560632983568) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 565315) (lf 666609717040283660) (lf 565315) (lf 565315)) (node (lf 13577380161132323242088) (lf 972852292208689160) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3514795) (lf 1062968266563715120) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p30333 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x169488ec08121672054390c7f30e411dbe859876e8b1b033c17543318b1a183c198854904ea1c6c40543a387ba0e8a88dc3dd0d0a0e8a88cc1ab03f9445e2e680b705690bee1f082faa22b0f6c12283f2a0d344547348e5d057e3a8a734d069057639a288ace591cde0b2473f507985a641e2889c56b0b4944462f885ef0ac5443e21384309c5338a40b481631c4938a674781611c5144362b58412a21709541488351051d2c1e7658df702c63f1a51cca3922162c1c1af8b0ca2170d641ae8b229473292451c835b147944260268134a20f052425e441180761042882c20f04320642135c25504d51eae3f987aaa207083c10c81968e6f1fcc39b51018096098a135c04b04d543fe1ff81cb21921c7c87ec7ad0e731e5439c468f8a9a153c347502f8b3240ba87dc5e707b20c2406782e8904f213c4288826a1f30f0c38183f887d31bc41e98241076e0fa287bc5e70bb2180287ac6f307cd43ce29286fb0a6943c61ff84118ae21042399c7790e6543be34087010dd143b6203852f084d43ae0b181208ef321243bc50e99d9e058c7f150e584aa013413441998ade3cf20cac19504220662870c11709050ce61eb833880fb00d4208807d21b31c2c3d2501f87a6407a86bc03508214356203806d084d434e01581a70455433e3cb90cd90b21dba865c7f70e8f21443a3508b848e05240cb5031a1661f0a340c6810cfe158a133c25504cd0a2e12b828aa05f095c84543fb87b60fea279c1a109e540ae343847909f1409e3ce87fd8ffe1ff280fc24107d53e5e02487bb00553c8e0a3824706c6065a76fc67d034a0e2a704c04d092d207626d86668403187408b832683ff07fc10782008e3f03ec09147178ada097a387c58f00c21082385c84b0e3d19c681887171c1219c4791824d0e1e1594385825e901f177c1e7470b8e2e382480f870f0e16409c20190d28e2301cc21846718e2e382480f870f0e16409c20185650af640cc20887a70e2220742d78fc70bf6176c34f82d7205e114c747466d8ce21b3c336470f806a407a385c70b07fe407a385d01f101e15442a684451f2e43543d387110fde1c2c76f844909c640bc819869f0a1a072c2258e8e8e17138c7cb902f101e43543d387110fde1e94387871f0f461c2c3e584490afa433407a90cb021a11c481550cd8e2e38242a985510af60134819802b0d3e014428680810376055c09a50098fa6216439d4f978a22203c2a8854d0889203e0578e8f016e43347cb4717901e1c5c74780ad1f2e43642bd9008a0471ebc3d15009a1ae3c8a38bd0230c16402440780230e2e40cc86782cb1f2d433e86782df202d408e81190330e2f159480f840d0f561c5c3b0857b1e460934872825ea047203c2b2901f081a1e8c3859023204e02dc0578f9705963a3a206c3ff0819408e2d7880f203e0ffc0118565100610ac81185850a9209448708f97202e02b416f8e8ea1c309441298f97219e402212ec25d0af9203e407901ea1971824305902b022e40227b3c69f0c51203e4078f23008209342b284150f561c5c3b0825e901f3d9c74790cb101d10561ff8414901f407c01d83ff008e15942a98415101e1e92865c57b219640ca7b3cf6721c2405a873c5fb0b453d9e023855321ce3b7c80f83ff0af640cc2b290c91f8e1e942fd880f8e1e203c13182930b46161c7b350e783de032a872c57b1e46010480f50e18af6438481950e38196075c0f1822aa1c30b547e350df872a08aa86ec83b1039436686c9032a1b707a406550d9857e3f1a86bc2b91f8d43562b284128e271c4c41b8628a1a715943b087170f561052868c64902a60d42867c5530a9e0e3c19450cd85960b0c819857b1e451ee63dc88490f45432e2fd8fc682fb05f40b9822aa19315d401f8414a18f03f409150c58c92054c25e50c3846a0834299874f10b21fd2860c123217f1d7c39ac8230e6942f6109821105f61b7c1a950bb8d0613e285cd0b905a20b3c6e950b99b820b5c6f250b7815a032a85ad0b502fe04d285ac7bb045605d409a4833a03a0a447b947bb8212041c115476b84aa0a4413147658ef2212441946bf8f761d9217cc3e105f11af635e86cd0d7d1c6e38d876a8f6b1fcc3da50b390b22092858c8490f711ebe38587aea15f001c000858704e51ec600380050f611eee424880c8edb21243b6477b8ef61eea856c14904553e8e2d885af1f451f4638987d0a157161420f50a98b4a429e387880ea14b16942a186228f630e0c305831a8efb1c4c3be477b8e1e1ec23b3c76710961dea851c84b0ecd42862bd906085eb0f8417a47c18e2e1f0284fc8490ec9427612a826aa137161c2d2509981e6425e3fd872d905a1cb284ac14d02a200aa849c14f029600aa848c145028600aa1fcc3db07f1423e34181ad09f14236067830501e1422e039828ca1130ef412283f8909b1e2c42c884ca10f0f4c1f4508582160c9a841d0811cb20b747c7508185a20b3c15c8e68a0ff38cc78a82cb1de141f612b82ed055d41ee7a38f0f05ae390283cc2d7057a3e8283bc211043207f283ac5690cb2188a839c213043607f2838c33d06f141be36a86cd03560e82836c6d50da641ae035806f0455103e1ff840e9bab41ac6ea802f0066387a6ead06b1baa00e46df506b806200dc01e8dc0a0d30b7c16a82c91cb1419e16482d505b63bc2832c24107cd) (ReplayFast.packedGroup 6 0x13ea8d8c233235f1bf484351ad886646ae2e78458a35303c48d3c72f0f3946962978473211d468e37f9086a343011c133519f886611628cec5df0d69466e8b690cba19607528ccc6ff210e409c29a519781a211828cacb4716561bec06885e501e21ca439687c30ff6118429b8433098e13d42398b34a327455c2065191a2ae18aa8c7cb3d0d0613ea8c6c79f1061461e8c38536a317081c1c651898a6a461e3fe882ea30b1f0c394510da21a180a8c1c7d10f5146060688718904f209c353517f8442065a8bec6a710461fda8bdc0d1165545e63d58756a2ef3f347c082cb1cd945d60d68b3ca2e709141fd517180c60194115516f8e2a1d5a84cd09922d944be106880aa24b03bc300910d8e6220c2885c01d012943fe2ba9158a1ef13748b350f5818e00aa875c0d101e1438e0238262a1b715d478450d79b8a380c1658deca18739f480282cb1f1942f685b80cb01b20bd2855c82b0c0142963c98800a11b045c30e832885e70f8417950658092438a734c409221d218e885828a90c31494861485f8ad24292198c24f0661217612b912e80fb0ffc03e485b85a639a242cc03121d5215e37790f690a315bc7b3484f806a4432425c2db224916361ec858c90930f4c87a484387fe435a41ec03f21fd13ce29384f29077085485e482d880242aa38bc24d0e2d1ffe02190da8e3f00fc38f47f38c7620721f5c3d307d50ba61ec82e88553094415447e9847a423229ac5250a69106e200841a88431004210433b87ae0cea13ac24f04e909c6127827084e7093c1394277849e09da175c3d905d510f6201843c866f0f5c19b425f849a097a18dc25306351e861e9906487cf0f4c1f3446f880a11ba20ec4010839107e200841e88db101423644618a5611823a9c7a10ea51e7e3d0879e8f271e843c947898f421e223bac7a10ee91d0e3d087428e631e84398420d8ffe08323a5c7ff0e951f1e3ff87c68f2b1ffc3f4472f8ffe1cba3a0c7ff0e8100463ca80108eef1e543bb47638f2a1d8a393c7950e4d1c8e3ca87228f031e543c047158fe61c52415c82d10551f1641687c48ee320b43b847d590861f52411c851109d1f9642887e48f1b21443c6480790b2201a38cc8590e311f8e42c87e28fa721643e947c390b21f0a3c5c8590f151e0e42c87828c6f208c31b4837904620da3f8c8230fe11f7e41187de8fdf20ec3f747bd90761ef22f6c84b0bd91f7642587dc90072124401470990921c223e5c8490f951b2e42f86ca9043218c365481990b61b2a405c8610d95202642e86ca900f215c3654637907a18da2f6c8210bd916f640c85bc8a93201c2a44805900a1522401c8030a911d6640585488eaf20242a4420d8eae08323aac75504191d4e3ac820c8e9f1d4c10647198e9e0832008c71900211c5638a80108e1b1c3400847098e1200421c5c3d507150e361ea838c89e3149c27844a98a5212a2255c529095512b629484ac88c714ac231443b880610ea21fc403087d10e6201843888e3101423845338a4a14ca8a4c241229137661ee8dd8a17714b485d5137852644da890c3db224144ae12b912aa20f14bc883512387ba448a880c255220145b611f90f2a03f1bfc80f50e18c3a4382864c3ff21913b7e1ea8ede8e1f1004387502b8a5a40aa847c519211d1dae026876a85ef0f8417b42fd87c20bf2131c25504c5099612a8264855f096415742b384b20aca158c259056113d629684f4888b1024222508584b642121a7c3df069d0d4e1ef835286ab0f7c1aa43a587ba0e921cfc3dd073d0e761ee839c851b095c146428984ae0a22147c257051d0ad612c82b4a0fb02c483e432384b60c8a193c25b064d120e2058482850f095c14344c18a5e130225fc52f097d12f629784bc869b0f7c1a6435187be0d42844c3dd21110cae12d832a864b096c192432984b60ca215bc259056d109e2038426897314bc25c44bb8a5e12ea1fac3db07e90fde1ed83f687e70f6c1f944fd8a5a13f227cc52d09f113de29684f689f714b427d514f880e453a8a5c36b229544f626c913ca22f096488b50f9848a43e2862c52f2189080612d8200a1a30f7c868473381f60c643998122a2d705b48b4c7f90e7b210c39e5167825e06423a8c7510419459601f8414a2c7048c87e8414a2c303f4209515f8f0e1f663ff87d88f0b210c3c2515d8eca0c628adc4dd032909a614382890026152c13451598c4e10548abc7ab1071455612283f8a2a7091c1fc51518e6e20e2388c0670e210bce37482f30455453e0398599084d453606d80d90055452e1ef863f028e0d428a4c5250dfe14ca8a3ced71fae072473d513d829244f28a2c2351002074c3a6c7a10e9944ee120913a9bb70c2c18689d09bb31a141cf45378a4a14da6e7c3df028e0d32420c843108136fe6ec8dcf039a073c6df4dcf9bb607246e74dd99bb237240e58e10a287019c0228094a2831de43d1513f8d9e1b5c35a441387fe00fc09090fd08252d4e205849295172d4c54883a9151544f62978645084612fa89dc5250dfe14cc813908687430f741d05139841e08640c75137808e44d60338094a267085c112818ea263449c121821903f544be894912aa25b007c04a512b80ce0a32894c5970b261ba218cc2530631449e121818e96a70ebc1da8b52a24b0b5416f8e32a2471a141d051218e060fda88fc58500b2)) (q (ReplayFast.packedGroup 6 0x1b4490b52258e9a07528e7c74b0f2121560cf867710aa07528bed1cf03a51b162ec830f0de245b48be87fb0d8a42aa911c7fb1056215e1818856a44315ac20a521f80ae161c8b7521d809242da90dc0c303a9486602480ca900b429c402521584f20bdc17a86df242945d623184610b0a45d421f521784f20bec90ac22106a5484e23990c48347068c1c552118e4e1eb2907c5a5241b429c3d24b4780ee2d1a905c04522e200aa904d1710129421e1da9086a40f119424952038f2a068433a820d093e13c28ccc2412331480602391fd8af642728dfc7e50fed421e84381d50e961e728dcc0d101dd46568ca8414a36717948d6c0d1224945a610983f8a2371f4c3fa85369687067c5a14b4b834e06a40154b4784da0a825a1c3b323592cf63968754964720943004b158356446a4f7c1a7025607ea0b8c53722d205c2398c5e7019e1f243e187310eea20944f74aef8bce033c3fa87fb219a1cb441589efa1f64804077415b82b627bc1878b4692530a9c7c149258c821ba2319c5eb08c1185e30b86e887d317ac174415b96862d1c1f48633124a2d2c29086fb13de2bbc0ad8b2b0bca03449039124924b056c2ec892508a6112c22a90031fb614041d88b3d162a06b48d9492582b639bc73f83b7076211445918b151063091488c43e993de2bbc4188b47168618cc0ad8929124a02ec1f48b4b21f2148459181ff20e646fc9018b1503561a141d0911b02160aac90391b905b21af422485df09f62cf4099909d00563c2c2728f0d04021ae414191fca3731bec8d1879b105646e2903c5cf0d79480e37d815b07020ea48d1879b1056480c88b91b9240b02ec8d5520385f23e0c2f19201859618028dfd19905be0b648018f110bbe2cd6026909c87d302ec5a18b470df627bc5778633237e2c8c1db83e9166a46628dfcb470bb22d0c37d863302b609141fc86cd237d47fe2d290a70eb947f636882fa966b2cd48fdc79d23b71ff429b51758f821d5a577c23f168520c65778b4713de033c3198b430df6476c591883101de463c8ea8729219a0b2487d4831a3b62c8c37d85e722ea18044128831219a1e7c87d82c7234545d616f82cb2346433c87d4b3582b613fc83b84c322ea14041078243167a29242638b3508e613e436b84bca3b71bec87c8b4b23b602ec2ec918ea3b743e45a5824522ea45b43fd882b10ad45d60ad84ff0a0245d40fe518f819e179c892518787721bcc84350bb819e0c140774b0d8dbe0bf255ec507150f1bc429a4633950e18cc55e472b8e06454a319cb4313de2c3459183b513de2d1c1888b430dfe08c48ed91af09fe1e743cd87c7105618cc05d872a961b056c8c3820f048e29248fd8b4b0e060fd41b08b47161a04e41eb815b0a362cac8c781a1033e2cf458a90bb0402448a8c7c0d10bca149411887550e321f143fa846122da10cc281918ea3f747945a351f98db20e8a8f2c3bb23c946ee0cf91ad8cee0e328c3c5250462056c1fc83f30d9a1c0c1b68361168e2d2c5248b0d0a0e0f5c09c916d0fea1f0c59585e501a21c64230819b0342067c2198b3d162a13f410083a0a2f7171415850ad8a5e42b2493c6370a91248e0968127005511ee40487d50959056e4f783a7168e2d0c0ad847b07862c8c120830d235e1e743978923017645ec077492382b611ec1e18b23074e2d1c5a18241061a46bc3ce879b10561f1c8cc84ff0c651ede8c3860088f72d2c5a38b43074e27bc11f847b16460c448d7879b105646ea319c9ef168e2d0c37d8b2b0bca034423091ad0c0111ee0ad8abd074e24a4492892712460ef41228b150bb20c3c33b918b15de45f427f8501167a06b48f6847b23c20fec5248361161a2cac09c83d5061e08fc37d85250bca03448928601018202f441788250e5e1f1c106880701e2118c0d186350c6601e400887b7084147de29b916902dd11ee36686d109f613e488b847b229a0be28f6c0c9026607e28bec6fb22fa45b28efc0c323d91f8617a82fb0bde0ad20adcb4313de2d1c54380c304620e9c18786fb02b62c8c395d17b23a5056e8ef8a87074e1cac2818b3d0d0613fc18787e101862af41df91e1162a29241ea819f02b547d62bc91f3808247c6206825f232b1d8c3d6415b84624654595807b02b547be84b8536a3db0c3c06782a701de43ec8f5d0cd0e511f868ef87030fc147a68498352a3cf035c23151e58a0e1caa8efcb4b150e2d0c8ef8b46a3c71a3427e51e1848e0db41fd51df8a0e0e9c4f7872b846a0c3c061916d0e561fec10391dd8e5a03ba8edc311233147660a38350a32f17948cb51d7802e0c9a8eac305019e474e84391a701dd0c8634481af06420e928d8c5e7060e46c48c68600a3a306dc27d51cf8e8e1d4242ac6a70e9b1d3442a51cd8a3a12328e5c31d06994726033828aa38f0acc1d251c5a2fa14d28e1c41700ee10c28e0c57b04c946fe4f78b2b047e03442f28601105e1ff43e3853508c213fc2808433167a466e0d684fa8fc30e9c5438b2323621e74397823513de2cac06880c301dd1cae11a919a82b708d437d852501a2179407787290e561cb43e187190e8e1fec23181d10a6e056c07b84a309a2048439c87e0a37b090c09781f8a3772d2c37785d9237318042f28b2aa33f17948cf8460a31719dc42b85e7054e2094866878b23160ba28dbd0cd05d146d60db91b38d1a) (ReplayFast.packedGroup 6 0x1eb43d28723214e01fc2d193330bf61154650533799e64cdc603533b83de486299cc041006a2f1299bc2b925d2334a99ac64d0c4d4cce63a80e718054cc601a932f882a436403f532d8b0a00d41ef83db0f5a1e9439190a7262a444c995c1570c9a28e2991d2eb1a9a161467993250b4617ec99153298daa1b8c02c931500fe19a40ab83e107b60c2c1808a3515f54c466938ce9182a01649885327857a2eea5ecd3210daa1b8c3348bd902b54c2696f88149a7334e4693858526114ba61ee83df07c20ac497482aea64b4c942ba8d64a64b159c2b593239ad632ac6698cf325c60af460d532185260a1a98fd31f0ada15ac643531f9aca15e464e531d8f0a1d3a3ebc7c50fad4c6e0828708a6330c24927876f0b194c5e9758c8b25a2197c2178c92a5834b04557530d80824c3412f531580b202025ecc65917b14c4e32c815aa623039c03f52d582ae4b52987c295050d4c363ae90a725a14c2e05682b6a613439c6744be5a5d60f7c1f0857f0b0a0a3c0338be4a60f1eb43b18716a60b173405b82b6a6071f64405530180661c5a428d2cb10a1201640285a4a5ff16c440152fd8b7610f2872c29121c9476e8ed8786a5f703ec977915110b14be62658b7ca5ef03f4304846ea5df15a497751ff8ada47fc38b52f5898e2e2a504c4c909962822506ca0d1362131c50952f387be0f6c1ba4d35993a0a4469a52f18a56035c10650bf81f642fa977c60b19714bb638a8760a5d70f7c1f0859900e60a3a974c555003a0a3a973c1690101106e2c2841a9997029c2dd843e9973195c3134af38f0e1d040b64a3587be0f841ed8af306ba28d2195c3dd07be045c30e832a8eeb1dd44104cb587ba0f8496b4cab87ba0f848bd4ca786b60d6409091510c4d310e0f783c4980f329c6218ccb180e32d416a8caa980f329c6218cb9180e1b741ee86d507b60f140fa86b4980f32ac6218ccb05ae301a972cb21060a2bb265cc3dd07b60f1a635c51d03f1310e1ee83db25ca0f1c9728cb918d64b8c6038c4307ba085410e83db196a07dc0e492daa5cb32e463592e3180e310c96e8cb50392085410e81f707b64b9453d52dda5c60f7410a821d07b61acc96e52e5997231ac97183dd042a087465a83b503ee0ea453c52e38af609aa653ccb918d6013465391fd1995329e65383dd0dba1b541ed85cf25c632d435b86a1164a2a241d58b16a5c7329c1ee83db0789331e41b8caf8c1618a2653c3df07ba49146578cb918d6013436e86d507c20f6c84e854d0af60ac46658ca7198e07cc35a83c6998f173c36e83dd0daa32d435b86a107062c5a65cccc70ada32e4970c041232b465438b52df8f56105296ec1f907894b6e53d8a79075a2a2296cc65702b54b5e05682aea17f048485f8716a5ab19341bc52d38b0a016421052d18b0a444a967c613020a11ba966ca451486140452552cb906e1d7a1e4c69103760f22964c3dd07be0c94191854f002e099a963c60b0c4d4b163028626a58720dc313515fa2be12b2960ca2706b22aca95fc35b15650a1e1ef83e100ce0a1a927c5e7249d4a6e264929aa57b1e0c3cb52bb8dfa08f418891d2a573096412b82f68c2f186c30b52b78cee1a9a915c5fb245610c2319c0d70c654ad60a48190a49708fc068924b0a6d4ace12383f2a563015c01a808121b2103a957c13b0dee4ab611d92ab82da1cf43fc8536a55306dc34684f8a54f469c1f5438b833e19dc1c552a58c8e0d52951c6f10a0214d2836c6d120da0bea8dcc23f23714a8631a814106754a7e1b79296a53b0bec3f086d121114a6e09d862f09554a662ff882b0d954a5e38283fa90ab0ecc42a4f97815a09647cb50cb846a068428190cb0a6504561ae8114a52b0d7409c863106754a4e94982dd05ae3c4a949ce7d05a23912948d2911cda0b4471b529185ba0b5c782528f9d260b3c793528d9e9640141678eb4a517195c32d9036a0f717648e24eb3a0f63acc16e82d11cf13ace7ff82cf1d654a262f28806a50f054c26051f7847647da942c50114494a0e33a91c4a50308ec0b74115827249ea088c115022208aa93fc473097149f60fe911903520ad293dc6f70476132c8fb527987ba06ac11550f783560e8a0a1c243028643da93bc51d23da491c015527584f20bf2939c575082a455c3115271858631d2937cf071cde0b0c7c15239828248e2936c1e50f75468e15383a90cfa06948d18799871a1e343cc526b815a49a2907d20f082949a62e282b2a19f433c1744b1587822c52933c2412345499629086baa4c706ac8914b23900e2c8a930c54d0af600542228458a4bf0344118925d957a496e84b80eea4b33b5c0f78e7aa3671bec11f91b28507036c14182fa967b04a4098802a8e932cf4077416b8086032a070c19f07aa08c43a481d101c2039c3a7873d02d51d263a487450e7a1c64071816aa4af015c13a525585ea08841aa52538b960ad2928c6750d4d493e1848600a39f473c0e9524d82960d32925c46124931f143fd5247834e04ac0fc524582160c8a921c153097d49062418494a38b1bc48e2523f85f609ec141837aa47b453417d523b8816102427b50f589ba064a0a1c51d043205140a191bd23da43d291cc635067148de3fa8534a46b110c0da84faa467007c09a52318dde08c42ec922f81864492916c7530f9148ae03b80f0a4530d841fd92278d9e))) (q (q (ReplayFast.packedGroup 6 0xc3c1868d6506da272a6b2c52f13f528de2978a29146e327c6848d65059e30da6b2c2d108aa36f251bcd090dca08a4297829105f628dc1818a5a9abf1eb43918d65262934e66af8c2f186e195c69c51958a5e14b430286091856354e08684829a7315ac69c88150f56354c20a50e58996428e2648b30982714bc29680f501fa03ec6158c130c3a120a6afcd5f186d36e608591088797182c07d84150f461eb43d487790e720f2a6c1c40b21c135f62bd91a09777168c5dd807e9abf354c2b584150f4a429c69c86550b9e357c2178bbd1aca10a46114d658f4a429c3d687230f461ebc2c28c3f00b2168c03f85e5061e08dc8d64d5f8ad610543d687231abe10bc5de4d5f8a5e4c549588d599846453c6044d53808200fc6028c011a9b15ec59a4d398ad614bc9688c23229e426c6044d358c2219dc18d4d27848e0dc41fd4d2384ae095414d4a1f943e4a145104d1386ce0d4a67cd20d0b4528265048a0c997315a465c4cd780c209ca653c38f222d3286237800b084131e60e490c698df1a0c27a409b81361c220bdc18b02f608aa628c58700ae09ca61cc09f187130fe2c28059083d30e62d7843c986b0cf41464c198b0e495a60ac5850b491c36851870c97ef0cf41934bf18c924a1a3b3d18308290f2e41b831b0e3e0ecc31443c9879647d41e583ab1a26306c628876701f6182c1e447679a2609a46288767065e348c01e8d3d17ee097c2b98d6b17e20b046694bf79a26314407d803d07be0f6c3b0875f0e6e20dc090815706f215dc30593348ecf00f407d826917ee1d9a572c5770c16097c18c87790eb51d9e572875b04be14f429c83190ece09c2572d09f0ef22b925fbccb517ed0f2601e857704be0f741ed87610ebe1cdc41b8123079218a2605c57925c10416082861308e1300e0b1808097770c241394ae78af2010420a4a75979a444a1e5c3dd0796320c1d58c79180632d4637838304d20f8453a8ae68f030c6c3c0875887970eac63c8c8718060f741ed83cb188630fa1e5c0fb177620e430583ca97771cdc1ee83db0e3e06ec1e243cb8aea00fc1ee83db0c521a445dd83ca80b7093c050805b0021301e20a90d901011c6e38d87ac97fb4b7c3b44ae584e2150c18c43ab980e2b941d58c02977706ec8b143ab86560f741ef8323248a0c9401183ab07ba0f6c1e281f509290eae1ee855b07c20adc637826919060eac53ac2e318e90eae1ee83e107b62b9c5748495075a0eac578851f14e92b961ee83df06460c942a7855b07c2008c15b860501ea31f466b826917762ff41358c1b1816303c171803f07be0f841ed8ae5194e2ba25fec26b17f92eee1ee83df06460c942a7855b07c2008c15b86052592306466b8bbb04d6306a5ddc26b07fe09a41278c1518160a5c2d88bbb186a213c2c391789833328460c8c3907ba0f7c192854f04d530661ff8c7d04d232ac9718c0b183230549648297177630d46078057109e161c17187a3213e09ca60cc3dd07b6306496e83c6983332ac605826907c20f6c60c8c0f05c60f945744cdd82c2104a66bcc070aea15bc6438ca198364b8c6b54c078aee47cc6034c9da30611ba645c0572661301e6038d6498fb0f741ef9244984319643134c07a5c20cac6ac8405183609a42c3824f07ba0f7c1f08323248a0c940118c510c0a156c01e82b70e2e334c3ad88030b6216ec6b5844f1aa52fde66982e319e52fc61ee83e10b8a4c2a5ecc09f0b762f625f2c09f17b3139421f4bbf8cbe16921bec56d232909a65ec8bbf04d20df42b684150f5a1d8c5ec82690e2e0df25ecc26900822efe99b826886fb301c683826905720df2390c2ff23450df69748cdc84d3301c5f282690e4209a45fb8c2106fa00d401f8bf1177e301c3b58bd886fb35942258c0725d6354c6a6837d0b5e16142298d5f19e6159c2fd85a31022437434f85da98432fdc1349339190d2fde6038be5a642321c603932118ea0df464e85fb0ace0f7c1f08067051e15fc5efc5a3179b2054392c7ab08190df6134837d19421154134837d180600ec643437d980e4c841be87218e4200d40178c1a8e432f7c01d8bba86fb301c990837d006a00fc5f88bf7177e15ec8728bd886fb11546b54269980e4bac1be8269190e4c841488cf317be35346b293231a46205439093288e171c94385807e978b16142d1426986fa09a46434a358ef610f2134cc0704ae0f841ef826886fb301c1be9321263e327420a87a5214e4c84987931718f90df66038bc5264a0df45f88bd317ca10543d290a70b4617ec5fb8cab08aa4c9c5e6437d978a322c603932510864bac51a8cf9265a4c9442187ad0e464c540ab805900fe1e94853837c946b2f146458c07264a210c3d290a70f5a1c8c9758a351a4e308466b4d27a5d2301a610cc0725d60f7c1f083db1842168c2d4857f05120a3c14880511a4e4cac0404c21980e4bac2fd8d8308aa0af46104a35978a322c99288430f4a429c3d6872300b21614968931500fe168c0ab8309062228d41be4c8b980e4c9442187ad0e464bac6be8d0725d2337402c807f01ce30d422a82bf1b710df66458c07264a210c3d290a725d60f7c1ed931105220df432692d11a0e039c61a4c8b980e4c9412b83df07c211546458d3504d1322e97583df07b64b4469c82910c9a0df25e2cc0725d64c7c64e8c8b18ea2f142c280591086) (ReplayFast.packedGroup 6 0x14cc30486270a661e4c08d8465000e125427f80030c1215d420a87a30f9603f423784c91b5218bc09d87a9106e1eb439c90b1176e148c8638629045e19d437680a30cc205842178bf481470684422883f0f2a083440384f30146117c2d9843c8f2714cc30480070aea10543d48837000614bc63287e70c521e4c6d9848b21ca36a23f3cc650a6618240038575082a1ea441b87a30f960ffc0018bb70da6148c37086230f2636cc9428dbd0d4235240f9848b1b52199c3f380f5021611bc68f813b098e094c5bd8aa101a608bc0d0917c8fcf000c0ab81352212012464f82dd186d1e4e272869f1b2a36f48d1844f19be28fc61b4533800e15d420a87a9106e1e8c3bc87ad00062edc29785230a5a367c20590e11a3e182c06a8c65090e36a431380030992132c6b240d58c161ce42ba83ff0e3e03ec3148627045e068469a831b0632141427883b302721f9c3f587850f261d4c94a805b2375001e2ba84150f5220dc3d687390f461de41ff8003176e14bc29680071b3e102c8708d1f04a6182c2998db301aa121c632871f01f6189c11781bf0632194428386288ca314bc291852d16fa2ddc0a0929b01a61f543a740d580061b4c29786e10a5a36a433380d525ea2e0206ac52f0a5a0352299c52f0a5a102c8708d1f0c161ea441b8575000612146d4862701ab132497c40078aea10543d488370f461f2c001860908da11c407e8c65000e36cc29980d50c461324328453380061b4c37083570cd214cc2638651891636a2299c52d1716122c32d8da881ab000c2968b39027608ec26386f122d614ca003c575082a1ea441b8609000e36f42ba84150f461f2c304847101fa31943d687631a9a4b22003c5751ecd000e06a8d9516fe16bc6b480071b6619446cf84e500061824238800d000a10fc4e5c7b921e1000e2d787cf0fa21ef43d4843f000643c2328cb7f1ad214bc296840b21c2347c3288c65007e03ec53190f08ca314bc29680071b662dfc6b485710ca204a424186050d3e15fe966840c800f03546ca8007013e114c61b4007800e31946848d69007e4b843d687390a5e14b420590e1250e347a003c0d51b2a2dfc2d78d6925c21e8c858843f0ae2100c4e586d30dc212242458d9f1b52199c234846709362cac6c08007006a200c5fa857f00d301a487652e196fe35a496fc57108194b763d1840c823b1ce408e52cd8e261ea25bfcb7f186e36f46b4857525c6327c02084150f5a1d8c6de8b7f186e4b8c964c25f193d4a1e07d812096ff36f45bf928588a236ca595c52f1396126c6c0914f1992093c3e5860901aa3654201865108e21c24028805721da2fd42bf8183100634dc21a865b16552dfe5bf803b1ad12dfe297852d16fe4a146cf810d250e120a942c4ff0ca211948d6c4dd09192dfe6328d69039620f48648d1f0f5a28ec39c8d9f01fa047206ac52f0a5a468c66f80d51b3e2dfc632810d0906156c22280af186e0b2c2248dbc96ff2dfc61b852f0a5a102406a8d9f21c2347c8d68dbd089a35a441e8db2a35b468c66f8b7f059630da5bfc52f0a5a102406a8d9f21c2347c07d844f1b7a35a42b8841281ab03542258c3694b3007443140d581aa31945bf8dbd14b2468e29690cf816e17342224b7f8a5a170c22280b719be28fe1618b7e81ab03f401b8a3f1b7a11346b48db30396035239ac7350f52103a51fca3f006e03f4202811d0e6a1ea42088d68947f072c2238db28ca3194451f8da909161214684cc65219e35a2531c7ad0e720482252c4a7094a117422d912e94bb00740654a3f8986272c36986e11ad228fc3338575148a131445d840d0f5220dc313852f0a5a119c3058d9f21c2347a52cc2cb19bd035608e87350f524322069c0d301aa1c2252aca55098a296251fc52d14ba272c36986e11b52199c8d14799871e0f1a328cdb30ca2298a39bca3b092919463288db30db61b4c10b821f0f32319439b8c9f0d6a47049718297186e07e46848bf50396039c4d14737a35a4a141e181bb0f32319401e86911b66272c5db86db0da61ad42bb8a45024a28f439b86ff107228fc317862aa50b36cc2968a451486140c50d4a3b8a5e14b46c147998f3236cc36d86d30a5a1ad451d8c370092113c09a8d95021a367c2728a4294774a1436d86d314754a661aa83788f331b6c3698799193e28ee6a686b48f3346b40f78c3707860f041d3865106ae14b45228a43147628f40d2867d0dfe0904161879907cd4a1e2a78b35250b327c1678d08a35b1b6c36986b8a3471314530515187f20de287ac1211493454431446518db61b4c87a86b90d6a1b843348d371b662edc5248651148a1bdc51fc5cf0a4614b45218a3f0a06286c1e08a3b148e19f42f29298a1eb36cc531c52d2599287e50f90f514ba141c53150f58a06141453349cb939614bc52050cf9b3e03f4597c5750825272e4e58451165e30dc6de82d71a110fa606b83e8965f114c4e5c9cb165e089410b90f4965f36cc0978d650a5e14b4597850314fd35962978b3096ff353464f4b61a1fa0472267c4cf15331f743d24a3781ae17ac86749cb946e14bc68489cb17060c34568836d16c1272e68486db0da614bc29689cb16fe2a6422a84531b7a36cc1688501193e2e1c8ce826a953314bc2968b7f042e087c61b82cf05ae327c6de8d4d08a207e46d985031531272e51b852f1a12)) (q (ReplayFast.packedGroup 6 0x429c31185d90b5110d66c3914f199910662e282b486fb161c2c281c798da453c646413f801a114463482d7189504f6384846b1005003605d80030a5e085c10f8523001a318c62b8b9d03f2100c04f856918a600ec20a87a30f5a1e9484f90b10e461c9c8538497098603fc1be843f0a8e16cc2db813f18aa453c2168c451786015c33d87092226020413a813d0c9e196432a874302d904fe6318c530ad200ec20a87a32162027c05d8217043e07e4261837d087e16dc2d98547087603fc3d7840308ba071c09f842100b210bc5e1413f8ad200ec20a87a3083204fc38441c788ca125209fc13f01fe15a401d84150f4a429c3d487f1173a14bc291852d18b2102c8708c4d0202071c3179112838f12ac3ed87d50ea620240e385310a150df607f8569007610543d488370f461ebc2018b9d0a5e148c29684e509d2316420590e1189a094c30592c70c9e195440185b3086a202c3ec837d095212ac02f841e86fb14bc5b98503152503fe29785870b0a31148a78c54801f196432b8d30801b129c05d80030e2e121c00783ff0ad600ec00680ff1b12182420a87a306fa200c126847b191d0df629785870b0a32fc8a78d7281ff00ec001856b07fe121c2978523013e17a45d7837d109e03fc3d187ad0f4a1ebc84f90b10e461c9c853843f087a19ec27484e71aea453c660858700ae306413992b10b4a168c31885e7027219545bd44e78b0a016422d84e7084117a601d8be50b7b1ee420a437d890e16f2006c4a70e2e003c00184870a8200346c4809f0b6616dc1be85bd885e2faa1bec48706fa039c67f44e78b4a0204327865526064a6a1bec0ff007615ac20a87ad0e4e19ec3d290a7175e148c06281c122264cc4327865500aa44ba07fc56b00a61f3a006c545094e1c5c007803b000615ac29184150f461eb43d787cb0e4e0df45d687c117d2139c238800d001603fc08185bd0bd219ec3e687cf81be4cc23e6d22d08c119ee01d81c701ca03122decc3f0f9d139e5d6803b0ad610543d290a70f46427c3d785410a5e148c33d84e70b7a30fc6b9914f197e015c60c82732562169499885a30c62179c09c865501be039489745bd8cf600ec2b584150f461f2c3d787ad0a8e0ffc52a84690f9a034c04e85bc94ab1a6c3e7c4291ae51f3629784690d2a00446b98057229e32fa2dec0bb0b791f0621787168b7b17a422c85cf0b791d0e3a188208d3715142a08ca08d2b11a420c870886fb129c38b800f0076000c1be8717085e129c38b800f0076000c2b584150f461f2c3d290a70a82169426180030caa193c2a280bb08f62e7c34a8bc888f7353422c400f890e130c0018d571ab615a4304847b085e1ef400785af0d362952007c4e508062f943df87c10fa21d5c00784708f7b14bc2c385850e1732ec8a78d508d37148c5d485b30006193c32a85b70d9620ac2d78541007218242b48be30d2a1f3485385a3059e180234ac5b30a4616dc40587d90ffa139404f852d08da11c4005813f020612b434a8537094a2dda34ac1c701ca1c2c062447b890e356c30480030ad22ea426185230f7a3224126847b0a82189c854883488f71394304856908062f943df87c1106e1f443ab862308da11c42c085830b0a1a5434d813f08f51ef604f856909ca18242018ba90a461ef42368471001e04fc5308be50f7e1f0441b87570c4616042c185850d2a1a6c23d47bd8f9e1ef421f8a618b5e35346b74a559ade28fe6a68c888e2f129c00186d30dc2199c38b8d571aba195c52a8bb7197628fc65d8d5d044a14bc370852d17022e2c4c5848d098e43845308d1506aa060c5a8832f1a4928fe2c3824f0cae15a420184e51ab61fac51f860510092ede6ae86570ad2100c297852d229e35442c28bb709ca356c20590e10fd6345451f860504a620125dbc2250a5e1b842968b811716262c24684c721c21fac53085570306024c1a8912a96f713ac274912e94ab000c2978a5519762cae8a7843094ab357432b85690b0e16944098837091a4b143f54717800615ac01d84150f461eb43d2909f0e461d8c8538a550cb2195c32a8d3116f6161c38b8bed00ae30641398bed0076000c2b580bb0b4602049988139046e05b407384590bce2caa38bcb7f0e2e325a5bfc045052e098a5bdccc31a020b3c3b58c9694ab00ec2b584150f4a429c52a911296eb14bc661914f1aed298e2188183052a450a52ac56b0a8600ec8ac4a3f8a5e10d45bd8b750a06131c54b812f14a91fae297852d1aa5129e00185690fd628fc6b184150f4a429c2538d9d090e369432b9112894f1194246842f000628fc232848d1ac615a420a87a5214e298c32c8655098610a400185690fd636446b184150f4a429c2d18bef0f5a1c8c3d187af017635ec02c8c3f0842116c253933101020394073816d08b22cae39f85cf2155298e00187eb0ad2169251fc03b1ac521161678d048fd714bc2c385850fcf33148a78d7a8b7b11843e385bc8f27311c15e8c4a820b139408245338b8a1782279c10b0651117e3269112889f460c08240a3852e4682003c0610b1e107a001cd69000600fc63280071b52121c6cf8609007630dc0028575091636cc20687a30f521f2c41b847109ca36542278f671b79001e00186d30dc2130c33380071a6e196c0ad4007806a2fd40208c9f007630dc14b9100800715d420a87a9106e) (ReplayFast.packedGroup 6 0x3ec305915d25dd071632b8cc280d301a42b5870a80d3117c4be852f06fa453c38583ff00d2285c42787a9106e1eb43d1875b038e04fc01881c5066e331222fc46506fa1d6c0e3813f023610a4249437d8e160ffc0348a17109e1ea441b87ad0f461d6c0e3813f0f9a00c408d81c51af60cdc4be84930986184c1be8413197a0ffc0348a17109e1e94853875b038e04fc07f815702c21fac148833d08be0dea309c3ff109e1e8c3e5877919ba104c0ac8612866f14bc296840b21c212141be92ef16e9071639c87790e160ffc3e6811b160a14bc291852d09fe1254205846521c20cdc1be8253037f1c7c8ac84130c520c640df81c501aa141c32841c78a5e071a3adc069142e00cc2b6825f0eb625f42028069142e1d843d5884f0e151d6e297852d081643841be8a6100d2285c980875f106e00cc3e68ae50eba429c3ad87790c1615b458280ff0a5e148c3138629217e28fc32a864f252a34d48a7878519f620242fb85a294c301a450b852f0a5a102c870837d26021d7c41b860b0ada12a424386270cae2dd2520c3c10d7117a62d585af0bd232fa385c52f0e15184e309831908de4a8431a915e8f9b03f407d87cd12fa18741be4a3f80d2285c019856d04be1d843d58415197501a6215806914c23232034c42b00d11f36297852d01ea03f4241897c866f14bc29686090c162902034ccbd00d2152c14991a080d31b4c370806906fa28fc19b87ea80d301a43f586d30dc20cde32c866902b501a60348cbd0f821f342b48cbd0c160cdc3bf87ab22ca3542530c56d23e635423e6c00d027e1f346468cfb08aa0b446c34a3f80d22a4a3e7c48309251ef600f832686fb14bc51f40ff81fe1ef219bc32d067a345c07d831881ff298401f8aff06fa16142c387cf16ea03fc2c185810a72150c8ac8655066e10a465e4337807e10543d488370c5245641ab8b050a5e148c8a7829116a220243c28b711a2e0cdc19e8aae96e300fc20a87a30ef203ec18c929508252d46148852d0cea2ada582c52f1756453c5d04aff8a7247c2530c53914c12a96965825e8f9f130c3e74a93997a0a540338c3494c304fc8f9837c94ab1e9c86e85da948325f48708a3f9a2e453c658497d8a5e33048a78d7481ff161c2c287eb0a72150c4be80ff147e19648ac87bc947f00fc3de4a178a5e2f9c8a78bca92fb046c09f837d0b0e16143f585390a8619643de804122b11f3e2c285870da61b843e747eb8a5e34a48a78cb28f9f199c96c8b748f9b14bc6ac47c1852a44aa3dcd09f0e391e4e34885e086fb14bc1be4743815a0aca38bc00d08aa10d234dc52f0cf719ec8518a448cf713142658a408953003460084a908aa31a22f4c52d015e1112254c13f18820b44625413f827e114c09f800d00061b4c3708c01086a30f42b385e9184646542458667185e195c25485fb182117a621a8c3d000614bc8a78c090ace12246158405183e465496e8587049e159c40184a70b5e30348d18c268b7308fc84c44a98b0a122461584050a5e122c617849b0b3e25f440687af0f961a6c40144a784a2159c97f413f8db61b4c09f86b5094e04fc00684a90bd219ec38b86d3042e0fe42dc47178dca1b6c11486d3043e07bc13591010ed60bec1e783cd0a9a153c8f083612212421401191c68bd317a433dcc330d3e30f22f4c6d3042e19ec36982170bd119ee1fb85b88bd307bc1fd83ce8b7317a434f86a3187a16e46a545e9986636dc3508d470b7307bc1e744e7864e0e92254c4a7027e003436980030dc2139c33484a9262633aa254c2170da60fec25485fb1a7619641868b70895316e410b86d307f61b94114852d171e2e645b784a9001e0bfc2438b050bd2468c17c45b99b6e341469985fb0cb22e62273c04d0dca08a43b58b3504c60bec2b2854d0a9e0a5c3f584e71b6e34146628d6317de17ec02b8b0506024cc2273c2290dca0bec296867b0e2e139c25485fb187a112c2dc44a989522a9238bcd0f19ee32b467f83ff081a093c2c386090f461e9440190a70ba6168a33dc2290dca0bec33d8c111a1e07bc0638cf105660b24668467b8a5a139c2f491a3088a02bc61e82bf181917a6369821708b216e40f785fb07f2285c1858b6e8b73365c2728da089cf2e3c1818afe894f318c09f8c690d3e1b6c36986b518d2000c37282290da6085c62585fb142e0c2c1808b6f160a2b841fd829105f511ee2738aa4886b34e460f413f801a04fc9718c1e827f4b8c69c400d801a468c09f84350f2611ec6a68c7088f70af423d4435886a129c00645b5a41a444a298d1790821129e8d182cb05ae334221ac003086a15ac6b74435886a00ec6b7443580060034253843518d1142e3048626886b1e9485387a30a16368420291a319c2094421a8bb90a46182440185b50b7216942d186f50c9e1b2c41582bd0c01142e21a84871ade36bc2b5803b082a1e9432b90a8886b14bc2c385850869119e233916e89cf2e3c254c503172904fe167800d23460b0c668400d827e0b3c00644a7882a35ba006c00d027e114416e8d0e88d7042c09a413f827e11ac01d8a3f007635bc01d82d719ed11ae006813f000611ac25385691ade10543d290a70952122c6d744a98a5e195c88992d10b0e10d2253c451001911ee6a68c7688d7000c2b3800d027e122424582d719ee340467f84150cae18243d487a5106e)))) (q (q (q (ReplayFast.packedGroup 6 0x349e2658d129a3f1eec09a4d1781ce4cc25b7c325064e0ef45b747a1a292409c3d04d138dfe47ec3d04d0fa16601fa477c6d90da209e447784530d69342601d8cf98b0e32a2477c2ef0db21b9436886df078e0f3c0d581e911de0bca656c1ef026a2dbe01180ca91df23bc1d2481d8da21b7c40e4a0381ce23aa138c271195a2dbc36883f50db21adc67883f51405337e13c835297eb09e45fa4b6f96de15f2664c6310cc12dbe36c86d10d6e153c2a6856519920a4414b82d705aa0afc75090411ee2384c7cf803500ae02b45308cdf140633e45b7830b265d33e616a82d71d421a7c229905494070c3418785d91405332616b82d522023a82656c27120ae32b46648f4a99bf1b6436883f922aa0d8410780cb23ae0e82664c6d90da21adc13082d30576337c75a8fa9061a0c3c4f39155216d32b636c86d10d6e09c482b8cdf0da232b466445ff8ff620ac2ff4cbd9bb62b0a138ccbd04e21b442fd83f519e32c8418589ec997b09c436886d90d6e0fd465e8cdf19d70c3465fc30f13cd32f636f86d10cd24c4c80e4afb95f62db417f8b0295f70c341818afa99770bbc2f948ef821e0c9a475c0351067015c62887b900fd207e01f881b8c1643fa40ac5a3101a205484f87ab215e10522d0c60b01f60c6a138c5a104e20b5c16a82bf0afa15941488297103e114c40d481f9d2a393c65d8dc8903717ec2a68565089620cc40f8e0d207e40ec7ce869f0b5e02b42ed82b310360b8484f8c50903f17ec2a685651976383c65e8df10b5e02b42ed82b31036207c170909f0f5642bc87848339ed637a465f8f6d175e16bc52a42718b4215342b2827110b63cd415d8f3d1e0202b415982ef11dd09c61ab85650db21b4414882970d6e20cc1698cdf11d6114c13848eb9d52395c4758dd299bf2d241db83bb150a455459042718aca0d5c14b883305760b4c36c86d10d6e098414885fd061e0c0c66f827120be1a8c4f842718a9a15944758df3015a298413887258e4a1da2138c5870aa2152c36c86df132609c40288061065a00ac70c81af084e10a41d0814d040212f266fc5651bd63dd47bd86a3175e00d43d487a51abe20dc8538f7710be10a432b8f789067410c4198cbb1c29333667c84149977161c65d4cc5975e1c6c62848ef9dde0a7496e854d213e0aec78080ad05660b844c9842b00c23d02475c057006a2ebc3d187ad213e1c8c628830900fd1aee2c385a28b431aec2d0885b90b60b541698e4690b738e416b8f348b43330c2d082d505a6216c7548e2d14e2432472b87a3213e333462889931ba601842158eac8b43330c36c86d10d6e15946668cc50bf60b5c4778ae111d62ab48348e951c4e175417790c91c9e1e8c3d28587214e168466ec6211005331675190431dc641e48648a710f463dcc84f8cc4999b15342a582e10be5331662889931c2a0184659c42b209129c62a6854b19651aee2a686d90da2114c22586bb220233146568cc915c20eec5384cc9861e27541dd89b4998b1b6436886bb1e623cd42fd82bf1dee29846568ae114e214148e88ad6998701341314cc181f61d8265fc69f1edd1ef619e87bd186932f634f8e10997700d465bcbaf1777015c3d187ad0f4a427c39190a7177532ce177828b003a0aca658c2ef056132b66ed91551586272618789c8995315ac9074171847605c2650c0db247d327e184918e8e630c3c3984aef861e2bba646c23d23a530862b48c2098f3159c8734c6d8a024a0a634c5e7263131962b5930c98c74a4c9464c598dfa46c262bc3b12315217611e91d4850f0a1c42e4c55860221c23aec4c50eb9313601e825e989715ac8b24c47806e31e2622c03b082930de1ec92f0984f036c8364c238a3a47b2604c51b2339300611e90ba97eb051c689438b87660e2a5f3c233230d2af611a8abc88230ffc20847a18dfe1e825f2c11b027d2f2e296908e837f06fc6644bb9878e2ede1e781ab07492ebe2b58842975b19249214b9d8a2a2e725d5c63106712ea605680a905f12e8629a924908c52e7623981ad09f12e3e12191669703086410881f896a31b9c36f852f02a212fc036c06d04552c1607d870a9327161c13948b18c2e0ca2340c257080e166434048af915e22c42b1497f92fe131c4c94aff846a1bfc8434ae58bb21bbc3004a9381a217942314a61815a0ad251fc6d10db21ad250bc7010ccd25f63828d26909f09141fb418fa122063a41fc23f25451f4e11a81d48f9b20043cf901e8ec3182c18c475d8dee08ec88d929a8eb703ec20946c789e21b1c38c470b807a430412f45e9871e0d421bec7d3107d071637b90ca837f071466181bf09520034604813f18da121c660856d049a01a420080ff0c1232ec1be84150f46200c2f48717199906fe0df8ccd0e16114466241bf837e33040348cbb06fa15ac20a87a30e163314304875b197e1eb439c840101fe16bc25388031952094c65884530a3614746048c79196e0e3c1e6475b80d2100407f91a3089a32a42538ccc8e1706fc08d861389fe12520dfccbb038a330c03484010ad60df420a87a9106e1eb439c87a30ef214bc296840b21c232c412984650c262e842918485198a182c0df46518e3248da309c52f0a5a03f407d8cc11b0632c20e2c4c3197615ac1be84150f4a429c0e2445f8046005c06541c581fe0714889437d807e010409f8c6c866f) (ReplayFast.packedGroup 6 0xd3c0a7828a91df06cc159474f91de1d3a5a3c6f7168d471e10783f8a377136c24b51b18db21b448cec51f0d691d360d0874d24a146560248134a31f16fc2f0518b8a3a07fa8c3c25704b60d3a1c5c38b0766067c8e7517da2361fe28b7d0a308c5434e84890d2a2d711d425e44c18ac6052420584070981441e26c91068973102c20384b8a2cf147c24a515f84b6102c30e8562a2bb1b4436f84db0cdd45661b09229107709e441d4b479dfa2d1c08a5145882e43b288dc63502821b6436f87d50f0a446a895c61d0925439e26990e6a23712ac91c8465062a187a883c475220d43b626984750971439e23a90c4a1cb046c90350e18a2e13ea865c3c10d6d3e9e05882b29c273e9c709474d8e9a074a424c3b706be2122693c35f1a4d3e9e15c82d11f4d42060cf8d8896bb42045ae45198a32466a85dc4cb0dee14da6cfc15306a9097677f825d0da247844ef425d84ba367c52350ab828212aa6cfc30f1dfe367c36891e1134e097612e8d4993ae36f212ed0bb02ae3bfc1f1825d0af615948658b4113be2c2c85581391b66056c6a4927b123601dc15150cb85c242ec77f89df2156055c1878ad90e7943062288496a17f451429a50bb8a9a152c85d85f293af0c0c18789d6a177097477f857b13be0d8413c829a939f08ec11b89ce95a7131c569491b923627b2857d0af1c6e0ae472d50af859e0af477a50ab8da21b7c1b7866893c30c0c18789e0a1471ed45385099935e0c2c528508f859a0b4c7205087a01205ba3d0c50707721e822ffc23b0bfd41b608d8494a0bf04e48fb505584320d5281dc13917553dee37b8efc895b18bc2564efd847637aa77cc6fb0a6d386613c83789bd74a5426591da84bb154c12e4ddb9ab208aa66bcd0f17892e163dd815496df18c41ae86608bff1bec2ff8536831f154c2a8818e9587054c1a94aad9c3237ac538c58f19ad27fe08989fe8f731ee46284a5984660ee44244a0d8a3a46f24d2c1a1244a494248fcddb09f509c60f9845884bb097413848ef8f0a2eaa2f4d14f21aa0bd2138c6d104e2247c47789a51dfe0fec1088a0d14b22d7414d854d0a961b7c03382ef196217a41474a59941a15342b280431c1a29645568ac3085610bc77c8e130b0a197c53a4a0d8da20fec10891e10dbe011c149866906a629c456c842b085e19c425f8efd141a0c3c5b6cb9314d2131c5c24ad99ece0c3c6d94a718dbe1b441fd821106a60914107854f0a9a1b647068b6f074a30241e64a0196da0c341878a0094b33c9c15f8ef4945b07d41e749a591de247c3688a5913920fec12390e3138a2d74538883b05c201dc36886df134a28b456c8ac1022a2b7c217866e9dfb4a2c32b82d71d212966477891f04e21b444e4804307f6091c88587fe91df247c13886d111de3bfc1fd8211048e277c15086d10dbe0a8c3348a591dfa3dec6d982791b792c0e581830114293dee18783031ece09e44eb4f6782b6269c1ae89e494b315342a586e70dbe0bbc658838f14b20aca77fcceb19e13bf677e8e93057a3e6a77ec2d7057e396a477c91f04e223bc4ef82a10da20fec122820f0a9e15342a586d90546012c7068453147e0f341d28b6f04f217ca6d9c15b16160d7452349df9b3e2aea477c91f04e22724150854f0a9a152c47785f293b3277c186830f060627625aecb5d1b653bee15583c6979b2f345e24ac395863cf277ccefb057e3d026bac0ab1ae9383653083bd216d2db650a830b16d935a68468354997b3cf416b8e3a93a338f416b8f40923f247c6b2857c934b318c1878e0d0bf626945388d68938b274418783031389272665e830d13913b8e1de816a9acb0a5c8714ac3857e3be2555c5170d690bfe17f830d06062aaa556cd651e950bfe56182ff15593ab6039828a9c8f43640424e139e8e0afc77e4e0f89ba0de2706cc630bf636ce78082bd1c8d359615f8efe9a8f03646a346bf8b0e314435f85a296bb0b5c15f8e30969f1be411c8d64965304ec09c8b4e923f36cc4f682711b662aec5948431082e1b7c368866706162d748f0891f02b635265a084cb148d247e36886df0cce247a5aec30b0aa21b6436885e316ba2db45b484cb14a2050c60483ce965336cc4f68db31576136c18584c3123f159448dc3570da2178c48f8b2102b6246c5a08b2923c20d84292823f0dee03445238b0b249614dc70683d7027218c43fc87f50f0a1c644039295175604042db8d489c1b056c5a08b290dee08fc7064b5d86162da45ae8b6d047e034437b8e0d88c6492429b4d598436356417a4ddb836e06b41e649d193a20c045564dbd93da0c0457649ff87220ca24efd2e513fe0bfc4ef4db386ae1b446cf881d19d647841b08303061e1cf2419c51108e6123239ec9e5134e27ac0ad81390c62045437d84cb047614dc3fc873d0f0a21040b692950cc200c44194d738dce1b9421390d5003a35ca6d4c4cb0389367e18789c69b2b1bb46c4c631027244ba6c0c06700ca0d526bbc6f70476132c29b4a5d802629726bac1dd019532b60248cac9ae701c43f090df05e91ed63b487b50e1d344e1208d129ad33d2c7778587085610bc7a08f3d1e8e01844c98769213e1ed4406870f0992444a6b2d295257a0f9a6acc395016a1f826a8c3950569349e11c8d269a9318442c783890f01351e05682f49a77147424b4d3988ca1d7269bc3bf0651)) (q (ReplayFast.packedGroup 6 0x12fa000c0850002020a978d0c90fde1432977c5750e3e182c52452eb8b2a1ba2972d10503f14b867e4869f1f994b2e096812707c2453411581a91245019e95c802b229a019c17d42fd84ae0bf2964c23d23194b162048458961b2c341aa52bd8bd618cc08f82ea8eeb14ac1ec85eb0eea0baa957c5e108b14a862a585550bc1269611883bb01862692947c5c10bc14a3628f86bc9d5b146c35e4d6982a62eb48628ead1ad1335e0a3837e824b0fa4319811f8f8e1dca002c125000a047a5c4c0590bf6159c66b41cf8396073c7664a9f97122e542828a9ea50b00c420a52298ad63112390c2410e41315e1818c56a0ff2d7483f45938b8e164a8b5c57924511906320916a943b1bd450e503b86ba40ea8f3c5eb23cd32c62e38cb0a50700d420745198d061462883c641220d2b0e3248ac29d5b166475652638782498a5bdc52716f504f6202813c894b14ac25252038a4e480a34ac4010d291e061298780a4ab1314957510fa156443a921cfcd1cda0b747824c0b9f96302c78250838cb643b2678d19119e141fe83f925121060b0c73f5191a3220b7c16482db1c6146468c88e39058a39728c8c2dd2485462632b8ad295a305e41154a2b95b62b442648a2a8fdf1fbc3d3511b9c5e0b1c7744ad38aea00fc8c84a2f8df646243004a2995a628bc2628a2895a7132c5694cbba2361bf22c9c5931975494683f82c52105490e16582df1ded48fe2c885f2a35f114435c518da35e446e8c6911aa473029c97e522d85b20b047245191a322105245bc8b712f2131c4c752298ae215ac7a545738ada15cc2bc90609037010440d52258b0e47fa86dc57721b5483e30490fea40f3e241628ffea3f7182431451f79c06377c1628dec9dfb0bbc77e4e47908600d47234f7780b2015c7bb51f1807e43fa8ebce1520ae3cd48218feb806a4c1c5d746e79fd61b9a852cf131f1a0b1480250679f0a0b147844feba0ce3e3c1608f1488ff429423f46e79f063f6c1628f0688ff1b9c23f4cf19d463e841618f34970733c45c14c659fd63ff47f18c651e1d45f602c8e2ca2df39e478782c31f111bf637e83eaa28b196473e4cf199e20d7c8f8511b8dfa1802876cfc70cb23ff286fc6fb0f6d42ee12090ad8dfe14dc813926683a31d2c0e848ef9bb223bc89150ab880e10c2852c6e7047208cc5105079957a42945a14b83970622ea260d107098141a604982a096c7086411080b921212c060308274909b21345a14afd85460d0c14e4af981260a7257bc2410a6d282e0ad89e706be269a1adc9e702b60d6c4f249db95ee282c4ed49dd95f2277257bcaf706120c145b14af996020c4457c4af795ee0c4457e49dd93ba2842505c9fb060e282a580cb69060a2c0257cc30915f11f3e28887ce93bb277418389fc9413055c5044f9b821a12326b9c1fd091607da678d1f106b6229a5c1c96106b224fa5b6c3a306512a361a8829506a91be637c83e694b72db45468a5b14c92a3626584c91705296e2628a5a943b1bdc37c8b688f8315c464546e7848208d411d8a1c84ff008c194402180420074009827f212601d22f8c90902b60d7c452447f949e08bc546447d8da2097423f8cf10dce3e6c2f885ef1392091c1fc83fb06c606340bc81830f82376c17a80d91ae6010c0b581f523aa40ac2b1848f08fa45326b9c6d113920fe41fd8d6504ba2d748c786b3092d2d4605580a904551b9e23f8cf11f36137421884dd0da2272412383fb06c60fe42f886e7080e40bc6ac8d7316a24ad485680d9167a40ae476830f10e1376e37386e505de0bc46ed4b478dce1b945a38fa721bd3e6e67889c49dfb171c1594ec7816a08aa678ccf106160c344f64cf18da211fc8f08cbf0da211fc8f08cf09d6f102c246484d909a4ada716c56b2661297e0db8a5e90c3140c0d088609b7b14449544cc987f608441a849d79d6e0afc75e447f93ae11fc6de49d788fe275a5a3c5c705611f663ec879c8fc3007406d87e095832da41858a1088ff2b0423f8b4095970b441678e2c958311fc18789ea94bf1444815491b809642da3eac7d505aa0aec7cd47d59f220afc80e47d3a0f241a239ed291251d13b616882b91d8d081611a85350ff21fdc3c28747067608143e9447f82b61cf427691d70db21b442f186df0dee246c56089af149a295c185863114a20fec1fa820f042209141d38a2301862b2c8e8924b038a1fe42198a5f0faa13f4232847f2156296a565c4c3098a45ac52d4ac192361cf427691d713da2b645608b4716152b065608aca92371cf448d8cf08e7b332456c873d199333ac48dd15913bd13b60ad8efd06f245bc4f689df0dee45bc77e835723ae14942f186df047e246c5268a5707ae18c40688cc90986131452d90ed08ea105c25e8463174204dc10c87c90f8a13fc3a986cb205613b452f4cc981a21bdc2f186df23a21fe43fa911b0f86296c8a284629237132c11f83e30dee0d5c85d87f910822c2c6648569123545be77e83570e7b0c3c170873c9dfb277c8ac8efe9583132c37b82e10bc6474477e917d15813bf626586f723a2034456087f51dfa1f0c8b751f191560d7449951d784ba475c88891ed92420c3c43b51dba3b6224c185895ca3b70c34187887ea3af24741878874a3ab21cc18788f0a3a7096412b825b24a9474611f8536a39f155c2ad85f2a013402494d414f86a2) (ReplayFast.packedGroup 6 0x256c43383fd12aa1d74288895708d2119a8d3c88112be25444ad80d1047e03c439687fb25f245b426184ff1d6d45ae2618430a2c710242059336a1e70a9c8795107835a48ea879d1b923d60fa2873d06f22a943168478f2ea10f090c93c50818a3612521d9c3b310993d16283823523893b1e76388ec8b7f16fc2e086e89e4b132c09c835d25013b1e470831110e136f688885630b8a0be26d5cf2f059e3a726d3d25307de1ba26d2d3190231045e5d9811721892c2e5858a4706b22c822b9c2d110b506662b9916b0331367e10982f89b3b19647a24d998cb2418a515cba902d50d96382836488ef11dc6bd4a29945228aa5efc56b0b0e2f7a6cac0c70269364612e909c9b17457423e4d7b8c7a12f26a2c2fb04ba463a63ec5c518f9108e203842321ce158a68cc4070846441c2b14cd98ad6161c66647cf8f9e125a649c6571e4931f620c82b101620bea62dc03f22c51326264813b210e12b2621c093147930b611a85030a692efe26d866c8faf171453044ab8c5e132409d85e501a211843eb84aa8633182c18c484b874e212c166885a9097212c78a82d91cfd2ece3248d9e8b6b16d45d74b898b0e2efa53cc05725cd1ec60178b888efb09e417d476189c2306a34ac2210426023c098819081db469c076454982724c7481d43d186da4aca195c7052671087638183c324c9085611a850321e646fc2784085934e024c4e3405b976a0f4402d8d190656124a02dc05b1b56152405d83d1010a35146558cd907061a52042c3dd042a08741ed83c5010a0f1a34ac3d118b6152405d83dd042a08746a281f714f10f4602d8dab1a9a0f422a4c05b1b560f449718c2c87a30f442a48c2d070e0f222a4c05b1b5632ac66c82c319250f466498d4500b636ac1f083d1185a49ac1608cd887a30b64649438787ba0f6c621405b8ae20ffc1ee83e100b633649828d8b0b5e32d4616803b0822027c3d187ad0f5242c439c8837087e30e41c38c5b0f9616bc134824f17660f441378d190656366430480fd08de47ec27786951006189c090862f095a1a642c4930284df1de4127860b01f6200c384826f0ec10e1e134824f18fa346430588030b0e369a02dc05b0a9235ea02dc5b10ae22ecc13483d118b60e1c208805b1b2234621c3cc5b0b6215c45d9826907a20eac68c90c900b703ec305803f07fe093c3d187ad0f521de4401873900b620dc3b0831b0b121c7c09086270c52067c1c3822f1b2915261958d190c1616c42b883ff04d2093c1ee83db059630b46d38587094e15243d1877d082a1ec46218d449b230b2c1d54d7b9b3218246d3857107fe09a42c384a725b935ae534830f1361249629789249ac711cc6de4d3d8622463269ac5d9145d34ce13c837e988b12dc21342038af23112079c045265103b6076820301e534761eb81390ea5341606892ba829f0abc1588023029d33ce15780b11d8d0d961b2863f0cdd336e37d8aef25f1334e11891de829f15542ad8329029d326e32c8eb4970b2e141154c87a422031217ec25905f930ce31f83509837024c0ca470d8e1a09ca53cc1c914f12ed66798bb51ad630cc65a82d7183530ce5da8d6b19e60afc6694bb599e62ed465582bb19a52fbe011801502692ed66798d3d1956334c15c8c8707ba085410e83db1a9a0f1c1e292e30109211611c823d13591f9e26586f72619073e0e78e23039a39ba39bc40d22ae308218cc587065e1694406909f0ef209d4005831888b700ec207441f9ac6000c2b58845193604fc01f84150f5220dc20f8bef108a326c0018d651a09107e6b180030ad6211464d813f007e10543d18d9d07fe1f9c20f8d912346112c66d8c3304a3094404e8708883f358c001856b108a326c09f803f082a1eb439c8d63108a326c09f8be5083e1c7c39b8d1c883f1f9c9a087a9106e1e8c3bc87af108a326c09f8d9d000603fc6b1856b17ca2ed429184130c4e32e4314822f0caa369424a8429147635ec68e841f08b6117469a831921020c6a682cd332682308203ec0c300f92e260738b888fcf14bc02b80590fcd21166828844a687408c4164845908a30ca6dbcc4522ae47ea552c577154a47ea682c4551b6e0b446824d9d81fa03ec6ce53418c1618246cecd1d1476367291ac60908e1409e97c902725f906d628b9234836306d40d8533f8486064299ec1b70d1a0e8299cc371048e0fda0d8c1b100552dce292852b0a5220cc5b951e3836e478a99bc51318dd4cd628b84f48d0f1a1c3458562a65b012c06545bd807616f4996532ba65e4cac28453338a5614a42928b72a65b14ac293932c98531224614446d8a4e14a4304846c8a13149c292869f0a114cbe29585270b5e10e220dc52b0a52106a996c09f08754cae85887eca653043401553278f5e4b4a20ec05908394c9632f85a8a6471c0c1fa53218b5e10fa95ec02f00fd1d3e06b92bc81ef03e407b80fb0e9d4c7e1ef863f0dd141ae835828ea633102c23b914ca4a70e5c92953178c2e0c92988c54f0c95186630c86150dd1486e11883bb24354c3e34283a4a45f08c49174d31825604cc8a64d2f9a6234bc115530d8f3a1ff48e8530b8c7618e42b153078bca1802953c23d254d198631784c90cc14bfe31e84d50ccd4a9e95380f0a5fb0c4437e44ad8276132425652f98df6474297ac7010d69407e1af901e810b1acc0fc40838c7a))) (q (q (ReplayFast.packedGroup 6 0x157420581d3093638fc1da82c100f60acc73141d3804e15742038e3d05820ed483d8e608207040c0e982d9080e10242058f3f09363d0a0e9c1d30936101c10a82d91e6d085604f803b081e1e8c858843f0a8a43fa0e9c3bb0816074c16c8f3883a7027c01d840f0f461ea48588837087e14ec2a286228207101c205893f013e085401d840f0f461ea485887cb106e10fc990853b0a8a16cc2db810308a24132081c2350a5213fc24d849d08e234fc07e810303a61d1440386f10c450856203840b042908ce2888984842b40f424d90388407146c4cc405f80be24320eac40708163a5c24d8e9a80bf0684293833900fa13fc2b085510aba156428d81d5046a080c03d8909042a26044c188fd065619d437892a307b217ac06b88af0fea20045d087e30e32201c68e84f100be162c30686370f66108210ac4c7046a06841dc80d1042a0cac45e88a10de217ac1198ba0842b08d40d08901133623d44d083d90bd619d43f2849f04290ee644c832b10d5080e261820313060ee437f8235034242fc1fec11b16a5080e37f83d3046a0684293840708160ed41018233208e127c32842338d8e48da101c407127e117479591f5207107560d083fd080e26544bb8869133219d43aa83d304660ee449f85730e961e5490181d303aa13c422e803701fa3cac81c80d30f46080a2b9c3b90de61e744298be70d4e173c2b947e58a4e08343a8880b0fca23423aac6750342149c03d890911fe0cac1ec80d7116a04ec11787510eaa1f943e284f10936479a49fc4070812102c822849b20950ce603e84c3080e10242058bf1097212ec45581490c5a1b3c36b81370432084427e8b83114e0ce43c387830f2e24fc45d898b12da147446d822f034230dc480807b14b2146c4d0493f80fa101c2058bf1098622ac0a484b90d9e12ec1088b83127e132c702889f8a3a227a702c4c30292132c203840b0976102425c88ad04321b5c27e88b30c5a04dc45383390f061e5c3c38235034230dc37c88a0927f01f426184b90c5a101c2058bf11156052436784bb04222e0c09b88a706721e0c3cb87870812086436b84fd116a26144b3851d11aa08bc0d086f9186e23fa37cc07b076a1be2453c4c3080e102c0a488ab17e2229c49f84cb126d2e0e1ab8b8280fb13fc26191d503e601f4488c029003604d40a4891080fb0e9c2b080290812102c03e88c30652478c48a8e83034214a408d88770462439c0e987450d8e1c6424f8e049d070f4c1ec807b11f13816203840b01863aaa363c7e30a52126c25186c680fb00a400d840b201a3c6409a88c302ae060c741849b1e363a14702857900b201f2741c4071d0621da78cd00d080e403c24d8f19200e010432d920ea01f102c8e34e8381863a0a806c4070816403c24d900c8293101c2058148a3ab130c5a951c7a3ea3c6a732ce13240e3c3a3b3c7671cca0b3c7c4476785720b0c73c4105808215e43b38104a38b18fc1a751bf8cda056a8d3c1ab073923c647892f8a243154400d909c97070fdc5c150e781a2243283dc07b056541e699387a2a0df15c442149738bca25b2466c8cd17ce25ca580c58f16013fd638d8a708d6f1b5c35b493385ae02ec46ec5cf24a1234624e84f089b3234449988dc80f701ec26c8c6f8a3a230a4a6c3bd21cd23a61a2828c917f114483f4873848a4a7a26cc07b09b221ca43ec5250a56259a439c877018606ec013801b019608c427f85510aba1784439830f1cfe17644b980d101de1cb43fd916d133121ce0618409081625ac4cf83bb10e626248f1894d132219dc92f8f45057e41e2439c231034207543a387f7107e264226cc51b00f701ec45f889510e622444be886b0e0a08ec26c910721f242248aa888d113a21f41d3867d0a0241ea439c899112a2214439915910f223a444888990dea14ac43c83d70bca18c463788070fea35dc26e886a91d342ac474889098df15840148409081619cc27a888d0cfa19d443e889d064e2542474c0770126045443548bf80f622fc87c88e891eb23d44ca86fb133523d637a86f7132123a62a8855d0bc223a48ac82450816158424a88f500520c9c1fc906f0aa2009c2ae801b213a0ad4373830f124123d62a8855d081231ba474d10711d123c684b91b891d315442ae85e10812102c47888f511d247542ec8ff51ff213948014deb847e437a637c1ef255d2636122929692c309141e19120917f01ec45f80270036032a499c9331331136626d80290036102c26c48bf917e4b144afc5510aba17824adc6cd07f124ce281898c917f24cc4ad88bf01864754204840b1cea39ec73b84e51229256e204840b18dd255e2f290de926700a42a8855d00364b142f0870323c204d449949559efe39ac1618f0292a31c0c1df91c7224524ce205849491a3234428285071309234646a850111a105260a484ba915718f425c488183de1252433c2df05aa46e226cc135091d01ee4af8881061e01ea234c51b08b101ee4af895111020b848d3807700f6136c855407b92b61bec11f85e501a2101c4b0807b08ce255426285370f6e1fec396882b0c0613749154467880e102c0a484d9097501ee4b0895b0df608fc2f284070812102c4558d77099601e403d87f50ff61edc92587c30e5a20ac2e785af152646e430180bb013e16142b3845908ce12645f890a31bd624ca233c8ab12c2) (ReplayFast.packedGroup 6 0x178c06684610622030464689332319030612d88f725721b6412c825705ea086c1d2831101821572230c25b11ee4ae436c825904ae0bd410d83a5019a178c2db891d110621ec1d483d384820f4c44d830d0bb246321e9c30d04b609641d2887b07a61bec933879d0f2e1e6c3e3882b08c2180c219857321c2222a2c6c7ef081915ce292867d100e18b43298a17112d08e61d382fd0ab9030647b80c11a0a0e9c1d482fd120503062f282410df6095412b8259018208e42eb82df05ba0b2c9338ee90f3a1e6c39787c7105643ac549860321461314263911e847302ec1f188f704b6095412b8259231a32ec2c683a7075215cc11c82c705b213fc17e907320ee3bcc586832f125d18de05d87c7233d18d605d91b88b6f247437d825504ae18dc69185b715f222a22dbc8f725721b7c8e9893106ae18d412c825705ea088412a815706f20a7403b842b20be020c2db463790ea23dc95c86d123c2247411f88a304b2095c47b82f504264ae436883fb06ae4a7c31a825b0db2086c1d286df23a6088406685e30df6095414e8077085612fc31b838924f604ec49a4637927a25fc82f463584aa095c306c42f05390e266bb87f90f0a20043fa852507ae18c481d8d1d12060e2440345f1a61e0f122dbc9591152131c4a945b381a24a9a2c6c8f7074e0bf42c683a9128d16361208a2e8ae70e9c17e857311920ebc4a0457387520ed4463456192c60ec44a0455d8752250a17ec25b04b20e741cf821b0db20bf2101c23d0405156612a825920fd151612a82590a8a154471c82bd1ded154615c82cf1cb9151612a825924dd137e26f866c88cf0e74107895b073d06de0db84668a77136c36b8a1689fb0e841ce85cb0e850df6330837d095913c652385d9149513662d1840d0973150452a449b807e126a24fc6df0da2199a24ec63b0b35126e5b08414839f073c8a3446784b6096434683a488bb05840b28dfe803711748f691210035101e11f8c9e80fb1bfc03e405f861a0ea4856401b8036193402f840718c9117626d801a88171fa48f5858c88131b6435c43fd8c7e0d4a1c5c035180d0ce636b86b8865712c43254239a45a446a0e9c30b2371040e18786008037056c11c801b08ce13740e9407d8f9a2bda00dc07d0036134c19c407d820608e400d85610aa215742ac88af12f608ec37b8d770ff61cb441584090a3622244b2807d01a203bc9029306846715ac625858522f1040e11c801b12ee119c45a840708162fc449b835d0272458c4c2805f112208dc081873b02de01dc26990aa82072244119852702061e0c38c832b1756069418a9263129108e611c84dd00360ce6205851b091908e611c88a4865723540818891034208cc38c4239827608e400d916300be3a0c461891510ee246437b90e710c108e600d88a50472006c28f89190276017c20586f7047641b4955423986ae25842f8401b803624b210ac3bd234d071685783fc80f73e0478282c51f9900a611f8cda804f41e45d7401b842a006c48485f102b6229411c88490f3a1ff448c805f229214043d089150656230a00dc15b0aa2102c00d821500520e2c09a8495213a0ce428880270aba0f8c03d82b300be230c48a8919038a02ec45f43fd9f023c141618e6c8773178483f438b8aa2006c84e80270aba0f8c03d82b307160ee44af907e8773102c0fa888087170f8c03d8215071602ec0ad88a511f21bb443b8237019e0c0449085e70bb244921c5c5510036427419c80270aba0f8c03d82b312be33c219cc0270aba0e9c1db807b12120acc1d883bb120a230c87b86cd2111085610a80270aba0edc03d82b312120e9c2b0802907620eec48288c3035643dc1ce86cd064e0d8c427421586720e2c10a84dd16a50856013855d00f60acc2a8848b0bc208521c5c40b23590ce619c830b10ed0ce619c832b00be2464461850722750ce6205833909fe136409784948673017c89d891886571454883423381a2259a10ac05f22423992101c5e51a79017e02f84c31d6d017e229912100bd075654c840e82830dcc3b0405f8282017c2618407086201dc448896704060cac068823103aa01ec18891a917cd07560688233067248c2081c3d307b201ec47f405f8206017c18a84ff0986101c26284c7086201dc0ea823f22da08543fd88010e5a1e7c07880d1019e23ec28d851d119a01ea0a0c1030a52017c18a8991098a131c4cd88b90a361474288914b133e23644c4893b03420f5c0a08235157a22544b591810fe90ce618188fe846717944b3421586220c2403d8909114225f448041d5898e1314294886b1132452c28d851d0a2221e444e886f111a0f5c31a8675110a052637d85e50465040e2618103115605240ea8215113e132c195c51d11a9085628e88da83ab101c26184b90812102c25d82190dae13f445383d70c5a0524455851b03aa23d410a8995131626844cd89730a4a19d4119c80b0ffa30b210ac22f07ae132c1ae898512ce26444cc85270342179433a8d89100e035c3cb86f911fd075645a88bb116622b443e88bd0dee19d461688b925121fd203ec311061201f20e9d0ab01262392081c51d0206233a02fcc6f00be040c26289188207130c0dd840b1222124a03ec07b11f9017e19c84ff09861024205805f00fa25dc4ba823523c6144c4a2898307fa0e2a03ec05f00fa08cc08181d5004e)) (q (ReplayFast.packedGroup 6 0x149402f85e703360e9c1ec81b711060ee418391992176499c120918d0a021a5c261879d0f2e222c40387c70c5a479c20b84a124fe221a1dcc05f10fe1f8c4369223157906de060823f0de21bec02f85d9193e02ec34882550aa6157c12c83b88183017c37885e703360e9c4478309018206dc4ac89970bb24b220dbc0c1036e1bc40cd805f132e234c1de87cc818306dc0cd80c1111e1bc402f80cf0612179c0cd83a704aa09644ac92c912664aea3f1c19b00be0ef43f141b7911e1bc40db823100be033c18480c301de1ca486690fb00be0a9c4a347e98b4a4b5404041b78de206dc3f2805f019e066c1d380c32576265c0cd83bf120d1f960dd819b074e017c12a802504b2006444d83bf0196476c43f88dd18b106de37881b700be179c3f28309019e48c23f2c6ef03360e9c02f888b0cea14142ec882710ad1d1e3a3921a8ee3066c02f83c10a3221ec390888a8de3017c44987e511ae0c0402f89690bd614ac4c7819b07b21fa44ce86f10fe625741de894b0cee0a9c1f487730ee21ff43e386cb23a220fc8f3862d0942130c4c3841724fe25e23f9c98f12d21fa44ce86f103360e9c02f90bb24ce466442e879d09fe140405d87c7130e18cc0d6843309ee283423988b68fd3066c1d3805f07860f044ae894b24ce0a9c51b47e580be224c067898f12d2066c1d387e50fd226743f9895d0dfe1ed23f9c19b00be0efc4a580c321e51fa6061925e8fcb224c180805e8fc7315c43d47cd98ae251a038c661032101b6038806c8f8714144d247b78d061c042b987f3091a30242ee84790ac51ed606187a1861632323cfc78103f1173605b85cd05651e6e07e847087371a1c1cd81b88b531ed458045a78b5214e42d347958062300a32ec5fd0cba16a2074c0e902ce00022c8c59125d5006e00d8dbc8f13006c91e40f3803603ca343c01b0d0d06c600d81b080cf006c0334783803634c23c0c01b16951dbe00d930a8ec3006c9654755803647a23a5c01b16c5008600d80208287006c0a147458036248a39dc01b16791c6600d92768df3006c7cb46f380364442363c01b24151b1600d90ee8d2b006c849466180364242328c01b212900ae00d802a8ac7006c2b1463993c22c0a31bc01b07c22ea4869816a8c6b19ec0ad460f85de2d722ffc2cf05a23aa22ebc03b190e10522dbc0fb0c161e022c5c4db092115ce3418aaa89ab090481343339bb60cca23bc4d508ed15862ca8c448abb1a0c870455989ba1a522a2c56d189914561208844847b08f497e44618c72285a203c0ad24a50fde00d82e100be453206ac52701a90f8e1eb8d8887a70d5c84143338b8e2d1a17ec5e50bfd06961ac8b4e833706940cd90f905fa0ccc02f825923b624a21c4ce59058238ca199c1a5033643e448383a905fb096c12c819b1bb2240a104c6fb080d06960d2825b04b2066c6ec833304b2095437384550a8906960d282bb05720bf20d2c20904b609640cd8dd900be009400c80cb10f606941808e588413096402f8255004a006406591910412234c43688d70207179c37d90fb0ede040a104c3af0a89066e12c819b04aa095c1c484550412066c12a825907a63bdc7d082d10dcd0f4e02f825504b20b8c37343898a8a066e495819b04b609641db83bb0ac2469c4644385a5da4c0217ec05f04aa095c12c8f071dee0b8c7764239835a14548de4215a4b614d2104cf4f1dda0b147b9419b80be096c2a9855f04b208e41e9892b033624e41048215125e17842ec83b1054e3e82104c92b033608e41e988c504aa154c012855f04b200642f080cb077633c20cdc239041224ac48e86ef00be179c43a8917019e08fc1fa870502b6066c1e888a28337066c1c44209925608e402f83d906da0dbc48e85e70dde21d40ad88a3019e18c411b82fd0336240c33b83e304121b2c41087710f1243ec1c2903a87c7017c2f380cf046e0c241ec8cef1b11066e02f83d904b609640db839f073a066c48942fd92560bf41dd88c085fb096c12c821505f90f4e12d825706c20d3c1a686cf04220fda0cdc6730336149c6c4423980be09542a9855f04b231542f086e6834b231c061887a80bf017c48b40c18786234a02fc0c100be238c43888ed2056179411f92f90df61edc3fd85cf0e5a18d42ac40c1834a030447b83a704710cce48183af11810bf648183b1125508e612b825925720bd43689168834b23dc060805f11c20e9c17e83a911bd030602f80c111c2017c0d288ec843b1bec2f2910d2371069611c830f0df608fc261805f11c60f4c0d285cf260e20bc39787c721d6470c54941a58bca034443286fb047e149412d80250496096400c85590176032c22580ef2366085410e85190e521cb439785d70ba6237c33988e70f161f0c41783d50d96069476f8a930c06162c25087190c1e194c199892687a7179406885530abe23cc2f085d915ca1b148d9882f09fe18da11cc05f10e1030637f824100be23dc12b825925720bd42f180cd018208e464680bb11da095412c88dd231908e647b92b904b2095c17a821b019a1b642f184c311060f4c44940c187c63b1a02fc05f0986030202fc5b700be344c1ab8d2280bf247447b85b7047209041d382fd00be21ea11cc2411df21fec47b8311204e42b41ab82390e5a095412b90eb00ee0a7a060c5b70482247437d88f704aa095c12c92b905ea) (q (ReplayFast.packedGroup 6 0x93c07e80ff080214b462582330f462eec2d587cb0e121e6c04b8437088a2fa23a4c657000514fe12780030e6214fc3a480fd0ad6356a2a9cc1f05ba35ba29fc285083e015c3a4853f0ad6159c60f8d5d1ade1e54226871d0aa6355a3a4c05701fe14bc3a48c1f1aba039c0b18795135a26ac39184c5102e16923a4c0ff196d1cc60018bd519ee340402b856b250a43643ca4717935a26ac26289b08db7004c9194603850a114c20f459b8916065a275c013051511ae022809308d512a6142848b083d0a162548be5000615a42758487050a166c6448c910c121cda2cdc285095213ac24380030ad203fc8f98d5b0cb2182430185a4850b12a45f280030ad20a142cd8c7e89d713ac142800f8006003c0ad46138e220a32301c003102620dc61044a98dc20a143698669095216ee98980028b532c7458f8501164912a62548003050a349462587a9106e1eb439c856b0a5a184c51d8d110e3e182c0dd824b0c51166e8f98d2489d70a1436986e10cd1092e12585070a022a02250d0c90f461de407d860b198215d48648b2f0f520d74961444f889e00fc01a8bc2889f314c0188be2886b011409a433d968a2cfc2818a88850b166c297914f050a13fc53184968613072c62d4285850a10bc19e84eb000615a425483090e610cf614284a90b3610bc00182910e6215a4184c0310b760c2422a833c8613180c64486010612329219ec4350b510a162cd84db09ba121c250811b0da62f9400681990e2e0124225828519220cf42274285885e2f9439886d30b36136c26e8be50236003424384a103321c5c0248003067a09b403484010afa095c14286da867b0cf49229071211211aa142c59b09b613745f2811b001a1c5c3698217050a0a043a442858b36136c26e8be50b760dec14289c48db7093407f86db0dc2187c3c985630c1216ac3ac876326011c5e2d484351821128608d8716889f32242508c7b089e10323c9c569192247cc6ad477b8ad629d23b9cd6f0bf633da3b8c03f0e6a048a3a4ccad22a11cc65e486f1a3ea2f8a319cad524aa28c22ddd0db0b7518462bb8cae8c03182430586011921180e27f8495147647cc12f8d6f1a2a1d7c34f8cc68b5313fc301459b8b36000c2b484ff0b5216ec21a860399123014006811b107a1254300ca3b18f510d6167843505a230f22d4c59b000615a42d485bb98ee47cc67b45a98006166c2b484ff0db61b4c22a86b50b52322465285fb0d3e2b84183829d085e325a2d4c5a9015a08a437282fb0da6085c4e289d9055e0a7477183f88b53115415c82d119c1166e2758297037e093c2d480570b76000c09f8be509fe125451d821f042e07e42cd8601086a072c3018cf701ce26da301c569266220f40738ce48c0335bc61e883d1a41166e07f84ff0db61b4c2e786b50b36312c3d290a718f2339441e8c108b771b4c3728be5027e08a417d81bf049e115436d84ff0d6a112c3708225092a28ec1aa8465092e000c10f84db09ba10a4300826b0a9a1d0c1d283cd0376180c6b78d971a4233846c383ff0c1616ec11946038d3e180c2fd8ce525de33da301c52f170e2e545cc875d14d518065f284ff092e1b4c26e84db042e45422d4cbe509fe125451d800301fe04fc5f18bd70ad20ffc01f8c4b0c161e8c3d48309100620dc5fd85ab0c5215ec3c9459b8a5a33dc60f81cb01ce270c4dd85011379157e2b184290b35154e04f87088a6b137424b44eb89fe14b4132826322024982274c16302ca2f6a272c0890055128e1c78d208943323c2728c9088df1fc428643e982764ab21ecc05700b201a21e1c24b16890ee62ee85df0edd062600a801d016a02540c48ad0866b010c904433181fa11ba184c5750d3e4b3487843078cae1034175c7a90f4a20dc853885e84972a0c2828b388483030c92e41b799ae0d52078d0a718320cb43f440c1a5fe1b345ce4025847e03ba00cc19b074e017c37885e70182090418480cf004a006496492bb24ce1e5c86682cb21f5009611f86fb0e61006637881b704820c1c8cb8a93003210cc0608241047e1bc437d852500be00a4577853509fe13a42758025017646ac261841700be0c242f383d904b6095c6348601164620bc31684a1186e04dc19a8355097e24d2012c23f00be033c18486fb0a4a179c1ec91b90e921ca425190cd100e0bac19a85a88033090437881b7060e465c060823f00be1bec078877321f6006466587bf15de1fc428685348033017c18480cf0bce1dcc1758a9300c243ec8cb80a70df620bc92784030376017c2f386fb105e180c2b385b10ee60bac29283d904b60954012824b00320b2c16280cb22ea38d4308833110150c1e0cd805f12de253c1e183bf1196334c4a140f1847e017c067830903361cbc07780f112de253c1e180c3119503c611f80cf06121cbc07780f10df61ff429a92f90a4a0f648cb8a93013e0c1c251820d038214343f690b12642332c0814307819e0c242f38307104a433487d82eb19961dec38743078612179c927860326421dec9694241836e1bc406086fb0336017c441889b048221fc1e183bf10da21ec11a8303033e0a9c1f487730ffa1f1c61b8ef9185a479c09b84a30986222c20b888708e612ea120c1b71136220c060805f0de2066c1d3830724ce1e743cb87c7219a18cc1f484330ee221b43f282a710f506de37880c10df6) (ReplayFast.packedGroup 6 0x4438a82e10eb21dfc2d5831b07020ac22ddc06f00d6045202ec5750076182c20080fb21921f3429687a30f5208bc87f81bd0ef220dc660831b0c5204e433b86ed0d4e2134411825100ba1d422cdc56921351646215904920ae410c2b5840d0f4a429c2bcc65725a1154e79a8cb320ae15b42c285a520ae10bc32b90528a8f0194031821e8a7f15e43ad452f8b0e2eea296c7350e3d148e34283bf0d7113a63288133170113261ed83450686107c25fc0b5022912b608a8781089d12a6215842f097d01b655792bf02b5000e001806c866b000c19a44a5800616420c4c0030311128e001931688e3000c31b444f8006347a226c0030b7d10de0019086883f000c6d3441380062e120bdc00302f50f660018cf2870b000c458437d80061d82198c00316a10cbe001861885e7000c83542e380064c7a0bec00302f90a1e0018616850b000c936424d800649e2119c0030df1044600181108457000c3634229800645c2112c00305e5087e0019064842f000c89441c780060a1a0dfc0030d89067600190b48327000c3dd416f80061ba208ac003045503fe1218b810325035624c8d8280d3393c1498dc8801f03e40de8122801b155c30a8355151a4722001c069037e000c6cd90e5050a107c0068453185d000e0078069037e000c5d880ff00ee0a1420f852f0a5a11942448a3b18be346c01f8c4b033a182c3d187ad0f5247c43bc8739106e196406a8cc10e3e045409c822f16fa40240b741bf885e003a0cec0ff14761f3468d40ff801e01a42178d5c80d3130c034400f801e06fc644800f037e2f2407f8603180a000c2548c4107fe00bc5cf8285083e0f642b5819d02be121420a8c910f461eb43d4860101fa42c43e58739106e47c419884710c52048c1288655034219d463891a3191e027c3848547049e10f425281c6837f47d407f81bf0952314a0dfc6f10066093430180ff050a107c2a9844d183e355c201809f090a356c07e800307b20e120cecc890ad645846488a3b0f9a31ea07fc069001e03fc64b413fa14e2f1207fd1f51ab901a6034874902b501a636986e10ccd003e07f8069001e0a1420f8229044a085c10f8489147612146278d111a5e349427487cc81ff03fc37080690da6003c696819d027d03fe034800f1a5a067429780ff043e08a411282170cf634ba0cec069001e18245ed8285083e148c2458d25189e113c2ba90ff081e03f43d187ad0f52104c84f87cb0e7220dc0af879b0662048c31481a10dda067420b87eb06fa12b402b8c5118321f6c99880cf1a390676142841f00d2003c3048d250aea2f6c245844f081e1ea441b8629189e03f43d6873902461e8c3e5879b0cea43fc37681a10662104c0af87af174a34a40018c3f088e1294695413f8cd6056a090c60b065e33043b28c20801f01a436986e1024219ac007412189b616ea07fc069050a107c11282170b3644ca034c069027e0a440df8121033a000c2b5803f01fe2f9465b823309262fb42328657103e10da119c12100d2000c2b58291037e04fc0ce803f01fe32dc1ab8285083e12145f5860901fa15ac01f80ff196e1054119841323e21e8c3d687cb0e720cc4863822f09910676001856b007e0ffc12780ff06ae0a1420f852317aa2e8c39883d9081e4cc43d187ad0f521e9484f87cb0e721c8c41b90a71326306404085a50b46179c067863102be056432a80f70e12048c242819d19fe44bc8fd8675246904860348cf704521b9414882fb037e000c09092e30ee62bb41718cd503931d0c2a6826a82430a1420f8451024101a68808069238204865f18c1f000633dc3b980e713d901a688080030ad604fc01f83ff238214fc07f8285083e12140348bbd182630f46158baf082618243d187ad02be129c3e58739181a48d409191a303421a6a034c285083e14fc242813f007e0ffc8e0800302421e8c3d6873900d2468c25183d9039233846d080fd04a1072600191c107fe14fc142841f090a04843d184a307b21e94853813f007e03fc63c81c901fa094466844a381fe2fac5fd8bcf027b18242534121975e10445fd4069827e000c8e0853f050a107c242813d039203f42b5803f07fe03fc2978123024208bc0de84a317362fec5f48609082216bc6db87a310061a64349824f121e01a448544a3807e03f409181bb074e0a142b583ff07b22ebc3d187a90ef2094441b879319c218248fd91f10d221bb442683cd0636128a3c9c03f01fa048409181bd045e1a6e5d787a5214e03fc63c87a9106e1e8c3e587af0ad618248fd91f106621bb4349842919f633f45d184a5187d0726142841f0a7e12148e0800301fe2fac6d08baf0f4a429c63c8cfe827b00fc34d83d9175e1e8c3d68739027a072409180fd05be368209ec7cb216215ac01f80ff174e352c6a08d431872027c2d7860901fa36dc8639235066204f48f881210dda1a4c11781bd049e01a625280688d372f745f58c4721fa312a29fc793044a085c5f28191027e14fc6ae8be302c6289a29fc0030ad6089410b8be50322180c34d844f082a483429f469b8006089436986e11476199c1bd815b06aa1a6c680826d17da30bc6d787b116e914fe297853f165606fa29fc60317ca113c1128217032204fc3f1869b0a7e2fb23f1c00301fe444a3e6c5750eb51e4e1428451083d10de297852d17ae360c5f5423380c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19a20aec0350ad62ebc2c28d5f0b6a1bd40c440e389a6490202ec6a30a19002602e80e3038200240ae82d51bc23ca477680350ae2210c2978f3282bb37947778f3d006a06647a5852f1085038e22a815c8017058c942849b0f5a002c391879480bb07040ae800900ba0f8422a845301c60aec16a8f011bca3d24176806f1d7a0734074cf3d1e9606645d787ad0f4a1c8c85380e9061e2f147a084291e8e058c3ca800b093503a699882cd00b23d1c2148f4080df02b4037921881c70574229844b08aa0704004805d05c2378479a8f291e5a3cc42b8906f0f461eb43d287a721621c8c3bb90a721ba3ccc2d78c81190a17ec2d18bc50bb6160c2c08f2b0d3a1a5c21488070d963cbc3cb87c501d24c941f3831301c6118c5bc850108710b360b190c921b200020e0c2cd05aa0aec0ae800900ba0b840cd842b085e11547a581991e7a3d1c7808f41081a1e8c3d2909f214e4b44326865f08fa3c9c0e08a711ddd0706056804300ce007c85b82ed052a0702166c0091e6610ac79585851e52057402e82e108aa3cd415f85fb1dee0b3496f8ff51dd90b360ae8043216e002402e83e105da01bc75d803f0311070602189c9012a091423841679a8a0bec36886d9235d0576004885b02ba0b4c72281671b820b4c71d856b05a62ebc3d290a7038238f402c8bc5061e4cc20e0c4511c8610a472086a305d5059e004815d05a6391402e82e1085638ec71e856b02ce38bc3928a7082cf002442d815d05a6391471d842b1c7a10bc7208167061e15ac228840d1c861e9485392d10cbe38dc14a8a631c3e07fc0e689b482cf00240ae82d31c8a38ec2b5842b179a38f20aec00902ba3bb402e8e391e660b840b38f2b14e21da43d592291e51059e2158f29140637820aec00900ba38e442d82cd1e5237840738f3322fa3cac170856b005e039c20b844908523cb4797809f2452391c998816902ba059c3d187ad0f4a014c85887270eee429c062865d013e320464284511e62070410687530f3a1f241f383130bee118c21d850314090b360048f2900123ccc42d8e39007610ac7958585059a0c3c0c442cd885610bc7998f2b0b0a3cbc01d856b08a211246548f311e5a197c04f8f210bae298c0e58eba84670c0418788ea80130b4416680090aa6475a037c0ad043e078c03782328aa70b44166800920862b9c3d290a70aa516460aa8114834b06944fa4579821619da2a0d2830cae180c3d241bf8ede06fa21fc5e10d02158c38189248013115416782cd00123a52175c65705730bac941400995ce1e948538041059a0b3c750856d05a20ae46e480091d2e2f142fe8d5e80130b341678ea10572372457387a5214e1eb439187a32162112474c84511d3e15b460b84290de203a432e8539061e17dc998800900aa014c32b91130a82160c5bd843e8a73195c2d342b995ce1e9485382cf059a10bc21586f10af23a5a0d7c057006a01fc38e8723213e1eb413985391085017615c805d10b606bc2c8870d05760b5437c8f008e1b164415c805d10b606bc79a82bf1dee1be64ec87430ab6155405682af138a0a741b0828f0026007c85b8bf71299164615c805d035e276421789c5052a0dbc31c859105aa3d2c32b8f468b23017431c82b91e663cd42fd82b900ba216c7998f351dda159c15f824f0b0e3bdc2d185cd0e8620344088f2d0b5643742018cdd0bb51546211914e89fb126438741898ad6333202ec2b9035e017415d82d313b211547228e3124d2171400e8023056206244e28361053a1544386430180ae161c01a856b0601062693480b108aa0f6c15c81af085e0624720836f09f9017622a82b91c720af477b85c5056249a405a80b10046007400a8f331902320c64285cf035e27644e2855106c216441b792a1051e153c31c829d064e3ca478b894d0cae06748628ebb085a20f402e8f2a8b231714158926900462714299855186de0d8423e84f88573276416882b9059a06bc4e283610aa2164414e84551f421d0c05685550ab60abc1478013003e0c9c4a690b68b230b44166842f08aa16448294551835e27644e2836f08fa0d8416782d1059a154475192690b8a007401182b109f21be414e870da5420a3a37cc9d9035e27141b782cd059e3a8421786f109fb195c31c44f987b61c0c33b895086031afc2d183011a1d06be38689c5054627140458091059e1be427e84f9053606bc75089d907ea1c1432c8638835f1d0c0568555035e0aba37cc6f90e1b13f44e284f91e660a8c2178f2f13b2197c1fa87050c711be627e82b923ea3e7227ec2d305760b3427e8e3105aa115478044fd8df249ac16982cd09f227641fa87050c72196472241af833600ac14781af063a13f237cc6f909f20f944f3830115d11be642580ad05aa0b3427c92b3222a48640b58ebd1bca05844d38301146513e627c82cd05760b541698ef51e4e49ac71b46f1a11e36aa374c78102291b96085802a89f33c8415c82d1059e3e4480e926b1d1106c60d884f88dc30c2c1878b208da71cf492146c78aee3132343d07f0d0e445a362c7df09991a9e01187888d371a7c7fd4687a552433a33bc287064d17262e484448ceb1a1c27d4637a11a46d46c14619836600aa30bc44309ed18560d7802a8c07429c2d3460187be051c08a45bf976e0e7a26bc2ab036647e417c431b89ae484a008c2530e1a) (ReplayFast.packedGroup 6 0x9ec13c827d0b9e0b8402f83e1074e1c641e6815b050e19cc2bc811b092a1194297830f0b23291c599875d16810a1e0b783a5050e192a2bcc009074e14bc1878561948e2ccc92a8b408a5f26dc4f88f4513d50a161b7836d07da0f8417c85c509a611c408a815500460ad41df841f262214ca0c5c455053a09ec13c827d05460b8402f818b09b60a1412e86f308c2463a142c00908a210c4142822121aa35ec109821b05c2017c1ad83cf0f0607e2142c45105f246ec88782e100be002431e8a17079e0f1c0ec81e505561c620c8c28503ca07642c8418b801211f41bc818b00120de423e82e100be0f84297821b04260884176819106fa0f141e7930f0d5e15e2297c00908a20be424b832185c2017c1f0817502fe0df408a83950789062e22882e100be061c0c5804f0a5e086c17683f703f20f141e783210bba177c2b1452f87c20be40bd8471872a10e605a841887eb0e5408a435b85c2017c1f086af0bba177c197856286331aa4357816e862705ec1bc83038cc619940b742d584ba0bea15dc0b101b9059e18c86590cb64142091ca490245006e0bb818102290026004801b22020994871857b0605006e00d8167057610e200dc2d502ce0aec88a801b0012066c1508313008e024c3e98471213a153412e835b0aa50b560b382bb222a276400d82bb001209ac150809304ba15342b292e30096059c88a819b05c20bdc1ad855307ea0b5480d8f65202613e62c385fb10290fd681b842f0ce219b432b8a0086270c4c6c582fa87e73b8470583d182c640ca18cd01b0cae405a15ec6590ad20c6215dc1670036002414b82bb060615ec6a6909d03fe00541e8926905790f4618985211a890aee004829702ce006c13592e30a9a097415d8a610e8606ac17d821307a214740fd43d1801209ac025829725c60aec00d825d0a9a1d0c0cd87890256059a169c561096210c2108c119095e192a0b3c16707a2006c00482d309f20a841f983f5008e08443678705213a0d4c2bd8ad908e113e6004801b06c20dbc14b847d060613e415ec5d70bee14bc34e82bd1f3e08cc7ce44f98af6427400b8c7d09f20b32181c01b06061b84340869d05ae415c119904285a7059c1e8801b0012012c85b92e305760a5c1f983f50faa0844367870506a62b6215dc01b05761a5c36582d304663e7c15f905685770aec16a8f511f5237cc1198fa48d97385415f8df085a73e7415f904282cf006c004819b02ce011c14b8093213a15342bd825d05a61f4c238855313b20d6e17d8789044202c48e582b485a7176c4ec416793b2059c004801b05c21bc400d82d30d021b84365835b0d391b8670a82d71b911b2e36581af005e3a52169c2d505a61b846e98e57035e3aa2378c04b2179059e0b389d88d3b3a841198e948baf0aec1698e491cce370c1198e5e82cf00242bd801b02ce0bdc36886d9235e463a0b3c0090af6427400a8419005a3534971869d08a2112400d85d705c20024166868502ce086c27d86f106160c3c5478b6916ce030c2818e9e8de31b2c6df89bf061a26e22ebcde91c9e3dc47608f6b1ede3db4073856b0396027c2eb46cb80ae06bc03f87b920811a7616980090af64274170802d1a9a4b8c00d86e108a21a743658dbf136d1b2e02b81af00fe1ee4753469d9c4239540e689b686070b5416983019ba63ad472b8ea9046708cc18183008d2f3d3c15f8f728d03393c16b8f728c7302ac06545f79e9e0af472745db9a8e05aa297cdf1057a372221dce271d2a3a046609141081d0f966a681fe8627086c1098d4d03ed006e00d89de859b15ec29941418a960a32034c59711d1006e18980090522006c2388141059a0fd4382863907ca01a416b865920ad01a61898009052211c41368068859b27640a0c31300120a4400d847104f2050495983f50e0a2b620a0c313003609e4004829108e20a4c166814086b70b5c0738e1480d301a4004414188e2154c0a082d71c2a039c26f835a828310ec0a043e58a5e056a166c5530a5e050626f8a0080370024148826d04d215ec84e8013002e006c99183f307ea463c29985e1251e4a84107821104261b3c2ad83a305f20ca4431401b93b200246a6829305220c4c00d814100120a4413c8d4d0526456c2a941419d12381c80d90131dba039c2b59331059a016480b84292029006e13c827d0012353414982910626006c2a981410dc20d6a00dc2d3033600242bd83e51d22371c74582ed0a6615ac421801b0d221ea430287128a5f0b541698c9a80d33a8475180691d2a159c2fd906f006a06243d28585214e3a5c99284291d3911c623882d505a63a4a21dc6591d410f9621d82bb05a6396a189c00922020024148831307ca10e688a89d887cb0024135854d0e86153c2a5804b04da09a4065801d004602ac4ec83f507e61b3c366821116da218a189c43900120a4c148804b033609e413d83131752032c015911508a609ac2b283e50a5e154c3a291308aa733ac585452f9c0e406c809901d20322ebc2fd869f0f4a429c26c43e581ea44540dd852f07ca04ac8988cbf161514be16a826d04d21f54176806f0a5d126e24d830d213114be81087711dc1126e4d4830f14a10d261368269050e0d24226856288e33a2416b901c88773a2415e8f9088734b8c00443e785224402189c25d04d50b4614687810d2a04520e0c6d70d9a)) (q (ReplayFast.packedGroup 6 0x10bc24b4055853a013c1b6836f08fa328400483ed22b203841f0807101d22d74176805503763acc85c8009033214bc005843f03b207cc07581bf02290156070804f06da03a414e8b5d05da01c475990b918c609f4136836f08fa32841ab915907c200240cc852f086200d409f84150f5a1e9439190a7022e10fc0b187951ad6000402a80530ca60c3c2d18a4d0b020cec3c387c708c6295a08bc36d07da0dbc2278193002a107c08b864b0826156c6a84117a4a612cc1698115072a0f340dc9117266903a6038804f06da002465684ae80e30a74027836d06de11f4650800907da0fbc8ac80e107c201c45ae82ed01d206ec1de84a309a603ac21f90b9033214bc01a84150f5a1d8c29686c71e3e0b5c71a40eb83b2104a074c0e1009e0db403884d3053a2d7417690b918c609f41b7847d194200241f69159033214bc01a813f082a1eb43b180e9087e1b1c21489d081d30b8402f83e1089e122c2098193090e15f400a839503720e6c88b84f480e30a7413e804f06da0dbc23e8ca100120fbc8ac80e105c2017c1f08cad175201c40ee83bd0946045c17c80eb0442134c00481dd037632b4064802b01ea0464232819902b61dc438585911bc603a42fd8f3a827f01645d793310f4a0c3c09f4149834a269a08bc3ed07c20bb420f8a61022a156c1954071809e0dbc23e8ba900120db414e827d19420fbc070807105f2086c225845309a611f45d480cb002e002465682e100be0f842be8495065e19d424140eb89da275a038c0cb002e09f41b683ed07de45641f0840705da107c229857d227e11c41e6404f80e20a6c13c80eb01c21cf402780930aa501c6038804f052a03ac070809109b6045c28e82e100be127c17d87890426491a08bcb5d05c2017c00483cf078a0ab450b857d0edd03ae03880eb0cda136c03840eb8012013c038829506e6176c65681f5237501c60708a0100e2318c07586590e7903ae075804f08fa0a5417d80d901b6084c0048d5900e20b8402f871881d7013c049847d052a0bec11080e100e22d74170805f00120de41e2838f055a0d5495286430afa158a038c04f00e20a6c1368279140201dc049849b02920a1494a87870e823c940b840719402013c23e8ba90086019c14a82fb019a0d5c05d80770126126c1bc842f022e00241d38171099608ec6bb8d1324f61fec09d872d01d627ea027c0e1053a0a8c13e827904f601c485c8b5d0c1e0bb4027837309362d74170805f07c200240bd84db1d66058c21f81d903e6079408a84130c7a13a450b8efa837f10c425a868708b105ee5ae82e100be0f8400483cf078a0ab42be81be809f280414e80e100e22d74176860f04f609e4151800906f20c8410781bb087e42e4170805f07c20664027852f0f02002c0bd8eb2841f2d7463183e100120f3c1e28685072a0c4c32b8eb280e3038414e82a304fa09ec038820f09b610c4170805f018e0324213865108ee00aa107c009079e0f14342820f221e18f450b420f87c20c0c2298a3e80e3083c14e827b04f209f4151847d17520de42b0800903de07741bc847d17520c341bc82e100be0f84038817a8ac3486426e830da56a443a107c2a3001207a410783730491083e0048213041e0a7413c82a307c211f417c840700de0c4c257417195820c340b8452f8bfe32f227dc55b0c9512de2a68a60895f114c24b447185c2017c1f082ad072a158c08a892502a910fe5658e1f05ae3af2185cc7d05ed062e2e2856281c3038422a818b061610bc33643d580460552185c00901160a541b782cf0d660244170805f2376136c40e848d021a1e22167c0091ab20b8402f8d45079e084c06c871883171154070809301220f84004847d03160a6c13c8eff15b2071423882cf0d521abc35983bf21f205bc20c9117004613ec09a8495092e0cbc2578482859f0714299842f0ce2056c32d8c93059e0a1e32b8e90850b27cc1878b4c831711f4070808b01220b8402f83e100120a546ac82fb05ee1e2463e822101b20e3c0c59159083e0efc95085330a9e192c6d2847d05f60364170805f01e6134c228848c810b02140d2c30f148d062e23e80e1052a0bdc0048c7d071e171417d822104260b8402f80910f12356422a809306f24a941aa86430ac6062c228800903f2203a0c5c009031604ac35983ce83170024923880e82e30c3c4fe407184260de42ac84dd0e7601c20a4c009074e0c2c18681a481c3115414e827b04f209f413682a305c2017c1f0800903160fb41b6836f08fa038421884510292086c11080d905da43540b885df0bba10fa0b8c5cf05c2017c00486410e320f34419849706ae00241d3811b210a0e9433981711ad60a14187823717322e4c6368b8c850b28645098f45138105c614285f71682291c37b84cb0ece05c40738e40850b00241d3830f0a5d052621883ed07c20be42388115221e11c42e2845107de0b8402f83e1087e12dc25a841f02de185c2ef82ab0d1d0386151818b06de11f41b6800907da0fbc22a8357053a09ec13c827d07c20e9c22882850436036417684d3050e0efc35490f902de18b4325832f089215749998495023615846b58149142a2d645518b2901c1052618789f7140e283c50989c107aa19f40a445618bae15822fbc9f5135e3dec50845d7861e15e64d389e924aa27aa143c00908a211f41518357053a) (ReplayFast.packedGroup 6 0x2c3c1ae8a4a80ab156c15a404f94a6131c5b24011847626a2004c32f09290006004804f010a004402a80011dfe45640bd8873048a0ef4150847d04fa0be410d805f18d611f407382f880bf11f417c80d90442086c170805f0012012c13581ef07ee15942a7818f064a2b6408c93190bd202fc15f8f951bde3e4c09f8f9881cf0b8402f878280ab011c1498d9105ed00060088085009e3bfc8ac817b0542000494f821322ba0be2000c26d001211f417c821b042603641fd932d0d9a1c0c1e683a50442084c00084dd032d00066dc80008023013c0048eff00220ef402a80470526097202ac04f1dfe00444398009077a0a1c88b9159010a015415081bb0292456c56c80e9022e134c0cc82d7006e382c81090372052039c5d7809f190d0526138800880ab3bfc004804f00220ef414382450522356412e804d18d5004677f9159010a013c170801100aa0a84023820f213a084c2b2929f12360a840498ad902920b5c7b49021007610543d1909f14e210ac81241499c9a3a2c74884f91d2502fe81290211c1604fc81b400195b2045c05f82d72042382c81b856b175e04fc3d690250e4610a41e88000817f00241d38e8b1d22371c749856b175e17ec09f87a51d1a429c63c8583085206e47478a651446293432e82050a0e136202ac04f0526004405f8055177e013c48d80111dfe4564042915b05ae2b648108e0b206e03a42b4813f0852409202ac0bf05ae013c77f829305de0bb413e801122b202141f08009009a01545df8b350a9e002456c91091b7205248108e0b206e03d4086900b0c962ebc816860b0932327205fc011177e013c77f8293123600448ac808502e202fc8ad819995b2453c0d24171809e3bfc14982ef12360bb413e801122b202141f08009009a2cd42a780bf0c96052402ad1e1048e015438183cc82930134884844f00460fc4929816e817f134c8458ad91d163a446e38e931d1e17ec2a04061a22e1162008ceff00120f841b7847d009e0a4417d80d9083e0db41f78d6522b202140a4800908fa0bec06c925307c205c400884930862129425990d48023246c16b8199001211f417d80d924a60f841708211002e00b433b84d3035e08cc2b4828520b23dd48088e170802163c03080fb0c16039c00880bf136d08ce8308e1d0aea08ca142cc4b0f46427c55682339eee345a0d7c3e1094a43520ccc28505a637741198ee482e3002408d804d22122cd4086825d0a96153c1df864b09a6123427f82e105ae066441981af0cae35ac0b88aa3018628520d7d0a11efa387407381ae8333386c7bc905d1406418a0a4c04f1dfe45640048d6505220fbc1b7836d08fa0f8417d80d9083e0c0c9298149092610c419784a50331052677f836d009e0a441b7847d010a00246b2891b22b20f8417d80d9083e0c0c10884d304c2052415a855509f505261808009077e0ab4186864502b60524288849508ca0c4c2c8430d86020b8402f856302b6297c0a4c009074e05241868313861e17644f8430d950a2d046d48b3a842311f417d822100123564170805f213a09743c4854b0a9e0e3c10843039236442459a8db9021a152c2a7864b0932134c18192d91d4e37447438eaf2506460c96743039ca6373475282331d610006073800085ab4a2c6cc42d39c560b5c77342cf8e0215ca12ec2e100be42742a6825d0d4e0ad2143c4b704d50a1671082d71d85083e023829305aa42720dfc6b102dd03a60748d6b03720b5c1f941b99c52371a074c1b905ae03a20dcc2871d1d06967458e911b8e3a342ba813e833312cc32541179c4a0b5c770411183ea42da074d28b20650216074804f0af60024042909d002a044408b86af02f6362c6cf83fa82f70a441b7847d05ed045e004857b213a0054088801700264564170805f231e178494782f90ab6086c1098327074a1c641e64111859a0efc20c40e9809e48040278085001235342bd83e101d2362c150827d04f2427400b811105f2086c109811703f21acc2f083c7251e156c19385be822f0f141e786af0cee4c3a088cd8b0012353416686b301e70d6c24a40e9809e02140048d4d0af60a4484e801301d20b3c35991ba81d315ec004909d05c2017c1f0847d06160bec17b82ad072e0b34357816f01c215641bc40e18c8e190c2b14085a5c6013a02ac2e100be0f8415583950cc20452027c055177e015407080850e7a0a8c049804f22b22b62042c0550546024c048829b04f6013c070808510e6362c515408580120b8402f847d145607bc0fa808505f210bc2478e132632296c1878a090e2d021623e8ba905c2017c0158009145607d40f7824507c20bb4088842f09210156027915900120fbc1b7847d00aa0a541f082f705f6036420f82211ab20b8402f809107ee02141de84a3056a15542ad87831b4a192a042c0e1009e0db48ac800907de0dbc23e8055052a0f8417b82fb01b2107c07482e1085e3acc04883f70442356402f80f3010a0efc25182b5023215542ad93190c9502161b6836f08fa0a5417d809107ee002417b82211ab20b8402f83cd071e046498c808481e7013c1b6836f08fa3284170805f00aa0a5417d80d901e60384074842f1d66088408b808482e300241d3830f0bf617f44e08a19141e08bc3a6408594b60c3c5048084822f10ac25d40eb8b0e3942074c47d001232b451581f500e3))) (q (q (ReplayFast.packedGroup 6 0x17600384f902d601740f581e3092d01760038043012a018c041806509f205ac089805d043e077c24b4113800e010c04a806500c613e40b5824d06ea001c021809500c6044c27c816b010601941ef863f06aa087c0ef908d0b15044e00380432269043e0ad8aaf06ba289a041c08306f6043c1ed84f9000e09c488a816a821f272432e808306f63efc00391011815020e000810f000e4404041865d0729043e1bf8083800e0f7c021801909f20254138816b0d2a018c2a39155048a077c12686cf035e3602033c10f0225017637186d50cdd01465598d131571001e00084f9000d0036559807d1571001e00c856d085e001c1ed800d008a450c21a8095048a0194031822b049a07640ed911507f21b3c382837b06aa4234246400d885e01c400684930402438c028864d092101461bd804f87a6056a006c071085e10ac5d6800706ca10bc2b687cf0a9e468431a8eb2800f10ac217856d001a0c24210804522860254325800706ea19b2003c06300ca0144196863f07fa36041ab8a1708b210cc04184350376011400c8077093e185c246866700ce127430e8483211a1bac2718441049a158c0f2856521ee0a9402e8007024a09dc2068fe31fca3fa4352804f0b66278a13bc7a30f52427c3f885f104ee11bc2c78fee8be33d8c7af86a50a1911be2c3827680bb3f6c7e78fd91cde3f447ab85f108221614092862d0f45001e02e8fe71fde3d84003840c80bb01742068fdd1fca3fa441686a508de1eca02ec7a30f521ebc3f8882d00ba3fb22f8cfcf1fb239bc7e8934308b510860068309085e108433644fda0fe0e3c1e84421885610bc2b68375175a10848d0854f0f9d1086217842b001a0c241ba8bad0ada19342f84309885610bc1bf865d0842014404a80470da50036217856d089211441848071008a10d4336842f0856025403280830ada0dd424f8617091a019c8cd800d09050c262288d7d085610bc1bf865d1f8e3efc7368fc108b61e8c3d7830922863d5427e8a288613071418484188cc71c0433444b78e0612da2f8c5f1092117a62f4803f0076388a328c651091918463088faa8cbb289c559835f02b5194e1dd83b51649194608684348c9715b428e84348c8f14741e6464587be18fc22646418e021ae20a4c3df029118b684f82768baf01042eb45f1a2561f3a210cfcd1cda3f1c7df8fcb1f8200ec2b884150b0a1e8c3d78421093228a2248c5f109d613b48f885430921185e36b86cd0ccd124627584ed007e13ac276849121fe2b4c30585d91f750cde19b8fac800f408c003460f9faa0b7c73c45ff84360be22fed2c70c4e18247d945fb87260c641c445f78a9e1782143c5dd050d17c67898fe710363ee21e9c3d321da195c7e5407188a201c22f4ce71006e3b3a2edce7d1e260b647ec45d7807638ca2e5cf0723ea3f3a2e0c52d1e0515b600b912c87ab00047878e7905b23f52184cfc91e0a39b47df8fcb1d9615b41ea838f1f5603ec184406fa5d201ba2a3c01d0a8d0fa626383e88b7f0ed43da437d84860df22d1c0012149167e0008afe8b230004861452d807e14b2007c037001d003630e800c8b074ae43c4457f80021b9a291c00115c90afe37a82be89af036426b44778e06148a0a6c14d08ed09fe1c7854f0a9a09fc15a4561803200aa10bc26d042d15662ba87368aa70004917430f861e48c220fc3db083d15261eb854881ef0f5c07b440b860a102a297c6491ad113ee12192e485873ae476282c31c45077e0f581df066913e600a910a89db3c247f482dd1ce113ae0008eb91db60b74711434d86a2461c34a43018602095c1a644e9a30e1d52089c1130229139e01181b309cd0ade05a82b689930a6c90082a0810b02140b744bb8b760a2a25bc68302dd12ce2f883ce851309b4144821784d2085a10cc21901721a5224dca7b076e2a2206bc0d70ee912462b593090b3d123e2ba857e820b3efc7e18fc91f563f140828f0488fb00047388f0905863e1223dc26504c6152c27542b18b960ac21fac3f525b511c67de8f0505b63f32231c001181e343416e8c74889f056c5598ab91a4e289a21fc0011f023f341648fbc882739b47e682df1f79100600091f687eb0ed41dd83af16a90fce0008e7d05be4012160c0011e0a0b047c0438980020fcc1c482d9058e3bc21c4c00107110e4e655839287e7000493743f180020f567de8e6d05b23c121e8c00110963c1c73782dd1fb50e6e0009066872f3c3c8fa8fe2872b3c148fa8fbe80f7000403d43938002333c9388c0e86b700048b7432b9f0a39c41658fe8864315ac2b38fe88627000486b430d800245da181c03f1d710c06070835085df04e4579929484e3010c885827085c702d46a842718ffe09c216bc35d16110b4e05a82b4857f1bdc3768b94855f11ec283850115350ab61fa83d8850f1dbc3334285889a1782108c5cb042109c60218d75066909762ef85dd01c108ce00e83d484230e5c158420f855e0ac400a854d2139081632581bf89a6125a000c0011a9106e64f680c3150906be8468494834b16440ad4199842e0bca0c7c4db1c1d05ee35581be82e31d744f5414981c205ba0a0c6d707260d4209fc3e105ee0be403580e682330fb426441178e020b8a074c26304ca004c0a040018002277a073c2170519013e0278b6a817f17043448562810b2494322856280bf) (ReplayFast.packedGroup 6 0xce420486db0bbe17746a685cf0032074420c92690d0a10940f5861f008a158c13e829e83a32fbc90c84c303a208d451c83ea846b337c11092748463115411841d1800211fc0e8423183be148419c84090012353483990f9046208d2177c42f053d092e19c84091a9a17ea118c3790bf61df40fec3af20e218320efc00903be2fbc90c800903be2fbc11a84d3090e122c1ab8d4d0236130c0fe84192552194c1b082310dee092c19e423182b60afc1ab84c3085e119c14e826d0d4e0eec1188a4b05de2c3a329c00109361bdc2d4807d0785126e329849a8af30fe438a42778236134c13b45138f0604520efc45503bd06a60d48d7283fb35341c441df846a00246a68451085e10a40fe907306ae35342e7801906c20084000838908d6056c15f811b0986134c13b857905561a5c5a08b1f164e077c10141fd86f2091441881fd035210641c4446b826604ac015442588d60a8a1fcc4250a0e140c5c842358012353438f41cf846a255a004c1cf0bbe11441fc87030d7219fc23b83390812134c24a80090a26005c011845f213a189620c85fa839f076c22883f909a61254232815b0a2614d40008455039d144e12285128a6b29fc541875d1435144e0fd81a7035a120a004c3db0812144c381800883c3056c0f081710e6a08dc52243f988a211548c5800107f111fe4ec815b0922282c31686250e490fe623f81cf02b61cc40f0421984320d421f5c53507d60b641fc43078ad20c1a1d7c5c511de45ea11dca6f075e2ac211ac23b046914d674591f51c6d0bc61788fa68a3f147c29a4749892a125c269848283c3056c24a849708ca130c2698735163e291459881e10fb24a6a39ac07d147a1d7458d467b8cb2166a13bc67b08ce09dc28a823f163d18b639a815a84ef18b45748277163d185636786148e831bac634473d847e279a006c65d0612003239bc0cf0a911cd6574835f14651cc653d835f14351c96590835f148d1c7e21782a28e371e1481d471984962cda38bc3f51fb2195c7ea471593822a445518203152d1c3e32b8e7c8e1b195c7ec46fd87be018c1bb4557802e2fdc2ab8c348013002424146f98aee15d42b48f3a8def40fc8fa8f308de711440c184968de30f7419146ef9fce3b643e68fb88dcf0fbc3834689891a1b2c241446793d6269c1f489e88747119c1d18689064d1b868748dfa88df078c23745798af2056a365cf9b092d0c7e070831f20aa448a362c3db06c20bcc14e46ab89b610c20b8c9e902e2269a353ca7714363dec54142f587ee0bd2212c425172d144e1ed84b70a260ce2352c9e5134e3dec4f5410d892e12340869108856f07f488c82b684ef09dc590469780fa1a5a34ec18f09b634ca34bca3d07d22c6a1aecfd91bf23f3c1ae8f568d1f09e414e46878f060642340c71b183119f66eb8dfb0a5a37d233ac711051d19ce70c829c8cd33d5c6fc92b11f9d15462a8902e8ccf18dc1aa44098da21022316c07d168218b457543398d9e0ce20dbc1b706ed186e92290850c3643da325c69506a9077e0ef8b1e8c5b179c65d462b8476255a27bc1ad09ed18962f38dea8c2b1b5c36f86e3010918063a291268bef07cc89f45f1803a10622dfc0011cd9090611f82408b67000c08a80b10055163e3309126897f02c425f42ad9f4e0ab2064c0c9018e19822c5c1770adb0cc490c454782160e1229ec6a10d4640d2282c5cd08b113e67ed869f1fad12e600084b8897747d471944b99db63b141658e22858f39b47c082c71f79086611082188827104c55f445d88ba2afa24ec6850789124e2a7909c8923056c58f835f148911be09581d7000600aa22ec3b71565062620a84b9031108d611f8235134510962828b8a88270eec53743eb9e4247d480943918ae2295487842c1a38a4b02123cb0708de117210fc217097507461608fbc832f000420941458cda07440cb8145074e00042e783d3158a274c56f82031599065e1628195025e05140ad8a6f15660ed40b34145858a091c0a2870307f505161628247032e051484583eb03a30b140ca812f0cda0e444e482c5032a124c66183a7084a046c881821f00da1804116849115b62b1453989d30dfe499c2df80c30f3a081c0e84491893a1244631865f1d651276732865f0b45087e369821f00f50e46162824707f61c0c1c88adb14e62b7c4e991e515c5124e16281950926330c2bf4493858a06542488cc307a112462128195043f096402480ad196a198410f4425842645fa03ac42500e911767e3845d1da907560ea84d088e300047f48fcf05be39c2237c16902ca375a220ce031bbe0b746e2442b8bba158a210c5d914d90fe61638ef487d74a8488743ad8f52195c362439f8c5614f4312439180020f4a1b2d30720622a4a17ec5d90dde1f0a162c66d06ca0e4455c82fd073e056c28d82c51b390bf65138abb157e17640ad865905fa2ad21cfc15b23ea196482d439184e20d96336830886bb161c2da430982b62ae42658a26858b382413142778bce437a138c0011f8d093600b848280cf019c19441ed800211c20f5c39f07420aac30a41e18dfa0fac50e8b9283bf2c4c1d68b4483b7156c2fb403980724892089c33f07220452041c1ed03c20452032cec51d720b1476d40638dc61b54333405d83d2077408a40078106001c26d805c800f13e4003816b07b61c14122827107f1)) (q (ReplayFast.packedGroup 6 0x78626981a483a3056c32b81cf9e2647d47f341a9818e11aa0d2c0b9034a06a421782d48353114422492a100e206940ed80b9085e024c30b828a834b01c405c8297012610bc00081ce829310348fa87a90f4a20dc8538149258e3c720a4c5a50a86189a042c5dd010902e603880b9029206a42188a170c7a18ec00c81d1034a0a720e8c7010af60a1a0d4c4db029106963888426829302e422880710032052426e84971a9a17742ef829d07262caa0a4c1a501721144038801900120de435786a90352125c6a685dd0bbe052418d868f239d073e31a8396835306941bc83df017201c400486af03521a3c14e834505020c6422685f28353134c26181a5000211441ab8d4d092a11940f041a581721144038801906da43e423b87030012115435481a5092e12340868bef083206a423a85dd0bbe0c6a0d4c63506b50696038836d001202e435490f908aa1c0c228847706c21a4400c81a5050a2fbc20c85dd0bbe0c6c302848f08f9069621484d30986000405c90f908aa01c41b684510b9e353424a84650bd2056c0d281cf02e21bd40618e231ce2371473e8e73219215d46af40b988aa11242288205046a4a840ed8071003202e41b4837309b6185c8dd829d210a19d4145848d0e2210c403184b503520f3c0f28364817311542248451040a08d4038829d06ae08d400082bf254201c42e7801904ee0d9c26e8143091a1c4488783cf08e602e41ea83f50e1a074213bc26d04d201c41ab823500020afc38385cf00120de41e781e5068a1a3c57e844d055a09dc0ad83970cae0b3623e91f51e2509de15f815b143a09da15fc495092e06fc23284c309ba078211ac57b059a353494791bb092a125c0df863709ba2ee4004420586c6081422882bf091a01c41b0836d06de00241f683db2542006414e84310cea1c448a784b5106600041b2815b05fe08d41cb436582661e0c25642bf80e20d8c08d820506da0dbc004845108924a841ab801909a600041b8815b05fe0afc1b24371853a0fb41b6836107b6076436285bb0d0d0d961e691b50e32287c1f483c286c70814038836d06de0d842288455050b125410086f9053a09b4000815b0d4a080c06181b2840b01c41b6836f00120fbc1b083db08a24a840ed857b1a9a0814142431b8ac6085c14e41b3897639c2008c23f002104c6378867681730de433a873b02624c640d982ab01710bfe0c18fe484070fe47848ecf160a3eba0c1d1f51e2101c6101818309c20d9410180710306080c1b884e1093e0dac218902f2182055c098812f0252160c1e782ff06c5080e0c1820306360d9650b863d05ab118400c845105aa1a2218dc4db0305080e228844908aa4a840ed91c10df24bcc0c1864d0b9e006426d8497091a1b2c30b828b09324bfc23986eb0e0a272400383750862054c20b831b074e0f3c0f281d9184616cc1ad847d081a175c3d481d50fbe273c266836518da2b1c57089d504062b3a1b2cad7139a0d94564431b88ba172a145c6cb092e1a248cd84350db6443a12ec1d9026908c60c680068307060c14583eb0de5060e145823106ee0fac0c18451003210c422485dd0bbe09740a3848d1a321544333428b84620dfa0c1c23106fe0a2c038c18300e10a2e118845107d60dfc2128377086227240ab92a10b9e00640a183cf06c61c44145914f0e760c6c26b871703a10d8e22e866886130064215423187d6104c1f783db06120d8c2288231077e1aa42128183086240bc25280190bba177c2b1848d1a320cbc21387e1247d08c61848425025e08c2184c3eb08260fbc1ed8019000e0dec212830921f21aa436d8431094a17742ef8423221d0c26209842507d60dec00383ef07da47041ed8019254210c4184908903b2000c21381530a2614ba184ccad06f60fb436d8bef084e19240a9841f06660c2220fc41f06130c241ad442588a20fac24b441388a20fac004836322a61cac36892a10c26125c0c18157025e04c43658583138a104c33443f9a3ea170475c43eb89ba173c261800115762ad455c862b144d0f9659b84c716890eee39e8b1e872744f41c942bb85da0aea161c00105850ebe00084ec85ab136c16a4241800209021c9c61509810d261de8830867b0f6c25b42f18726118a168c5c705e1096e12d86e4831709640c5425784ae0b4218fc56b09b10b6612d834885ab145c3db42c786ae0b52125cb2b05410026004845104960434125845125c60f9214fc651092d092e000845500120f5496c85da84770fe45508aa70a022a7211aca1f09960f0a0fecfe51dae14b47db40e181c208620efc001058d074654585791fad06a600081a923ea3f3c16c8e7083533c1c7848f111e061a8c305848e8013115422884d3035200240ef837b065a07448e0842f089208d45f7823108120ce40fe41cf95062a140e78a7c846b12546ea84650c6e056c0b88535018610ec1dd8abf08ee08ea0d4c1d1048a06a428e8831083200248e0838883bf074400481df264608c655f89c715762ae48f28a6e83bf44540e8c00923820dfc32e89c91f7a3c1416c84551cd900260048d4d03be08c42458bef08120ce490c81d103fb11dc31241d1801208c45f781df09160ce420485df0bba353400c81d106f208d40fe84190d3a0c7c2af4235846200245f7921903be122c12541eb81862a0a0e8c23100122fbc24381df0916) (ReplayFast.packedGroup 6 0x64e8c3821882db17ec83f416787b61bf209ac05b0ad9043e25f82b2820f024c99f4011847e47bc00840b98cbe05a488f40ab8092117c02d831102690036024800d00b602ac054801b00463652048c2af153d00360108019243211ac02d81d703c616ec99d812f09b610bc04886d10019024602d842f09b64864097801908d6075c0f185bb00424cec04886cf0019024602d842f0092136c90c812f003211ac0eb81e30b76134c245845526761af44f7802102360a7405c84e9021e07dc04840b98d7a0d5c2c189c500c6024656e863315c50036006829d243204bc99d915506fd0036177884f13920032038c253263501be8a7834e80c713e435183628043006402d804922022cd42a68063123602b43a181d703c601bc010829700e2064c04883f700564a7400184db07e90246031812b123501c60f181ef03ae2984056805b009201c4085810705b225341ad407187ee09640158583253a000c24f83f48043018c59a854d0e86246c0f181ef03ae2984056854f2202006402d804900e204ac11583f7005604548e6846f004205442419085267901c659a854d00c61d0c0379101085e0a82031d10102ce07bc0d38063052e4452031c23b090e44040b381ef034e06a497182d3166a159405d811b05420d5c000807100c6024414a80b900ae161c5d79331006a1e8c3d6909f0e4609d413980810272033c11b816d23ba1cfa0d4c2912229069e0b3812b047601240d4848722020a44971816703e207bc35e81e303ae2cd42b2805b05ea0a1408a89d900c6069c8d3833f04b90a1602d823b0352061c00c804902ce02a4237910105220bd42438357050a4b8c0f881ef0d7a0b4c59a85650236276403186ab09a60a9c0ad8a1d076e0dca153c9d902b62d1452589f1054e2c920d4c167050a4404150801900b6075c0f185bb03510a160b380c700b6059c0eb81e30452096e00c846a8477059c0f181ef03ae0b4c59a91010032016c024823b052e0a4c11491150cda19c406383d90456096c9268a388477059c063819d8032016c024846f0861059e1698b350a9e152c88092e300b6012431c845f2432297488480a9062206740be8453221e422c41981670d220a14756913f0d9a0f142738bf513b20f4c6ff8fe305723ff20b3c66d079e126c827816704750b4e88092e300b60124169863908be486452e9109015206740be8453166a153c26181570aca152c8878499211620cc18b8691050a3ab489f86cd078a139c5fa89d907a613443ef87dd0f52204c41a840d10be3f9a18bc4c30cda0f3c24d8167047640fc708803503a90b4e06381e303de075c0f884c30032016c02489ef08de08ac21842239eae37e402b822281e31e8c3d687a5213e1c8c07842239bf23f6c7e78571071508260f886bc80c73f647ed8f831f9e3f4c7ab840d0b0e04f43d1405b870e082411186e307c20f6c16984890916016c25e806313ba276c2628afa85a7082465a8ced199e0b2422b8d0c841302ec1d583e107b632d41c389d90daa1b7435c83dd07c2338c6818ccf19da1a8c1c182c916ae27e45ad820915e907de29e90190d3e40720d1c679062e068a0bcc6a1060d023e53082d303ed02267b18f4d0596392a041c2430032023c044817901061e7a0d3c3b10751010e121801903f607fc88280ab034e010c27243a9964a0ea458b43b187620edc5884423834a080a0b7c0b102dd0e7600c80c884bb06ac30d839c8213042412e4233846612fa20fc5770066097a209cc15178a30fc96984ab26290c460c0858a85b3049c22f418b995a07bc0bf81750ad902fe05f818b05b20e9211ec29106fd03be867845881db0c44076823c802303bc012801087f31b3c35b43ef94c20fba1fac37900420dfa1f7c2e303f10fa63f784148383070435a416fa4a60b440b742a78fce407a0b9c9c907a5025601c837c808b01140b9809482070a9c08143d9810e1d121bec00107a905ce0b9837c87ab19b402743c38a9e152c3de43bf8546051209ec40502790ed635e925325e90e86030907e864b3f247658e6d1f7e20f47d541238c1603ec091405586460c94011805485830b0432e43998e020ee433543938aba46d41e6434182de0d04251406f85da01ba12cc2590cc20e4a0c9c177025a049c121825907260074058837d03250e4e15a82b307ee10da1bdc52103fd0dce34b8b1e86e3122c22c436f8d2a0de20f0c1e1163d021635786a9010902d619f80b502290d9622986bc86c71a84801435b87421b5c30b929886370afc23442d5960237f215fc5730b921ad2156c3d108720e2214fc09f26410a567c682c920090a2e1918325002e124a143c4450ab613ca0c9c17704b2064c00d861907b10a1635a849d0d7902d605a839900aa019a038c0711c050a062ba85690ade418213bcdf91eae015c7e78df91c5a3f6211ac5030b3d0816288844308b107861da8a8283a315d496641a58aee3c542b38f12829b4aa488b82b50d1613d2008c515002208dc4fe41499fd23eec2968eda81733e141648fe881233d8c1648f4c81170bc41ec40118a2a004452740719bda0b246fc4039834a074403880b903c218f450b81db06de0da43268297000202440458295012600640a6802b064e08141e780c721b6073c0a48f091eb200e4738420588a212a422a9077053d074603880b9052e00040f081d1072d)))) (q (q (q (ReplayFast.packedGroup 6 0x1e5c3c580e7050a040a019d0f900660d8a081cec91e0615dc363870b0ebe068c38940e787822ac41d38315211a3b7c5e58ab6806702ec1d38032803f0d8c1d390f9003e02ec019c00115662ae44e392670f3a1cbc0e98ab4803f04fc8e083630d66040c36c800107821a440dd8033038e039c6588dd5003e0b3416183230ad2048c4aa403380020d8c1e090f90d2200cc0fc81ad1ab20842019c24302ce001c9608032827f46c4081c363078243e418d8103027e1a0c0d2816f05ee08465598ab915622adc3908aa882df1b5c108816f05f506960748001034a0a260dd8202827f0d8c1e0919d0207173c3548319027e0c2c55c89c715762ac40818aa8827f0a242cb828d0be204fa1b9d08d22cd0dae28f837e86c74a3422a837a85a7051c169420983de0822105c38306e60dac01a83ab041600841d68575082a1eb43b1841e84170e0c1b9836b006a0eac1c2838706c6082c22584290719082e1058d79075236121d6c20b19320ea46514385841631841d48c6686e70e0c1b9820b07090dae1c1837304160dac1c2cc1d1ada3584995844b1aa90dae1db838304160dac6da83ad18c2008464c804107090eb610583831b6a00fc1c2c38507610dae10583ad007e0ea45fc8dbb007e0ea4105836b07650eb61db83ad07920f2c0108c5d085e2f021e5cc95085e2f1a1e4c20b00820ea45fc83b3885e36b21d6c20b0766319c0108ca300820eb21d9c57507650ede2ba838306e6082c61d8c310767163428443b18896363a1d4c57507510eb61b58dba86c70d8c81190c8875715d41b9820b187630c41d4c3e90a110e361058dad18ba363401f8384870f14a4292928302c6133a1c2c9cb265d0e0e1b9820b08a6111c61d8c1d184a4cbc3df90b10fa21e8c8648bff08da30a21b9c20b06e60e14214842f1ada353c6b38be10f6233d21b9c387070600ec105838d06e636121c6c5750b7a00ec87887a30f521ebc3f8841b1ae2111c2848d78870f0e0c01d820b070a10bc6bf8dbb17e643c48118362870b14ac293852516e62dda1c1c5750b7a00ec1058429081e0e0c3d48dbb1b261fc428484471b610e0e2ba85bd0076082c207836b0f5236b46c687f10a12111c6d1420b8b9e1b24295852704161b0c292844908a22ddc5bc9333140a154c54a847309ed0dae294852506d50dd62ba840f21fe1e942a190a886e7103c811841a86d70eb420743638a5614a420e435ba58230cc32e408d83560ef40fd40878032023404382d2836300ac24081b08677000469a425f871e0cea019cdf71e0a00cc2bb8aa504be3f143af8201106e18421a0c33f24a50a8e32c8ed8846719cc151405b80b608ca041c05b01050cfe02d84be810b016c042433b80b60d0205ac05b0169044e02d8112866b016c2a3421f80b6087a033c05b00cd017602d805c8633016c18c417b80b605ea0c8c05b0321006e02d801a8333016c0cc40e780b6039a198c05b0b75095e02d82568007016c001432f80b60cd218dc05b09450c5e02d83848623016c19842f380b60cba11ac05b05e505f602d817c8457016c115422980b608a208ac05b022906860d0823485e3016c8e7832e85df4b5c28242e7a202098c00a831a80c3298403042d986d6137a0c7c57b00720a8a083c379031e041a169c05b04861ba2137c4dd1835085e10b82a0835306a476c426985023f2c7aa8fbf1cda3eac7e68f81049e161c1ff803b082a182c2d8917884cf0cb4100425d85220f0c133423180023b32087c05b021d014e76c8f8d1f72014c7f34167848609141ba41218a8a1d7c41b86590d3e0e7a04fc09f0b5e487a02dc26904de00040b38ce904620eac6078ce300b604846244231976a00ec000816719d209bc2b58269261219ea0b3c23102ce0bc405d825c84630004134826f0b0e2ed42b583df07b62f4c02b85b525aa0e2a0b3c2970462059a137c0011a0d097602d83c883a3015c3ca865703a108ee02b8657257a0746859859a837b00047f4419f8aea0f2a029c3ff0c1600c407d82530a5a1f3486491f103a2057c0b187a30dda1de40298cc10b42067c12e40a18ade182c01881d1219247c434c86930f461eb43d287390141026601f83ff0c1603ec11d8411165e316c34c86930f461ea411781bd0ef220dc66085a1258e04e45a186310f1e1e443c68785041a206419d80990b5a09ba15dc03f03a1034e3509188814314b43e6822f0ef216840cf8cc10c1603ec129803f07fe2164069838d0b62200c029825d0b020f8a029c05301421c22069c63107ae04e407d8253007e0ffc3c787910f1a1e14420820d10322dc45b780d30b0217d42d682e70bd909460cf92b710aa0ecc429825100a60832159c03102450abe0008df8854f2ebc3d687230f46427c2c3805718a230643bd92b10e6e01fa14ac0011fb10a16305873284eb00dc018803f1b95097668e884716dd096632b8f6083a3074420742198ad6086211dc56f0c52455c2084227852e001a10cc62922ae2eba0fbcecd05923b120f8c5d9157d009e6fb8fbf1f82009c7e541a99d9e15948c98ed50aca195c0d492c71d9106a676a8657035207c42b2857b1db609fc762815b0c4e19b43048ed304020da416591011c4507c62bd8edb1d9a1a841cf41a9812a15f20d3c0fb0c1643d2038c40500e105be113816e8317016c0c5406b80d60aea0c4c5670311) (ReplayFast.packedGroup 6 0x48040098217051e0a82034c0510af609ac0ff405b80a200b402d806900db2c541e0926b03fd01a6028805b0af6007c97191fd1702005c8b3908d21a20d4418086430b8601a202dc051003e1af489f83c100b609ac2a7804b06e643441a8834d029602bc24a80698a32120a02dcb81035e0d42028c02d003e001c87c89d900a21af489f805304120e9c1e0805b166a0984107854f09e601a41a790d1032647641368293086645dc31684910496164426186590e9e42ec5af4069966a152c0f281d913b208d41508093147209a202dc0510d7a0f041048a3f227e00b4177816c80a300b40288685162a0f04320926b0b8a0adc121800880a3177c2ee802d22f6007c0038019025e04cc6a6845508920a6c38f91cd0cda423400480e10d5e07640f286a9033100b602d802d0a42007c003801900a228fc036806905ed01b6003801f0a42016c02886bd005a445c13781ef08b1016e01682430a4200640d58b1507820aac02d81fb184e1d12028c05100da014401682430a42006436f86d10db2102404281ef03b2049c09682f5044a11243a540858a4200b400f80070376021c1b98084810f090c0fc8b810436021c89c408580024b8c03dd0db040501b6016801f000e0064185806985f209ec11080d901261802028c02d048614842e287d724fa0b8c8de402d8a42007c003802d0da228fc2f7840900b6014490a883b04f20fbc6a6829a80a3007c016915d003e000487c8691147201447e38fbf060e3f2a028c01f005a43e451c80070a421b4402d8a3f00021c7c22a8d4d05160c92016c0510059016e3428a4080a3148400f8007242e09e489f833907820c2a016c521003e014401680538e020702016c051005a0f0402981ef0a42006422c91170f060be2029d0f91472014401683c1003e1a440dd80011f9a3b2c7df856f22ca4bbc3d68fab0ec60a2c3638f0480a300b41e08521000e0c2c13e80f3000e00b41e0830b04f600642ef80850f060642016c01f0a421af419c86630011007e02883c1005a423400f9166805b00b400f8001037600e4211405180724a32016c039251a0f04290913f000e0a4414b802d003e006487c80511702050c1bc837306a9014601c928d0782148489f8007005a007c00c90f90096014406380c906dd01461488495211a0d54083404582ae0e2a019c0570b0e03c2016c03900021c04016801f06e600cc140801f051100ce380802d000e0da4326801f0d2206ec14b82910a420a2c97a803300020ac410582810cfa011415c8052808b3b3c1598fae806728fc17b82fb01b20ed2016c6852195007e01c801f005a285c097802d00724a341e08521003e082400c90f908b2445c83f8379009a2cd43b5854f091a13cc5d9864b040a354a016c0390a42061c87c84db06f24a340ec81e50782007c104801908b200b4009801d0662121c3258bcb050d00b601c928d0a42082421783c108b2445c0c390f909b60de419681d903ca28fc003802d05021dac17b89d901121644189858724ae1da43d58843065500b61198afd022a02cc06e401f8bee0fe2003c02d003e330c87c8033008a01441e081ef03ca076435786a906320cd40348007022a0514258801b00da106463e834b00b501b60e282f9043e0b02034c0510782011400f802d0d5e0cd40f78033198643e4110806d038a0d6c093806880db02c420c4069844201441e08045003e00b4357833506321aa40ec81e50066006487c835b025a0fdc10f8dcf077201b2028c045006600b400f8cc300ba014422a82211986006487c838920e60fc42e280b11f4e1ab420c82ed01b6498c3a2810b02620ff432e405d83ae06ac15640518066007c0038145001a00cc00f8007028a330c87c805107e1001e0be800680a3006c6b981e70672198c32e404580ba00b4019801f198643e41d383c103de07940ec8069022a01140a38051038a457432e4051800e051436f8001029e32c417084db0cba3f2c7aa8df7198a3efa022ccc3003201ec0e2841922f600740228051028901ee36886df258201b400d866a80d3007c0ec81e503de1b6436886df0066330c87c822105a201a40e283530cc601b2034c225043d01762908408806700e4016d28d003e07cc1e0820919860e8200fc363078243e400f86cf0da21c0435786b1006600b402e836b00d201ea02ec363003e0f0435881ae805b0d8c01681dd03d243e41e0801f0d9e1b4438086af0d6200cc000911725ae298428c8c270aaa156c0d7805d06ae01a632e91d900d9017605681e9074e022c176828d00d2017400b834302a6120c082408b82b606dc0b9805189860142034c2ed04ad00b61b1801f0d5e43e41e086cf0da21c04358803300322e040b684eb18c64c4c369837706fe0cb412181f90116086c14182d3005a039a019c0012202098c1328015002e15342a782b506521644989917706fe06dc121847b0bfe07e200fc521003e4704173401f8066007c0008363078243e4081813f0a422e040b380690dbe32c401c835280d31064011801d0d520c6408b8c7d062e01a432e832482cf00cc09f80071baa007c19680e709d504fe081801f06c60f04121814706820cfc20c919c820700cc00f800106c641fc16686b30206001c16c8243262607e40e2821b0105040e161832d1baa039e000836307820e9c87c869103762acc55c8ab124ce)) (q (ReplayFast.packedGroup 6 0x1252082c1930072114424b8d4d038a056c32d8396809f00e45df800107d6013a06bc14b072903562e78e711cfa37140ae8e72817f196406d4019803202fa063c01902a502be00c81b0813b00642c7407d803208aa033c499221d017e1ff85308067012c010826b0a9e002c8808d750196117c48d80a908a6017c25983270066019a02fc0cb08be29741b683ed06c20c440df815480670d9c124402784d6002c6b28001006644041b0854f25c600841d38027200a38047f38ed900be021c0fa8fb908be0c9a013c00b220200cc1b080270d2200041f38d6504d6153c9718281004201f40dd845f015e0f341938381013a06f47678f591fbe3e8c7d78587080616da04ec3ff081a1e8c3bc90b1013a031c30585a11d7e3b142c384a6818f37d47d88f7f1ea6322c0a782fd1995027676d85a11f7501f6005910100660d8400092e30502114c1f3826b0a9e4b8c010807d049e161c04e83ff081a2f7c3bd87ab0c421d5c2e88edb0292316c07a832680671a44000800b07ce35949718281004228b402f807d006602760de869f1fc901f67b1869f1ebd017e802869f200100ce127840d0f560ffc2c38bdf0ef618843ab85d11db6380c01f8032805719f420680350065009e00092e30042012c48d81c3022206ec0a4869f03f9002e00080210056036c135854d25c6012c7e68fbf007e002c7068f8100be02bc7e190f10f461ea43d290b1106e429c66584e3004e114c97040279f7e0ffc7e58189060e217c138859d094e04f421784290c163f1401380d51f55017e7df80db037607d41de92e125de06bc7d5400b80563efc01092e301b60a0402f8df710861ea43f8809d0376001c0fa800b25c23f24287807d16490276971802b1f9a012c010810b0702017c7df83a701b637dc0438fab03863e042d8828110861e9485387a9106e1e8c858876d22020a84136803f07fe3f2c1e780cb015e1a4404b809d0312217c15485f90c9e167408280d680bf00ac7df92e31f96114c9708307085e09c2015c001177e00ac217804e805709ac2a7804b1aea0084015845f015e114c1c987488057031c12a804b00424b8c8808115000207d41508d7503d20cc40dd858f0056050443983bd22e61b3c0d1828b1b6605242ec805e828309540259101022a0a846ba810b03a609e434a831d039205041d241d3977e28e20d1c1af06990456135854f0a964404971804b1aea008400380cb1236001c0548a5d0542114c51f913f17520a3c0d184b3068e04548ad824883471c0c0d18cc8838f00047df409f849e027a0e1c27f21390706000832a836f0bac2ec854080270a44009414182820f1a0dac453236906b695681ac80bf017c0ad41ad94ce42ec529403d9e2a401401e8eda83570f9452541a5a32e49248b641a3800e117c69b419d8d0606d2057c0af265900460688010833705841c54199847e0852002c7390009050e2838142832700e45df40bf89b602fc01c839882e7179437d924a823b1eb4061811c82b305648df4127824e47f2009c25d0026155a09ac42114d103fe0bf81750269020e28e80ff02e61374121812f03f2086c04184fa81ff04bc28e84dd01fd05ce097918a82df1c0c15f416d829a03ba0b3c0c702ce07bc0f181d7066205b20b3c0c702ce075c0f1822903de05b60cd846a82cf008414e80c703c6075c097832f001a06720acd28b058e09c20a9c02b04f6160a033c067064d05461d784531fc901d60a88074829f00d466c414b8cb2073a0a2d1451cd9050e1208abd040e1d1c3fb413fa30a46e2099c70f1cf104c60678c010f421ca436091b682170f1c00383c4818b15ac08540bf8a76146c97a409d9f8648e47c04091826216fc18685cf0002077c0e28f811f9209542bd8b35013a036c01b81cb1f7e0c9422d87a30f5a1ea43d28265213a48043b690b10e4e20dc8538017018a04cc09f918f03b64a842f0844913fe0ca419385ab099246d41c080bf055209b4375870718d20d24048413f8d521abc10b84490bba457c7e18bd91f8904ce0008fbf0aea193409986910d521abc31182170c0a10aa099c64d0b9e00040ed85e106520c9c2d58fcb0702191415485a70b361d02098c451061904b601a857117f90216305803b07fe20f407d82bb219214b440f87cd0f46070c37681590ef202142d0409f8806027a093c047009a065204fc02f0ace027a08bc2931985044e3408bae82172e249069220820f0b840e4405380a61c22082c607094d040e0ec81e5022903de42886c681e70b7478540678226019a078c6650dcd039e48f824c81c300046fb40dd946a30fa06dc0011d950236122808c81b31964802406fa1a2109c2ca806e807b195c01e86c723fe1d7c2a188371971032600084408143425c97c40999d723b6c16d8230811703bc83f408984160a9a043c20b01410216105825080db082c04c4069841644ba02dc20b0a91014e10580f680a3082c404404184160832016c3310531007e00f83031e11007e020803d1d9d001e2908051005a007c036837300a200b487c89d9000e436c144401f800e014401690f903761af41e089d9003e4234211401f80a21252003c051005a007c00390f90d2206ec02d80690d7a014c1e0828b13b2021451c8087147209ac0f481dd0a9608d483440859f7e3b2c9778faa80d300b402d801f000e01a435786a923fa) (ReplayFast.packedGroup 6 0x1a34057410b8002005c0db803c820300046eb8ed9036e3b3a061c4c3018500de26180370187005c0724037802e00dc080811b09860064000803d01e6030c69d810a806f040401b811b098600040b28163021a00e46b2803d0dc22f4418982cb05be01b415780431be904360008247038e44dc1e98fcb19f23d52085ca250bb2288a080c0010986005c07280a31cda059401e80190cb619b409a40a38002359405140f3936617644d740e581e60ebc0728eb281e700041d785d71d6600f42ec90f10f4a429c29c8c6281cb0c1c63140d99e060b7473540a1800203cc73a40659f5e008e8fa8f028033008c00c851b002e001c032802501421a1497a815b0c6a358c06c84cb168227ac0f08d05164d036650d8a450342290a050c0650a36005c00383c50d79019638180170ae6001c28d80230986043400b86bd092e32b404540238032146c00080e500ca005c73e8e71007a15bc35e83a7000e1a4422c8433004610bc214840d13d6371473987a30f5a1e9401a82190f5e1c8c85386090825019600b800109b6001c28d86bd006602ac8408465074e056c00c842f09a6112c0b8863700ca0a9420386b50e06009422790bb014208cc5754065800200f41cd80650b46100404380d881cb006428d8007000239e422f9195092d006600380e50002005c01e82df0176146c00c8023898628fc89f845921760094381833d02de1ad40118bef0cfe038a00cc019000e02ec28d8017021a41fc759863508b2123423990ce81cb07ac4f540d99fd63c0a067c15b000e2d140678357131a0092067c0cf000e0d6406c8b0f02d2055c1ab8007157e18fc26180070cde489c5a481ab15e22b0c2f3826d0815036606782370dfe14dc3fd872d2176005c01e800710ce2cb2067c00713e102e66eb803f0cb20dd2052c035029e062401386a11ead028e6e28e7d006204cc1ba8e7081370b7c71140858a3a018a039c587213e04f460c82671fc1019e00b803c808309647ae403d9fd2028c01e80411c06045c0208e03007a008473f8fe900762dfc7e68f63200a036467c404180e600f403380d91f9a1dac7b1803d00ce008473f90051fd20c840208c8a80e700f403380211cfe00bc7f4900500e63f3465485430ab101ce03390051fd22ebc3d290a7007a166c3b58f6280cf3c548fa8fe880b7059c0248021031642dc2bf403da00a026c190803d1fd20ffc0338edb1c0600c48b287a30f5a427c3b193011e2a02147dd80131ec6093c02b8cf91832314402092b1065a0b840678e7f02be01cc0e4805b0e1202947c74085864200f47f48edb22ca1eb43b18e0326023c543d488371a1602140738caf1cfe009c7ed409b9fd2026c051d1f51e29026e033809b0522271a042c0e70109026e190803d1fd2380c6458f6280e703f407d8ff904023eea033c0671ffe3b6c01e8e031f9a058401880e50f5a1c8c98a84291fe1019e01e8e031db63f3401880671ec629e439187ad0135019e0518ff11f9a3b6c7f4803d1c06166403984c302c200c4802865f00ce0752051d0051db600f47018fcd00620c8405c403d9db6028c2178fff1fd204047e682270079040601f900523ea031478a91371ec5028e0518fff031a13847e680d902b5028e01e80931fd2055c76d803f200a48843d290a70986056432b87cd0146166c7dd83c31ec503967f48edb007e40141908414813743247f440418b0e037c072802f00ae093c68583211fd20ffc654884319b20e2c37a87a3213e30641398139249e20a44178785008240ec080809a820b495c16a40cb9ffa3f8c6ff814f1eb9027604e80ca81a3072c34f8122818317ac8f3811f05d1020e22581b480870e3c02a820f04fe09948ac810a804b00944f3804314f6146c58f8143164900960608b25008629ec58f81270a062c740ce81111632005c041815b13ce03445908001020a0454012816b22d5049e5908b1f0df62c6400b89e701a206942198459017600040cc40c1808629ec4f38b21163203442f2830e808704c458f8007164a279c0218a3d046e2c6459085e5027e16a40608b1b098e049c77c413f963e001c59289e7008628f411b8b191642179419d413182b62c8458c85e5000e2c940218a3d163e35dc093c7fb1056148a041c53b25e9010e26e8083024e010c04a8077017600042258b1f13ce2c8400385b9078e46d42d44127800e020c27f80bb163e0eec4f38b25150e1fec396800123722c62088c0bb002e2c7c167815b022229ec11c91a5179628f469c8b1a822b279c22c843302e6130c265843118862aca088c0c313cd04160dd841714f62c7c4f380c3163204fc549408781ce021a07fc12f032103ae32b859a80bb076402e40e7807e067a021c12f0085035609780fe811300d4044406d8ade01b2050c305026102660008098813b04bc04e4095873a2e3a012c0a10049013e3bd858501d5005e004804f012a00e438f4009802e0004004401780721374093400981ce064c22884550af6013c01c80090d5e1aa46a68495037e125c261842f08520a8410b909d002e04146c1848305e6178c2c982f1242a0c9422a80e7000e064c01c85cf147236cc7b383fb01aa08b406190df15420b5c510410581ce11e418440e78002013c22a80e70a66063c217809481cf064c0ed804f0072041426e84d300121124228871f0af6353484e928f01ce))) (q (q (ReplayFast.packedGroup 6 0x1c1488d6504d6153c2a68565009602b40e48a6118b603d42b083f708a6020c03a9240800f0004971803d0096000c00c800501b63efc0058fcb1f7a10fc06986a1216e2d244f88b45222a135401240038116005c0ab84dd0006065402583e704c60db40038095000200cc24d8668800f001c0198364800b005c1ab804d001600041ab83d5085e000401e8071059210a4026804b012642dc05681bb000e00146eb8ed11d9e3b6401a8585054632a2002c04d00960d5c04e8001007a00140238dfa800b000401e857122ca1eb4002816101723802049c00103ee3e146f68f870ae201640cd40718852000401e82311fa210bc14a856700020abc02c816107163f3a026c001007a010402680710852019a03bc429008101c6000803d009a01c4020807701260b7c2178dc4812701dc020842f055d01de000803d00b2058404980770529024e0b08059000200f41f980778ace0e2c23840718002026c1184067800239cc16f8fd0809b0204049804d009f01dc027404d8972010c000803d06ae3b6405f804d0145013e0208001007a02dc0278ecf030a01c2027c001008213740278001008200f426e8067003b00741b840b7800200f41898e010086028c32c804c8127024c0008275014600f403080b708221eb439c92872626164405ec0431f7102de9898e7c8147000403093131fcd024e0b08001010237ec1898043094237d2040c42f0081019e000803d1d9e15c402084110f4a429c03384291da1019e76c82a318290076020848b0039018626d8040809b15bc0208001009a20e43d58411082a00d46e2404d8ade0004963839f0bfa1a7c2428fb68083005c00180e4805f0bb4087401580020362001c00100ce000c0ab809306fa00e401e8041065a0d9c0a38f231986098c1328b8f220a00540d480a305be00bc00983450dde0cdc1e784b31dfa05ec24b402f800200bc1be404186fa027c000802f812600e401e80670006055c140802f0bd201042388037082a1eb4391808100ae01847ab404180020df401c803d0126019c0268041008616440db8312808300042f48281007a000c0ab86ef016e02f40208374817b10543d290a70d7617640d38100816f37d49588f52813f0a44074404d800207046fd8fe71d9e010c97d8fae805f0004049837d0072019c0018157009a330c3b5812f02ea05fc59a836d0a9a027c1e780b71ce237ec7ac8fe7005e015c88e80ea816f1a4405b859105d60c4a05bc003067e0ccc0878129018d027e01c800302ae000423880610445024e03380030117024c87140678002019c6b283d480cf000473c8017007a3ff46ff806704e20f4c7f185b50822150c3d487a5106e429c2d385d920e9019e0008e7900ce005c01e82cb1f123f8c02184111f6a1eac12980011fc60ffc6ff8ffd0ace182c0438ed50ed63d7404f80ca80cf00040458066816700040d940af803a116201dc5cf0002000c1e88471009a0ffc2b88063011600ec13184871cfa39dc304804f006e00d45d7818924e61eac2e9859d028a1d5c148824f1c95013e73e9137044e10b40a2804e807700042e7806308e20b7c01d840f0f521eac41b85cf07a20004001808b08e215c41ff804d04c6121c14a8fd30c1241d40cb82911eae0624127809f8b0e174c3ab408b8002183a00ec5cf0002000c00e8e791d663f8c165803b19863e2434d8ffd0b9a329c20782e11f6a1ea4305883720ea09c46b282911bfe33147ae401d8b9e046c04f808b166a121c2a680ef088a2fbc0578565003a01c2057c00124b20b2c7c5408b813e173c045409f80e2110c04f80011cf60b2c243814d1f15027e2b88487003b1a7c00c801d09c64aa41e681bb0b1a143200ec5cf01162cd42a68cc30d3e173c1d380010236000c00c840d01de1ea43d284450b2220dc3f890a7003a02cc5f7885f09a606ec08186590caa03fc2878137061a0d840d640718b9e000c0008fe30382121c2458459016e05b2037cdfb1eb2111c04f8fde806f000401b404782c213c2001c0c30986000400b8003008e44dc11383d300de39b47df8fcb1a123d52037c00100de01c40e08fe71eb2070c15e8fae80e3000401e80711cfa392c18385d917bd01c6000803d0ade10443d290a70f5220dc000803d258e01c42c881c31f7101c62d385d9060d01be000847100c239bc14a8f5700760312030c001007a05e41f940379b8a0b7c1574003818600dc26180010006330c0d482648007000400b803d000637147008dfb08b6195c18387a50bb2180a001c0c3006e00042618017007a04040268431082e15bc0018e7108e207047f386570596070c7d782530c1601bc2d3880d216201847ac823b0d7e037c17080c10b9a30e47ef4061886200043b587110cda01847df406f8002130c00b803d0596195c00c85d90ba601bc7ac876b237d01be32b858701d62014406840312e2427c0928c508007030c01b80010986005c01e8101009a00d4085859107e60a540e18fb90c1601bc2ec927307a60a440018f6080df00dc00084c3002e00f408080c307e60a542c8804d038610c40018f610ed61c443368fcb00c301bc6d940038002130c00b8591018600dc01e8101009a0fcc14a81c31f72094c0848b350a9a152c73e856f10861e8c01a83ff0862015c64580bd0e1201c407a8ff7221212240f2845901de018400180b71cd2) (ReplayFast.packedGroup 5 0x2401e80210082046c002804f030a001a002c009000600840008013000a00f4057800300421374020401380060084245804080230004005c03d003a0102002c0030002002401e856f004201042388037000a019c02c8045000f122c01d40058006008403b40038006001400080070bd2005c01e806100163efc76781c11ce211c46b280431fce3ebc07d860b00223f94037809f047a164c0358118802315bc068400b8002001c00b803d001600a46b28e011db216441f98087017a0a52005c0170022000400385e90ad610543d290a7008200f42ec80291aca10a4013801300162f147ad40278baa0004013802b04a615ac305805f0b0a3b440438dfc80571764000869f1f6e14740dc4029800200f4003800519ce036c7368197061a0b2c021806d1f55009e7118dc5010e39aa008c011002e000c89b8001000e17a4002803d0312009c06d80e10122065c04380431f55009e0018019052207c2008c001000e00140058f551d7e392c01c8d65007a379c16582df010e3d347ab80431ea5002e0038041085e000400385e919b233e437a8587049e15ac20a87a3213e0ffc00180410032005c214803d020a174c2fa88030c620f5c303860b00a21c6c278400780024b8c880803d000e3594148800b0066009c0dd81f500224b7c3d187a9213e1fc40158dd71db23afc0808ed7014a1f0462880290a1d00ae008803f0016009c01981f503760004025800704d644041488d650a9a1594001801925de00c470680431f7200ac7a9403180024b8c01e92df0f521fc43d190b122020a446b2826b0aca02ec0188e011ec240047c68c8b0896143c2d88ff30722029c10e843c80634b7c3d290a700020c7c18389f1168a23c45964011801600cc0fa81bb0002001c13592e3004e44041488d650aca00f405d8ecf1bf63f9c7ac8fe50062074402b81231fc63ebc214804308963f747c28fa31fbe01cc053871d0fda203406e807f0a1e23c435d400ba202001c1488d6504d6153400092e3007a012c05d80030032002c7678dfb1fce3d647e781d105921a847c28b4913e242dc53085f908a6023459680111689002e88080070522359400092e3007a002c6eb8ed91d7e07dc02b812d020e264a005c03f07fe440400382911aca09ac2a7800125c600f402580030032001486487a3213e002c22f932d123618e404b84f1006a0a541578f5704ee3e0c1ae815f00f2093c089899305ca014a01ac00101ce0b2424d8f7f06c20e8c194400ba202001c1488d6504d6159400092e3007a000c00c81bb0a5a002c2788c5b01f2011c1648f8d1bda00d47a64047852a0abc7ab803582be0222005c1bb2202)) (q (ReplayFast.packedGroup 4 0x401e800308a6112c00590db003e1a7c24a81bf0c6e003c0328f091d9e182c07b400fa1e21ea441b8caf0045002e0048453000600040c181508013000c00886d307a2000483f8009016203341d785d7007a15c41ff804121e21e8c3d687a921621f2c39c8837001613ac250801509fa329c15a907d014216ac009848501660b74007829f18e63bac786824f0c1247ec07e90c725ee142c27788030d322cbc117813b0c5e1624034401380060e82008c00320fe002410983d104420d041688001000a0ebc020803d0032004400a80810192021c00e84ea802303c412f4009808210bc0018041001213ac2458003000a0f4400080af0079002e001800500220f42004c00301920ebc000803d00120584948800b010e0052005c00320fe0f44002801909fa1e641e68055048a02d2004c003000a0f441d78001007a0064004801509fa191c1d04009800a006407980030002175c07d80090a7e38ca004c11d0821001626e8041000a12ba003c00307a248742bf40058006001406a812f0156012431c9219015205f41df4005802e00040018041030e1b4c030803d26264a4a001c003004201040048005000e061c0bb8181032e0c3459a8cc30a9a41a4171802f0035001e00180210012000401e8041000e000c01080010012002a002c0030002) (q (ReplayFast.packedGroup 3 0xf42b780070132001422f801f001a004424a84970b960b6c784800f0026187427180e2801b000c0058001007a1a842e5400580160004042851d0376002c0008003000e15fc002808d048a023c4f7855b065201ea002c025001a0d5c00580010006001c04c8009017600f4002801909e227c45a48b4509aa058c076400d80160004001803d000a00640f6911509e2009428e835f00c6033a003c0090006002c2bf80ad000a001c02d800d00ba04ac0f1825b058a01f401640139e0e3c440e692f08017002c008c4530011002e0028009195a000c000800b007a0bfc1ca801f039e035c1ba8f0902423b3a005c0090316) (ReplayFast.packedGroup 0 0x2e0024001800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30333 : (runProg 6 (evenMask 217) (s30333,get4 s30333 0) p30333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [30] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h20 h22 h26 h58 h86 h88 h90 h100 h102 h104 h106 h116 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30333 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R (R Z7561 u88 88) u116 116),(R u1 Z3 1)⟩,⟨Z723,(R Z4857 u72 72),Z723,Z723⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6032,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2883 u40 40),(R (R Z6803 u88 88) u116 116),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),(R Z4008 u72 72),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z952,(R (R Z5110 u26 26) u90 90),Z952,Z952⟩,⟨Z2122,Z6189,Z2122,Z2122⟩,⟨(R u127 Z3152 127),Z6960,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4364,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u22 Z1185 22),(R (R Z5503 u112 112) u120 120),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2351,(R Z6384 u88 88),Z2351,Z2351⟩,⟨(R u127 Z3291 127),Z7200,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z604,Z4688,Z604,Z604⟩,⟨Z1447,Z5855,Z1447,Z1447⟩,⟨(R u49 Z2595 49),(R Z6592 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3561,(R Z7399 u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3820,(R Z7650 u98 98),(R u65 Z26 65)⟩,⟨(R u79 Z751 79),(R Z4917 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1789 u36 36),Z6066,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u58 Z2966 58),Z6885,(R u58 Z2966 58),(R u58 Z2966 58)⟩⟩,⟨⟨(R u1 Z206 1),Z4064,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5188 u112 112),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2197,Z6226,Z2197,Z2197⟩,⟨(R u58 Z3195 58),(R Z6989 u116 116),(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R (R Z4412 u26 26) u90 90) u120 120),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1280,(R (R (R Z5539 u26 26) u90 90) u120 120),Z1280,Z1280⟩,⟨(R u102 Z2394 102),Z6444,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3357,Z7227,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z622 15),Z4732,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1496,Z5890,Z1496,Z1496⟩,⟨(R Z2669 u20 20),Z6668,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3620,Z7442,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R (R Z7694 u98 98) u116 116),(R u1 Z45 1)⟩,⟨(R u15 Z768 15),(R (R Z4973 u26 26) u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1905 102),Z6104,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z3056 127),Z6912,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u22 Z259 22),(R (R Z4134 u26 26) u90 90),(R u22 Z259 22),(R u22 Z259 22)⟩,⟨(R u22 Z1081 22),(R (R Z5244 u20 20) u120 120),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2241,Z6272,Z2241,Z2241⟩,⟨(R u63 Z3234 63),Z7057,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4470,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1371,(R (R (R (R Z5581 u26 26) u90 90) u112 112) u120 120),Z1371,Z1371⟩,⟨(R u49 Z2514 49),Z6504,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3437,Z7263,Z3437,Z3437⟩⟩,⟨⟨Z680,(R Z4766 u72 72),Z680,Z680⟩,⟨Z1536,Z5959,Z1536,Z1536⟩,⟨(R u113 Z2731 113),Z6714,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3668,(R Z7503 u88 88),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R (R Z7766 u98 98) u116 116),(R u1 Z104 1)⟩,⟨Z906,Z5049,Z906,Z906⟩,⟨(R Z2001 u40 40),Z6155,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3096,Z6937,Z3096,Z3096⟩⟩,⟨⟨Z356,(R Z4210 u20 20),Z356,Z356⟩,⟨Z1129,(R (R Z5311 u20 20) u120 120),Z1129,Z1129⟩,⟨(R u100 Z2288 100),Z6344,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u127 Z3258 127),Z7116,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z579,Z4548,Z579,Z579⟩,⟨Z1425,(R Z5739 u112 112),Z1425,Z1425⟩,⟨(R u113 Z2537 113),(R Z6555 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3495,(R (R Z7317 u88 88) u116 116),Z3495,Z3495⟩⟩,⟨⟨Z707,(R Z4811 u72 72),Z707,Z707⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5991 u98 98),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2801 u86 86) u120 120),Z6753,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3732,(R (R Z7525 u88 88) u98 98),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3773,Z7573,(R u1 Z8 1)⟩,⟨(R u15 Z734 15),(R (R Z4890 u72 72) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6040,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u58 (R u49 Z2920 49) 58),Z6824,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R u100 Z176 100),(R Z4028 u72 72),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z965,(R (R Z5114 u26 26) u90 90),Z965,Z965⟩,⟨(R u106 Z2169 106),(R Z6196 u98 98),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3163 127),Z6971,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4380 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1192,(R (R (R Z5517 u26 26) u90 90) u112 112),Z1192,Z1192⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z6392 u88 88) u116 116),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3317,(R (R Z7205 u88 88) u98 98),Z3317,Z3317⟩⟩,⟨⟨Z608,(R Z4700 u120 120),Z608,Z608⟩,⟨Z1466,(R (R Z5863 u112 112) u120 120),Z1466,Z1466⟩,⟨(R u49 Z2607 49),Z6608,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3579,(R Z7406 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3828,Z7665,(R u65 Z32 65)⟩,⟨(R u79 Z755 79),(R Z4931 u20 20),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6079,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u58 (R (R Z2990 u26 26) u42 42) 58),Z6896,(R u58 (R (R Z2990 u26 26) u42 42) 58),(R u58 (R (R Z2990 u26 26) u42 42) 58)⟩⟩,⟨⟨(R u65 Z221 65),Z4078,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1049,(R (R (R Z5208 u20 20) u26 26) u90 90),Z1049,Z1049⟩,⟨Z2210,Z6236,Z2210,Z2210⟩,⟨Z3212,(R Z6999 u98 98),Z3212,Z3212⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4416 u26 26) u90 90),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1286 u90 90),(R (R (R (R Z5563 u26 26) u90 90) u103 103) u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6460,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3392,(R Z7238 u98 98),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z646 79),(R Z4740 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u22 Z1502 22),(R Z5914 u98 98),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6680 u116 116),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3637,(R Z7486 u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,Z7703,(R u65 Z66 65)⟩,⟨(R (R Z810 u72 72) u112 112),(R (R Z4977 u26 26) u90 90),(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z6114 u88 88),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z3063 127),Z6917,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u102 Z291 102),Z4146,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u22 Z1085 22),(R (R Z5287 u20 20) u103 103),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2252,(R Z6284 u116 116),Z2252,Z2252⟩,⟨(R u63 Z3244 63),(R Z7082 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4500 u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1382,(R (R (R Z5585 u26 26) u90 90) u120 120),Z1382,Z1382⟩,⟨(R u49 Z2524 49),(R Z6524 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3454,Z7288,Z3454,Z3454⟩⟩,⟨⟨Z688,(R (R Z4773 u20 20) u72 72),Z688,Z688⟩,⟨(R Z1549 u90 90),Z5964,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2743 113),Z6720,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3688,(R Z7508 u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3958 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z914 u90 90),(R Z5054 u120 120),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2096,Z6164,Z2096,Z2096⟩,⟨(R (R Z3119 u116 116) u122 122),Z6944,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z370,(R Z4236 u20 20),Z370,Z370⟩,⟨Z1153,(R (R Z5420 u26 26) u90 90),Z1153,Z1153⟩,⟨Z2303,(R Z6354 u88 88),Z2303,Z2303⟩,⟨(R u127 Z3263 127),Z7173,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z585,(R (R Z4638 u103 103) u120 120),Z585,Z585⟩,⟨Z1429,(R (R Z5747 u112 112) u120 120),Z1429,Z1429⟩,⟨(R u58 (R u49 Z2543 49) 58),(R (R Z6560 u98 98) u116 116),(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,⟨Z3505,Z7341,Z3505,Z3505⟩⟩,⟨⟨Z711,(R (R (R Z4820 u26 26) u72 72) u90 90),Z711,Z711⟩,⟨Z1630,Z6000,Z1630,Z1630⟩,⟨(R u63 Z2820 63),Z6768,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3739,(R (R Z7529 u88 88) u98 98),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3795,(R Z7595 u98 98),(R u1 Z18 1)⟩,⟨(R u79 Z743 79),(R (R (R Z4898 u72 72) u112 112) u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6048 u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2930 49),Z6835,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z4036 u72 72) u112 112),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z998,Z5146,Z998,Z998⟩,⟨(R (R u106 Z2185 106) u122 122),Z6212,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨Z3177,(R Z6979 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4400 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1202,(R (R Z5521 u26 26) u90 90),Z1202,Z1202⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6404,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3322,(R Z7211 u88 88),Z3322,Z3322⟩⟩,⟨⟨Z613,(R (R Z4712 u112 112) u120 120),Z613,Z613⟩,⟨Z1479,Z5868,Z1479,Z1479⟩,⟨(R u113 Z2632 113),Z6616,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3595,Z7423,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3832,(R Z7679 u116 116),(R u1 Z37 1)⟩,⟨(R u15 Z760 15),(R Z4936 u20 20),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u116 116),Z6087,(R (R u100 (R Z1868 u98 98) 100) u116 116),(R (R u100 (R Z1868 u98 98) 100) u116 116)⟩,⟨(R u63 Z3025 63),Z6902,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4100,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1071 u86 86),(R (R (R Z5223 u20 20) u26 26) u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2225,Z6244,Z2225,Z2225⟩,⟨Z3219,(R Z7028 u116 116),Z3219,Z3219⟩⟩,⟨⟨(R u106 Z500 106),Z4426,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1356,(R (R (R Z5573 u26 26) u90 90) u112 112),Z1356,Z1356⟩,⟨Z2470,Z6476,Z2470,Z2470⟩,⟨Z3399,Z7244,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z657 79),(R Z4749 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u22 Z1509 22),Z5934,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2707 49),(R Z6691 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3644,(R Z7493 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,Z3875,(R Z7724 u116 116),Z88⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5009 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z6130 u98 98),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u58 Z3075 58),Z6923,(R u58 Z3075 58),(R u58 Z3075 58)⟩⟩,⟨⟨(R u15 Z309 15),Z4172,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u22 Z1089 22),(R (R Z5299 u20 20) u112 112),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z6296 u88 88),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3250 127),(R Z7086 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4524 u103 103),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1390,Z5645,Z1390,Z1390⟩,⟨(R u113 Z2528 113),(R Z6536 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3462,Z7305,Z3462,Z3462⟩⟩,⟨⟨Z692,(R (R (R Z4781 u20 20) u72 72) u120 120),Z692,Z692⟩,⟨Z1553,(R Z5973 u88 88),Z1553,Z1553⟩,⟨Z2755,(R Z6728 u116 116),Z2755,Z2755⟩,⟨Z3703,(R Z7513 u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3982 u20 20) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z939 u20 20),(R (R Z5070 u20 20) u120 120),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z2108 u42 42),Z6176,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z3123 u116 116) u122 122),(R (R Z6949 u88 88) u98 98),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R Z378 u40 40),(R (R Z4244 u20 20) u120 120),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1171,(R (R Z5430 u26 26) u90 90),Z1171,Z1171⟩,⟨Z2318,(R Z6360 u88 88),Z2318,Z2318⟩,⟨(R u63 Z3267 63),(R Z7188 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z591,(R Z4647 u103 103),Z591,Z591⟩,⟨Z1439,Z5752,Z1439,Z1439⟩,⟨(R u49 Z2547 49),Z6571,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3540,(R Z7350 u116 116),Z3540,Z3540⟩⟩,⟨⟨Z715,(R (R (R Z4825 u26 26) u72 72) u90 90),Z715,Z715⟩,⟨Z1648,(R Z6018 u116 116),Z1648,Z1648⟩,⟨(R u127 Z2850 127),Z6782,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3746,(R Z7537 u88 88),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3808,Z7639,(R u65 Z22 65)⟩,⟨(R u79 Z747 79),(R Z4903 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1783,Z6058,Z1783,Z1783⟩,⟨(R u113 Z2955 113),Z6854,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4044 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1017 u88 88),(R Z5180 u120 120),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2189,Z6219,Z2189,Z2189⟩,⟨(R u58 Z3188 58),Z6984,(R u58 Z3188 58),(R u58 Z3188 58)⟩⟩,⟨⟨Z455,(R (R (R Z4408 u26 26) u90 90) u112 112),Z455,Z455⟩,⟨(R Z1259 u26 26),(R (R (R Z5534 u26 26) u90 90) u103 103),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2384,Z6430,Z2384,Z2384⟩,⟨Z3327,Z7218,Z3327,Z3327⟩⟩,⟨⟨Z617,(R Z4720 u112 112),Z617,Z617⟩,⟨Z1490,(R Z5872 u120 120),Z1490,Z1490⟩,⟨(R u113 Z2636 113),Z6654,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3615,(R Z7431 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3848,(R Z7688 u98 98),(R u1 Z41 1)⟩,⟨(R u15 Z764 15),(R (R Z4966 u26 26) u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1892 u38 38),Z6094,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z3045 127),Z6906,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z244,(R Z4112 u120 120),Z244,Z244⟩,⟨(R u22 Z1077 22),(R (R (R (R Z5231 u20 20) u26 26) u90 90) u112 112),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2236,(R Z6254 u98 98),Z2236,Z2236⟩,⟨(R Z3226 u122 122),(R Z7039 u88 88),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4458 u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1364,(R (R (R Z5577 u26 26) u90 90) u112 112),Z1364,Z1364⟩,⟨(R u49 Z2509 49),Z6486,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3420,(R Z7251 u98 98),Z3420,Z3420⟩⟩,⟨⟨Z669,(R Z4757 u72 72),Z669,Z669⟩,⟨Z1516,Z5946,Z1516,Z1516⟩,⟨(R u49 Z2718 49),(R Z6702 u116 116),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3661,(R (R Z7498 u88 88) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R Z7739 u98 98),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5034 u103 103),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 (R Z1975 u98 98) 102),Z6148,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u58 Z3086 58),(R Z6932 u88 88),(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4180 u120 120),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u22 Z1093 22),(R (R (R Z5307 u20 20) u112 112) u120 120),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u100 Z2277 100),Z6330,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u127 Z3254 127),(R (R Z7092 u88 88) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z567,(R Z4538 u112 112),Z567,Z567⟩,⟨Z1400,(R Z5705 u120 120),Z1400,Z1400⟩,⟨(R u113 Z2532 113),(R Z6546 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3467,(R (R Z7310 u88 88) u98 98),Z3467,Z3467⟩⟩,⟨⟨Z703,(R Z4802 u72 72),Z703,Z703⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5982,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u22 Z2768 22),Z6737,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3722,(R (R Z7519 u88 88) u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z146,(R Z4000 u72 72),Z146,Z146⟩,⟨Z948,(R (R Z5103 u26 26) u90 90),Z948,Z948⟩,⟨(R u106 Z2115 106),Z6182,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3137 63),(R Z6954 u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4316 u26 26) u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1179 u88 88),(R Z5460 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2344,(R Z6366 u88 88),Z2344,Z2344⟩,⟨(R u63 Z3271 63),(R Z7192 u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z599,(R Z4682 u120 120),Z599,Z599⟩,⟨(R Z1443 u90 90),(R (R (R Z5832 u103 103) u112 112) u120 120),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2551 49),Z6587,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3553,Z7390,Z3553,Z3553⟩⟩,⟨⟨Z719,(R Z4848 u72 72),Z719,Z719⟩,⟨(R Z1656 u88 88),Z6023,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2870,(R Z6795 u88 88),Z2870,Z2870⟩,⟨Z3760,(R Z7555 u88 88),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,(R Z7562 u88 88),(R u1 Z4 1)⟩,⟨(R u15 Z728 15),(R Z4858 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6034,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2884 u40 40),(R Z6804 u88 88),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4018 u72 72) u103 103),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z960,(R (R (R Z5111 u26 26) u90 90) u112 112),Z960,Z960⟩,⟨Z2135,Z6190,Z2135,Z2135⟩,⟨(R u127 Z3153 127),Z6962,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4374 u26 26) u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u22 Z1186 22),(R Z5506 u120 120),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2352,(R Z6386 u88 88),Z2352,Z2352⟩,⟨(R u127 Z3294 127),(R Z7202 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z605,Z4692,Z605,Z605⟩,⟨Z1452,(R (R Z5857 u112 112) u120 120),Z1452,Z1452⟩,⟨(R u49 Z2596 49),Z6594,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3572,(R Z7400 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,Z7655,(R u65 Z28 65)⟩,⟨(R u79 Z752 79),(R Z4918 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1799 100),Z6068,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u58 (R Z2986 u42 42) 58),(R Z6887 u88 88),(R u58 (R Z2986 u42 42) 58),(R u58 (R Z2986 u42 42) 58)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4066 u26 26) u90 90),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z5190 u120 120),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2198,Z6227,Z2198,Z2198⟩,⟨(R u58 Z3196 58),Z6990,(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z4413 u26 26) u90 90),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R Z1282 u90 90),(R (R Z5540 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2401,(R Z6454 u98 98),Z2401,Z2401⟩,⟨Z3359,Z7233,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z630 15),(R Z4733 u72 72),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1497,(R Z5898 u88 88),Z1497,Z1497⟩,⟨(R (R Z2670 u20 20) u36 36),Z6675,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3632,(R Z7445 u98 98),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R Z7695 u98 98),(R u65 Z62 65)⟩,⟨(R u79 Z785 79),(R (R Z4974 u26 26) u90 90),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1906 102),Z6106,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z3057 127),Z6913,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u22 Z261 22),(R (R Z4136 u26 26) u90 90),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u22 Z1082 22),(R (R Z5265 u20 20) u120 120),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2242,Z6276,Z2242,Z2242⟩,⟨(R u63 Z3235 63),Z7066,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4482 u103 103),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1375,(R (R (R Z5582 u26 26) u90 90) u112 112),Z1375,Z1375⟩,⟨(R u49 Z2515 49),Z6512,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3439,Z7266,Z3439,Z3439⟩⟩,⟨⟨Z682,(R Z4767 u72 72),Z682,Z682⟩,⟨Z1542,Z5960,Z1542,Z1542⟩,⟨(R u113 Z2732 113),Z6716,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3680,(R Z7504 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R Z7846 u116 116),(R u65 Z115 65)⟩,⟨(R (R Z911 u86 86) u90 90),Z5050,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R Z2002 u40 40),Z6156,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3107,Z6940,Z3107,Z3107⟩⟩,⟨⟨Z359,(R (R Z4222 u20 20) u103 103),Z359,Z359⟩,⟨Z1130,(R Z5312 u20 20),Z1130,Z1130⟩,⟨Z2295,(R Z6350 u88 88),Z2295,Z2295⟩,⟨(R u127 Z3259 127),Z7126,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z580,Z4550,Z580,Z580⟩,⟨Z1426,(R Z5740 u120 120),Z1426,Z1426⟩,⟨(R u113 Z2540 113),(R Z6556 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3496,(R Z7318 u88 88),Z3496,Z3496⟩⟩,⟨⟨Z708,(R Z4812 u72 72),Z708,Z708⟩,⟨Z1606,(R Z5992 u98 98),Z1606,Z1606⟩,⟨Z2806,(R Z6754 u98 98),Z2806,Z2806⟩,⟨Z3733,(R (R Z7526 u88 88) u98 98),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3774,Z7576,(R u1 Z9 1)⟩,⟨(R u15 Z739 15),(R (R Z4891 u72 72) u120 120),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6042,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u58 (R u49 Z2921 49) 58),Z6827,(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R u100 Z177 100),(R Z4030 u72 72),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z966,Z5136,Z966,Z966⟩,⟨(R u106 Z2175 106),Z6198,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u127 Z3164 127),(R Z6972 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4389 u26 26) u90 90) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u22 Z1196 22),(R (R (R Z5518 u26 26) u90 90) u120 120),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6393 u88 88),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3318,(R Z7207 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z610,Z4704,Z610,Z610⟩,⟨Z1470,(R Z5864 u112 112),Z1470,Z1470⟩,⟨(R u49 Z2608 49),Z6610,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3589,(R Z7407 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,Z7673,(R u65 Z34 65)⟩,⟨(R u79 Z757 79),(R (R Z4933 u20 20) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6080,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u58 (R (R Z2991 u26 26) u42 42) 58),(R Z6898 u116 116),(R u58 (R (R Z2991 u26 26) u42 42) 58),(R u58 (R (R Z2991 u26 26) u42 42) 58)⟩⟩,⟨⟨(R u65 Z225 65),Z4080,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1063,(R Z5211 u20 20),Z1063,Z1063⟩,⟨Z2212,(R Z6238 u88 88),Z2212,Z2212⟩,⟨Z3213,Z7003,Z3213,Z3213⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4418 u26 26) u90 90),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1287,(R (R (R Z5564 u26 26) u90 90) u103 103),Z1287,Z1287⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6464,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3393,Z7239,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z647 79),(R Z4745 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1503,Z5918,Z1503,Z1503⟩,⟨Z2700,Z6682,Z2700,Z2700⟩,⟨Z3639,(R Z7489 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,Z7706,(R u65 Z67 65)⟩,⟨Z811,(R (R Z4978 u26 26) u90 90),Z811,Z811⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6116 u88 88),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z3068,(R Z6918 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4158 u103 103),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u22 Z1086 22),(R (R (R Z5289 u20 20) u103 103) u120 120),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2261,Z6286,Z2261,Z2261⟩,⟨(R u63 Z3247 63),(R Z7083 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4502 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1387,(R (R Z5586 u26 26) u90 90),Z1387,Z1387⟩,⟨(R u113 Z2525 113),Z6528,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3456,(R Z7290 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z689,(R (R Z4778 u20 20) u72 72),Z689,Z689⟩,⟨(R Z1550 u86 86),Z5968,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2744 113),(R Z6721 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3697,(R (R Z7509 u88 88) u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3976 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5055 u120 120),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2102,Z6170,Z2102,Z2102⟩,⟨(R Z3120 u122 122),(R Z6946 u88 88),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4241 u20 20) u120 120),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1154,(R (R (R Z5427 u26 26) u90 90) u112 112),Z1154,Z1154⟩,⟨Z2304,(R Z6356 u88 88),Z2304,Z2304⟩,⟨Z3264,(R Z7174 u88 88),Z3264,Z3264⟩⟩,⟨⟨Z586,(R (R Z4640 u103 103) u120 120),Z586,Z586⟩,⟨Z1430,(R Z5749 u112 112),Z1430,Z1430⟩,⟨(R u49 Z2544 49),(R Z6562 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3506,(R Z7343 u98 98),Z3506,Z3506⟩⟩,⟨⟨Z712,(R (R (R (R Z4822 u26 26) u72 72) u90 90) u112 112),Z712,Z712⟩,⟨Z1631,Z6008,Z1631,Z1631⟩,⟨(R u63 Z2826 63),Z6777,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3741,(R Z7534 u88 88),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3797,(R Z7633 u98 98),(R u65 Z19 65)⟩,⟨(R u79 Z744 79),(R (R Z4899 u72 72) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6052,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2932 49),(R Z6836 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u100 Z187 100),(R (R Z4038 u72 72) u120 120),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z999,(R Z5166 u103 103),Z999,Z999⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u122 122),Z6214,(R (R u106 (R Z2186 u98 98) 106) u122 122),(R (R u106 (R Z2186 u98 98) 106) u122 122)⟩,⟨(R u58 Z3182 58),Z6980,(R u58 Z3182 58),(R u58 Z3182 58)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4402 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1207 u20 20),(R (R (R Z5528 u26 26) u90 90) u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u106 Z2380 106),(R Z6410 u98 98),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3324,(R (R Z7212 u88 88) u116 116),Z3324,Z3324⟩⟩,⟨⟨Z614,(R Z4714 u112 112),Z614,Z614⟩,⟨Z1480,(R (R Z5869 u112 112) u120 120),Z1480,Z1480⟩,⟨(R u113 Z2633 113),(R Z6619 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3596,(R Z7424 u98 98),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3842,Z7680,(R u1 Z38 1)⟩,⟨(R u15 Z761 15),(R (R Z4952 u26 26) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1871,Z6088,Z1871,Z1871⟩,⟨(R u63 Z3036 63),(R Z6903 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4104,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z5224 u20 20) u26 26) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2229,Z6248,Z2229,Z2229⟩,⟨Z3223,Z7029,Z3223,Z3223⟩⟩,⟨⟨(R u106 Z503 106),Z4428,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1357,(R (R (R Z5574 u26 26) u90 90) u120 120),Z1357,Z1357⟩,⟨Z2477,Z6480,Z2477,Z2477⟩,⟨Z3412,(R Z7245 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z658 79),(R Z4750 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1510,Z5935,Z1510,Z1510⟩,⟨(R u49 Z2712 49),(R Z6692 u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3647,(R Z7495 u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3878,Z7725,(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5011,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6132 u98 98),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z3079,Z6927,Z3079,Z3079⟩⟩,⟨⟨(R u15 Z315 15),(R Z4174 u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u22 Z1090 22),(R Z5301 u20 20),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R u106 (R u100 Z2270 100) 106),(R Z6310 u98 98),(R u106 (R u100 Z2270 100) 106),(R u106 (R u100 Z2270 100) 106)⟩,⟨(R u127 Z3251 127),(R Z7089 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4530,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1392,Z5661,Z1392,Z1392⟩,⟨(R u113 Z2529 113),(R Z6538 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3463,(R Z7307 u88 88),Z3463,Z3463⟩⟩,⟨⟨Z694,(R (R Z4782 u20 20) u72 72),Z694,Z694⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5974 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u22 Z2757 22),Z6729,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3716,(R Z7516 u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3984 u20 20) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z940 u20 20),(R Z5071 u20 20),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u106 Z2110 106),(R Z6177 u88 88),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3124,(R Z6950 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R Z379 u40 40),(R Z4250 u20 20),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1174,Z5432,Z1174,Z1174⟩,⟨Z2319,(R (R Z6362 u88 88) u98 98),Z2319,Z2319⟩,⟨(R u63 Z3268 63),Z7189,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z593,(R Z4648 u103 103),Z593,Z593⟩,⟨Z1440,(R (R Z5824 u103 103) u112 112),Z1440,Z1440⟩,⟨(R u49 Z2548 49),Z6572,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3542,Z7351,Z3542,Z3542⟩⟩,⟨⟨Z716,(R Z4827 u72 72),Z716,Z716⟩,⟨(R Z1653 u88 88),(R Z6019 u116 116),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6791,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3756,(R (R Z7543 u88 88) u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R Z7640 u116 116),(R u65 Z23 65)⟩,⟨(R u79 Z748 79),(R (R Z4907 u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1786 u36 36),(R Z6062 u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2956 113),Z6876,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4046 u72 72),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z5184 u120 120),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2191,Z6220,Z2191,Z2191⟩,⟨(R u58 Z3189 58),Z6986,(R u58 Z3189 58),(R u58 Z3189 58)⟩⟩,⟨⟨Z459,(R (R (R Z4409 u26 26) u90 90) u120 120),Z459,Z459⟩,⟨(R Z1260 u26 26),(R (R Z5536 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6432,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3328,Z7221,Z3328,Z3328⟩⟩,⟨⟨Z618,(R Z4724 u120 120),Z618,Z618⟩,⟨Z1493,Z5874,Z1493,Z1493⟩,⟨(R Z2645 u116 116),Z6656,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3617,Z7432,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R Z7689 u98 98),(R u1 Z42 1)⟩,⟨(R u15 Z765 15),(R (R Z4967 u26 26) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1893 u38 38),Z6095,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3049 127),(R Z6907 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z247,Z4116,Z247,Z247⟩,⟨(R u22 Z1078 22),(R (R (R (R Z5232 u20 20) u26 26) u90 90) u120 120),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2237,(R Z6256 u98 98),Z2237,Z2237⟩,⟨Z3227,Z7042,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z519 15),(R Z4460 u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1366,(R (R (R Z5578 u26 26) u90 90) u120 120),Z1366,Z1366⟩,⟨(R u49 Z2510 49),Z6488,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3432,(R (R Z7254 u98 98) u116 116),Z3432,Z3432⟩⟩,⟨⟨Z671,(R Z4763 u72 72),Z671,Z671⟩,⟨(R u22 Z1520 22),Z5954,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2719 49),(R Z6703 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3663,(R Z7499 u88 88),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3882,(R (R Z7760 u98 98) u116 116),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5044 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1989,Z6150,Z1989,Z1989⟩,⟨(R u58 Z3087 58),Z6934,(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨(R u79 Z343 79),Z4184,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u22 Z1094 22),(R (R Z5308 u20 20) u112 112),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u106 (R u100 Z2282 100) 106),Z6336,(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,⟨(R u127 Z3255 127),(R Z7093 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z569,(R Z4540 u112 112),Z569,Z569⟩,⟨Z1401,(R Z5706 u120 120),Z1401,Z1401⟩,⟨(R u113 Z2534 113),(R Z6548 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3488,(R Z7311 u88 88),Z3488,Z3488⟩⟩,⟨⟨Z704,(R Z4807 u72 72),Z704,Z704⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5984,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2774 u38 38),Z6744,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3724,(R Z7520 u88 88),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z152,(R Z4002 u72 72),Z152,Z152⟩,⟨Z949,(R (R Z5104 u26 26) u90 90),Z949,Z949⟩,⟨(R u106 Z2116 106),Z6184,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3138 63),(R Z6955 u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4340 u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1180 u88 88),Z5462,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2345,(R Z6368 u88 88),Z2345,Z2345⟩,⟨(R u63 Z3272 63),Z7193,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z601,(R Z4684 u120 120),Z601,Z601⟩,⟨(R Z1444 u90 90),(R (R Z5833 u103 103) u112 112),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u113 Z2574 113),Z6588,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3555,Z7393,Z3555,Z3555⟩⟩,⟨⟨Z720,(R Z4853 u72 72),Z720,Z720⟩,⟨(R Z1657 u88 88),Z6024,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2872,(R (R Z6796 u88 88) u98 98),Z2872,Z2872⟩,⟨Z3761,(R Z7557 u88 88),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3767,(R (R Z7564 u88 88) u116 116),(R u1 Z5 1)⟩,⟨(R u15 Z731 15),(R (R (R Z4879 u72 72) u103 103) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6036,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2912,Z6812,Z2912,Z2912⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z4020 u72 72) u103 103),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z961,(R (R (R Z5112 u26 26) u90 90) u120 120),Z961,Z961⟩,⟨(R u106 Z2163 106),Z6191,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u127 Z3154 127),Z6965,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4376 u26 26) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1190,(R Z5507 u120 120),Z1190,Z1190⟩,⟨Z2358,(R Z6388 u88 88),Z2358,Z2358⟩,⟨(R u127 Z3297 127),(R Z7203 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z606,(R Z4696 u112 112),Z606,Z606⟩,⟨Z1464,(R Z5860 u120 120),Z1464,Z1464⟩,⟨(R u49 Z2597 49),Z6595,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3575,(R (R Z7401 u88 88) u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3826,Z7658,(R u65 Z29 65)⟩,⟨(R u79 Z753 79),Z4920,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1800 100),Z6071,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u58 (R (R Z2988 u26 26) u42 42) 58),Z6889,(R u58 (R (R Z2988 u26 26) u42 42) 58),(R u58 (R (R Z2988 u26 26) u42 42) 58)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4068 u26 26) u90 90),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1023,(R Z5191 u120 120),Z1023,Z1023⟩,⟨Z2203,Z6228,Z2203,Z2203⟩,⟨Z3197,(R Z6996 u98 98),Z3197,Z3197⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z4414 u26 26) u90 90),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R Z1283 u90 90),(R (R Z5541 u26 26) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6456 u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3373,(R Z7235 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4734 u20 20) u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1499,Z5906,Z1499,Z1499⟩,⟨(R (R Z2671 u20 20) u36 36),Z6676,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3633,(R Z7451 u98 98),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,Z7697,(R u65 Z63 65)⟩,⟨(R u79 Z787 79),(R (R (R Z4975 u26 26) u90 90) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1923 u103 103),Z6108,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u127 Z3061 127),(R Z6914 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z269 u38 38),Z4138,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u22 Z1083 22),(R Z5266 u20 20),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2248,Z6280,Z2248,Z2248⟩,⟨(R u63 Z3238 63),(R Z7068 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4492,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1376,(R (R (R Z5583 u26 26) u90 90) u112 112),Z1376,Z1376⟩,⟨(R u49 Z2518 49),Z6514,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3451,(R Z7284 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z684,(R (R Z4769 u20 20) u72 72),Z684,Z684⟩,⟨(R (R Z1547 u86 86) u90 90),Z5962,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2733 113),(R Z6717 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3684,(R Z7506 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3907 u20 20),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z912 u86 86) u90 90),(R (R Z5051 u112 112) u120 120),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z2083,(R Z6160 u116 116),Z2083,Z2083⟩,⟨Z3116,Z6941,Z3116,Z3116⟩⟩,⟨⟨Z364,(R Z4232 u20 20),Z364,Z364⟩,⟨Z1141,(R (R Z5418 u26 26) u90 90),Z1141,Z1141⟩,⟨Z2300,(R Z6352 u88 88),Z2300,Z2300⟩,⟨(R u127 Z3260 127),(R Z7135 u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z581,(R Z4628 u103 103),Z581,Z581⟩,⟨Z1427,Z5742,Z1427,Z1427⟩,⟨Z2541,(R (R Z6558 u98 98) u116 116),Z2541,Z2541⟩,⟨Z3498,Z7332,Z3498,Z3498⟩⟩,⟨⟨Z709,(R (R (R Z4813 u26 26) u72 72) u90 90),Z709,Z709⟩,⟨Z1617,Z5994,Z1617,Z1617⟩,⟨(R u63 Z2814 63),Z6762,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3735,(R (R Z7527 u88 88) u98 98),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3793,(R Z7588 u98 98),(R u1 Z12 1)⟩,⟨(R u15 Z741 15),(R Z4892 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6044,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2926 49),(R Z6829 u98 98),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z181,(R Z4032 u72 72),Z181,Z181⟩,⟨Z967,(R Z5144 u112 112),Z967,Z967⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u122 122),Z6200,(R (R u106 (R Z2183 u98 98) 106) u122 122),(R (R u106 (R Z2183 u98 98) 106) u122 122)⟩,⟨(R u127 Z3166 127),Z6973,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4392 u26 26) u90 90) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u22 Z1197 22),(R (R Z5519 u26 26) u90 90),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6394 u88 88),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3319,(R Z7209 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z611,Z4708,Z611,Z611⟩,⟨Z1471,(R Z5866 u120 120),Z1471,Z1471⟩,⟨(R u49 Z2609 49),Z6611,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3591,(R (R Z7408 u88 88) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,Z3830,Z7676,Z35⟩,⟨Z758,(R (R Z4934 u20 20) u120 120),Z758,Z758⟩,⟨(R u100 Z1853 100),Z6082,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z3018,Z6899,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z226 65),(R Z4092 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1064,(R (R Z5219 u20 20) u120 120),Z1064,Z1064⟩,⟨Z2214,(R Z6240 u88 88),Z2214,Z2214⟩,⟨Z3217,Z7007,Z3217,Z3217⟩⟩,⟨⟨Z496,(R (R Z4420 u26 26) u90 90),Z496,Z496⟩,⟨Z1341,(R (R (R Z5565 u26 26) u90 90) u103 103),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6472,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3395,Z7240,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4747 u72 72) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1504,Z5922,Z1504,Z1504⟩,⟨(R u49 Z2701 49),Z6683,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3641,(R Z7490 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,Z7721,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4988 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1958 102),Z6120,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z3071,Z6920,Z3071,Z3071⟩⟩,⟨⟨Z300,(R Z4160 u103 103),Z300,Z300⟩,⟨(R u22 Z1087 22),(R (R Z5290 u20 20) u103 103),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6288,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3248 127),(R Z7084 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4504 u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1388,(R Z5605 u120 120),Z1388,Z1388⟩,⟨(R u113 Z2526 113),(R Z6534 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3458,(R Z7293 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z690,(R (R Z4779 u20 20) u72 72),Z690,Z690⟩,⟨(R (R Z1551 u86 86) u90 90),Z5970,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2745 113),Z6726,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3699,(R Z7510 u88 88),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3978 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z917,Z5056,Z917,Z917⟩,⟨(R Z2104 u42 42),Z6172,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z6947 u88 88),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R Z376 u40 40),(R (R Z4242 u20 20) u120 120),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1167,(R (R (R Z5428 u26 26) u90 90) u120 120),Z1167,Z1167⟩,⟨Z2305,(R Z6358 u88 88),Z2305,Z2305⟩,⟨(R u63 Z3265 63),Z7177,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z588,(R Z4644 u103 103),Z588,Z588⟩,⟨Z1437,(R Z5750 u120 120),Z1437,Z1437⟩,⟨(R u49 Z2545 49),(R Z6563 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3517,Z7345,Z3517,Z3517⟩⟩,⟨⟨Z713,(R (R (R (R Z4823 u26 26) u72 72) u90 90) u120 120),Z713,Z713⟩,⟨Z1644,Z6012,Z1644,Z1644⟩,⟨Z2829,(R Z6779 u88 88),Z2829,Z2829⟩,⟨Z3742,(R Z7535 u88 88),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,Z7634,(R u65 Z20 65)⟩,⟨(R u79 Z745 79),(R (R Z4901 u72 72) u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6054,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2952 113),Z6837,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z188 u72 72),(R (R Z4040 u72 72) u120 120),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1004,(R (R Z5168 u103 103) u112 112),Z1004,Z1004⟩,⟨(R (R u106 (R Z2187 u98 98) 106) u122 122),Z6215,(R (R u106 (R Z2187 u98 98) 106) u122 122),(R (R u106 (R Z2187 u98 98) 106) u122 122)⟩,⟨(R u58 Z3183 58),(R Z6982 u98 98),(R u58 Z3183 58),(R u58 Z3183 58)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4404 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1235,(R (R Z5530 u26 26) u90 90),Z1235,Z1235⟩,⟨(R u106 Z2381 106),(R Z6412 u98 98),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3325,(R Z7213 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z615,(R Z4716 u112 112),Z615,Z615⟩,⟨Z1481,(R (R Z5870 u112 112) u120 120),Z1481,Z1481⟩,⟨(R u113 Z2634 113),(R Z6620 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3613,Z7425,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3843,Z7683,(R u1 Z39 1)⟩,⟨(R u15 Z762 15),Z4955,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1885,(R Z6090 u116 116),Z1885,Z1885⟩,⟨(R u63 Z3037 63),Z6904,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4108 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1074 u86 86),(R (R (R (R Z5227 u20 20) u26 26) u90 90) u103 103),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2230,Z6250,Z2230,Z2230⟩,⟨(R Z3224 u122 122),(R Z7034 u116 116),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R Z506 u90 90),Z4446,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1361,(R (R Z5575 u26 26) u90 90),Z1361,Z1361⟩,⟨(R Z2478 u40 40),(R Z6482 u116 116),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3417,Z7246,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4751 u20 20) u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u22 Z1514 22),Z5938,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2713 49),Z6695,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3649,(R Z7496 u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3879,(R Z7727 u116 116),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5032 u103 103) u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6136,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u58 Z3082 58),Z6928,(R u58 Z3082 58),(R u58 Z3082 58)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4176 u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u22 Z1091 22),(R Z5302 u20 20),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R u106 Z2271 106),(R Z6312 u98 98),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u127 Z3252 127),(R Z7090 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z562,Z4532,Z562,Z562⟩,⟨Z1393,Z5662,Z1393,Z1393⟩,⟨(R u113 Z2530 113),(R Z6539 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3464,(R Z7308 u88 88),Z3464,Z3464⟩⟩,⟨⟨Z695,(R (R Z4783 u20 20) u72 72),Z695,Z695⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5976 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u22 Z2762 22),Z6731,(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3719,(R Z7517 u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z139,(R (R (R Z3994 u26 26) u72 72) u90 90),Z139,Z139⟩,⟨(R Z941 u20 20),(R (R Z5088 u26 26) u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u106 Z2112 106),(R Z6178 u88 88),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3127 63),(R Z6951 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z406,(R Z4252 u20 20),Z406,Z406⟩,⟨(R Z1176 u88 88),Z5453,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2342,(R (R Z6363 u88 88) u98 98),Z2342,Z2342⟩,⟨(R u63 Z3269 63),Z7190,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z594,Z4676,Z594,Z594⟩,⟨(R Z1441 u90 90),(R Z5826 u103 103),(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u58 (R u49 Z2549 49) 58),Z6580,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨Z3543,(R Z7360 u98 98),Z3543,Z3543⟩⟩,⟨⟨Z717,(R (R Z4835 u72 72) u120 120),Z717,Z717⟩,⟨(R Z1654 u88 88),(R Z6020 u116 116),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2860,(R Z6793 u88 88),Z2860,Z2860⟩,⟨Z3758,(R Z7544 u88 88),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3813,Z7641,(R u65 Z24 65)⟩,⟨(R u79 Z749 79),Z4910,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1787 u36 36),(R Z6063 u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2958 113),(R Z6881 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4048 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5185,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2192,(R Z6222 u116 116),Z2192,Z2192⟩,⟨Z3191,Z6987,Z3191,Z3191⟩⟩,⟨⟨(R Z481 u42 42),(R (R (R Z4410 u26 26) u90 90) u120 120),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1273,(R (R Z5537 u26 26) u90 90),Z1273,Z1273⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6436,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3351,(R Z7224 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z620 15),(R Z4726 u120 120),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1494,Z5882,Z1494,Z1494⟩,⟨Z2652,Z6660,Z2652,Z2652⟩,⟨Z3618,(R Z7434 u98 98),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3855,(R Z7691 u98 98),(R u1 Z43 1)⟩,⟨(R u15 Z766 15),(R (R Z4968 u26 26) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1894 u38 38),Z6096,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3050 127),Z6908,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u22 Z250 22),Z4120,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u22 Z1079 22),(R (R (R Z5233 u20 20) u26 26) u90 90),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2238,Z6260,Z2238,Z2238⟩,⟨(R Z3228 u122 122),Z7051,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u15 Z524 15),Z4462,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1369,(R (R Z5579 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u49 Z2511 49),(R Z6494 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3434,(R Z7255 u98 98),Z3434,Z3434⟩⟩,⟨⟨Z676,(R (R Z4764 u72 72) u112 112),Z676,Z676⟩,⟨Z1529,Z5956,Z1529,Z1529⟩,⟨Z2724,(R Z6704 u116 116),Z2724,Z2724⟩,⟨Z3665,(R Z7501 u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3883,(R Z7761 u98 98),(R u1 Z101 1)⟩,⟨Z864,(R Z5047 u112 112),Z864,Z864⟩,⟨Z1990,Z6151,Z1990,Z1990⟩,⟨Z3088,Z6935,Z3088,Z3088⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4188,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u22 Z1095 22),(R (R Z5309 u20 20) u112 112),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u106 (R u100 Z2283 100) 106),(R Z6338 u116 116),(R u106 (R u100 Z2283 100) 106),(R u106 (R u100 Z2283 100) 106)⟩,⟨(R u127 Z3256 127),Z7107,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z574,(R Z4542 u120 120),Z574,Z574⟩,⟨Z1404,(R (R Z5729 u103 103) u120 120),Z1404,Z1404⟩,⟨(R u113 Z2535 113),(R Z6552 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3489,(R Z7315 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z705,(R (R Z4809 u72 72) u112 112),Z705,Z705⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5988,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u102 Z2787 102),Z6746,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3726,(R (R Z7522 u88 88) u98 98),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4004 u72 72),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z950,(R (R (R Z5107 u26 26) u90 90) u103 103),Z950,Z950⟩,⟨(R u106 Z2119 106),Z6186,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u63 Z3140 63),(R (R Z6956 u88 88) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4348,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1181,(R Z5496 u120 120),Z1181,Z1181⟩,⟨Z2347,(R Z6372 u88 88),Z2347,Z2347⟩,⟨(R u63 Z3273 63),Z7197,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z602,Z4685,Z602,Z602⟩,⟨Z1445,(R Z5853 u112 112),Z1445,Z1445⟩,⟨(R (R (R Z2593 u98 98) u116 116) u122 122),(R Z6590 u116 116),(R (R (R Z2593 u98 98) u116 116) u122 122),(R (R (R Z2593 u98 98) u116 116) u122 122)⟩,⟨Z3559,(R Z7395 u116 116),Z3559,Z3559⟩⟩,⟨⟨Z721,(R (R Z4855 u72 72) u112 112),Z721,Z721⟩,⟨Z1659,Z6030,Z1659,Z1659⟩,⟨Z2877,(R Z6797 u88 88),Z2877,Z2877⟩,⟨Z3762,(R (R Z7558 u88 88) u116 116),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3771,Z7569,(R u1 Z6 1)⟩,⟨(R u15 Z732 15),(R (R Z4881 u72 72) u103 103),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6038,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u58 (R u49 Z2917 49) 58),Z6818,(R u58 (R u49 Z2917 49) 58),(R u58 (R u49 Z2917 49) 58)⟩⟩,⟨⟨Z175,(R Z4026 u72 72),Z175,Z175⟩,⟨Z964,(R (R Z5113 u26 26) u90 90),Z964,Z964⟩,⟨(R u106 Z2166 106),(R Z6194 u98 98),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u127 Z3162 127),(R Z6968 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4378 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1191,(R (R Z5510 u26 26) u90 90),Z1191,Z1191⟩,⟨Z2364,(R (R Z6390 u88 88) u116 116),Z2364,Z2364⟩,⟨(R (R Z3316 u112 112) u120 120),(R Z7204 u88 88),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨Z607,(R Z4698 u120 120),Z607,Z607⟩,⟨Z1465,(R Z5861 u120 120),Z1465,Z1465⟩,⟨(R u49 Z2598 49),Z6596,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3578,(R Z7402 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3827,Z7662,(R u65 Z30 65)⟩,⟨(R u79 Z754 79),(R (R (R Z4923 u20 20) u26 26) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1817 u103 103),Z6072,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u58 (R (R Z2989 u26 26) u42 42) 58),Z6890,(R u58 (R (R Z2989 u26 26) u42 42) 58),(R u58 (R (R Z2989 u26 26) u42 42) 58)⟩⟩,⟨⟨(R u1 Z213 1),Z4072,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u22 Z1025 22),Z5192,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2204,Z6234,Z2204,Z2204⟩,⟨Z3201,(R (R Z6998 u98 98) u116 116),Z3201,Z3201⟩⟩,⟨⟨Z486,(R (R Z4415 u26 26) u90 90),Z486,Z486⟩,⟨(R Z1285 u90 90),(R (R (R (R Z5562 u26 26) u90 90) u103 103) u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6458,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3380,Z7236,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4737 u26 26) u72 72) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1500,Z5910,Z1500,Z1500⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6678 u116 116),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3635,Z7481,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,Z7699,(R u65 Z64 65)⟩,⟨(R u79 Z790 79),(R (R (R Z4976 u26 26) u90 90) u120 120),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6112,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z3062 127),Z6915,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u102 Z282 102),Z4142,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u22 Z1084 22),(R Z5267 u20 20),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2249,(R Z6282 u116 116),Z2249,Z2249⟩,⟨(R u63 Z3240 63),Z7080,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4498 u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1381,(R (R (R Z5584 u26 26) u90 90) u120 120),Z1381,Z1381⟩,⟨(R u49 Z2520 49),Z6520,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3452,Z7285,Z3452,Z3452⟩⟩,⟨⟨Z686,(R (R (R (R Z4770 u20 20) u26 26) u72 72) u90 90),Z686,Z686⟩,⟨(R (R Z1548 u86 86) u90 90),Z5963,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2739 113),Z6719,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3686,(R Z7507 u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3930,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z913 u86 86),(R Z5053 u112 112),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2095,Z6163,Z2095,Z2095⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z6943 u116 116),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z365,(R Z4234 u20 20),Z365,Z365⟩,⟨Z1148,(R (R Z5419 u26 26) u90 90),Z1148,Z1148⟩,⟨Z2302,(R Z6353 u88 88),Z2302,Z2302⟩,⟨(R u127 Z3261 127),(R Z7170 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z583,(R (R Z4636 u103 103) u112 112),Z583,Z583⟩,⟨Z1428,(R Z5744 u120 120),Z1428,Z1428⟩,⟨(R u49 Z2542 49),(R (R Z6559 u98 98) u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3500,Z7338,Z3500,Z3500⟩⟩,⟨⟨Z710,(R (R (R Z4815 u26 26) u72 72) u90 90),Z710,Z710⟩,⟨Z1629,Z5996,Z1629,Z1629⟩,⟨(R u63 Z2815 63),(R Z6765 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3737,(R (R (R Z7528 u88 88) u98 98) u116 116),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3794,(R Z7591 u98 98),(R u1 Z15 1)⟩,⟨(R u79 Z742 79),(R Z4896 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z6046 u88 88),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2927 49),Z6831,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u100 Z182 100),(R (R Z4034 u72 72) u112 112),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z969,(R Z5145 u120 120),Z969,Z969⟩,⟨(R u106 (R Z2184 u98 98) 106),Z6204,(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨Z3175,Z6977,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4397 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u22 Z1198 22),(R (R Z5520 u26 26) u90 90),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6396 u88 88),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3320,(R Z7210 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z612,(R (R Z4710 u112 112) u120 120),Z612,Z612⟩,⟨Z1478,(R Z5867 u120 120),Z1478,Z1478⟩,⟨(R u49 Z2610 49),Z6615,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3593,(R Z7409 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3831,Z7678,(R u1 Z36 1)⟩,⟨(R u15 Z759 15),(R Z4935 u20 20),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6084,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u63 Z3024 63),Z6901,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4098,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1070 u86 86),(R (R (R Z5222 u20 20) u26 26) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2218,Z6242,Z2218,Z2218⟩,⟨Z3218,(R Z7024 u116 116),Z3218,Z3218⟩⟩,⟨⟨(R u106 Z498 106),Z4422,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1343,(R (R Z5572 u26 26) u90 90),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6474,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3397,Z7243,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4748 u72 72) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u22 Z1508 22),Z5930,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2706 49),Z6684,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3642,(R (R Z7491 u88 88) u98 98),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3874,Z7723,(R Z87 u98 98)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5008 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1960 102),Z6124,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u58 Z3073 58),Z6921,(R u58 Z3073 58),(R u58 Z3073 58)⟩⟩,⟨⟨(R u15 Z308 15),Z4168,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u22 Z1088 22),(R (R Z5291 u20 20) u103 103),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6294 u88 88),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3249 127),(R (R Z7085 u88 88) u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4522 u103 103),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1389,(R Z5640 u120 120),Z1389,Z1389⟩,⟨(R u113 Z2527 113),(R Z6535 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3460,Z7296,Z3460,Z3460⟩⟩,⟨⟨Z691,(R (R (R Z4780 u20 20) u72 72) u112 112),Z691,Z691⟩,⟨(R (R Z1552 u86 86) u90 90),Z5972,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2753,Z6727,Z2753,Z2753⟩,⟨Z3701,(R (R Z7512 u88 88) u98 98),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3980 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z937,(R (R (R Z5059 u20 20) u26 26) u90 90),Z937,Z937⟩,⟨(R Z2107 u42 42),Z6174,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3122 u116 116),(R Z6948 u88 88),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z4243 u20 20) u120 120),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1168,(R (R Z5429 u26 26) u90 90),Z1168,Z1168⟩,⟨Z2312,(R Z6359 u88 88),Z2312,Z2312⟩,⟨(R u63 Z3266 63),Z7186,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z590,(R Z4646 u103 103),Z590,Z590⟩,⟨Z1438,(R Z5751 u120 120),Z1438,Z1438⟩,⟨(R u58 (R u49 Z2546 49) 58),(R Z6564 u98 98),(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3536,Z7349,Z3536,Z3536⟩⟩,⟨⟨Z714,(R (R (R Z4824 u26 26) u72 72) u90 90),Z714,Z714⟩,⟨Z1645,Z6016,Z1645,Z1645⟩,⟨(R u127 Z2847 127),Z6781,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3745,(R (R Z7536 u88 88) u116 116),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,Z7638,(R u65 Z21 65)⟩,⟨(R u79 Z746 79),(R (R Z4902 u72 72) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1765,Z6057,Z1765,Z1765⟩,⟨(R u113 Z2953 113),(R Z6846 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z194,(R Z4042 u72 72),Z194,Z194⟩,⟨Z1010,(R Z5170 u103 103),Z1010,Z1010⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u122 122),Z6216,(R (R u106 (R Z2188 u98 98) 106) u122 122),(R (R u106 (R Z2188 u98 98) 106) u122 122)⟩,⟨Z3185,Z6983,Z3185,Z3185⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4406 u26 26) u90 90) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1254,(R (R Z5531 u26 26) u90 90),Z1254,Z1254⟩,⟨(R u102 Z2382 102),Z6416,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3326,Z7216,Z3326,Z3326⟩⟩,⟨⟨Z616,(R Z4718 u112 112),Z616,Z616⟩,⟨Z1482,(R Z5871 u112 112),Z1482,Z1482⟩,⟨(R u113 Z2635 113),Z6624,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3614,Z7429,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3847,(R Z7685 u116 116),(R u1 Z40 1)⟩,⟨(R u15 Z763 15),Z4960,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1891,(R Z6092 u116 116),Z1891,Z1891⟩,⟨Z3042,Z6905,Z3042,Z3042⟩⟩,⟨⟨(R u65 Z239 65),(R Z4110 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1075,(R (R (R Z5230 u20 20) u26 26) u90 90),Z1075,Z1075⟩,⟨Z2235,Z6252,Z2235,Z2235⟩,⟨(R Z3225 u122 122),Z7038,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z512,(R Z4456 u112 112),Z512,Z512⟩,⟨Z1363,(R (R Z5576 u26 26) u90 90),Z1363,Z1363⟩,⟨(R Z2479 u40 40),(R Z6484 u116 116),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3418,(R Z7248 u98 98),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4754 u26 26) u72 72) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u22 Z1515 22),(R Z5942 u116 116),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2717 49),Z6696,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3651,(R Z7497 u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R Z7730 u116 116),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5033 u103 103) u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1970 102),Z6140,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u58 Z3085 58),Z6930,(R u58 Z3085 58),(R u58 Z3085 58)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4178 u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u22 Z1092 22),(R (R Z5304 u20 20) u120 120),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u106 Z2272 106),Z6314,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u127 Z3253 127),(R Z7091 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z565,Z4536,Z565,Z565⟩,⟨Z1394,(R Z5704 u112 112),Z1394,Z1394⟩,⟨(R u113 Z2531 113),(R Z6540 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3465,(R Z7309 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z702,(R (R (R Z4799 u26 26) u72 72) u90 90),Z702,Z702⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5980,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u22 Z2766 22),(R Z6734 u88 88),(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3721,(R Z7518 u88 88),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z3996 u26 26) u72 72) u90 90),Z141,Z141⟩,⟨Z943,(R (R Z5102 u26 26) u90 90),Z943,Z943⟩,⟨(R u106 Z2113 106),(R Z6180 u88 88),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3128 63),(R Z6953 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4314 u26 26) u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1177 u88 88),Z5458,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2343,(R (R Z6364 u88 88) u98 98),Z2343,Z2343⟩,⟨(R u63 Z3270 63),Z7191,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z595,(R Z4680 u112 112),Z595,Z595⟩,⟨(R Z1442 u90 90),(R (R Z5828 u103 103) u112 112),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u58 (R u49 Z2550 49) 58),Z6584,(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,⟨Z3551,Z7368,Z3551,Z3551⟩⟩,⟨⟨Z718,(R Z4847 u72 72),Z718,Z718⟩,⟨Z1655,Z6022,Z1655,Z1655⟩,⟨Z2866,(R Z6794 u88 88),Z2866,Z2866⟩,⟨Z3759,(R (R Z7554 u88 88) u116 116),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R Z7647 u98 98),(R u65 Z25 65)⟩,⟨(R u79 Z750 79),Z4916,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1788 u36 36),(R Z6064 u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2961 u122 122),Z6884,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u1 Z201 1),Z4052,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1020 u116 116),(R (R Z5187 u112 112) u120 120),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z2193,(R Z6224 u116 116),Z2193,Z2193⟩,⟨(R u58 Z3194 58),Z6988,(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R (R Z4411 u26 26) u90 90) u120 120),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1274,(R (R (R Z5538 u26 26) u90 90) u112 112),Z1274,Z1274⟩,⟨(R u106 Z2393 106),(R Z6440 u116 116),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3352,Z7225,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z621 15),(R Z4728 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1495,Z5886,Z1495,Z1495⟩,⟨(R Z2668 u36 36),(R Z6664 u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3619,(R Z7441 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,(R Z7693 u98 98),(R u1 Z44 1)⟩,⟨(R u15 Z767 15),(R (R (R Z4971 u26 26) u90 90) u103 103),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1896 u38 38),Z6102,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3051 127),Z6911,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u22 Z255 22),(R Z4124 u20 20),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R u22 Z1080 22),(R (R (R Z5234 u20 20) u26 26) u90 90),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2240,Z6264,Z2240,Z2240⟩,⟨(R Z3229 u122 122),(R Z7054 u88 88),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u15 Z525 15),Z4464,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1370,(R (R Z5580 u26 26) u90 90),Z1370,Z1370⟩,⟨(R u49 Z2512 49),Z6497,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3436,Z7257,Z3436,Z3436⟩⟩,⟨⟨Z678,(R (R Z4765 u72 72) u120 120),Z678,Z678⟩,⟨Z1530,Z5958,Z1530,Z1530⟩,⟨(R u113 Z2727 113),Z6713,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3666,(R (R Z7502 u88 88) u98 98),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3884,(R Z7764 u98 98),(R u1 Z103 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z5048 u120 120),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1993,Z6152,Z1993,Z1993⟩,⟨Z3091,(R Z6936 u98 98),Z3091,Z3091⟩⟩,⟨⟨Z354,(R Z4206 u20 20),Z354,Z354⟩,⟨(R u22 Z1096 22),(R (R Z5310 u20 20) u120 120),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u106 Z2284 106),(R Z6340 u116 116),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u127 Z3257 127),Z7113,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z576,(R Z4544 u120 120),Z576,Z576⟩,⟨Z1413,(R Z5730 u103 103),Z1413,Z1413⟩,⟨(R u113 Z2536 113),(R Z6554 u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3493,(R Z7316 u88 88),Z3493,Z3493⟩⟩,⟨⟨Z706,(R (R Z4810 u72 72) u120 120),Z706,Z706⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5990 u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u102 Z2796 102),(R Z6750 u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3729,(R (R Z7523 u88 88) u98 98),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4006 u72 72),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z951,(R (R Z5109 u26 26) u90 90),Z951,Z951⟩,⟨Z2121,Z6188,Z2121,Z2121⟩,⟨(R u127 Z3151 127),(R Z6957 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4356 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u22 Z1184 22),Z5502,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2348,(R Z6380 u88 88),Z2348,Z2348⟩,⟨(R u63 Z3274 63),(R Z7199 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z603,Z4686,Z603,Z603⟩,⟨(R Z1446 u90 90),(R Z5854 u120 120),(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨Z2594,(R Z6591 u116 116),Z2594,Z2594⟩,⟨Z3560,(R Z7398 u88 88),Z3560,Z3560⟩⟩,⟨⟨Z722,(R (R Z4856 u72 72) u120 120),Z722,Z722⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6031,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2880 u40 40),(R Z6801 u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3763,(R Z7559 u88 88),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30333 ok30333)
