import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s36241 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 7748542319452104507412) (lf 57349)) (node (lf 1564833) (lf 136352529055856) (lf 1044953868591235160) (lf 1564833)) (node (lf 120410416439435) (lf 9298167921729048674362) (lf 120410416439435) (lf 120410416439435)) (node (lf 68726792478797) (lf 1062964973599031378) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5033271307) (lf 3342701) (lf 972885283060777002) (lf 5033271307)) (node (lf 25841409253391) (lf 1135043453861691408) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804116066455) (lf 123159127523406) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 891810587452260360) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182728842672787832836) (lf 138549404860432) (lf 891820490707484728) (lf 10182728842672787832836)) (node (lf 12416639129) (lf 85766202310684) (lf 12416639129) (lf 12416639129)) (node (lf 12839492374438441861196) (lf 972854491232067596) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1139548160517701820) (lf 6567707499954620760076) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3959660571) (lf 900827140340645946) (lf 945866985576218698) (lf 3959660571)) (node (lf 614467) (lf 13422362670) (lf 614467) (lf 614467)) (node (lf 958565) (lf 1044932977064665138) (lf 958565) (lf 958565)) (node (lf 3293461) (lf 8560235083095773691916) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335431) (lf 3457359) (lf 1044916485195890708) (lf 1335431)) (node (lf 6509830169) (lf 85766202163216) (lf 6509830169) (lf 6509830169)) (node (lf 61028197556239) (lf 138546787221568) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449927759) (lf 127551134302303) (lf 7449927759) (lf 7449927759))) (node (node (lf 42333143932939) (lf 3449251) (lf 8707836073776157229098) (lf 42333143932939)) (node (lf 16308953267) (lf 1008889885857529880) (lf 16308953267) (lf 16308953267)) (node (lf 66526426767385) (lf 16912449648) (lf 66526426767385) (lf 66526426767385)) (node (lf 113643749955258445145505848) (lf 1062950674377408520) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5838675991) (lf 89620399128600) (lf 8707773031077955321912) (lf 5838675991)) (node (lf 94902964506261946789871642) (lf 837755300114546716) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778319) (lf 860288693830090772) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 8117315066942334484492) (lf 2023615) (lf 2023615))) (node (node (lf 15944730714125) (lf 1597504) (lf 1062970471492714588) (lf 15944730714125)) (node (lf 56630687883271) (lf 1135043453861691438) (lf 56630687883271) (lf 56630687883271)) (node (lf 15638257831) (lf 105015977869372) (lf 15638257831) (lf 15638257831)) (node (lf 3178789) (lf 8560036929110215540756) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221601413) (lf 3293529) (lf 945863685028069414) (lf 13221601413)) (node (lf 1368103) (lf 102258876825616) (lf 1368103) (lf 1368103)) (node (lf 1835208) (lf 138546787516480) (lf 1835208) (lf 1835208)) (node (lf 7852679251) (lf 765693303332175880) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301985295) (lf 3539327) (lf 1062957276145221682) (lf 5301985295)) (node (lf 31339772796967) (lf 83567984508952) (lf 31339772796967) (lf 31339772796967)) (node (lf 1117015867454570648) (lf 13154115592) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8255135803) (lf 127556503011336) (lf 8255135803) (lf 8255135803))) (node (node (lf 1253401) (lf 963877533110681628) (lf 909834889485434940) (lf 1253401)) (node (lf 68723839311931) (lf 10469605404) (lf 68723839311931) (lf 68723839311931)) (node (lf 17248821465) (lf 105013293514772) (lf 17248821465) (lf 17248821465)) (node (lf 17249050873) (lf 7453313345080875483148) (lf 17249050873) (lf 17249050873))) (node (node (lf 103914386186389) (lf 1335372) (lf 972886378948526150) (lf 103914386186389)) (node (lf 7896134315035445444742) (lf 1116992771199696950) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282196226605860044872) (lf 129755526299743) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3408175) (lf 8707664924895688933396) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 8707836071577133973542) (lf 13356032135)) (node (lf 58827831894059) (lf 1135017065582231568) (lf 58827831894059) (lf 58827831894059)) (node (lf 1089990970752647314) (lf 14630469708) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1675407238955417700) (lf 972868784883023880) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 5570224147) (lf 4496818192) (lf 945853786067976242) (lf 5570224147)) (node (lf 9076653869361651925158) (lf 1134990677303197720) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675210) (lf 129749620613128) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366109) (lf 990907372917112840) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 84628054252200188107194376) (lf 837769597188259894) (lf 8560235109484052758588) (lf 84628054252200188107194376)) (node (lf 16980091037) (lf 9298275991627431346204) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 891817740988891178) (lf 1925351) (lf 1925351)) (node (lf 3383707) (lf 972885281047511052) (lf 3383707) (lf 3383707))) (node (node (lf 8117288054694580748428) (lf 1335408) (lf 990902976481296458) (lf 8117288054694580748428)) (node (lf 14564270277) (lf 12482773050) (lf 14564270277) (lf 14564270277)) (node (lf 8255266891) (lf 108864469893190) (lf 8255266891) (lf 8255266891)) (node (lf 3440955) (lf 7969840197942238478356) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 155655) (lf 3424585) (lf 8707773011286746021908) (lf 155655)) (node (lf 1826971) (lf 83565970915344) (lf 1062977063193772136) (lf 1826971)) (node (lf 1053955576127045770) (lf 109956263641152) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13429788193594314408036) (lf 1044953867785855064) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10403029131) (lf 3441009) (lf 107763548979242) (lf 10403029131)) (node (lf 11142328850567594852366) (lf 702645109048705048) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798002144061472918) (lf 123159664394326) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440393817) (lf 990889780730806280) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1243008891927830532) (lf 819744752580083736) (lf 990899682509815864) (lf 1243008891927830532)) (node (lf 2039993) (lf 1008892084880785436) (lf 2039993) (lf 2039993)) (node (lf 123709890977949) (lf 1044912086343737356) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007727) (lf 7305577262904345001996) (lf 1007727) (lf 1007727))) (node (node (lf 6107389979) (lf 1008913531397734458) (lf 1062960575888064586) (lf 6107389979)) (node (lf 1663171) (lf 136347495530542) (lf 1663171) (lf 1663171)) (node (lf 129757943210180) (lf 105015306780722) (lf 129757943210180) (lf 129757943210180)) (node (lf 3490073) (lf 8560262104693537964044) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597579) (lf 3195219) (lf 8707664934791293583398) (lf 1597579)) (node (lf 10805813401) (lf 1116978477548142608) (lf 10805813401) (lf 10805813401)) (node (lf 16040714443) (lf 14362001472) (lf 16040714443) (lf 16040714443)) (node (lf 16040911055) (lf 801717702841434120) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887580933094851559428) (lf 3187075) (lf 990885384295252010) (lf 9887580933094851559428)) (node (lf 133603213598867) (lf 819738700165857304) (lf 133603213598867) (lf 133603213598867)) (node (lf 123709622509769) (lf 1117015860944175200) (lf 123709622509769) (lf 123709622509769)) (node (lf 141303956054201) (lf 909830483788398600) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5838659591) (lf 1134996726496591896) (lf 945857084602859576) (lf 5838659591)) (node (lf 103916399648939) (lf 927827290380304412) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827023) (lf 891794096455729172) (lf 1827023) (lf 1827023)) (node (lf 2105473) (lf 7969759128750899150860) (lf 2105473) (lf 2105473))) (node (node (lf 33537319477261) (lf 10939662400) (lf 129755526365292) (lf 33537319477261)) (node (lf 98531217821732469624815622) (lf 100060658925622) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 111063828521034) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 882798995385434132) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1006706695) (lf 3490139) (lf 1062957275339915302) (lf 1006706695)) (node (lf 1324114368627269638) (lf 102262098051088) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 12470512453668972421186) (lf 109958679593032) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7718199347) (lf 107762071797768) (lf 7718199347) (lf 7718199347))) (node (node (lf 9346855575561) (lf 10939662403) (lf 7969885250431186681906) (lf 9346855575561)) (node (lf 30239992635415) (lf 1116976278525181976) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398278219) (lf 111057050353672) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 972886377069330440) (lf 16980598971) (lf 16980598971))) (node (node (lf 18143619751945) (lf 107212853608476) (lf 1044942878306795580) (lf 18143619751945)) (node (lf 1423205656265465914) (lf 927827292662120476) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 876645) (lf 860290894061338662) (lf 876645) (lf 876645)) (node (lf 3162371) (lf 8560117989505461846028) (lf 3162371) (lf 3162371))) (node (node (lf 121508719730843) (lf 7516815427) (lf 8707908146763358076998) (lf 121508719730843)) (node (lf 1646665) (lf 123157516910646) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 909835982755938374) (lf 15638257865) (lf 15638257865)) (node (lf 3522863) (lf 7305739396888977145876) (lf 3522863) (lf 3522863)))) (node (node (node (lf 40133852209159) (lf 3228003) (lf 8707908129171172032550) (lf 40133852209159)) (node (lf 12550758539) (lf 113257214492688) (lf 12550758539) (lf 12550758539)) (node (lf 48934106587159) (lf 16912449612) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147447) (lf 91267250044936) (lf 8121147447) (lf 8121147447))) (node (node (lf 82814444134824463330082835) (lf 113260637044752) (lf 972875383832248370) (lf 82814444134824463330082835)) (node (lf 1515577) (lf 10201464856) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 666609717040283660) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419772) (lf 990910671452045320) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 101715631349909) (lf 900827140072210486) (lf 972880881390387260) (lf 101715631349909)) (node (lf 516151) (lf 1116992771199516718) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 990896932791222314) (lf 1990891) (lf 1990891)) (node (lf 3195149) (lf 107761535713292) (lf 3195149) (lf 3195149))) (node (node (lf 8117414157133615890572) (lf 16913031292) (lf 8117540285406610391122) (lf 8117414157133615890572)) (node (lf 1044953874296258756) (lf 1135009369000771642) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16846266603) (lf 972888576562495562) (lf 16846266603) (lf 16846266603)) (node (lf 3244349) (lf 891820488291565588) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 9518817189505810874372) (lf 3260747) (lf 8707809040083765051412) (lf 9518817189505810874372)) (node (lf 8191210140627507527822) (lf 900803493189845008) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 51132458688525) (lf 1117002666804314176) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429788193594314358860) (lf 118760074543192) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 13624270987) (lf 3539313) (lf 8560181056392919564330) (lf 13624270987)) (node (lf 63225878470707) (lf 8043483061248158040088) (lf 63225878470707) (lf 63225878470707)) (node (lf 66526963769431) (lf 123159932829786) (lf 66526963769431) (lf 66526963769431)) (node (lf 70926621122649) (lf 846777889042399240) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 86321931657349) (lf 83567380529176) (lf 7969885253729721565240) (lf 86321931657349)) (node (lf 33539064487979) (lf 100066027552796) (lf 33539064487979) (lf 33539064487979)) (node (lf 123160135155868) (lf 1062926485121916940) (lf 123160135155868) (lf 123160135155868)) (node (lf 2105595) (lf 8117234002149041668108) (lf 2105595) (lf 2105595))) (node (node (lf 14698127515) (lf 1135009371618508858) (lf 1044950575425060946) (lf 14698127515)) (node (lf 109964384813188) (lf 1135020364117164078) (lf 109964384813188) (lf 109964384813188)) (node (lf 7047274567) (lf 972882535221231672) (lf 7047274567) (lf 7047274567)) (node (lf 3490077) (lf 990868891620835340) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3342675) (lf 7969822193439333613606) (lf 1089541)) (node (lf 1368227) (lf 376848) (lf 1368227) (lf 1368227)) (node (lf 16040714383) (lf 16643981376) (lf 16040714383) (lf 16040714383)) (node (lf 13577380161132323242088) (lf 891789696731021320) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10537246853) (lf 3416479) (lf 828760195756130354) (lf 10537246853)) (node (lf 12685041813) (lf 837753097870065688) (lf 12685041813) (lf 12685041813)) (node (lf 119311441666201) (lf 118760074371160) (lf 119311441666201) (lf 119311441666201)) (node (lf 1121531562716496056) (lf 1044938474622779400) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12282175639) (lf 89620667170844) (lf 972878682367131704) (lf 12282175639)) (node (lf 138001260109979) (lf 1116978477548437532) (lf 138001260109979) (lf 138001260109979)) (node (lf 106390194929471084095537184) (lf 945837291984273428) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067521) (lf 7305712370893166362636) (lf 8658067521) (lf 8658067521))) (node (node (lf 51131384569869) (lf 138546787147840) (lf 8707773038774536716358) (lf 51131384569869)) (node (lf 113812943986823) (lf 1135007169977516086) (lf 113812943986823) (lf 113812943986823)) (node (lf 66528037642343) (lf 118760409915480) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227943) (lf 6789203541226405904404) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764852231) (lf 3293533) (lf 7969885243834116915238) (lf 4764852231)) (node (lf 15503515783) (lf 5100797968) (lf 15503515783) (lf 15503515783)) (node (lf 102158438020456222074355730) (lf 13422690376) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315699) (lf 972858889278226440) (lf 16846315699) (lf 16846315699))) (node (node (lf 1224996691971784712) (lf 89620666875920) (lf 891810590539431986) (lf 1224996691971784712)) (node (lf 93696104730989123407855638) (lf 7896107267041817853976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 118753631862792) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250171) (lf 108859436351496) (lf 16846250171) (lf 16846250171))) (node (node (lf 31338296188937) (lf 107214866432046) (lf 8117459208518689669180) (lf 31338296188937)) (node (lf 12685107357) (lf 10469900316) (lf 12685107357) (lf 12685107357)) (node (lf 843843) (lf 945860936248999974) (lf 843843) (lf 843843)) (node (lf 3252619) (lf 7748479264659274694668) (lf 3252619) (lf 3252619))) (node (node (lf 103914654638221) (lf 13826023502) (lf 8560235117180634153034) (lf 103914654638221)) (node (lf 57730333745161) (lf 1008906379606097974) (lf 57730333745161) (lf 57730333745161)) (node (lf 16712016073) (lf 972886377539240006) (lf 16712016073) (lf 16712016073)) (node (lf 3326259) (lf 8117396136133673811988) (lf 3326259) (lf 3326259)))) (node (node (node (lf 79791760533807327459983364) (lf 3178857) (lf 801734199945347114) (lf 79791760533807327459983364)) (node (lf 1548459) (lf 15033171984) (lf 1548459) (lf 1548459)) (node (lf 119311441748167) (lf 1135026961187029068) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130803) (lf 945849385739436040) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161191059) (lf 117658683621392) (lf 1044932977870307378) (lf 14161191059)) (node (lf 66524816023577) (lf 9298140881439586730008) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332555816989) (lf 107764958461964) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067049149) (lf 1044956066809085960) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 828750302635278484) (lf 981891933365026870) (lf 1062952873937961020) (lf 828750302635278484)) (node (lf 70922862567481) (lf 1116994970222805038) (lf 70922862567481) (lf 70922862567481)) (node (lf 1990819) (lf 107764958773298) (lf 1990819) (lf 1990819)) (node (lf 3375377) (lf 8560181039900245147660) (lf 3375377) (lf 3375377))) (node (node (lf 221207) (lf 1117012567442522202) (lf 8707854110164899299410) (lf 221207)) (node (lf 58829979623499) (lf 12482871354) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943787) (lf 1062960575552520266) (lf 16040943787) (lf 16040943787)) (node (lf 3408193) (lf 1062957274131955732) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 972858891157831700) (lf 1335429)) (node (lf 4362346525) (lf 1116976278524854288) (lf 4362346525) (lf 4362346525)) (node (lf 1495245658989871116) (lf 119852807848000) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 1957999) (lf 1062970465587028060) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 3342709) (lf 8117513241818613563434) (lf 7453250302387237781643)) (node (lf 1378164161762451474) (lf 9297861658262689251352) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 66526426882073) (lf 15033303136) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926621024313) (lf 945857082320945160) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 702645114753925252) (lf 963859940656201752) (lf 891813889074315320) (lf 702645114753925252)) (node (lf 32439015923739) (lf 9297978754052024352796) (lf 32439015923739) (lf 32439015923739)) (node (lf 138553499295900) (lf 860280997248581652) (lf 138553499295900) (lf 138553499295900)) (node (lf 2056439) (lf 6936723446222775697420) (lf 2056439) (lf 2056439))) (node (node (lf 14698111115) (lf 5100822592) (lf 1044953873959944280) (lf 14698111115)) (node (lf 1630279) (lf 917550) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 891817742196850748) (lf 6912794663) (lf 6912794663)) (node (lf 3440927) (lf 6789149498030877360148) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409392645) (lf 3539287) (lf 8560136018197622521894) (lf 1409392645)) (node (lf 2392164) (lf 12214255632) (lf 2392164) (lf 2392164)) (node (lf 15034073288) (lf 123152819290176) (lf 15034073288) (lf 15034073288)) (node (lf 1657395039200706664) (lf 990868890009567240) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 3154255887) (lf 3383707) (lf 945863685833375794) (lf 3154255887)) (node (lf 12349489300) (lf 837753101091291160) (lf 12349489300) (lf 12349489300)) (node (lf 136904298930329) (lf 105014500835336) (lf 136904298930329) (lf 136904298930329)) (node (lf 8389615731) (lf 111063828348936) (lf 8389615731) (lf 8389615731))) (node (node (lf 12282159239) (lf 107212853313564) (lf 8707908139066776682552) (lf 12282159239)) (node (lf 9224227824150619963546) (lf 7896107269240841109532) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 141302345474265) (lf 1044940126843371540) (lf 141302345474265) (lf 141302345474265)) (node (lf 8657969249) (lf 8707664920497642422284) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127663781805736280076) (lf 981894683016511560) (lf 8560235114981610897478) (lf 85837127663781805736280076)) (node (lf 118211393151111) (lf 8265042165009354391606) (lf 118211393151111) (lf 118211393151111)) (node (lf 108807751488355205487820872) (lf 127556503724136) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3244331) (lf 7748434233061047418900) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 7969903258232626429990) (lf 11208351879)) (node (lf 1908921) (lf 138546787123216) (lf 1908921) (lf 1908921)) (node (lf 133605361344659) (lf 9298276015816687157320) (lf 133605361344659) (lf 133605361344659)) (node (lf 13724936103172250681444) (lf 81371645247496) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1812111379) (lf 107214597963792) (lf 909824989048946738) (lf 1812111379)) (node (lf 100617327796375) (lf 10201169944) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733373595) (lf 127550328659976) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732084845) (lf 1044946171204288520) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 84628054144109948558278664) (lf 1335342) (lf 7969903270327254335548) (lf 84628054144109948558278664)) (node (lf 139100906021021) (lf 1008892085954936860) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925349) (lf 105014501474342) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 846753703544717324) (lf 3318163) (lf 3318163))) (node (node (lf 121506572181645) (lf 1135020366734786638) (lf 8560262138778398425162) (lf 121506572181645)) (node (lf 119310502125765) (lf 9298276005921082507318) (lf 119310502125765) (lf 119310502125765)) (node (lf 8255283307) (lf 1044943978019749958) (lf 8255283307) (lf 8255283307)) (node (lf 3211577) (lf 882808890990231572) (lf 3211577) (lf 3211577)))) (node (node (node (lf 9740205143287027277828) (lf 3342697) (lf 7969840210036866383914) (lf 9740205143287027277828)) (node (lf 1548429) (lf 1117015860944044048) (lf 1548429) (lf 1548429)) (node (lf 119311441649815) (lf 136347495825484) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880279) (lf 1062942977795899400) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161240211) (lf 10939662352) (lf 8117414170323392626744) (lf 14161240211)) (node (lf 1405189058732695576) (lf 1116976278525575192) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 68725987057741) (lf 909804095509356556) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153060609606910172) (lf 127551134302216) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 972878685320454294) (lf 107214598438966) (lf 990900782826750022) (lf 972878685320454294)) (node (lf 11806492703664705601568) (lf 7516717102) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852597349) (lf 909832140035276850) (lf 7852597349) (lf 7852597349)) (node (lf 3522833) (lf 7969903243938975268876) (lf 3522833) (lf 3522833))) (node (node (lf 86441664369572614215221262) (lf 1117015865977405536) (lf 8560280160873489334360) (lf 86441664369572614215221262)) (node (lf 99740291179273090748661770) (lf 123157785346106) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224444023324234301610) (lf 972892981051457618) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522881) (lf 8117459186528457113620) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90117) (lf 3260743) (lf 7969903248337021779988) (lf 90117)) (node (lf 1269911) (lf 138549404860528) (lf 1062968267100749912) (lf 1269911)) (node (lf 129206509461643) (lf 1116994970223247418) (lf 129206509461643) (lf 129206509461643)) (node (lf 68727060930661) (lf 1062964968028889170) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 2885902347) (lf 3285391) (lf 990899681570291754) (lf 2885902347)) (node (lf 61026049810471) (lf 702645107840745496) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076798002144061571270) (lf 13825343566) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9150697582724241866934) (lf 909824986230177800) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1243008891927830546) (lf 138546787147792) (lf 909834889216999480) (lf 1243008891927830546)) (node (lf 16711622839) (lf 85767007617052) (lf 16711622839) (lf 16711622839)) (node (lf 12839366271999406604316) (lf 972882532268441612) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 1153060608667254972) (lf 6789068428839538032652) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 6107144219) (lf 927843788759089210) (lf 972888583340490826) (lf 6107144219)) (node (lf 680003) (lf 622638) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 1044940128856637490) (lf 15906709733) (lf 15906709733)) (node (lf 3326229) (lf 8707809035685718540300) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597575) (lf 3490127) (lf 1062930883705405460) (lf 1597575)) (node (lf 4362346513) (lf 85767007469584) (lf 4362346513) (lf 4362346513)) (node (lf 12322920488879339945998) (lf 13825065024) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7449927727) (lf 129755190820972) (lf 7449927727) (lf 7449927727))) (node (node (lf 15944059559941) (lf 3473785) (lf 972870985785737258) (lf 15944059559941)) (node (lf 12550824083) (lf 1116976278525034520) (lf 12550824083) (lf 12550824083)) (node (lf 12691900407449987498056) (lf 138555109113976) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 136905775456473) (lf 101162854842376) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3691175955) (lf 107212585173016) (lf 909828287583830072) (lf 3691175955)) (node (lf 94905178124558541550665754) (lf 9150422815860589019164) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843423) (lf 107764958527508) (lf 1843423) (lf 1843423)) (node (lf 1958111) (lf 8707610877302113878028) (lf 1958111) (lf 1958111))) (node (node (lf 33537051025429) (lf 117658683621440) (lf 120959433343068) (lf 33537051025429)) (node (lf 98531217821735768226848834) (lf 837769590544482358) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911047) (lf 108864806051910) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 8707610881700160389140) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3342681) (lf 972885282792341542) (lf 13221666949)) (node (lf 30239724199943) (lf 900822184887795728) (lf 30239724199943) (lf 30239724199943)) (node (lf 1728595) (lf 1135043453861691456) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 801722100888010760) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706443) (lf 3244417) (lf 107764085850162) (lf 13892706443)) (node (lf 31339772796951) (lf 10201071640) (lf 31339772796951) (lf 31339772796951)) (node (lf 1117012018962432152) (lf 108864469516296) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16980599027) (lf 129755526299656) (lf 16980599027) (lf 16980599027))) (node (node (lf 13745439023113) (lf 1008913529384468508) (lf 945863686504464444) (lf 13745439023113)) (node (lf 68723570860061) (lf 963856087936237596) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101272225) (lf 860280998456541222) (lf 15101272225) (lf 15101272225)) (node (lf 17249050849) (lf 7748461250260765179916) (lf 17249050849) (lf 17249050849))) (node (node (lf 121506572230805) (lf 1597516) (lf 8560280150977884684358) (lf 121506572230805)) (node (lf 8486430125394151096454) (lf 1135007169977614390) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196226605860028488) (lf 13154902132) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3440943) (lf 801722105317441556) (lf 3440943) (lf 3440943)))) (node (node (node (lf 891803995751956615) (lf 3539297) (lf 972868786762481702) (lf 891803995751956615)) (node (lf 1342104577880973322) (lf 622608) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 8929206034056095482002) (lf 15033172044) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1675407239156768868) (lf 990883183660941320) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 3422773267) (lf 109962102112272) (lf 8117540267814424346674) (lf 3422773267)) (node (lf 9076653869361651925142) (lf 117657945423896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191345281055680184474) (lf 12818743304) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366077) (lf 1044950569250865160) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 101715094462613) (lf 878304194132918326) (lf 8117540273311982485564) (lf 101715094462613)) (node (lf 1564735) (lf 100059853537326) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 909832139498405930) (lf 1990887) (lf 1990887)) (node (lf 3408135) (lf 990899679557025804) (lf 3408135) (lf 3408135))) (node (node (lf 8117414157133615939732) (lf 917571) (lf 8707908148962381332554) (lf 8117414157133615939732)) (node (lf 15638012101) (lf 1008908577555349562) (lf 15638012101) (lf 15638012101)) (node (lf 8255266859) (lf 108859436556358) (lf 8255266859) (lf 8255266859)) (node (lf 3473723) (lf 8117414150532183326740) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548871) (lf 3162443) (lf 909808496374530068) (lf 548871)) (node (lf 1237135) (lf 819738698689216528) (lf 1237135) (lf 1237135)) (node (lf 1053962173196812426) (lf 13422362688) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13429734148749317144652) (lf 1062968266563715135) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 11476770955) (lf 3457393) (lf 7748524317148222898218) (lf 11476770955)) (node (lf 11142328850567594819598) (lf 7379400274593406222360) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798001593970114710) (lf 14362214486) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440295513) (lf 1044932977064558600) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 86321931657363) (lf 878301993096364056) (lf 1044942878038360120) (lf 86321931657363)) (node (lf 16711622809) (lf 1116978477548290076) (lf 16711622809) (lf 16711622809)) (node (lf 139103053766813) (lf 1044940126306500620) (lf 139103053766813) (lf 139103053766813)) (node (lf 974959) (lf 7453151215494289850380) (lf 974959) (lf 974959))) (node (node (lf 10537361555) (lf 102265521045562) (lf 111063828693066) (lf 10537361555)) (node (lf 1728707) (lf 138546787221550) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 97864320278578) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 8707836057283482812428) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335443) (lf 3227987) (lf 801732000922091558) (lf 1335443)) (node (lf 15100813469) (lf 1134992876326060048) (lf 15100813469) (lf 15100813469)) (node (lf 13893197967) (lf 14630469696) (lf 13893197967) (lf 13893197967)) (node (lf 131407344877774) (lf 828739301008310280) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 9887797105876965343236) (lf 3219847) (lf 1044928579823796266) (lf 9887797105876965343236)) (node (lf 8929061901273685835922) (lf 100065759117336) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136904298930391) (lf 1135043453861691504) (lf 136904298930391) (lf 136904298930391)) (node (lf 1153058410315186392) (lf 945859281344233480) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 5838921751) (lf 107212853067804) (lf 8117540271112959230008) (lf 5838921751)) (node (lf 138001394393259) (lf 10469507100) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843297) (lf 909832138022010900) (lf 1843297) (lf 1843297)) (node (lf 8658067577) (lf 8560054939110678544396) (lf 8658067577) (lf 8658067577))) (node (node (lf 33537050976269) (lf 136350381572160) (lf 7969903275824812474438) (lf 33537050976269)) (node (lf 98531217821735768159698950) (lf 12214337590) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 115461875818578) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 7969759133148945661972) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543577607) (lf 3178845) (lf 107763280543782) (lf 1543577607)) (node (lf 1324114369164140550) (lf 1116994970222805008) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 12470404365078690807826) (lf 117661166649416) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577880275) (lf 891794094777597960) (lf 16577880275) (lf 16577880275))) (node (node (lf 18143082815497) (lf 138549404860483) (lf 8117459203021131530290) (lf 18143082815497)) (node (lf 65424633258023) (lf 1134990677303099416) (lf 65424633258023) (lf 65424633258023)) (node (lf 104575551798932480008470554) (lf 115461539381256) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846315739) (lf 990900775847247880) (lf 16846315739) (lf 16846315739))) (node (node (lf 31337759285257) (lf 1134996726765027356) (lf 1062957276816310332) (lf 31337759285257)) (node (lf 1423205656064114716) (lf 9150512887853136592924) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 942181) (lf 107764958674982) (lf 942181) (lf 942181)) (node (lf 3187075) (lf 8707691942095406694412) (lf 3187075) (lf 3187075))) (node (node (lf 88521223348365) (lf 136350381572172) (lf 1044943972986585158) (lf 88521223348365)) (node (lf 57730333745223) (lf 12214730806) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835899593) (lf 945864786217418822) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162419) (lf 7453313349478921994260) (lf 3162419) (lf 3162419)))) (node (node (node (lf 40133852209157) (lf 3260771) (lf 1062940779310055462) (lf 40133852209157)) (node (lf 15772115115) (lf 1135020364117164048) (lf 15772115115) (lf 15772115115)) (node (lf 47834326425623) (lf 117655261069388) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986896951) (lf 828755793682972680) (lf 7986896951) (lf 7986896951))) (node (node (lf 10134659219) (lf 113262784528400) (lf 8560280139982768406578) (lf 10134659219)) (node (lf 35737953558553) (lf 136349643374616) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 860278797688422412) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 1044953867785797640) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 119307817394325) (lf 927841589735833654) (lf 8560280145480326545468) (lf 119307817394325)) (node (lf 516143) (lf 102258876825646) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 1062954526829281322) (lf 1925315) (lf 1925315)) (node (lf 3244301) (lf 7453376395475658784780) (lf 3244301) (lf 3244301))) (node (node (lf 270363) (lf 1008923975214694486) (lf 8560262143176444936274) (lf 270363)) (node (lf 1663051) (lf 109963645616186) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 990902975072010314) (lf 15906726091) (lf 15906726091)) (node (lf 3277117) (lf 972885281584381972) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 8117540251321749930004) (lf 1106053)) (node (lf 1318945) (lf 83567984181264) (lf 1318945) (lf 1318945)) (node (lf 59928551710733) (lf 1135017065582231616) (lf 59928551710733) (lf 59928551710733)) (node (lf 16980484331) (lf 1044956066809086015) (lf 16980484331) (lf 16980484331))) (node (node (lf 11476885643) (lf 3178869) (lf 891806192492920874) (lf 11476885643)) (node (lf 63225610002451) (lf 8264843990133075312664) (lf 63225610002451) (lf 63225610002451)) (node (lf 53332287348761) (lf 14630649946) (lf 53332287348761) (lf 53332287348761)) (node (lf 66528306077785) (lf 107764488011784) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537345173) (lf 107212584779800) (lf 8117459206319666413624) (lf 10537345173)) (node (lf 67624059232307) (lf 8264961085922410414108) (lf 67624059232307) (lf 67624059232307)) (node (lf 1135030266232520860) (lf 105012756643852) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105591) (lf 8559955859918876213260) (lf 2105591) (lf 2105591))) (node (node (lf 12550627475) (lf 1135009369000796218) (lf 1062964973934575698) (lf 12550627475)) (node (lf 1026930679425286276) (lf 14362001454) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274535) (lf 1004421476508172344) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 8707908114877520871436) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3424599) (lf 882808892198191142) (lf 872488965)) (node (lf 1400995) (lf 136347495284752) (lf 1400995) (lf 1400995)) (node (lf 8781650092016033906830) (lf 16912449600) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657386792662171752) (lf 909804095508938760) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 85771370446980) (lf 3506557) (lf 8560136024794692288562) (lf 85771370446980)) (node (lf 12685090965) (lf 7379535382582227583000) (lf 12685090965) (lf 12685090965)) (node (lf 136903762043033) (lf 105012755791880) (lf 136903762043033) (lf 136903762043033)) (node (lf 9445854497302006923448) (lf 1062952873400696840) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14429659287) (lf 85766403784732) (lf 8560280143281303289912) (lf 14429659287)) (node (lf 7010609527555859234970) (lf 1134992876326354972) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12987084341976450695200) (lf 972882532805312532) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034801) (lf 7748434228663000907788) (lf 8658034801) (lf 8658034801))) (node (node (lf 85835946946058649289785356) (lf 109962102145096) (lf 909835984165224518) (lf 85835946946058649289785356)) (node (lf 127008023060679) (lf 900819986133090358) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243913) (lf 120959433957468) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309863) (lf 882803393432010772) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617434119) (lf 3342685) (lf 8117459196424061763622) (lf 2617434119)) (node (lf 1035927981061849222) (lf 524304) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 133605361377491) (lf 136352864600136) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 990873288056143880) (lf 16309182643) (lf 16309182643))) (node (node (lf 1224996691971768328) (lf 107212852920336) (lf 7748542335944778924082) (lf 1224996691971768328)) (node (lf 93696104730989123407757334) (lf 8265042148516679974936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139091) (lf 120952453586952) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846119099) (lf 945866977925742600) (lf 16846119099) (lf 16846119099))) (node (node (lf 48930482233353) (lf 109964249595950) (lf 8560181066288524214332) (lf 48930482233353)) (node (lf 16980091067) (lf 136349911810076) (lf 16980091067) (lf 16980091067)) (node (lf 942187) (lf 972882534013272102) (lf 942187) (lf 942187)) (node (lf 3260675) (lf 7969840193544191967244) (lf 3260675) (lf 3260675))) (node (node (lf 121506840682637) (lf 113260637323342) (lf 8707809069770579001418) (lf 121506840682637)) (node (lf 1477237857281687560) (lf 9150593966940080570422) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1117020816129425608) (lf 990900782491205702) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359031) (lf 8560117993903508357140) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740205138888510980100) (lf 3211625) (lf 882806693443338282) (lf 9740205138888510980100)) (node (lf 1400973) (lf 917520) (lf 1400973) (lf 1400973)) (node (lf 135804250415315) (lf 123152819290188) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130791) (lf 972870983906312200) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 117660831105040) (lf 1062947376379822130) (lf 12013723795)) (node (lf 1405158271937331224) (lf 1008889886931681304) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 68725718605901) (lf 107761535541260) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304224653533) (lf 1062970465587003400) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 972865490711134356) (lf 1008906383028650038) (lf 909835989533933638) (lf 972865490711134356)) (node (lf 11806208975238779568160) (lf 5100797998) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8929278100447367282850) (lf 107764085678130) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440913) (lf 8707754992490189996044) (lf 3440913) (lf 3440913))) (node (node (lf 221199) (lf 123156241973344) (lf 8707908153360427843666) (lf 221199)) (node (lf 50032947060747) (lf 102262098198586) (lf 50032947060747) (lf 50032947060747)) (node (lf 16846250187) (lf 1062960569982378058) (lf 16846250187) (lf 16846250187)) (node (lf 3440961) (lf 107762072584212) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 8560280123490093989908) (lf 1597573)) (node (lf 6509830173) (lf 1134990677302771728) (lf 6509830173) (lf 6509830173)) (node (lf 1495254455082893324) (lf 123151745384512) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 7584211023) (lf 1062977068226936936) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 3252619) (lf 8560235099588448108586) (lf 1155085)) (node (lf 1378164162030886930) (lf 819738698689396760) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 66526963769417) (lf 136354475212896) (lf 66526963769417) (lf 66526963769417)) (node (lf 66527500640313) (lf 972878680487821320) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1237015) (lf 963877532842246168) (lf 7969903268128231079992) (lf 1237015)) (node (lf 67623924949035) (lf 7379535384781250838556) (lf 67623924949035) (lf 67623924949035)) (node (lf 794719) (lf 801722101760671764) (lf 794719) (lf 794719)) (node (lf 2056431) (lf 882796795825274892) (lf 2056431) (lf 2056431))) (node (node (lf 14698373275) (lf 13086851136) (lf 1062968272469459032) (lf 14698373275)) (node (lf 47834058006599) (lf 16643981358) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040927463) (lf 945860937725395004) (lf 16040927463) (lf 16040927463)) (node (lf 3473695) (lf 882796796362145812) (lf 3473695) (lf 3473695)))) (node (node (node (lf 106501) (lf 3178841) (lf 8707709970787567370278) (lf 106501)) (node (lf 19596607492) (lf 1008906378532012048) (lf 19596607492) (lf 19596607492)) (node (lf 1687752) (lf 1117015860944044096) (lf 1687752) (lf 1687752)) (node (lf 1990771) (lf 1044912086343319560) (lf 1990771) (lf 1990771))) (node (node (lf 5301739535) (lf 3441023) (lf 972885283597647922) (lf 5301739535)) (node (lf 12617924756) (lf 9150422813661565763608) (lf 12617924756) (lf 12617924756)) (node (lf 136903761928345) (lf 105014769303560) (lf 136903761928345) (lf 136903761928345)) (node (lf 8389615707) (lf 115461874925576) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642887) (lf 927831143905607708) (lf 1044936276405190712) (lf 14429642887)) (node (lf 9224227823600260169882) (lf 8265042150715703230492) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890961569) (lf 1044916484390510612) (lf 123709890961569) (lf 123709890961569)) (node (lf 8657969217) (lf 801717707270930444) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663780156267462668) (lf 1008916280780783688) (lf 8117540278809540624454) (lf 85837127663780156267462668)) (node (lf 127007486173319) (lf 9150485880549023481910) (lf 127007486173319) (lf 127007486173319)) (node (lf 13282196226605860044900) (lf 127556503011423) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309867) (lf 7969795161945964691476) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355835527) (lf 3440993) (lf 909818391979180070) (lf 13355835527)) (node (lf 15570763942) (lf 109956263641104) (lf 15570763942) (lf 15570763942)) (node (lf 1089990970954113218) (lf 13825065036) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13724936103172250681444) (lf 846767993437601800) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3422724115) (lf 102265520603152) (lf 7969939293626715226162) (lf 3422724115)) (node (lf 135801968418983) (lf 1008889885857775640) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855819) (lf 127556167467016) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732019293) (lf 1062960569982205960) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 84628054252200188107210772) (lf 1597486) (lf 8560199080687033729084) (lf 84628054252200188107210772)) (node (lf 1548445) (lf 9298167905236374257692) (lf 1548445) (lf 1548445)) (node (lf 1990885) (lf 860285396771553322) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 891820487754694668) (lf 3326211) (lf 3326211))) (node (node (lf 121508719730837) (lf 14362894422) (lf 8707836091368343273546) (lf 121508719730837)) (node (lf 14564270279) (lf 900822184887844922) (lf 14564270279) (lf 14564270279)) (node (lf 7315742795) (lf 1044943972181205062) (lf 7315742795) (lf 7315742795)) (node (lf 3277113) (lf 7305757411287486660628) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1138699) (lf 3178861) (lf 8117414162626811232298) (lf 1138699)) (node (lf 1941693) (lf 1135030259721961488) (lf 1941693) (lf 1941693)) (node (lf 135804116164807) (lf 138546787516492) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880247) (lf 93466273333256) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161436819) (lf 7516741648) (lf 8560136028093227171896) (lf 14161436819)) (node (lf 1515703) (lf 1134990677303492632) (lf 1515703) (lf 1515703)) (node (lf 53332555702301) (lf 909832137485139980) (lf 53332555702301) (lf 53332555702301)) (node (lf 1153060609606910140) (lf 129750157590536) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 972878685320454292) (lf 1116999922186387510) (lf 1044943978355294278) (lf 972878685320454292)) (node (lf 11806492703664705568800) (lf 136347495432238) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 860261) (lf 945860937054306354) (lf 860261) (lf 860261)) (node (lf 3391763) (lf 8560199054298754662412) (lf 3391763) (lf 3391763))) (node (node (lf 1319067) (lf 1135030262339436640) (lf 8707854113463434182744) (lf 1319067)) (node (lf 99740291233316286277107722) (lf 12483166266) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1941613) (lf 990907379560972370) (lf 1941613) (lf 1941613)) (node (lf 3547567) (lf 8560181044298291658772) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 8117477200926966628372) (lf 155653)) (node (lf 1269903) (lf 1135043456478969976) (lf 8707908158857985982556) (lf 1269903)) (node (lf 1053962173398212802) (lf 1135009369001164858) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129722662989) (lf 115461539659858) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 5033517067) (lf 3375473) (lf 1044942877098836010) (lf 5033517067)) (node (lf 11142112669538808283150) (lf 6715317487938654404632) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8191327264458147414166) (lf 136353267253326) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2039929) (lf 945853783786012680) (lf 2039929) (lf 2039929))) (node (node (lf 1243006692703223812) (lf 878287699444989976) (lf 945863686236028984) (lf 1243006692703223812)) (node (lf 136901614297241) (lf 927827290380156956) (lf 136901614297241) (lf 136901614297241)) (node (lf 12839492374438441861148) (lf 972854491702034444) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1056891) (lf 6936642381429482881036) (lf 1056891) (lf 1056891))) (node (node (lf 3959644179) (lf 13087752250) (lf 990902981850005578) (lf 3959644179)) (node (lf 1614019) (lf 123151745384494) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 1062954527366152242) (lf 15638241477) (lf 15638241477)) (node (lf 3375385) (lf 945832895347048460) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1204363) (lf 3539279) (lf 882798996593393702) (lf 1204363)) (node (lf 6509830161) (lf 10469212176) (lf 6509830161) (lf 6509830161)) (node (lf 12322920488879339913230) (lf 113257214492736) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449731119) (lf 129750157590623) (lf 7449731119) (lf 7449731119))) (node (node (lf 42332338626565) (lf 3506553) (lf 8560280135584721895466) (lf 42332338626565)) (node (lf 16308986035) (lf 1134990677302951960) (lf 16308986035) (lf 16308986035)) (node (lf 12691792317210438467608) (lf 9298167939321234718810) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 136905775325369) (lf 107764756480008) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5838659603) (lf 1116982327987077144) (lf 7969939296925250109496) (lf 5838659603)) (node (lf 94905178124558541550600218) (lf 900805692213428252) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 107762072412180) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 747674511742386188) (lf 1958079) (lf 1958079))) (node (node (lf 33537051025421) (lf 119857706909760) (lf 1062977068562481256) (lf 33537051025421)) (node (lf 98530627489893313900199942) (lf 7379535399074901999670) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911015) (lf 108864805265478) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 747678909788897300) (lf 3227941) (lf 3227941)))) (node (node (node (lf 107762072780933) (lf 3359067) (lf 990899681301856294) (lf 107762072780933)) (node (lf 56628540203047) (lf 12482723856) (lf 56628540203047) (lf 56628540203047)) (node (lf 63227757748243) (lf 13422395464) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986896947) (lf 828743699054886920) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892706439) (lf 10939293712) (lf 7453376416366379712562) (lf 13892706439)) (node (lf 31339772698647) (lf 1008889885857677336) (lf 31339772698647) (lf 31339772698647)) (node (lf 1117015867454455960) (lf 108858027065352) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16980599019) (lf 13154287624) (lf 16980599019) (lf 16980599019))) (node (node (lf 48929945346069) (lf 89620667564060) (lf 972885284268736572) (lf 48929945346069)) (node (lf 68723839311901) (lf 85769423781916) (lf 68723839311901) (lf 68723839311901)) (node (lf 9445746397716005191840) (lf 860285396503117862) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17249018081) (lf 7969822179145682452492) (lf 17249018081) (lf 17249018081))) (node (node (lf 103914386186381) (lf 123156241842252) (lf 8707854103567829532742) (lf 103914386186381)) (node (lf 8486466154191170060422) (lf 117659958689846) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915977) (lf 13154287711) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457327) (lf 6936804515414115024916) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13745036271623) (lf 3162467) (lf 8560280133385698639910) (lf 13745036271623)) (node (lf 1342130966160039946) (lf 136347495530512) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1761367) (lf 917580) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 1044926379994693640) (lf 2023543) (lf 2023543))) (node (node (lf 5570256915) (lf 109964249595920) (lf 8560262125584258891826) (lf 5570256915)) (node (lf 9076653869361651826838) (lf 119856968712216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675162) (lf 7785406472) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329235005) (lf 1062964968028782600) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 119307280507029) (lf 100066497396790) (lf 8560262131081817030716) (lf 119307280507029)) (node (lf 532543) (lf 12214255662) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 945860936517435434) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 1044942875085570060) (lf 3211529) (lf 3211529))) (node (node (lf 8117414157133615939724) (lf 1597552) (lf 1044946172009840714) (lf 8117414157133615939724)) (node (lf 128107668906181) (lf 102262098100282) (lf 128107668906181) (lf 128107668906181)) (node (lf 7181262891) (lf 945866978798223434) (lf 7181262891) (lf 7181262891)) (node (lf 3506491) (lf 8560136008302017871892) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 155659) (lf 3195211) (lf 7969939277134040809492) (lf 155659)) (node (lf 1564823) (lf 837753097467133968) (lf 1564823) (lf 1564823)) (node (lf 8634058124478159274122) (lf 1008916274136809536) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314408012) (lf 1062968272133914712) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 13624254603) (lf 3482023) (lf 7969885246033140170794) (lf 13624254603)) (node (lf 1466419) (lf 85772107743256) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 136353804124246) (lf 1777753) (lf 1777753)) (node (lf 66528440295481) (lf 1062947375842476040) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10268876947) (lf 837759151089598488) (lf 1062957276547874872) (lf 10268876947)) (node (lf 16711622809) (lf 819740898383806492) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218653) (lf 1044912086343999500) (lf 139103322218653) (lf 139103322218653)) (node (lf 909407) (lf 7748299120674179547148) (lf 909407) (lf 909407))) (node (node (lf 10537361547) (lf 107214866874426) (lf 972892981387001938) (lf 10537361547)) (node (lf 125907571875973) (lf 13825065006) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449944167) (lf 107764958822456) (lf 7449944167) (lf 7449944167)) (node (lf 3391773) (lf 972854493111320588) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3277139) (lf 6936804525309719674918) (lf 1597587)) (node (lf 15100813465) (lf 102258474074128) (lf 15100813465) (lf 15100813465)) (node (lf 16040714439) (lf 15033172032) (lf 16040714439) (lf 16040714439)) (node (lf 62129856946281) (lf 846753699786227720) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887797112474035109892) (lf 3375485) (lf 882806693980209202) (lf 9887797112474035109892)) (node (lf 12685090995) (lf 8264961083723387158552) (lf 12685090995) (lf 12685090995)) (node (lf 123709622509721) (lf 105014501302310) (lf 123709622509721) (lf 123709622509721)) (node (lf 1153058410315186360) (lf 972880879511109640) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10268893331) (lf 878301993364799516) (lf 8560262128882793775160) (lf 10268893331)) (node (lf 102816351084699) (lf 1008892084880932892) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450695256) (lf 909808494965243924) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8658067569) (lf 8707628891700623392780) (lf 8658067569) (lf 8658067569))) (node (node (lf 51129237020685) (lf 136352529055808) (lf 8117477228414757322822) (lf 51129237020685)) (node (lf 118211393167559) (lf 1008906378532094006) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870068535266164902) (lf 115461875032146) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162407) (lf 8117333085738890510356) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3244381) (lf 7453376409769309945894) (lf 2617319431)) (node (lf 12282290311) (lf 1135009369000722448) (lf 12282290311) (lf 12282290311)) (node (lf 12470512451469747699730) (lf 119860189937736) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880243) (lf 909808493555515400) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224988445433233416) (lf 89620398407696) (lf 8560181060790966075442) (lf 1224988445433233416)) (node (lf 65424633258007) (lf 900803493458673688) (lf 65424633258007) (lf 65424633258007)) (node (lf 104576584825608357357961242) (lf 115455096930312) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315707) (lf 1044943972181000200) (lf 16846315707) (lf 16846315707))) (node (node (lf 48929945329673) (lf 1134992876326379548) (lf 107764756938812) (lf 48929945329673)) (node (lf 1423205656265465884) (lf 119857237147676) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 876647) (lf 107763280371750) (lf 876647) (lf 876647)) (node (lf 3195139) (lf 828739305035202572) (lf 3195139) (lf 3195139))) (node (node (lf 103914654638229) (lf 136352529055820) (lf 1062958371496099910) (lf 103914654638229)) (node (lf 48933166964745) (lf 136351656640566) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712016101) (lf 945864779774967878) (lf 16712016101) (lf 16712016101)) (node (lf 3227955) (lf 7748461254658811691028) (lf 3227955) (lf 3227955)))) (node (node (node (lf 40133852274697) (lf 3309923) (lf 882803394908405802) (lf 40133852274697)) (node (lf 15771984011) (lf 14362001424) (lf 15771984011) (lf 15771984011)) (node (lf 103367511432038939215151126) (lf 1008926169741606988) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798679) (lf 846770192460890120) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403094675) (lf 1335312) (lf 990889782341763122) (lf 10403094675)) (node (lf 66524816023607) (lf 138548666662936) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555817037) (lf 860280996711710732) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852675792889672121417788) (lf 1062968266563715080) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 119309428007061) (lf 13087719478) (lf 8707908141265799938108) (lf 119309428007061)) (node (lf 1564859) (lf 102259682132014) (lf 1564859) (lf 1564859)) (node (lf 1925283) (lf 105014769909802) (lf 1925283) (lf 1925283)) (node (lf 3293453) (lf 7969885229540465754124) (lf 3293453) (lf 3293453))) (node (node (lf 270359) (lf 117658683834454) (lf 972892976018292818) (lf 270359)) (node (lf 50033081294923) (lf 8265042167208377647162) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726059) (lf 1044946177043005514) (lf 15906726059) (lf 15906726059)) (node (lf 3350935) (lf 990899680093896724) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 8560262109091584475156) (lf 1138821)) (node (lf 2214830105) (lf 10200743952) (lf 2214830105) (lf 2214830105)) (node (lf 59929625468941) (lf 622656) (lf 59929625468941) (lf 59929625468941)) (node (lf 16980484325) (lf 1044956072647655516) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624369291) (lf 3277173) (lf 7969903260431649685546) (lf 13624369291)) (node (lf 1378133375436873746) (lf 702645112269930520) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 66526426882121) (lf 136354072559706) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528306077753) (lf 891813885987192840) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268876933) (lf 10201096216) (lf 8560181064089500958776) (lf 10268876933)) (node (lf 33539064422427) (lf 819740901605031964) (lf 33539064422427) (lf 33539064422427)) (node (lf 1135030266232520860) (lf 76973599350796) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105583) (lf 8707529812508821061644) (lf 2105583) (lf 2105583))) (node (node (lf 14698111123) (lf 109955995164736) (lf 115461875204178) (lf 14698111123)) (node (lf 1026930679425286276) (lf 14630469678) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927751) (lf 107764958855228) (lf 7449927751) (lf 7449927751)) (node (lf 3359007) (lf 1044912087149379596) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409359877) (lf 3473751) (lf 7305757421183091310630) (lf 1409359877)) (node (lf 1466531) (lf 100059853537296) (lf 1466531) (lf 1466531)) (node (lf 15101190345) (lf 1135024762163740736) (lf 15101190345) (lf 15101190345)) (node (lf 1657395039200723052) (lf 945832893064773640) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1171471) (lf 3539325) (lf 891820490304831538) (lf 1171471)) (node (lf 103366442500244) (lf 837753098675372056) (lf 103366442500244) (lf 103366442500244)) (node (lf 136904298930377) (lf 76972189384712) (lf 136904298930377) (lf 136904298930377)) (node (lf 1153058409375531192) (lf 103361878130696) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 12282159251) (lf 900827138327379996) (lf 8707854095871248138296) (lf 12282159251)) (node (lf 9224227824150620029098) (lf 900805692481929244) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12987084341976450662432) (lf 972858889748545556) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658034785) (lf 7969795157547918180364) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127537679366701088780) (lf 13423370312) (lf 7969939304621831503942) (lf 85837127537679366701088780)) (node (lf 118210990497927) (lf 109963377180726) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129454227529) (lf 120959433171036) (lf 62129454227529) (lf 62129454227529)) (node (lf 3326247) (lf 7305712375291212873748) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 8707755006783841157158) (lf 4765048839)) (node (lf 1515687) (lf 123151745286160) (lf 1515687) (lf 1515687)) (node (lf 120410953375891) (lf 138551887888456) (lf 120410953375891) (lf 120410953375891)) (node (lf 1126035163082014898) (lf 1044916484389896200) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1204243) (lf 13086605328) (lf 7969903264829696196658) (lf 1204243)) (node (lf 101717107957911) (lf 9150485864056349065240) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439131) (lf 120959097602056) (lf 121510733439131) (lf 121510733439131)) (node (lf 9298289549712696230074) (lf 972888576092618760) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 48932092846089) (lf 13086851118) (lf 891816088097570876) (lf 48932092846089)) (node (lf 12685107357) (lf 138548935098396) (lf 12685107357) (lf 12685107357)) (node (lf 13060808272824844976194) (lf 1044940128051331110) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3285391) (lf 8117414146134136815628) (lf 3285391) (lf 3285391))) (node (node (lf 121508719763613) (lf 113262784806990) (lf 945866980207509578) (lf 121508719763613)) (node (lf 1477237858288345096) (lf 1116992771199991862) (lf 1477237858288345096) (lf 1477237858288345096)) (node (lf 1925227) (lf 990900776048754758) (lf 1925227) (lf 1925227)) (node (lf 3424567) (lf 8707691946493453205524) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740205143286557491204) (lf 3260777) (lf 7969822195638356869162) (lf 9740205143286557491204)) (node (lf 1941675) (lf 16643981328) (lf 1941675) (lf 1941675)) (node (lf 119311441748119) (lf 1117015860944044108) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130775) (lf 990885382684229640) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161207443) (lf 119857706909712) (lf 882808893406150712) (lf 14161207443)) (node (lf 1405189058732695606) (lf 9150593950447406153752) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 51133398229021) (lf 891817738975625228) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224522429) (lf 120954064437256) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 7969822190145161576596) (lf 1008913531129298998) (lf 945864786552963142) (lf 7969822190145161576596)) (node (lf 11806492703664705601592) (lf 524334) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876069) (lf 122608701292594) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 891789699818504204) (lf 3457297) (lf 3457297))) (node (node (lf 778267) (lf 123158389456992) (lf 1044950570056351826) (lf 778267)) (node (lf 99740291233317385855918146) (lf 1116994970222952506) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846250155) (lf 111063493148746) (lf 16846250155) (lf 16846250155)) (node (lf 3473729) (lf 7453376399873705295892) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 8707854076080038838292) (lf 1138823)) (node (lf 2214797329) (lf 819740897712504848) (lf 2214797329) (lf 2214797329)) (node (lf 1495254456089550860) (lf 7516815424) (lf 1495254456089550860) (lf 1495254456089550860)) (node (lf 7584210991) (lf 1062977062656868447) (lf 7584210991) (lf 7584210991))) (node (node (lf 15944059559947) (lf 3375481) (lf 8117540263416377835562) (lf 15944059559947)) (node (lf 12550856883) (lf 83567179055128) (lf 12550856883) (lf 12550856883)) (node (lf 53332287234073) (lf 138553498501216) (lf 53332287234073) (lf 53332287234073)) (node (lf 113643749955258445950943320) (lf 990893079265738760) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1677910023) (lf 1008895936929988632) (lf 8117477220718175928376) (lf 1677910023)) (node (lf 67623924949019) (lf 102265050841116) (lf 67623924949019) (lf 67623924949019)) (node (lf 778331) (lf 860285395295158292) (lf 778331) (lf 778331)) (node (lf 2056383) (lf 7305658327697637818380) (lf 2056383) (lf 2056383))) (node (node (lf 8043618171440365453450) (lf 113260637044800) (lf 118760410087512) (lf 8043618171440365453450)) (node (lf 56630687899719) (lf 16912449582) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577798375) (lf 972882535489667132) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 7453232284685629177876) (lf 3490079) (lf 3490079)))) (node (node (node (lf 172037) (lf 3227993) (lf 891820489499525158) (lf 172037)) (node (lf 19596607492) (lf 1116992771199516688) (lf 19596607492) (lf 19596607492)) (node (lf 1835214) (lf 1135030259721961536) (lf 1835214) (lf 1835214)) (node (lf 7986913395) (lf 1062926485121237000) (lf 7986913395) (lf 7986913395))) (node (node (lf 3154239499) (lf 3473791) (lf 990899682107162674) (lf 3154239499)) (node (lf 12617973908) (lf 9297996766251510611992) (lf 12617973908) (lf 12617973908)) (node (lf 1117015867454570696) (lf 105015306240008) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8389615675) (lf 118760409858056) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429905047) (lf 10940022812) (lf 1062950674914705464) (lf 14429905047)) (node (lf 1548349) (lf 9150485866255372320796) (lf 1548349) (lf 1548349)) (node (lf 17248821469) (lf 1062954525352886292) (lf 17248821469) (lf 17248821469)) (node (lf 8657838145) (lf 6936804511016068513804) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127663781805736230924) (lf 109962102440008) (lf 8560262136579375169606) (lf 85837127663781805736230924)) (node (lf 127008023044231) (lf 12214435894) (lf 127008023044231) (lf 127008023044231)) (node (lf 13282160193960349040712) (lf 129755526299711) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326251) (lf 8117369114535909539860) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208417415) (lf 3473761) (lf 7969939287029645459494) (lf 11208417415)) (node (lf 1400875) (lf 13422362640) (lf 1400875) (lf 1400875)) (node (lf 981902380672499858) (lf 1117005965339246668) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1675407239156768882) (lf 107763279904776) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 5570207763) (lf 107214866432016) (lf 8117513246216660074546) (lf 5570207763)) (node (lf 135801968418967) (lf 83570400526360) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003407855771) (lf 127550328922120) (lf 138003407855771) (lf 138003407855771)) (node (lf 70926889558125) (lf 111058459639816) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 84628054252196339615170568) (lf 117660831105070) (lf 909830486607085628) (lf 84628054252196339615170568)) (node (lf 2072765) (lf 1116978477548830748) (lf 2072765) (lf 2072765)) (node (lf 1876163) (lf 107764958707754) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 909834886264209420) (lf 3350935) (lf 3350935))) (node (node (lf 121508719730829) (lf 14631329882) (lf 972888577971781706) (lf 121508719730829)) (node (lf 15638012103) (lf 102259682181178) (lf 15638012103) (lf 15638012103)) (node (lf 7315742763) (lf 1062958376529264710) (lf 7315742763) (lf 7315742763)) (node (lf 3359035) (lf 7453331363877431509012) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1812045835) (lf 3244397) (lf 8560136020396645777450) (lf 1812045835)) (node (lf 1941645) (lf 136347495825424) (lf 1941645) (lf 1941645)) (node (lf 118211661586583) (lf 1135043453861691468) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 846774590507466760) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 13087146000) (lf 8707709980683172020280) (lf 1220629)) (node (lf 12416639129) (lf 9298275989428408090648) (lf 12416639129) (lf 12416639129)) (node (lf 68725987057693) (lf 945860934504169484) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606779068) (lf 6124985642184786214924) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1269787) (lf 1135007172595253302) (lf 1062958376864809030) (lf 1269787)) (node (lf 1597507) (lf 138546787123246) (lf 1597507) (lf 1597507)) (node (lf 7852630117) (lf 972882534818578482) (lf 7852630117) (lf 7852630117)) (node (lf 3178773) (lf 7969939272735994298380) (lf 3178773) (lf 3178773))) (node (node (lf 1319063) (lf 1135030264486920288) (lf 990910673062690904) (lf 1319063)) (node (lf 99740291233317385788735498) (lf 136351925076026) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930667) (lf 1044950575089516626) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162439) (lf 8707754996888236507156) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90119) (lf 3342663) (lf 8560199058696801173524) (lf 90119)) (node (lf 1564827) (lf 702645106632753168) (lf 1044956067614490716) (lf 1564827)) (node (lf 981897982089117834) (lf 9298276008120105762874) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727060930637) (lf 1044953873624399960) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9597722763) (lf 3408241) (lf 1062957275608350762) (lf 9597722763)) (node (lf 11142328850567594852390) (lf 6862891440528599253016) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9076798002144061571222) (lf 138552290541646) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440393833) (lf 972875381952888840) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1243008891726479364) (lf 107212584632344) (lf 972885284000301112) (lf 1243008891726479364)) (node (lf 1515673) (lf 10469359644) (lf 1515673) (lf 1515673)) (node (lf 139103322218715) (lf 990896930777956364) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056879) (lf 882786900220477452) (lf 1056879) (lf 1056879))) (node (node (lf 3959644171) (lf 1008908582051905594) (lf 1044946177378549834) (lf 3959644171)) (node (lf 1630403) (lf 7516815406) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 97864320016434) (lf 15906676933) (lf 15906676933)) (node (lf 3424537) (lf 8117540246923703418892) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335435) (lf 3162451) (lf 882803394639970342) (lf 1335435)) (node (lf 6510092321) (lf 1008892084880637968) (lf 6510092321) (lf 6510092321)) (node (lf 13893198023) (lf 1135020364117164096) (lf 13893198023) (lf 13893198023)) (node (lf 16040943823) (lf 666609712007053320) (lf 16040943823) (lf 16040943823))) (node (node (lf 42333143965709) (lf 3539321) (lf 8707854088174666743850) (lf 42333143965709)) (node (lf 16308920467) (lf 7379517368183718068248) (lf 16308920467) (lf 16308920467)) (node (lf 12691900407449987498008) (lf 9298276025712291807322) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 141303956185305) (lf 891816085010481160) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3691175943) (lf 1116999920173121560) (lf 8707809059874974351416) (lf 3691175943)) (node (lf 94905178124557991190806554) (lf 85767007764508) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827031) (lf 891817739512496148) (lf 1827031) (lf 1827031)) (node (lf 9445859000902036996286) (lf 882798994848563212) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 18143888187405) (lf 123156241842240) (lf 127556503109736) (lf 18143888187405)) (node (lf 98531217785703672605851654) (lf 900819985864589366) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 111063829307466) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 6567806583544469602324) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3391835) (lf 1044942876830400550) (lf 1105927)) (node (lf 56628003266567) (lf 1008908577555300368) (lf 56628003266567) (lf 56628003266567)) (node (lf 63228026183699) (lf 981894675969966152) (lf 63228026183699) (lf 63228026183699)) (node (lf 8255332403) (lf 846758097832804360) (lf 8255332403) (lf 8255332403))) (node (node (lf 113259295359110) (lf 113260637044803) (lf 7748524321546269409330) (lf 113259295359110)) (node (lf 65424767508519) (lf 83570400428056) (lf 65424767508519) (lf 65424767508519)) (node (lf 1794139) (lf 111063492804616) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 909835981346619400) (lf 16980599003) (lf 16980599003))) (node (node (lf 31337759301641) (lf 85769423708188) (lf 990899682778251324) (lf 31337759301641)) (node (lf 1423172670715281436) (lf 113260167282716) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 843877) (lf 860288695038050342) (lf 843877) (lf 843877)) (node (lf 141304157634784) (lf 8117396131735627300876) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 121506572230797) (lf 10939662412) (lf 990900777458040902) (lf 121506572230797)) (node (lf 8486466157489704943750) (lf 119858981978166) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016103) (lf 909835989198389318) (lf 16712016103) (lf 16712016103)) (node (lf 3506479) (lf 882806691966943252) (lf 3506479) (lf 3506479)))) (node (node (node (lf 40133315338247) (lf 3195235) (lf 990883185271996454) (lf 40133315338247)) (node (lf 1342130966965346314) (lf 13825064976) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 48934106587207) (lf 16643981388) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147479) (lf 1062940778772611080) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570453523) (lf 10939367440) (lf 8707836078174203740210) (lf 5570453523)) (node (lf 9076653868811560468630) (lf 123155503644696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029609626) (lf 860268902083624972) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68726792364093) (lf 115456506216456) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 119309428007063) (lf 107214598045750) (lf 8707836083671761879100) (lf 119309428007063)) (node (lf 516155) (lf 1008906378532012078) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 972882534281707562) (lf 1892515) (lf 1892515)) (node (lf 3293449) (lf 1062957273595084812) (lf 3293449) (lf 3293449))) (node (node (lf 8117414155484147122316) (lf 16644595832) (lf 1062960570519355466) (lf 8117414155484147122316)) (node (lf 15638143177) (lf 1116994970222854202) (lf 15638143177) (lf 15638143177)) (node (lf 16040960235) (lf 972888583004946506) (lf 16040960235) (lf 16040960235)) (node (lf 3178813) (lf 8707709960891962720276) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 548883) (lf 3244363) (lf 8560235087493820203028) (lf 548883)) (node (lf 1564815) (lf 83567178874896) (lf 1564815) (lf 1564815)) (node (lf 59929625469003) (lf 109958679560256) (lf 59929625469003) (lf 59929625469003)) (node (lf 13429788191944845590604) (lf 1062968266563772504) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11476787339) (lf 3506545) (lf 8117459198623085019178) (lf 11476787339)) (node (lf 32439284424723) (lf 7895909108658213191704) (lf 32439284424723) (lf 32439284424723)) (node (lf 53332287348809) (lf 138552827412566) (lf 53332287348809) (lf 53332287348809)) (node (lf 70926621122665) (lf 97864319909896) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10537312403) (lf 89620398735384) (lf 107764488503352) (lf 10537312403)) (node (lf 1531963) (lf 819740899189112860) (lf 1531963) (lf 1531963)) (node (lf 138553499295962) (lf 1062954524816015372) (lf 138553499295962) (lf 138553499295962)) (node (lf 115457138689183988937637950) (lf 7969660049559096819724) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550643867) (lf 1116994973108994106) (lf 990907379896516690) (lf 12550643867)) (node (lf 125357748953282) (lf 1117005965339246638) (lf 125357748953282) (lf 125357748953282)) (node (lf 7986815079) (lf 972878680487878712) (lf 7986815079) (lf 7986815079)) (node (lf 3473693) (lf 8560280119092047478796) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7158066364012550996100) (lf 3293523) (lf 882806693174902822) (lf 7158066364012550996100)) (node (lf 123156108116120) (lf 4295344144) (lf 123156108116120) (lf 123156108116120)) (node (lf 13893165199) (lf 917568) (lf 13893165199) (lf 13893165199)) (node (lf 70926084186217) (lf 107761534861320) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10537246859) (lf 3391869) (lf 7969822200036403380274) (lf 10537246859)) (node (lf 12416606357) (lf 819738702581776408) (lf 12416606357) (lf 12416606357)) (node (lf 136903762043081) (lf 13154902111) (lf 136903762043081) (lf 136903762043081)) (node (lf 1153058410315055288) (lf 990895278289027080) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10268893319) (lf 878304192388087836) (lf 8707836081472738623544) (lf 10268893319)) (node (lf 138001260109995) (lf 85769423683612) (lf 138001260109995) (lf 138001260109995)) (node (lf 12986944728738600517664) (lf 945860935041040404) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8658067553) (lf 882803392895139852) (lf 8658067553) (lf 8658067553))) (node (node (lf 51131384569877) (lf 138549404860480) (lf 8560199086184591867974) (lf 51131384569877)) (node (lf 127007486189767) (lf 100063074844726) (lf 127007486189767) (lf 127007486189767)) (node (lf 1908841) (lf 118760410701912) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 8560054943508725055508) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764803079) (lf 3277149) (lf 7748524314949199642662) (lf 4764803079)) (node (lf 15503646887) (lf 109955995140112) (lf 15503646887) (lf 15503646887)) (node (lf 12470512453668770955282) (lf 123158724870216) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846315731) (lf 945837291111350280) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224996691971784716) (lf 107212584452112) (lf 8707755013380910923826) (lf 1224996691971784716)) (node (lf 65424633159703) (lf 109961363914776) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357895706) (lf 118760074313736) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250203) (lf 1062958370958917640) (lf 16846250203) (lf 16846250203))) (node (node (lf 48932092846101) (lf 107214597963822) (lf 7969885255928744820796) (lf 48932092846101)) (node (lf 1548475) (lf 123155772080156) (lf 1548475) (lf 1548475)) (node (lf 942183) (lf 909832139229970470) (lf 942183) (lf 942183)) (node (lf 3219847) (lf 882808890453360652) (lf 3219847) (lf 3219847))) (node (node (lf 121506840682645) (lf 138549404860492) (lf 8117513259410799607882) (lf 121506840682645)) (node (lf 57729259986953) (lf 138550679928886) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241481) (lf 972886383981690950) (lf 15638241481) (lf 15638241481)) (node (lf 3277107) (lf 7969822183543728963604) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9739988966106397196292) (lf 3342691) (lf 7969795174040592597034) (lf 9739988966106397196292)) (node (lf 1053944578863022218) (lf 14630469648) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 103367511432038939215052822) (lf 119854284357708) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986667575) (lf 107763548373000) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 1597456) (lf 8707908135768241799218) (lf 12013707411)) (node (lf 66524279136281) (lf 8265123213309972791320) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057755) (lf 860285394758287372) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067180253) (lf 118755041148936) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 119309428072601) (lf 963877534855512118) (lf 1044938475428446268) (lf 119309428072601)) (node (lf 1564855) (lf 12482723886) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 107764085415986) (lf 1990851) (lf 1990851)) (node (lf 3326221) (lf 8117459182130410602508) (lf 3326221) (lf 3326221))) (node (node (lf 270351) (lf 1117010366271782998) (lf 8560280157574954451026) (lf 270351)) (node (lf 58829174317131) (lf 9298059835337991585850) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040943819) (lf 1044946171204460618) (lf 16040943819) (lf 16040943819)) (node (lf 3375425) (lf 1044942875622440980) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3375437) (lf 8707836061681529323540) (lf 1204357)) (node (lf 2214830097) (lf 1008889885857349648) (lf 2214830097) (lf 2214830097)) (node (lf 1495254456089550922) (lf 117653516156992) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 138554371817700) (lf 1044956066809110620) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13624500363) (lf 3309941) (lf 7969939289228668715050) (lf 13624500363)) (node (lf 1378164162030911539) (lf 9150287705672744402968) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 48934106505241) (lf 138553095848026) (lf 48934106505241) (lf 48934106505241)) (node (lf 66528305946681) (lf 909828284765110280) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10537312389) (lf 13087473688) (lf 8707755016679445807160) (lf 10537312389)) (node (lf 67624059232283) (lf 9150404801462079504412) (lf 67624059232283) (lf 67624059232283)) (node (lf 138553297944732) (lf 860278798225293332) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105535) (lf 666609718449569804) (lf 2105535) (lf 2105535))) (node (node (lf 12550627467) (lf 10939367488) (lf 990910678431400024) (lf 12550627467)) (node (lf 125357547602052) (lf 15033172014) (lf 125357547602052) (lf 125357547602052)) (node (lf 7986798631) (lf 107764756766780) (lf 7986798631) (lf 7986798631)) (node (lf 3408159) (lf 1062926485658894348) (lf 3408159) (lf 3408159)))) (node (node (node (lf 73733) (lf 3490135) (lf 7453331373773036159014) (lf 73733)) (node (lf 2392068) (lf 900819985864507408) (lf 2392068) (lf 2392068)) (node (lf 15034073288) (lf 1135026961187029056) (lf 15034073288) (lf 15034073288)) (node (lf 1657395039200723048) (lf 972854491231649800) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1140973579) (lf 3359103) (lf 909834888814346290) (lf 1140973579)) (node (lf 12617973938) (lf 102264782405656) (lf 12617973938) (lf 12617973938)) (node (lf 123709622395033) (lf 105013292728328) (lf 123709622395033) (lf 123709622395033)) (node (lf 2056315) (lf 108864805060616) (lf 2056315) (lf 2056315))) (node (node (lf 14429642899) (lf 89620667269148) (lf 990893080876646456) (lf 14429642899)) (node (lf 9224227824150620029082) (lf 109961632350236) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101305049) (lf 990873288258060308) (lf 15101305049) (lf 15101305049)) (node (lf 8658034753) (lf 8560090967907697573900) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663781805736280084) (lf 963880284506996808) (lf 8117513257211776352326) (lf 85837127663781805736280084)) (node (lf 127008023109831) (lf 7896107283534492270646) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642313) (lf 127556503011391) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162411) (lf 7453286327881157722132) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79187223900077411688054791) (lf 3375457) (lf 891803993469665318) (lf 79187223900077411688054791)) (node (lf 1908903) (lf 136347495432208) (lf 1908903) (lf 1908903)) (node (lf 133605092909203) (lf 9150593976835685220424) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727597867123) (lf 1062930883167813640) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1543675923) (lf 100066497314832) (lf 8560199075189475590194) (lf 1543675923)) (node (lf 135802102669491) (lf 9298059816646293913624) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139083) (lf 120952655151112) (lf 138003542139083) (lf 138003542139083)) (node (lf 2072701) (lf 990902974870536200) (lf 2072701) (lf 2072701))) (node (node (lf 84626873552489231146975240) (lf 113262784528430) (lf 7748542341442337062972) (lf 84626873552489231146975240)) (node (lf 16980091067) (lf 9150548916650155622428) (lf 16980091067) (lf 16980091067)) (node (lf 1892581) (lf 1062954526560845862) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 8560136003903971360780) (lf 3293443) (lf 3293443))) (node (node (lf 103914386137229) (lf 1117005970372755534) (lf 8117540281008563880010) (lf 103914386137229)) (node (lf 13490512069) (lf 1135007169977909302) (lf 13490512069) (lf 13490512069)) (node (lf 7449976939) (lf 1044943972181000255) (lf 7449976939) (lf 7449976939)) (node (lf 3506487) (lf 828743703081713684) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9740205143287027277830) (lf 3309929) (lf 882808892466626602) (lf 9740205143287027277830)) (node (lf 15906349227) (lf 16912449552) (lf 15906349227) (lf 15906349227)) (node (lf 135804250415303) (lf 1135030259721961548) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130743) (lf 1044928579017981960) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 123156241842192) (lf 7969840217733447778360) (lf 12013756563)) (node (lf 1405189058262908952) (lf 9298167903037351002136) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 68725718605853) (lf 891789698409218060) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104127525053) (lf 1062977062656868360) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 972878684850667668) (lf 100066497790006) (lf 972886384317235270) (lf 972878684850667668)) (node (lf 96718788228421268288241696) (lf 123151745286190) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315726437) (lf 891817741525762098) (lf 7315726437) (lf 7315726437)) (node (lf 3490065) (lf 7748542315054057996300) (lf 3490065) (lf 3490065))) (node (node (lf 188431) (lf 1117015863829921888) (lf 1062964968565866578) (lf 188431)) (node (lf 99739700883462732043010058) (lf 9150512904345811009594) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15772246187) (lf 111058459811914) (lf 15772246187) (lf 15772246187)) (node (lf 3506497) (lf 7969885233938512265236) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204359) (lf 3408207) (lf 8707908119275567382548) (lf 1204359)) (node (lf 4362346521) (lf 837755296490422288) (lf 4362346521) (lf 4362346521)) (node (lf 1695823) (lf 136347495530560) (lf 1695823) (lf 1695823)) (node (lf 7449960495) (lf 127556167565416) (lf 7449960495) (lf 7449960495))) (node (node (lf 42332338626571) (lf 3424633) (lf 8560262121186212380714) (lf 42332338626571)) (node (lf 12282388627) (lf 10200924184) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769369) (lf 16643981424) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445950812216) (lf 1044936275599491080) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3691192343) (lf 1008913529116033048) (lf 8560199078488010473528) (lf 3691192343)) (node (lf 67623924883483) (lf 8264979100320919928860) (lf 67623924883483) (lf 67623924883483)) (node (lf 778327) (lf 801722103908155412) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 7969741114352389636108) (lf 2023663) (lf 2023663))) (node (node (lf 1286173) (lf 1335360) (lf 1044956072983199836) (lf 1286173)) (node (lf 47833655336967) (lf 1117015860944044078) (lf 47833655336967) (lf 47833655336967)) (node (lf 15638257863) (lf 1044938474622804028) (lf 15638257863) (lf 15638257863)) (node (lf 3522847) (lf 7969741118750436147220) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000375941) (lf 3277145) (lf 909834888009039910) (lf 10000375941)) (node (lf 19596607492) (lf 1135007169977434128) (lf 19596607492) (lf 19596607492)) (node (lf 15034073288) (lf 136347495825472) (lf 15034073288) (lf 15034073288)) (node (lf 8255348851) (lf 76973598670856) (lf 8255348851) (lf 8255348851))) (node (node (lf 3154239495) (lf 3506559) (lf 1044942877635706930) (lf 3154239495)) (node (lf 1499191) (lf 900803493190172696) (lf 1499191) (lf 1499191)) (node (lf 1008925627905540248) (lf 13154902024) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8255332411) (lf 120959433146376) (lf 8255332411) (lf 8255332411))) (node (node (lf 7896026202252887867526) (lf 13087506460) (lf 891820490975920188) (lf 7896026202252887867526)) (node (lf 35738222026781) (lf 9298059818845317169180) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101304993) (lf 1062930883168428052) (lf 15101304993) (lf 15101304993)) (node (lf 116061638501487749844697152) (lf 882806691430072332) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 86322065875085) (lf 109964249923656) (lf 8707836089169320017990) (lf 86322065875085)) (node (lf 8486466157489772093634) (lf 1008906378532192310) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282196222757368004680) (lf 129755526979692) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3359023) (lf 8560090972305744085012) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355901063) (lf 3490145) (lf 8560262118987189125158) (lf 13355901063)) (node (lf 32438747488267) (lf 1117002666804314128) (lf 32438747488267) (lf 32438747488267)) (node (lf 1089988771729391762) (lf 14362001484) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1675405039932162148) (lf 891803990382395400) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 3422740499) (lf 10939269136) (lf 8560235103986494619698) (lf 3422740499)) (node (lf 7010591510958326464662) (lf 1116976278525280280) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407790235) (lf 129755190755336) (lf 138003407790235) (lf 138003407790235)) (node (lf 70926889558077) (lf 972892974139195400) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 84628054252200188107210760) (lf 136352529055790) (lf 7969939299124273365052) (lf 84628054252200188107210760)) (node (lf 16980091037) (lf 1134992876326748188) (lf 16980091037) (lf 16980091037)) (node (lf 1876131) (lf 107763548807210) (lf 1876131) (lf 1876131)) (node (lf 3482023) (lf 945863683283238924) (lf 3482023) (lf 3482023))) (node (node (lf 6936696433977169445004) (lf 15033983072) (lf 8560280153176907939914) (lf 6936696433977169445004)) (node (lf 128107668906183) (lf 927843783054721082) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449960491) (lf 1062958370959122502) (lf 7449960491) (lf 7449960491)) (node (lf 3391803) (lf 7748479269057321205780) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2885787659) (lf 3260781) (lf 891820489767960618) (lf 2885787659)) (node (lf 129754989936780) (lf 138546787516432) (lf 129754989936780) (lf 129754989936780)) (node (lf 135804116164759) (lf 119860592590926) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781943) (lf 107764085309448) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182728842672787832836) (lf 136350381572112) (lf 846777892800528440) (lf 10182728842672787832836)) (node (lf 16711622839) (lf 837755296490569756) (lf 16711622839) (lf 16711622839)) (node (lf 68725718491165) (lf 945832893937762316) (lf 68725718491165) (lf 68725718491165)) (node (lf 9445872513899808129212) (lf 6272559594774731063308) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1946378259) (lf 102265520652346) (lf 108864805437510) (lf 1946378259)) (node (lf 581699) (lf 109956263641134) (lf 581699) (lf 581699)) (node (lf 893029) (lf 990896933328093234) (lf 893029) (lf 893029)) (node (lf 3277077) (lf 8117513225325939146764) (lf 3277077) (lf 3277077))) (node (node (lf 1319055) (lf 136350381572208) (lf 8707908156658962727000) (lf 1319055)) (node (lf 129207314800843) (lf 138550948364346) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722712141) (lf 1044950569250971730) (lf 62129722712141) (lf 62129722712141)) (node (lf 3211591) (lf 891794097865015316) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p36241 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcfc0c081b6a64b086c43181b70f271fec3c95311844e4c42991c6c906694c8695881b48a6b146c29a531f86de04c416f531d90b6227e450889ea6334c6498dd31b035e06c4713531b9ca606ac71c53199c8e38b40d68eaea62f1c4c38c86f888bf194c22f5315831a02bc0ef445f81f6117a989c3e9084e0f1a988c51b0e7a14c49518378a61f0e242fb8572a61b148c25b822d0e86151219bc36d066d4c2e0fd820302e14c2625b822d0a891ef62ee807f0aaa099443787ed0f794c1e0788460a60b16a42d28726a60708a40b8530196a62ff419f8c30a5ff0e2c078845ea5fb1b2419b52fb8716117a97cc591009e16fc03a887790ee1d9e42a8766a4a318dc3dfd2510f7d4bde05c828aa5eb165c32282cb0aaa092c3ae886e86730db419c52f386da1b2419c52f1831e0792977c50d08814bb603f8266a5d746641e79176a5d34ba40aa814d1e054ba67a2814b1e1d3d767b18f67081e3d72973c7190e221aca637cc6f18f613bc63952e58266121a3acc3810bca1d6496f52e388224682970c1fb040605ca96fc08504cd4b760fd820302f11ee606e803d24de1ec693481048f0321543c047838fda1e0a36ac5610ac61b523bac5590ab61b52335c2250e72146c30e836b01720c3c42b885d117222343ca87bf116e1dd444592db0516033c06886350c6e09742c9804d00fe00cc2ee857704ce1eec3dc885511361d5c43487b10022155412581230cd607e4387817d0d6e0ce296dc61d06d602e414452d98e5a1aec30384f30dda18d445788b1110d4b5e3988376a5ab146c39c85328e0702bc3818059005d4b4e2be92d1806e08ea94cc57d25314b3e2bf85dd00fe4a4413292cd8f6e1e82965d2b50e821c9a964c155029a3f1a963c14d02094b1604282648f9722a43e5417b8b0215fc8d4417782ee07f40bd446381f6118a168c36905a14b0e2498ad8a52b0d9494a52c18fde4afe45c87bea57b146c29981b5257721643c6c8b10f194ae60998178a56f494440e52b58d8a1b0c2b952b3811a1022958c1f3019d4abe363850b0dfd4ab630e8636a557023420552a98a164a9e1b08700a54b146c11392950a664a8e3fb885f90c2217a94ac22706f521f6360818906450e4e292836d0da61c9a0f4c0430725079e0f381fb03d1202e2aa92950c1d08f62bd823c8ffb166402a83a88ecb08ec3a8c0730e9f1e8c3a5c8ab0ec90e461c8912d0b0a441a1c8ce9b006e1ff488d8575220e161c89785db04761e943a8887d0e96183c92d841322563d1413c839103b20af21c8ce9b006e1ff488d91070b0e44bc2ba823b0f4a1d4443e85db0e96183c2098f4504f201043d1874f0eca02cc012839107920f5c15e91110232013c0a080748e973a6c01b8575220e161c897823b0f4a1d443b587a10e96202c3fe911b22621b8c87b92a304f23d12951c6e122561b5c2ed83810102104c1fd80ad098e4a860cf8516a53f067c940c4c724eb1b5c28b46b5883e10ea358c6b50e261ac23fed2750aba15643fe837f2222109c20447fda4ea3a6c2ba855d0ab2102411d87a10e961ff49408427079e444294ec60d24ef4a2c3d25275a20e3a6c0468f450066025c83a8025003a44c42ba855d0aae161c89785dd04761e843d2874b0ea2219443e929b225649dc89283830c8215542c8911107ae49d293bc55d0ab649da94dc6e1082a183a94cc6e30c1d4a5e2aa929590f622a443252938dc21982948c03b047d4a3e2ed860aa51b1774305528b913621f2944c6e30cc14a1e2ff85bca50b0764941c03f01654a0620f84272222164402783a68eab1d5444a8660a4ff15d411d527d8d0204f4171527b8f5208ea93cc7a1047549de2688460a4eb109c1e14391805200541c85273901622a43d043978ade156c1cb527181ba041a937c581047d49b6340813d090d49ae1c1864101ba113a934c7a70eff220c3bf526780820e4a932c6a124c71e2443088a4a4c30da408f866905a61a843e988b91139497e36384e4a4bb0f9c2e992598d461a9c393461187124962306c6110a92183292dc5db081e183a92cc5f7012e102292bc38507c20e4a92ac54d0b79484607680eb04211c0e0df81cb015e084407592108e031c043888702a42308c4059802f037e072c90847b582620bf40b8475d8eba1ed2402c8551009491e1c29246a4a71c3c31b88b724a322e4442524f9152202a926c74b0ff9492e3fe88a910e11ede45487b6a493161c1cb524787c20e42922c133042120b63aa882ca48716441d348738e9e21ca920c5bf0a9e19623e7c7550f9d1ffe3a787fea47f0e141c84395870a0e5291ec385072d1d661fc87590f7548ee307880b115221ea91cc72d0c6d1ebe45587ae902716141c283e307251d663ac8812a46f1ccc34f47ad91521eb23e6c7cd246b226c3dc52338b2616fa918c85d245f22343ba522d826e04ec0174135827204d4017522b825e04b401752298d8e06442724761817203421bcc36506f11d7e30e87390a3a02e4112853310ae21743b0875f108a1dd444584cf019e104c31a5227811e09ba912c1fd04060792911d1090822440a910c229026205e290fc18d0322102a90ed1030826443290dc23100461594129521983fe08140f252178e2e1c441348338a42b1c5c388818f066d484e02c921180ba0842907c041072d483601b803d0076389a905c22706ed) (ReplayFast.packedGroup 6 0x4f4630393a6a73b06049ce53cf83160634017539d86864e729e6c11f02bd4f2e9178794a793211c40f53c7910a18d29e2c18f25e51d7e0c486c10ebd4f0e38987190dfd1dbe3b78880a78309bc13f53bf8cf21c9a9dec3ed2777189421153b98d9a0cdc9dbc64d0e4d4ed63128288a76716fc9d8c8730f454ebe3fb885f0a694eb62fa826ea7571b4419c53a98e9249e29d3c0b90c3a482a9d2c181067e06e29b5c34526d54e8e05c80cea74313f43978532a7070d149c1539f84ba4b6a9cec6bd064949162939244a7370de4376811191061fc2085c111021600ba95cc4ad25714e6603680d08ed302b42df88730ed14e5e1139352a5f34be431a53778c3a4dda9cac041247d4dde39d9376a7271e1c3b9539183e64de29c7d2310a694e361058170a7171b041f684cea71308b42a2538786ee4bdc0af5385826a0b929c1c21909fa4d4a9c0c6d309d14dfe09882e2a69f186c9a7537d817610941e78636a6f702e49bcc37926b2033a9bbd35d26eb4c4c31a478d8f1a1e5a9b9c6ed0f271e4c45a537183fe082c0b9536f82620b92958d2b103714db62c3838ea6d71cc41bc53698322139a9b3c61b08454d962d583c4a6c7060c27b86bb099d4d862bf935fa68e1c1e93b860e8c73066c36984e68c6718e43838632a6bb08649adc73b06f14d663bb87f6a6af1cf41bc535590be1f1a9a9c73d06f24d469518532a69f02ec211534d911618da95dc1b9257614ca989c7f911214be696b8534a5ef1e243fb52e38a664b5e42f888ea58f1de406852c58c4a0a2a95ec6bb09994a961058178a5374d2491880d0a527219c42b52618eb6215a921c7570f3149060fc886aa417033c31a87798ef22242461c3ad0911230605d80d08cd70db43354703807e1c0a45fc389262522f62bc92408ebf13b43af48bb879e4be245cc21b25791d9601b8764916f00d496348b185de4982457c57d252522ae2c09288915315f494d48a186ca4a9244dc41325c51d660428758912b0dac97b488d86ca4b5a430c5e5258921561bf9242909300f4937437b86ca0dea144c36b05110ff61c083fc8ec3088c3b045338a3614ca1d1c37f07450ea61bf83a885a70da4169428b86d60a2a142c36b05090fe61c083f8850f0dac14347fb86ca482a1bbc36506ed0dd61b2837486e70d941b9444d870611321d2c37f07490e9e1bf83a687570dfc1d5444987061122228c38308a1112e1c1844a8997147426544cf8a3a133a211c52108451dee3fd877a8ff31fec3fc47c98ff61f223bcc7fb0ef107e643081f88f2321843c8481b90c2206a411c86110451fb643088488eef21843bb478990c21e22008c7ed00211eae3f687aa8edf1fb43b747d18fda1f423abc8550ead214642a885090832154420476d90aa1db2417c855105d222e446888a9043223441047c5911a1f12419c8a110652026450880881d322c40744883916222ba423c8b1108d206645888188fbf22c43ef48679172219a3adc8b90eb5211645c8844903b22e440e47dd91721f723e9c8b90fa521be4418894909f220c427483f910620fa3f5c8830fd51f6e44187da8e7f226c39f484d91362132407c89b101d1fa644d87e88ed7226c3b547d991561f623cec8a90f391d264548748904f22a4413473f91861cfa387c8bd0e1d21b6460870e90d722fc387486991761c3a433c8b70e1d1556435855490cb21a42aa479f90ce15523cec8650aa91e6e43785548f3321b42aa41f98f3a07e23cac79b03f11dee3cf81f88ec71e640fc475b8f2a07e2074c77b01d1015e3b1805680231d6c00847578eae00423a9c75300211d363a680108e931d24008423f8afa08fa9a5c04324790c9e1b3832686430d9c190432386ce0c8a192c3670649133628e84cc88db147c236446f8a3e11ba212c52108490fde1c083f687f70e041fd43f587020fd2227c383089d14c628d85308a5b146c296452f8a3614ba924c38524914cd62929334a657089c995532386da4c8a92fc52524bd4c262919308a41f0e1490752e58a4e4b92987c233261d4bf61b692fca60f0e2c9835349844a4b5294ac73d25294b7e2f292de88c7194c23152ab87124aaa9a3c57f252121f61b3887ca5670e2495947fd86fe1ff29a2c041072d07a61c281e8a4cf0e1493352298a1648a29a1c043248d10ce2948432a6830e2490744e18a4a13821c7c385071d10361c4840c880f0e24203440587121012170c36f05c10b961b782e485cf0dbc173445b8716116a19dc36d06750cd61b6833486670db419942538462094a913c233244d11761c5845c878b0e1c1e2448b8a4e122a244c5270911121e293848685bf0dbc16f42e386de0b8a155c235055509be119826e878f0e1c1e343c3870e0f0a1dfc387077d0f061c383c088130e24204440b8712102a230c38b08c1120e2938482890b149c24245458a461512274c52509d1139629284e489c7149427144e78a4a139a90fc389243d4cc61c39330a65b0c14996526d8a4e49b293ec36f24f94cfe0208812a67b056c42d878791421e1a3cbc79703f120de43088368fab22843ea533b80b2084299cc781112d16862d485a10d594cde11684b702f14cd60cc925ea66701841f4533180c216ac1e3532f846a1b2436182aaa65b0dbc33b813105c54cae28d873d0a61485e0cb9216a6531b1c28586fc88bf0e2c22f53278432)) (q (ReplayFast.packedGroup 6 0x37646938d771b9615ec06d86490476113c676c82f0f51331e1b6836f055608343908ced198e0e04040949d1af633ec6ec8d611aee15ec2f283e1047612243d092fb0f3a19246e54d7b87020db41b782ab041a1c8465d8cdb197a0f842f2857b091208ec97d87a11af6332aa4ec38106da0dbc155820d0e4234e468c8d1d0af60f842f2848904764bec3d08d2f1af719243ce4cfb8792013c1b6836f055633ec92687490752037406d8d2b88ca4bec6bd4cfb8f42517a663cd2b1b8e358c6638d7906fe01fc02780db2932517a676cd0b19ce33d46778cfb196633b41bf80db009e021411e94998eae1ea26acc36f1aab16ac03082529aa700f40a592689a9700741294d178bd64aaa675c57f047649dc92d42879a960a1c68b8ceb29563552675c57b19d61e9c4378d4b050e345c9a18d591aa652746564ceba93233ac01d82871a2e352c0218813047a3552a4cc2871a2e352c6ac949d267e35542bd93431aa61a4c32f88990f56526411e54bd803a02caa5dc7ab047552e644094b78f5608e2a58d3d3036d52b60aa8074a95716149a554958102522e3d4876d0159355e21386109aa3119c6464d4f8b220e8a6a4c4d12555351e1f0838e9a8b02040564cb98a6e13021f2c537097d0a1ea55803d28be1e843d487a70f961e044378107020a0f941438d5897ff0aac458c017004a02ca143c28704325274330865f068a1cc41788d4906ee351c3f982ad0faa3514a1982988f130cfc1a28bfe87cb00f4a55945f0f521e0408285750af6352c6aa838f19720f940a68d52850f0a1c3c494ac850f22c46aa857b050e00f411d87a90f0252aca5881069a8714dc28c4cad8d26197a3c4cd59067a22c46aa857b050e00f411d87a710de1ea43c080fd293a0aeca528d5124e206ac4558ceb04fa355a143c8b11aaa15ec68b948b05d20acc1578d491ab2351418382390f4e1faca5b86930f120c441438d428f130db41b78ba315620d1ca19811f042a0c4e3eb878902b50a1e68b948b1ab222c46aa94b70d1e1a1c2bd82390f4a4a2c1578d4505663524656871d0e2e0d8c12e82751aae1beca4a8d4f0dc62df418982870c1152de4588d550af608e43d3886f1a2e522c1848d59293a0acc6a4836d17ce196c1a186e31662355c08b92491a9552d63d394b390de196aa45c25b1163522ca55803d1162041c3bf87a728bd22c64588d4b0aea483ca58cceb182a029c52954af87c60e3a458c8b11ab152b613c8d4891635274a45803d04761e9c43787a90f0222c4330549d8c8652746a248b1a91652ac1b788b1175552ae06e80db1aa252946a254a987ca529e2c2838e916300f42d7865f020a1cac458814d197152961b6836f294703ec32982aaa94317ac30b549f84f20af2a4ec36d06de18ec32082ab01f63542a45d48b1a2d526e29b84c4a93300dc65c54978eaa1e9a6a7c5dd1a9e350aa4acd571a921c741b687171ab21bec3718be8a9274a2c3045491846e520ea4180aaa91f000c00282670f9a0a6aa45cd4b0b0a522a61fc259056d2ebe61f82ef175d0a1e30e82870f931f24436548d820a4ce432f548ba696352aa44c07f0159353e1b685d50bb609bc04b8d4ea90f0c44a42c5dd25d9520e3b587a4a90306b40835269820a49a411e547f8a6e12f2a3ec3cf0b22013c1d4547b807a0414a3cd269047551de23892fea8eb11c41ef94738b3e0f12a38c64901ce1132a37c23b0cbe51b643787a6a8d7187431a546986ce1af443354678e764de61119378a8cb115c24553b78ca24edaa31c6bd0dd9518629b8438a8bf00f411b545d814e085c0dc545b845a04cc2a28713091151662d783e8a77703049dd5457806e1604a2ac0750e9f1d3c11d54538442056c3c3885b0a6951460cd86d309c9513e3a286aea89b1d14a22544ba6b20deaa24c18106471af4191544786ae4bcaa22c22b0a89510e39e9441844a14d2a1fc66f02560b4aa1ec4fd03711f863ea87e0a6e713fc9b9543b8f561e6aa1cc28d05754dce1a19372853f04d4017829f05c550de1518336a86b186c31a478f91161e3aa19c2ef2863047c33482d2a85f50bc89c8697241150be349869b227950b624c8c88a83b5074575542b835e06c47875429827a122aa13c4ef15315096333869ea8473d7444d9184a84303e407a8210a83f1274629541d89362b3aa0dc4f909f62d52a0cc18f06a2077aa0bc7310d7613cc9cd541586da063c1085413831e0ce29e6c06d27994fce09593f2a8231f7c3f853c586b24f129abc22726ad503e0c792fc864f4b6c9f68326a81b1434a05c22b25e1502611192db0e764afc3f7837aa80f085c39680a727a14f1e43393c6a563085c3bb87912561501691880cea7974f2c06752618a36124c09092610a69500e026824aa80301b40af53a184364e829ffc6bb0dd94fbe9f781b6a7fb1c6433d868125fe13929fdc13d09114fe60998488971f02ec05c8b8ea7ef0e2c1c484e2a7eb063c0f153f38cde0b42412c77b10494fc60ca8210a7df1e443f253ed8fbe1f029f5c61d048222529b9c1810d7a4dcc0dc53e78266230a192c32527ce133a9f4c3670fba1d6c191811b051a0b8a9f3c7ed0fc94f963ab87baa7c7010492453e18da209ac19c53b986da4ee29efc7870fe60dea9eec5a707894f6e0c8850903c94f664238858a7af1fb426753d586f206e49e9c7910fed) (q (ReplayFast.packedGroup 6 0xc4320955b23fe52ec424844f0f521e9c263878110de49c433088af033e1b5c28b91f8aab715d4aaa54bba97620c23bec64101ba0e0c3a480110efa224c4189559820a197c22695538282554aaaac64101ba1ee442481410f421e9c413886f089a197caa9c4650d0a130aa3fd01f20423c4c32093470f4e21bc330865f2aa61b84342846520360f147fd846728fe4052aa9d5530c824d1c3d087a7104e21bc2248661098e1b5c370901b0a6e143aaa9c641202a4d1c3d087a7104e21bc226865f1156039c34b8fe51f7e0ab47e9445188a20f1423295592aa63bdcaaa9208aab33e5471d9555829a5552aa9c0dd2ab20534aa9555981ba555e3d89346aaab0374320844d10621e0c082445188a2472c766814d0f71114606e846708a20f34aa9cef90c821134aa8cced10911146233848d08863114625848502662b3c0a68ef71df238ec20984510f522122228c4670906121438f820b026611442048acf200e053476c4451905e201420f8433074a0e8c20580090a9e131c228554f8e321c4c37d54298d0250a2aa6c5590aae109c1e1954b803a102291dc0810bb6104c91d83f88fd308ec1a587e90f4950361ac940caa9300ec01b8e2eaa87039c14d9543047555163d087b70f9655123d7c7af0f45551e2689306aa8b0a5c14a8553001a099aaa1c7cb0f4155069b5875b0fdd54fe10c93d4a8f351e4083553d81ce1924227553b80f609baa9cc2c105ed54de0a68074aa6b003414d553386220d2a3e8c29b0fa21e6aa98c7cb0fcd54be183949a914f229c3fc837aaa5b1cdc1bd552b86862f82a94c4270875549e0cf9270aa1f543c2c08dc2aa4b0d6c15e55238ac6156c2e9552185de0bc45d5551f8b06174a944c641251154761a0865aaa3752ec44c4a9b85da0bc454d55198c0e482aa8bd511050d54560268074aa271a5432f55118482096aa87c23919e2543c13e8dbeaa1f1e9c4378cf1294a36ac13c8d951b86543632088aaaa171eac11e55098bba22a2a83d2770c1554161e794dc910352ec44055038d3616faa80c08107f1523e188948ea9ff32fc0198cf0a9fb16442de4ceb807a00dc65b48358dce33aa143c28704ae20d2a7dcba705de3042a7cc56904dd53de0ec80b2997b01fc0408d5d197a369a3ccc8050f3153d63aa880295bf1d9ca6e483595be20d4a77c57b1b7120d656f88351b71535e3ea87629ab3158430b48359ab253ba410c8211069387e1ae86169ab32b7c6ac94eb047535663d18873050e356456f8da30b22535c70f85bea9e70af4a7482b6a9af535c14354f1a96e21e2a77cadf1b8553b60738748a9d700dc65f54e986da0dbca73c0ef05555396090942524c6056aa71d46b0f7e2252a70c7170e421ab2a6fc41f087953760278074a9b700f40a59454a9af1a5412a8d8ca9a317fc3ce4e23809e052c03a4e1f879e32fa702c41f074d362603f80aa9b0714dc2204d7ba9761e6a695c56104a5331e3d0823c997b0db465dc5f7012e09ba56fc2871ab20db41b78adf0aae15d42ac855b0b0a161c1298047003a007c13782ab1976535c1e48cbd1bc2387c6c48e231ada0dfc2c880370bba08ec3d0924d0f3a0ea4324846525f6381265ec3c906da0dbc155826f197a35dc6c18d5b1b0a0dfc2c880370bba08ec3d0924d0f3a0ea43208d2a997b0db41b782ab041a1c8465e848d09124bec6bd8cc70d2653426bdc6431bb237f401b846701ce08ec6b1cced089932f66bd8cbd07c2381a65ec37f0c860f241b6826f0b225364926879d197a21546b5841f0bb610246b154d98f42530265ec59106fe32f2a6bc28715be0dbc2ab8253002648fa6f8d46d115d32f6926879d10aa17942ee841f081237c265dcce319be330c66d8cbb197a17741bf85910c861e743d08238a9ab4ec42de54d38bba1e72a68c3cd0b2216fc43c94c38f56530601b823c998f37646bb8de1006e190c349865f28da08f256fc287198e2b7ca6087211ab20834246848906de48f4009801704a6330c2b192fb1996119c62f54c195be351c6674d218bca0fe256fccc7050e1c5c1b787212982351c1c783e3298634849a58d3304aa1acc6c8814b15822aa41768adea9932b7ca62d4c5178134869a5838f07c6530c1e48d59006e3484a5294c9029a53440a687170e4237643558de10d262b7aa68d4a5009e119c03a8dfd0e961e8c11e54c99a5e119c6934d21806e35641c783e3298653241e494d115b2055412a8d20a9a3013c0a694cf80ea53363a587a3046d532e00b923ca99337646938d77006a05346b254c78ac21022a60cd472981531617582ef183d530e1068201269605caa60ccc70e420a1c6ac820d0912317a663ccc7050d52fe06d8cfb293b4ce445b4cfb8af233ea9d9c82d100549a62bd93b30479373e29080c103f1372e3ff874c9417282c1768a0e9af70f846e74d6581b649a267dc643195902863d087a90e921e040508106998f3564106836d04020dbc390923d071e004c00a80170062010c02082530ac2158c2c585c904de331c204840b083e131c1f0848902e64bec67d8d0319ce33f467a8cb3029a119c5714cfb8e42083424492fb06da0dbc1558d7b06fe33ec69c8cb71a323474697857b009e01fc07393a899f74bec6e5837f25f632ec6b38d6519f6119c04f8a6c9b970dfc1e4807f046e33ec3d08ccf1996493423383a29af7) (ReplayFast.packedGroup 6 0x108472c444ba7661122210c641071a0e3c0218581006208ec3d3886f07c60f8432f8e550d263942028c42100a2112a343c1ab24e109de36384e080a300c434387850b0219042fd80dd071a0e3c020804300620e0c0d581a7034206b498c8cd719a609dc73a807f0f7221243d087a7104e1d24437844d089e04a4330865f0d761cac24c86ed1dd222cc1ec81f900a23b2a3c2c03124de160432080dd0f09112e77f8ef9084203741c6838f079200c400c8017002a0e141eb83e11da23bbc2c8846708963c44663444b9da216442bd80dd0706110c2ea85690bda39ec11e87a10f6e112c3ce92ed18be1924187942905563a3a788ceef1da2119c22188270896113462f863b090619f42b9444ba49a209c1d1844b083e0fb47848edc9e1706aca3c4f098bd6102277fc38d295d10861c6838f07c610826b1cad9093e318a210c0310842358a718c6590db3181c2dc44218c8203742c084211dee4d1c3d087a90f4e209c3c0886f089e49c44578661098e067c93a8ef08843160432080dd08421b64779823d0f0b1e843d487a7104e1e04437844f24e24a7c33046d9835a1a1e938877f0f4e2122228c5f7081510862c0864101ba4d1caab84510f421ea43d3844d089e493c3c0886f0a3e04842639271195a22bc330865f033e069c0d086d70dba1b6434a868702be145c3c28cd3108a219c3ad84cf08421df26b1c38d071e3bec06e803107ae0f847688eef08ce4d1caab87a10f52053c41387811d461134083864903563a3c1568eb499db1eac9a3438d8082010c2c3838d0b0a019a223c309098905be2a983fc81cb020420980aa80fb0e0c072807d0e91059e0b7816704210fc628781910a310f960c884e8873f107ca304329898a19d425f40a18d6a1df2033c55b0ab215d42ab8031002e0054009838308860f94050839f00ce3c5478b864124fe1e843d387b7249a209c43788ab1e0a0fc478585db0f3a164478483c508ca33b42248f01098e1324788928706523bfc29b92df24da0c3c15543298ab6005c19482ab0a6e49b21f8c40b0812131c20f84492abe11941e28f0887df164c026824880cf15642ba85570706019c811864107e23ff41e78c4524f21644926879d2abe0fbc20f840920110fc632083c3078a107c232823b088e1e84804882707e2102a676c64101ce358ca6044478102190411d87a10f4e493c413886f088e112420884c7203a198432f86d70d26143c29b9016888f190462283d1202e0fdc26384c9203a14dc28786d70cc1019e2ac85750aae08ec3d0924d19da019c8058409084e107caaf8ffe80cf08ec3d2928b0f521db43d0924f070602042ed841300ce3fe422383fa99db08ec3d188730f4a4a2c3d083830c8233b47fc8e311fe93fe62ed84130f3a182c2d98c449feb190411d87a710de22ac3d4876d0f42209c7ee8ff5078a11942268449001a131c7fc8415200a4a1c29b8cad20054a1e287835f0a213fe662280ab07a201b48018ad9095a1102676c64104761e9c43787a910a21d9c3d08827249a102c20484c7083e113c224800908ca0f14676928707a23fdc950852b0a6e3fe437084150a014a8625e86850cbd4a1e6228073082a029c7fc8b370a121102718c591079e1e749438c448efb02042ed947e87e3131c224439f8ab215d472b8e591c4e19049a387a10f521e9c413876d10de198432f88ab0dae1b8434a8e471ca639141568e432a7a131c20585171c9a067c0408413015902862ac85750aae00c400a80130142556c32080dd07060e7c71e8451089a113c23284c7078a102c7188e330b22176c26485551c7221bc3bf866124e21b5c950439f88a2555432080dd070611342278465098e0f142058ecf1db61644233808109923bb43be8ef3073e31141f885550a6e1dfca938510aaab190406e9555268e1e843d487a7104e1e04437844f24e2198465688af098e067c36b85171dd1556e32080dd0ab215d41c1955b04761e843d487a7104e1e043b6886f089a113c45b9271020a198432f8465098e067c0d681410dae1a14261840b0a2e47ec03391d6aabf16441e7804f074d4a2694481ab112e1e04938555d879e46faaadc64101ba08ec3d087a90f4e209c3c0886f089a113c45b9271020a198432f8465098e067c0a086d709ee1a1428b84c31f0d35962c994028ebb1d743cd4451aa1620c2050c0dd0aea155c0188013014238fc2288f3b0c92359411d8141029a1e843d18f8d104e21cc2268465078a130c7ba8685297716441e785be88a303746a98f4d04761ea43c08105020e05040a68f8d055a3d640d78f910612526a050c0dd0aea00c41c180a108a23bea050c5570062005400994bb2ab603749a387a90f02041c0d68ef503563ad40cf87a1104e0e0c050835d0a2e131c2258465073e0f14768555b81ba15646228413082a3b7477a840b08125534263841f1da21644aad846508ce3bbc29b84bf0282555aaadd55b0745019e04084130e9202ac0338c44aab74ecc22554bb8aea0374018838308a3114411d547f88260fe2676c3cf10a911463d48781020a0284032806914b902863d48781020e1e840508749013a298a1f2c5590aea155c0188015002651fc22894bb241248047ca8ef9268e33b406e8031268e1ea43c08105020e05040a581ab035a44ec8b7920707ca11942268649055a43c2a5dc0dd0aea)))) (q (q (ReplayFast.packedGroup 6 0x181c9b94be598822cbc1a18be498af2b4c1788c56976f048408f8bb6ac2f588cb0b56538b264142b28cac5042a2cb2b16c5832c59593e2ac862aac9b13fc27b8c6cac971c9438d87230e2a592a044c089010e0842212c013002a031a1cdc66707361094237564ba60a094ab1dd22b2c7600bab24c49115c5331e14e8cc72c8f080c17156458bde4acaa0fd41f1935590e0128118ac83127c616563f8d2a47f2b1ec11f17554cae178849f09f64caa4b3c8850c6122e627d88b89227244c1778966ac7704340b8561985fa5862b1cc4530ca958de7fa8510aba7158c2b4862aaa6354c41a54763aba61d8ab1ac66728d158ce0c783512c630a7419b562f846208d4170435f8e361c541af86fa915b51a435e8343115a1baa9f7d3db068606049f7562d8b36174aac5c6292b1558ae1528336ac530c24a275263a4c6246ab13c5b72b6d589601f8118ac470e2c1c38482ac4308d41c586530ae5587e2e886b2ac3b0124039561b85420b8aadbc2ed2b6d5866150937eac2f48b42445615818e0842b09c21b144158461f68824a79310547b0538ba7164f249de560f89d2080c245533d8442047c99e47938f2606dab06c0dd28f1582e012801f018d4cf699e852eac130a7493e5607827a0b9a992d3250a65581615582b8ac0756fc05f5601853a0aeaaffcc9f094231425eac2f105d62f52afec4fd068a4caaafdc2fb057957e614e8cc6abef080c17355f5823e569a3a5c74b0e994d4627384e1032a4bea3fdc73d26a21feaaf9c7390a6957c639c852cabdf141c273442583ee1092975d2eb1d7957b609d825280df1d3c03755eb8b2249a2af4c4931915579e908813ea4ff00dc93f55e5a43a3cfaaf1c6e70dc644daaf0c63f0f39577e2cc83aaabbb066c0c98460abb700dca6083cf009e1d42aecc13d05c9575e25586b2abab00dc01d8e3caac73e4c71e83cf1ee5524eab187fc9b13524c3d240bf8b3202fa210c219068a22320f6c8470fe107ae01d84211b1106f68be83cd233506ee93983fa82c306ec0f581bc82bb05840f6815caba71f54ad355d181b622daae7cc9f185e0bb45e555cd80da16f2ae5c49515c54e1e10f9386a63b1cd498e55c7ab8e327aae4c19b0675499633492652799571e574849f1931571602f847907895076a0f941cab8719a408f9240ab831cd4110849f0a691eee3b387baab7f1ecc40287fcab7b104c21155bb879e45f2995d32b25461feaadcc69524054c7624d931d0a6956de33486a0aab7556c350469f8fa61a7aadac429256556ce32180db053556ae083800d0159227606d957e8d3f227434f470384621c0a459c7311165550e3249542aaaf00ecaab54e589325392930c22124c1567e33c95aaaa2715e4a89559584465652ab9c07f2ae53c2e01d8f0aa51315f494454e38c3a538aa1ec21b28794f3610e93cca6f7088c9bd55978b36567aac4c2252b111a1e01c86869b9f0dac6e7541f893e507a9dec0c127794e2e0c4938aa747088c9d15353844a4d4aa32c1392b2d32b60988caca8b719e4a325449895a516a9edc34328914dae10c936aa57308ac9ed5229845a4ae23fdc73d0ff514962929228ab6301fcad7c5dd04c956b6268840aab5715c42b7922d005e0ed424453fb8d024feaad4c59b0b3a1c9aad3c66905a15696012801703a602caad1c19109c9568602f83c0ab3f179c2c18572ab3b168c1e1559b8e4a1c7c293813b0912566602d8210ab2f0934172559586e64b0444a55938b26092248dc21f02b5246648c891b0ae5564610c8223043e281a4f7c9ef092627daac7d147081e4502ac6c5f7012e142c205537d8c3602ec3fb87f50eee208c445937d01a1562e3138572ab1302e4a02934891431cf445055878176186c2125585812a136420553f18e821aaa9ebc52527e122ce27986bb27fe505c45981eb27ad560e1858174a74b08649d24af585da0bac57a54cb88ba156ca655581807a4ce2abfc643053155f66258493189d51e601e94789ff33fe45a7486190924b344304e23806a388a6a9c57b1aa60024a6d54d5a9aa08eaabdc03d047555e601e8104aaef011c12947d18fa21e740029278aaeb00dc0269454a9a715dca695573836202b22dcc5fd0b7155c6320865eaadf01343b2556da49e1df29eac19f27a955ae2c985bcaad3089c39e837b25464caaab3c6e118d1209641284228a53148c294843caacb4b5c31a5563893216faab0c31125bd556e44f8868aaab01542cc83a6a673190499c9270aa4f088439a8531263b4c74350542d893e50b2a3fc1210442124c397933d0a61509e2c3934aa7ab1b5c28953b58ab248f29cdc6e115d94e460829339a6721982578c2e305ca0a84577c24f0ae52a46548939115de13f4578539189e213dc57b536581824ed29a6c73b0c36088c97ed28706f54a8639c9349253f4b5c31b5287a69a1fd2088c1110dd549fe3a78078a4f703c422e44638716118a93ac5eb080940763a1850d2889401627f80a7042e1cb41a2939127a93fe65aa84ef16993fd6369819b06713c461a2834315613bfe39886bb2735334e0309364998f0d4c97e4a919522509c5494cad86020b9243ec579195920be3c0882f020a126422640bf80aa092202bc79d00fe1edc97682650706209c3a4844f089a04a405f8247074221f43ef80568f0b167c1e144218eda49ea028c04300a2) (ReplayFast.packedGroup 6 0x8da3fdc2270ff51d8e06c80d701b61d8ab97c36f0cee1c9a932c4a124c9114604b8450ae570184b95572d8cea1ab2909d21304a541fe83f9085079e39baa4bd49704755cae2d583c2a8df1604a3757298c9e192c39352c58cf21c9c327848a9b2703049624d919b26364410853af8e7a4ebab93c73b275f089c9d757258ce619c42b952ad8e761d843bc92acae470dec0fb87f30f0e4bda9e6c22305d64f7c9e6533b8c264ceaa00c22328010c1633b8305289d5c8633384990d41512e182936ea803512c06852f7843a50022e5d2f7155117162e285caae3f1c64b8ec4af27e15c6e39c9440ae33100421945cb8b964ad234ec7332882216c42e889f11161a74b8bc70b0c6d5c561789294ae2711f402f83c488b319d4244407988b213a203bc079000201dab88c35128255c3e2c28394881b17ac206570d877e595cb85c5a70e4d5c26ad485d2873712541cd57078e8a12e42a2570584aa05c2b81c2232d815c0630e8af4adff088c1bc56fd86b6044c0f356fb84461cec9be8378adf3187414587bf15e95bde30e86350f7e0a2a57ac73315e94dd631293bb26ea0a2a3e4c52106d618943e4828a8737186c39985b70c6e2224447883307355bd644f8772ade7512c06756f1826205c21cdc82307355bbe2db86a0addb186cb6041098c360422b75c0bb28cd5ba6021923eadcf17cc202541f8e66507ab72c5cd0b8e4ad2b71c35d0e015b869b293bb26eb208c3e341098e764dd41ba41038212001408156df809a5b76a4c82368c630fb430d872d0c0e13cc35d8631111e1fb441184cf03e6108ab6dd201079e4702b6cc0dd01b642e2b6bc5870c2d50de04b8cbb286e00ba5f1cb2917be0d0c6134b5f86822d7a58bcb1717c55b3639c872f188156062c09580a51300e494456c584d25b32b4fc5f12d8926b639a89acad070874b414bd58e662f52af7c6c72bdd586e33d961aabeb0bbcafa56198cf65862aecc6812bb156d62f795b4a8b704dca2d540f86b2503a412c521104920be06e882ead275a7caf9559d885a5672a48c6f7057927be01d949093d7301cb498c9a923324644f789249233246448e849913d5246624f84911231312e6278c530922312a315c093065a03dc0ce459b8b3618aab6ac3ad27f557a6af48c98ada708e4a368662ada313d427d8c90ad9f2dbc5ba833f160d5b360cb967ead971ccca7256c9892a322aaf8c2192625559639c95652be157a6af48ae89293263419f8948a5c71ce49718634a6274c4c55456c7853a4c8ab62c5a50c555b0e2d1842d0c555976b2e9144ad834d6c989d313180134860428d20ad7f4cd4784474f857a5a6c15b4071806e1d3c03856bd8af64822b5dc57b0afe4692b5cc6410c863a12b5bc6430cc15ad63208660ad67131425e813309155ac602696af8afe1d92b56cfeb0296441ab55d22b02f15aa6027804d1e395a9e027804d20a95a96320865aacfb194cb3e549180fe5242b51c03d1c9159462bf823a955b572c5564b1f963e5942b50c2f115b55a7e39c929ea50f1cec943935cad3b0f9c12d4a8589e2318242cca8510b1598e10f82f115515946b319650acb7508422e4a8585e22a12a0fd5f30b6e4a7a57ac5b70c6d2ab6567965b18a525ee113821f1239249e57a897b05e22ab2485c90b124d5076a0e941f15cd2aa639d837a92270bb41788aa89217242c1788912a5af4b5c31953afa75e4a52b4dc0ef02314be639c92f8ac8330c4b208ac2ad33089cb4bc73d0a6a4a8c9ab56958e2a1c7c3565693991a124c57556498b2649a2a16d31326b5301ea16964915cd2bc617d962f15e12bbe17d962f027a5764b0d8aee98031cec31a4bd3870e0e141f44b1facc6087c10c8a92962f2c5c1a08345163d2c5e600833f16b51bb635e81810dd91e4e35d818309ee1332376c7930dd9216658b82eb152d206640c885892f72bd45e9492792f6249a591cc0706820d145914c0796c20cfc6035605ac0a0af2b48ca1f14b1508e101820b013248aa95dc5ef085210128eec22525753d767c6841323b9226e7ae9423113610548c452bb814e13ec95d568f80aa092ab44c42307d65a2250fca1f14420d0c52054638c0e518ab46c1fd0a895a2e1d6848aad1314249b449ad8e6e26b2b43c4ff09ea325a50fc341068a287ab42c4ad02e95a0e10f821514415a062f38616acff0d3c19c5669844e14d299dc6150ae51c8e39287232cd24cec12953e789624f9ab3ec0fb08c11be628386f8acf7044c9815605869e5812b23c35b02260af2aefc71b0e3e0d3c51ec29d2c8e0cda50cc0552bbd282e50c8a0b05e20bbc51a4a1994ae28641758a3cacf3089498e56778772018aa0fc141283a507c2508c4eaceb0ec403154bd802652f2b39c2a10ca958461ad810f03bd583e2909610987b1c6c38f960e950b2a241768a849217244c176890a935b1cac61e497b935a0bac4bd567185420adab37c4c5072159b639b837697c72cb45f18343187959ae078811896370d0458d4bd58e6a1cdc61c4aaf955e0bb45634baf97aa2eba3a8c0370ea208dab34c05d2c95599e0399665809e01348285663844e086c1108a88acc3519414f565f837a3bb2b1ac51f2c6959768a483d11d49596e24c8c4aab97572c24b84a11919572eae58aeaacb317c413756578b460efab27c5572c9d5956010801d0026093409a8062a6e7)) (q (ReplayFast.packedGroup 6 0x7bc0694caf8e661fcc3fa889f11165c5c3504bfd86d2047c3bd4bb184060cda58cc731030613dca9f44cf89da0fb429993d9099d2c561ed843295731b34b15499b8e5a518a4cbd2d72691253695b93bc928f064428592af04fa0792499c6770d65240e30e8739253e5c6a47dd67d285123864cd8997005d05760ae88ad843e4f7a446c385048e014a3c5c0e72e7919162bd82388c13593cb4045e39f261a547cb45df8bd6102a2a4c5c70b9a15ca1b8d5e704210d1e2b3855f0ba50b1eb3e82b6858b328c618834117f90a56647849915d9092656c8c5f0932319a123c56b0aba185a121c5610ab2174a0d3c67705c5044639b812124c65c82054d3cf03bd015e25b817680a714dc44d400b807608dc3d4876d0f421edcad8831906360a0402b800b051e0b2c16482430eae014c4a682490159014e2ee857f007608dc3d2928b0f521db402980a9014e085c94681f90e5a21aa054c0ab082a22b439888e080a715fc14a400b8bba15fc01d82370f521db40d3800b26be029c51f400b801610540538a35043222343988110801700ec11b87a10f6e56c414085dd0afe1e9494587cb0f5a1eac0f5928d042e1cb4054824b0016014c322879a8153153c2cb829910d6037c0fc4057807608dc3d087b72b620a0418d83190bba15fc3d2928b0f521db4a84864300ae1e7412382450b26165c3ab80df01b602a40d3c0ad1632181c58a40a9807608dc3d2928b01521b74a34886b0f1607e49938217146902a62bf8bb1250e182202bc03b046e1e9494595090f421edcad8828106360c642ee857f0f521db43e5800f2afe0b2c16480570152069c14ad35f014e240a0d3c6dd28d221ac3c581f9264e085c47040a9929a02a449986dd28d2088c3f7888c80af015c0d3894d0493181c4a341a7834e029c0fc88fb11c21cec4354057af26522436e81a7248100161b78363050e32bc0028d9504e209e413d835b06ba35746788dbf197a00ec9a392cf0f421ea43d387a50f9621bc9458dc32a1236cc02b82491b1a0acc69180db2afe090c3ab837f0702368c6d382591b7233ec6d78263884e0f6ca3042498bba4d1c3d087b704ce1e9494587a70fb61ea43b687cb259e0a04141857f0076092202bcdc3000a365413c8cf104f636fc9a387a10afe09c46ae85dd007632f4143836d06de35c4a51979f1b560e0c32096df00ad09262ee83190636190c1608299001e002406f92f50492098c10c821505e5098e0548223161909260fc87f710d606a45d8935b0c1106a6398872b05e900161b680051aba32ec13a82731b4e36fc67885db082615fc9af86e31b8500166e1833d04ba00141888d712a1e026c13f803b06de0db4a518dab050e160493786410f421ea43d387ad0f0221bc3ed86871a460abca748d8d0ac65e6c6d781a904921a1434a8db92a3e0f7c65f8da30b32500a124d51d05e906a600283111ae2543c1b7836d294636ac01d926f050e1e843d687b70c8216041c18cbd03521e74122826483530a1c2a682610492013465f400586da0dbc0028d712946543c6d5803b03520abc11b8d230f521e0434341a986de0db40028d71294636aca87803b197a0a1c65783631b1a08dc3d087a90f4e1edc3b687eb04c6099c14182810a9a178c14a8243058e0b1403e8dc3068e06a40fc886b06e21b7c1a44347869602a41a386df0446490214ad50f00760a1c11b87a10f5a500c65f4005800a53ac11b4005850e1e843e580050a923632002c2c12a8a001414a45498f422ae42a485de95731f2c3db8267001a5e6414d45df8f421f2c3db82870a9a154c2ef85e30bba0a6c14b800d01c60b2c13182811b8636fc13e8cf10f4621cc3d387eb195e0db41b18259060e0c246dc8cbf15725e941a3834917ce2ac40d486df2b852ae652495cd15715e9639d93c6af475214bd0c7b70f424d1abcfc36d06de528c1588dab01ba348a322c64524815e7601c81ab01595e6ea748dc30c765d5abccc6431b855e5e10f8223142d5e5699d86faaf2717743075791968231a427e8c62af1f01fc3a4578d88ce51f2bc5c58124f1546e2c0951b2d695e26320844eaf0f161ca505785808202cabc1c57b29824ec4a5d52a3ae364a8c5545781832208ac28481e2aeff02e49e557778cea120aa2fc59f077d06660cc9776916b04cc11481728dd322d437447b1a8be00f406d87b0aefb066c3698336916b22d43fc8378aef719d425788c2aef3070c08c5777832a00babbac30b02ed5dce3a0830b0d5d5dc695f939ea4cb0bbc9324377a7a60ddabb7c20b09155db610284e8aed71b1c27457698b3e122a9c0c19b27015d9e36586cf0ae55d962c086e52d695d8e9d983a4ac870054b2157618b3a19e42b9575f9a9e3312baec5e90bd61382ba6d74d2ea1210e3d58842ae8b148428e80850bca0ff21fac3f52e8a5d3abadc01f02315d66a3b8e02aeaf1a5ca3757558bba1c1aba9c54d0b7d5d4628e851f0c821122ba7c51d0a3614063708500ae9b209c41d574b907e200a1fac5210a3a176c1fa4d4f8a42147c6a75749907e1292281c1ad0a055d1e1fb9745a49e212aba1d24d28f95d0602783a4ae7f1edc0418267030a1d22b9ec64905315cee34d83d10b855ce626a846108ba19e49fc57378bb60feab9ac3d72a99530ea618806ae6712cc22c57318dc615f4304537581824dd2aa2c2c12a8a) (q (ReplayFast.packedGroup 6 0x107c3cb459580ce105485e85372176104c85b84d1217210ec20f8427216a166402a84670f2d112e0339027000a35d420a90bd082642dc2ca84c709a2135c85c85b90cb2430c3209259217610dc20f8427216a166402a846708960eaa32cc067082a42f420990b7204e165426890b90872107c21390b50b32015432c8797875633b4403465988ca119c25e90ba8b7310a421b459580ce105485e8413216e114483685dd0b2a16e438984372186107c213857d216a166402a86592172548caa34659a16a0dfc22186412d6619622dcc59500ce104c85b845120da177420a90bd0a22076c28792bb000a35d41cf90b9070616e439396e72186107c213857d0c8242d4b59859900aa196685d879f08ce1ffc1d545b98bf616e22cac41500ce42f428881db0a1e17ec3a085950b731c6437d459580ce104c85b8415217a35d400292bb0a1e1d041c487270be6102c01396e4873f5ca4aa3410180ce095c85f40e189ae5b9a039c4d903861442033c0732dd2019c03980e1294e3efa070c073082610546ca84150826019c0398dab117a5ba47de80e11f72530cbc6955f073e3eea039c8bd08260f8c1f0807321ae3a0c86a90d901d31a4cbc1407387c20f8c45e806700e63efc7218fbb01c219647dc40e1917a013c0198067082a3ef468f8d1b06fe110c26884511f4e01fc2ee95db29b2530c3a480cb01925cfca3e812501d21e5a039c3e107c60f2445e839908261054021807321da3a2487590e30afa16e486e80f1247a156c6dc407380860f841f183c9117a4d2c2ba85590ab6551c08088131b023a2c87290f10c82119c027803b08264d1c3d087a9249a209c03e876707520e9422694dd00e61654070815301922092080c3e107c60f2445e837f082616446c8882921d23a1c0808641012e5364a69906e905316e47478659a9865e322dcc4670b220dfc3498641105200241d48803249a1ffc43788710f3e16e432c4d919d0a5e0c870869321b522f603384131b660f246c8857707ae0f8474090c921a21a4ca6087a70f4621bc43985c30c0e22f26d9cdab1b465ba47da4dabadd23eda6d1d54d084e0e540098015298e0f0a6c8c3e307ae4332414c6410b2215f42338693089a20a44138873112638c2409c81321bd1b6621383c2889f029c081410187c23642033c067002e48f42c28559247e009436c84130202113c6c8cdab21c9113e03386d901aa0534aab410180ce005c9234067889e1b6407e8413082a17ec04d8101091a52a46f38d91071e48fc0338db321a536461f081019b22368c1e486d907c60f5c08090e521be36fe0a680dd2aad040601c810121b637e48644101829a04026d1c6d901fa17ec04d94a7071e48fc03390db21be05346e14d919b22113c36c8413082a4bec6df8d9d08ca05346d194a721ae370e1e881009b470f8c1eb8da321ad364622786d901fa104c20a809b1b86438c87688490f4e21bc6c8868721d5370e2fd848d1b860f846f385af071e48fc03390dc9bf353041c180dd009e576c3d0809f0e9136ce2ac83e12e6a48fc00a838d0812437c20f8db29bcf4bec6df84711b72370c6ce94a921ad370ea5490ea9b7f43546ce90e29b734bec2328da31b3a36e26d1cda3218936e68658da3a98651f256fcadf0f51113e36c85690ab648f41c78015089e368a6d9d0c71b5f530caaf4da38826368c6d5c3d707c2432486a84092986369e20f955e9b470f8c1f090e4889f156c91e8015071e15a431d86d9082610546d183c907c60f5c87590d7219a56b4204840b009e437c20f84c701ba119cbb1844e9b471b640a6855b071e0f24080c577007253043d4927f0f021d9c05380750012040236cc413082a36541e483e307ae0f847458e811d0e16442bf8e8f268e1a4c3d387a310de21cc36c86629b3b13442304d95871e48fc2ac8e891d0600541c695ad1d09364601e869310fa0f442a792689afb12ec0bb4d67845a04c418081789a6719dca254d03a6b20332667c667092a5bba658c11f29ae57d24c9c217014e4e9a3e8c61d24a24b6a3cdc33f26b91dfe1759312837306041a181b88d0f1614a574363a96e2262005c00b1afa52946fc820d041e08041038e1106c6367415882ad1a6636442c080dd28f6052c66743639c22002c6be94a51bf200143438e0d0dc61e6c699864106c51a1e34393e300091a1e708800b1afa52946fc80051a061f4470694271a6600e4343877f0f4e49ba3e8ce11001635f4a528df9000a4a24699879ba9d21c762ad934a86c7160401e94968017002c1468363057636746b38311000a0e14143871d06da1c5ca138e0d04fe483c9a2857f0bba155c2af85852f2a384470386430dc6164c4c987d086c70d8c01d82731a050d8e1b68cbb1bce09d470685db06c5154604081b1082202b21b1c38100160a3400282870afe08ec3d58e110576190c3cd85932956381a005c2870402081c106820f00160acc6c882c11c221604002804306b608e43d087cb2afe039c6fc81792cd5002e13c8d031a66036c01e833d19620a1c1b1836f06ba0d6c66782370f421edc3d6827b1c1a09c46b3807f259e5214b6f82830aa2002c16094029b1b03542304d718b06185a6aed7a1290d348e01f808d29ed149e29393be99e34edc1554cbf8e5a546265ec55b0c2d0c860c0832095f3190406e948c81a72ebc57c40cd819a) (ReplayFast.packedGroup 6 0x275c30e8637111e221441192bf2b0e3efc6c94955870e0e141f48259220d229e1c3838507d2268445389230ba2096450082f1220d229e1c3838507d2181447e85af1342088c2e88d67140225e439b82ed114e56da4a4c3851d7918164d08387070a0fa430289f50b5e1cf4b34885b10c6227c3fc9357252a0ba42e88257140256dcb8a897912464c7c910829d129118164ef87390c0a59a44d046058e720e1c1c283e90b5e2174917888b0c6e18cc30c861d0c360e141c38389087a10cc4aa88d5016a18143038225019e48ec8c14fbf8b325a3a7dec36906d6253a7ddc38907165daa7dcc0b91f6f08940674fb5844a50142994fb38a0e09da194c4bf0652122a7d3c22525c52f4e2e88bd291e72364a1488f293f33e9c4fc873914013e9e399873513e93a164969429128109de1c4838b04ed3a0e09984848373029c0dc4e818cea588a721c29d056d301e2848c069c63126ca0f4e11870e0e2c09984b10909383611697069c0f19d425596229b03080c0fe81e2980f06449fb4967a33e3afc1e79178899f24fc26789df1b02379c603819113ba14740c789850d820d9c10281fb13ca37e47038e0d122e27942fd838728925c1c12389db13ce4c343998667136a219c2db89669c1b08744774e0791de301c0be818f130a0d9c0c889dd0a3a36040f3820513ca37e46f385fb1b2a381c6e18113122d381e0fc888f18022682267c4cf134137e61c383890c32186c21989d0899f301c10288ef1b02379c0c889dd031e2614360817d099d379e1c283891136270a267c5fb0e7a08941c383891386279427684cf13a210cc30c92e29b03301c0c889dd031e26146f389df1b0223ba6f3cc07037e07ec1c388ef1342379c6e189172892276c09587b512d9379e0be8223031e26141b38d950322277428e809b2795365605c895a980f26844e18c071bce27a43988d95122e087c04d88ef13ca181c9d3895a9bcf301c13e87009b67127c2498db313ce19d44ed4dc3870e0e2c08f81211b1936e605d88ee9b6712342498dabac46276a6cac2290226078a6c8c4330879301e9fb89dd244a079c0f280fd0226084c1158917134223bc4ef8d91130a301c4f484ef1b2a0ba417882eb13ce25b40d3c29d034d36561c3838b28fe276c242848d2ad1301e4ef8917070e0e2cafc86c912da0bac37e87130e82122c4f289e7180e4a8a6c8c1e50456277c47793f71b0227726c6c96d2852276a6c0c9c313ca1d7c4ad4d758316043c0f14d6f8c0e4b8a68fc2292829346e24d8c3089b71c9c26d8594980b1bcc377872697cb109c7844b5f885e1092590c4ed09f62d322f3c5e70bd21c9a45ec0892c2922ee1ad81e690f32d446178c992bfa3282414c7410d6520865f2882116420d146024821867e2d7a409c35b0575201665d834f286d1ef6adc91fe88af0e1c1d98137090e115c2b9479f815e590a0d1c1a301b2041a0a2c14501ae55e23cbc3112a6a099a3c2d23f071a0e3a2fbc1330cea12cc243431f8cce1264090861b0176108c410846c80cf1a04b03401199da019c73f8011082a42f4403831f07ce0f6c29b90bf216a537caaf431f90f2019c73f803300220f2485d93470f521d9c18f90bf07ba09642fb431f80ce42ec0088413216e16bc1f48d57084e41b418f82e904b64ccc0a99330863f4d1c3d087b72b6252143d487670f5a15fc0338e7f006600441e48d6f1ae642b412a90270b260134a01956f05060a042de85bf00ea047cad380cb0c5e1a2c65887d5063e21a23a6c5932a0517de85a90ad086f0554a6e439f809a52b20a9c5ab04aa49f4129401180ce105485e8011020314fc220401180ce104c85b80110122025400e80051aea105485e8211020242d4213959d0bee0f0c2408561080a135c393853d086d0406033874d204e39fc20990b70022025404880051aea084408d839f2176025c83681011ade054c34990c282a70dfc02680330bba15dc45d94bb02a621c43db924d2e7e56c4aaf8281050620923a6c067073e42ec0808e7f082642dc32c90b504aa42b434d97828bef109cad0439f80ce10546c190bc802310ec0338413216e105485e81010f0a409c1cf906d00fe164c20f8427216a01542fb837f09a256b42b493071f6600e43a688071b1a00423a6c3ab08ca116a2fbc0670f0a409c20990b7084e42d402a837f083e105485e8101073e41b403f8593217200ec9a387a1249a1d24a69844507550e7e3a685f72b0a0e7a3c2c067082642dc32c90b50482040473f93470f5220142c8837f0aee105403390bd082642dc019804f2abe51f420f93750c22101c83684d100fe1ef485c84450ead040603390bf0202095c813474d8be6135c2054659884e5caa080c067082642dc080842b087504060338415217a104c85b810120da17dc228958509ae0e7e65d8271066d04060338415217a04047d98039073e42d421d841f00fe104c85b865900aa16641bf874d0ffe0e9c73f83cd1b0642ea32cc4292db21344b6c80d5000a35d4220853d0b2b5ca4230444bae92200a1cfc067217e00146ba8415217a104c85b84270f0a007402f840709b2084429f84388203019c85f8413216e0404813844b0b2a0e7c85a84270f0a007420345b9812210ac203439f80ce112c813841500ce42f40028d750a6e42ec20990b70a7a165495d839f2172119c21d80550b32))))) (q (q (q (ReplayFast.packedGroup 6 0x50a44ae402d891a06f42b78d7d091a0e1c1c581bd090a07f401696230e2615142b789f1123d06f6246802d037a091c4bc8868903f1d142a2424793b6211c0de802d0052006c40f8869261a02cc123486993be276c248892f13cd211e42389db091a00b4a2689df091e2f4c4da4847837a067c01689db103e257c4ef84cf11de4c3419e89e9134210d44e189e50446274430396ec848f091c6f341bd93b600b424688471b5606f467c8745086a26842a2959106ca07ec0ff93f7122e048449f89e513ba23bc4e88df91b2a270c0c1960e908f36ac016848d289a06f2016c8691632276c423802d13bd2c6601689df091a2f4c434895f13b527f639e873113f9207e4da849513cd00b60168029003602cc4e1848d203a091c43489db13ca27a4303881e93af0d1458c4869891a3a046dc8869203a279c4eb89c29b7342dc01647cd8c921f326d9c22903be080c0ba4d7d9b66245a4afc49113cd24be497884713b524be2468bd292170c346be402d925e00b44854847891e26d23c6c73b0c6d00b6016892f048e270c1c283870716207c42384130f1a3d7a016c02d1f6610d44e1895f1b7223ba4afc95f13a136e6246901d014e24fa4afc92f12be0fb44ee402d938600b44774847870a0e1c1c4838b108d207e1c283870716464c233917c805b24bc1c28387005a207c6dc824708ce27944f4860722f936e61238385071627a44f2860723251e362338f5a805b24bc05382171b721e34016828d13ba060c4da851f092a279c996896d1f7a256c095977e9b733ecc603893f13d2256ca0389e48f1b1e3467cc917092e26d23c6c4350f1a245a4afc38707120e2c7b584671eed1e36090851f09d60e241c589c313ca257c47789d1042e029c05d861b19f227749c08fb3130a27a41b381810f1a06e267cc18307da33e44124dab93ce126448b492f925e270a4f8cdb313bd24be4ed886913b624bc40f848d1d02279c4ebc247070e1234b11871f07120e2c242820b0866080c38c84e913ba27444f289e907da18c4303869323cd207e246881e925f12344ed9623070e0e2c242871f0712082c21982030e3213a46e18369023624bc10a89dd13a227940c183ed1bf236e4412492f891a15bc48b4869891a15bc48b8869093e277a434c48d1d02279a168c3ed26cd00b6168802d13b506f64ef8493122d00b60168869037a242e27589df091e26d424689e5070a0e1c4ad88ef0c3a516495041bd891a06f440fd01d127d06f64f489c3103e0e241c581bd0a2e4e044d08341125d06f6485848d070a0e1c12388ef13ca26d44ad872d0c0e06f4a3589a10ef21d82485cc07086a091c48589dd07da2742485c90b139b181c4f2490b870e0e241c5890a92bf12341c383890716125c49f89b5180e40744ee89c3086a27a44f2824713a2181c1f6890ba3a6119c8d8486992be21a448589c292bf0b444ed490b814e23ba434c385071621a42338f5e90d30e141c38f5a908f46042339172903f0e141c3838b2286119c89f47d7a9625bfa312c0a72b11132e3fb936a88d30fb41b593bd0c4a030440f8825108e11a426542d1891a0e1c1c594291d0215bc4858869091a3a041c3838b090a082c1c496230e3e10cc4eb82030e3213a44f886650236370c16887d7104627349de895e90d31234b118665070e0e2ca148e810ade1214485811b1b860b443ea83691b560e1c246838b090a082c1c496230e3e10cc101871909d219944ee89d113d2147435d872b10d242e630d89e493ab18744ea4dc3870e0e2ca14896c9b5712341c3838b090a080c1c496230e3213a42b78e81285225b44f3891713ba0da46d9851d13be407449f88ef042a060c6ca8cb08dd708640c181b686eb1aec39886ea805b0dd40ed848d005a006c08c82b10ade276c1c28387071642e423390b48adf0e1c1c58e8286eb15bc1ba82b88fa750449ed437585d20cf42468375122e370c869896d1b561f4c3f789a1043e0dca869c387071650a417f89db0932279a6d5c2d127e619946d5437585d20e1c1c5830b05fa26844f3896d0e6e19a41ba87f30faa0b449f9811b090a276a2b7d0d5122e0ab419e856f005a434c275848d026205d411688ef13be4d4c4d050d586ba15bc016838707120e2c86a89e70932276ca1482ab27020d4428b50d59b66277c156848d0ade00b4a27867721a70d3c155420984121c9a866c67705c1432e3d68fbe8f9b039c188829b0f9a4b7a864c18f0665431e1b4836505e5431601d8081275135ee2bf85db1af542de014801b016541be1238bb1a336460c2098f609293465c8c184111ec118161c2838722ee2ec41c283870c0a4bac12b82591292597c75e82bf0ade00b41c28389006e460c8839043058242ec155830f20de4b3411b506f84ea4b7c8404949870a0e1c30292eb04ae0df41c4838b0afe252401b9183231a410c2ed85992ca21e843ce864123392ec65d88385070e18149758257129200dc8218fbf204f1ebc11b4bb1870a0e1c8bb4a01853a0b8416f8719176127d6129825a92f31d149c446058c0a26d24aac2051bf1229e38c87110d5d1d463a086ae8c0b26841c3838507d218140a083c904ae0e1c4a49665006e533a302c387070a0fa42e8895512160afc1c3838507d225542d78257114e181421a83c9129259943a8873b006e08dc3d087a90f5a1d9c03a82f112be) (ReplayFast.packedGroup 6 0x192477345358436086410b8a54873b08d411986d306750e2e27484e30d8e14621c4d59106e50e1e39d92fc870b3a941e7914880534df4554402380da500200dc01b070e0c2401183850052443c320801b0d0a00dca37438780360c2401183851d250df610f85cb12350c1639d93cc84c30f3c880402d89720c12014c023070a0e2c882402393ca2684016873b073a089caf9885d111600a42ae80230c6d00a61ce802d1342089caf9885d111648bcb4b833d0e760df4174801b0ad60e1c1c480230c6e18cc30c861d13f217ec21980b5019e026c014894f0cee4cb413f9227065e28f2014c9a1073a089c01695f310ba222c39d80230c6e27e491783870712186421980b5019e082c00d838b06fa17dc30e895d10ae5a5c28d836505d204ac3ad967b034a24aa011c535005216d4011801b0d0a486c15f82608a6b16bc222c2e904b50e76016860500360df425c89de86fb008c48b43158c3a25346004261847201ac17b4029936a006c01484bb17a500a601188cf134200b40118029123e248cb8d885d111648bc42b92bf0e720894b4b833d120e51ac96d93a30bf6091e12e81a7813609fa014c01b096a276a011c02905d2006c01185650ba227d400d8677134200a400d802d0c0a174425a81a705d2087c123801b005a277cb4b8069068227a2123c02d11ba262439e853510ae4afc4a8898d27d6096a0a8c61d127d01a63a086ac805301a41c3838b11a60afc01481a70ad609bc1be83850712054412b8e5d1d763adc75c8e6f1d8a01542cc824b0c8217942c0875c82a30e1c0a0801b11a619dc1c5942905d200b4302801b0d5a1d1425f406b8fb21e8a034c06911aa01b44a94069862a234c1ce806d0052069c2b5826f11fa187415f82470a3e2374034806b028e05444af82e906fa0e141c3838b0eae098412f825713421cec11b87a12e7e1d243d9863718020f3c2d994d3088a45d23d9c01b070e0e2444781f9016a23acb4a84328ef71c6c37e475784ae0e141c3907e873b0c54120814702a20e1c1c588d32852069c4af898111ca26dc28f89bf017200b430e828b0f8e217c0fc971b031206044dd89b9180e24d218ac941034e0ba4469814702a20afc014856b04de257c1be83850716237412388e511aa01ac034825b134216bc47e831511b209843ab839d2082412c11b86410b0250ea3abc01b0d0a0e1c1c5904f125a415a18ac51f005a0df44a1825f05021d5c81394030cda11bc41c87f90ef60c549ad47578c3a3efc3d9878d0eae223c0c281f892870e144a18fbf0f5a5e2c844494380361a141c3838b2116424c496c64128dd23661c2902491a726840d3895f05d6258c4b488d9129e234c3b0821f003600b43b8922f10ba510c4ba8e0712de147c090875b031206044b88c07125924be9188760834f268417581a712d923be30396f6834f23bc49789a105d2006c14e90cd048219dc663802d034e27f44ef944110ae4afc6c9895a834f069c4ad488d8e8a12d4b0f41a780360a748668241034e046c10f802d1b261f0c3c38605111a12d407e8159128301b44da493f84820a2a497c2e900360e1c1c481a7041624bc4e8493986ca060caa048eb91aa0304475492fabbe10ca469c94f01722362296c67705c9133e397853086b31b243a183590a1a1bf200dc01b138509de38c86fc814b467c7b28411230d006e4f389e50e6602944f4801b130a09dc4ad8359033e133c28689df005a13ac2968b1911dd09de05289e907160e2400d8985270227741c2893f09ea0d5c13b89df0a22086c46990b71135234e4f285fb04ea4b8c4aa944684ef02944f48743127e279400d89850d92279c4f886ff0bf609d4a2396c7040a25b46fc89a105da57c2052c38b0712006c4c2938113ba33e44f3872b139a279435d851d12b60dac469401b814a270c4e680a5003609dc67c89e70e5624fc60389dd0a3a1af41b3895b13ca234e30e93c68adf46a48c584131ed109de4f380a50e561af41b38cf913be146c13b455da17227544ab4277805a256c47789e52e36187494941bd851a0ae2052c0a513d1006e00d89c3037a02942b741bd833e42da092d58f2295006e052819f0aba00a42b5801b0166185c052819f0a32379a052c1bd04ee13ac7dd817d071614947d9836713ce00b46dc894311a61cd4112853110c624bc09280a5120b0f2422041258a360e1c1c5926117fa3a12052cdb9071606f4292893511a624bc7d98943044a00b44f3873504ee13ac298885d245e215c49c851b1f7605f41b3837d120a38444a0875b01a2033c025809f014a04943a5c74b00e936e60de8fbb02fa3ecc4f389df138623bc39a91dd067e26826cac7330b6e49920dec9c3037a36544ed80290036067c05989e7070a0e2402985fb11de256c4f28733132536566ca81bc9b5718749294d95927e14341b084ce9b1b087c5544cf993ce0e1c1c58cf89afb1c7c2454cf98cce19a46c649f98c3a23520dec9c313ca27744ef86c10a3a27e41b389e7005a13b4296885f037a21ac30e895a837b199c33481bd0ebe091a58cc37d0cd527c629b89da92d325a403688d893b700b430242d181760b424bcc82711265ad24afc36706d62542497c0b9125523ce2bc94f510a922361a7829d056921a61839646908f09046c9456f805a0e141c4888d20dd091e1c3838b11e506f61c3838b129e)) (q (ReplayFast.packedGroup 6 0x263627c92d49317456c207916a9313345c20585f30dfd261e114930b03bd2616062802e93030d4c4b6954e92f702c4057892492ef060c95e81ed084125d6112929a86c716041b19512820b4acc2ac93408003000400481048f331e641d349738d8e1bea4b8c72d0c0e4ffa4b7c4f91add170e10e806d258e2bd22e0d5bf1f7d151e2e185470b81201601a95368b47168cb85401b803620124b6c01b2675152600d854892d3006cbca496380365d9a4b0c01b2ec1066600d81988153006c054495f80364f3a2e2c01b0b89257600d972492b7006c9c2495780365aaa4aac01b2845254e00d8af092a3006c577494f803659524a6c01b2cc1251e00d963a9287006cac549418036565a14fc01b053d042e00d810a8e07006c381493d80364b2a49ac01b256904d600d8134925b006c9154925803648b2017c01b005d15ce00d85729247104c81f48e3846a08c44718964841308d411882fd263d081e103820892431cb49e8491f84460dea3f2c7310fc90dd61a283748f1b18743c6415380c2054a48ec733199d23fe11392a291fb1cf4b3448f7896e359a475c03b24dd23a62bd957a91bf089cbcb48d7811a5e1203cc19500f1233639e96cc918b0d4cb63475787ae368a391c3692b851bb61a186ec8437086c99245a58e6e589a2b3c5a50e4511160c59610862f0314b3a42d38ce258a20fad2fb0a490616476899f13c2088c0c281f4834f43040088f2e830b0b4c11a8233030a4c8c4ac836b0462248c0d3897f11be26a405c861d11d624d418b890f135608ac3a1821d0e66251c4d2851d03121b04ae1875712c9069e49189590462159c4758935124a23fc4ff821d0c3a069c2228aa88acf159c2468923046a23ac46288e9119a087c1788aa90fe6172c46b82fb056d23a64628231088a088c4748958918b23ac39b823111f2248411182f106f61fcc2e589770eaf0bec12d456785a6061480e892312b208c44f0861d11d623f449a83170ace23fc46289f68acf24d447582d3030a407411a82332646159c48f8aa90fe61f5447b893d0eae233247bc92d12b1159e47582d3030a407411a8233264625644a0898711ee24744b982f10ace0beca048311215d250649e88cd127f0bc424f93ae927b256430e8231118b069c2229294862f24d447588fd046a08cc0c29323134e25fc46f890f13562314497831712c924d611a8309056d24be24f95c105de172c42d4317934e256405c851b0c3a0dac11a823100ce159c48389a32e3626ac9308667062e215a496c98711ee2474a0483112be9248e11a8c3e91e318741c342d3927a23b44cf89e1042e0b4c0fad35b03ea2562169c2d3067e267a169c23504660614991802b04620064478896105f60b4a478c23504660614991897f11d62434175898b12b2085c474c61d11d123ae11a8307056d23a60d38aa891c74c7c48748c9a6ae4b0414548c58e7a1ce44d447af92fe0604498470d8c3a5b022d9c21b25a90b4e15a931f023106164ac892305d206144d78a031202187439d82230b650616491899f030a088c10f8307119906164cf873112460ba411a823306f6061435b87090d7a0cd44c581a711b506164918307030907d630e81a6830b267c398892305d20dec3f78959030a07d4169861d05d216ce0d3837a85a70bec4bb41f592b208d411888f911ae187403388eb120e23c446d963511fd06164cf873112460ba41bd81850fe6227c3fb895903ea0b4c47c88cd023e373c474830911fe16cc2e588e3093e10d447b42d386f6069c4ac80b906f61fdc1b58921023e07e46e7851b13a627cca00843500da26f20fac95906d61c3430e88f9124202e408f81f8830b1fcc3ea899f12460ba44ac8235046607c40be833303ea1c2c30e898b11920d040c2818705f625dc1698283123239b20fac235046605f419981f503e61fbc95f899f0e62248c12c895906d60a2c14488670b2e2314496866f0cce24d449f83191cfa500c3d7892e927f2584483898e926b0d0417d8960925f00dc11b492d91e2069c4f648c58fde4afc0f989590512020c1458235046605f4199892d118a236c1a081850632246473e492d846a08c403387ef257e07cc4ac828b06d61cc40fa88670b2e08cc0be8333034e25dc4c589210cd20b2c1a08e7d216600dc0369268834f1fd444587f70eee25641198c01034e4e8a495c88b28d5248e11a82b6859f1fbc95f87f706d602e41118895059e07e248fc2eb05da249248cc0372dbd245e2fe879c920f08d41188303219923f64bd89a70442243a324c649291e550a475c235046208cc19a83330e3257da2b6c5fb04fd069e2fd81a68acf15c411a855f0ada08c42b3806711d60bf417f891891d708d411880670ae2157c2b68567263e433448c4317862e219a472c1332e65237644582310c36236631b85af04b50c6e18d82c90596490246ac619070d00a6111873b0051234e1118aa8907320e449d894b1262181c467c2232dd920e605382171072186c05d96eb197e26ba41cc9d9200a26723f2c3412dfd1f8636386fc86eb13dc1ba47d989f64e5a3d9d5f50fc24f6a1cec19b07391d7611a823306a64c8a3abc49f0b95133e10a93db09fa1f949f7885f029e133a302c92f2885172e08f87870faa056cafa80fd287116d62388cd28b671284b13456b811a4a0a2b2c5930af616fa2aed6b91d1e) (q (ReplayFast.packedGroup 6 0x19ec2b94e8592c6066427345f38be61c9a09fc2110a4e04fa354c025027d1a9635286a90e4d37e61778ac48903017c2404b699bf22da48b7869722c92da634a869b22d12a8e5b482eb15453a0634a914c9cfb4694736d5bb1d8538464ae86ac9c0f05940b58210870b0e1489f4df9a1fe43ec34990f69bcf1bf438c8dc38b5a24d26dcccf90e3201a26d1c6770d592efe5df8f569adf05540a590169acf39cc0a58faa9a3f11d468bc38b0a2133e63a086fa99e308140ff81e2999f1c6438886ac991b074c0e3821098e324bc5d54c3f8b2640d2154c2a90ae5301e4ae893c980b0a9415b4bd388f20f025e0d5d312812efe34a8f58975f26ec2b94b3f935e094a58dc0ef005d2c660d68af50f512be64b184e088c7118ca514af580721e043b695aa955f522c11b40d3975e2abc0694af18a5a0b942ce85d295df514465d4a87924a1212542d74b094506ee2ed81ba89bb13741034a3d92c6139a487c5db070215f43209297251d219604089a288c718e423145558afa176c1c084c90c8221942aa880f105a243a0cbc197032600ba240c48127b9281604a840a94070bac1788bc093ff12749d749fd83fe4e324fdc36f02620842367cff52cf90ffe1ff86cf2eda10ca4fcc7130a8927de3a185070a8927ce23d84d309aa1c9c294959c93e308b4099968493db109c99849e980ba016410849e5809e0f3c4f249e78af248ca4f2c14b006a01d24f0c1bf04211abe33a84b30d5d277e0498210929b0bec4a649dd8812101c2f984e493b719d425786b2934b15fc11c45298a5226922d1c5290b4522f629488bc8bcf14a42f344db8a52136a2cac5290b2927662948d1e93ab14a460243718a520dc24e9c52924b1059e294816693a314a467849cf8a52596a4e6c5292589272e2949708811314a404449c78a525ca24e2c5292e19270e2949212937f14a4b9749bd8a5256a24ddc529276d26e62949414936f14a4a1049b38a524ee24d7c52926091c0e2948702927b14a449e49ab8a5249724d4c52924211c9e2948726842314a4108437784320cfc1bb9326934f257435741a181b2068408349a3a68e00eca41499d891e32324c8c5990f39260e2bd94f10ac925fe5618aed06822ada4bec7a310e653f24bbc03724d125d62e4857292df1904a69496b806e54524b2c3cb126d252e1608fbe928b0bbca6e493b85821e2a49bc46712524ecca384931a1961e82324c3110c9124a623387fc921f5cdc0069788921b1604b5b490984721e9c3d2886f25162406330855325310e761ce8b3e91f30134402474b80961d2a47ac03d24d123b624a8c8891cf0f9c25f48e385d62efa470c8db18c523769618c5e91b731a42778c6089e313c427e8c7091a32a145a048cb8b0e351a463c7671009221e23088398d861bf2291c36d0a461d0c36485a2901748fc1c780130aae0f0a3b4c4f911411afe38f87150d5d0e7658d8b24859b3c445438341151105fe54f849f1735019e0a58af880570aac1568ff480430614010802b06ba2402015c021030a0d6c1ae802b1296280c3b489ce805706141ae89ae804f1fd4445872d0c3a4e0ca3582cd0c6d008636b806702fe10d41ce8021004e1afc4f9402792b21cbc11284f90a66217444587af101500860c2802b0042009c00c89c506b624dc9c188e082ff0e740c2833d12b205fc4e3835b128a26a4053873126f505fe4ac861d030a0cf40158021004e08c400c817f107224dc47089b3250e16bc2db89cb0612096a41cc9590c3a061419e94070c0e5c0c498439d830a0cf44ac88e711f21874396860725b218d447a8887073a220c46d899b09fe0d6c468480b830a0cf41ad89b712891f8e27c93968f5f1cb4303946a8ed31cec0c2833d12b2029c9bd47238cea1aba387c37f079e1e6236dc0112eaa4d1a35fc9590c3a061419e89fb0c0e5c0c4d3468b817225d2312c6072625180e27b89768373085c27f81b8859f13ec31242cd8c061874112896f01721ce428d836b0fee1fbc42f8777257e5c6c29980d1019e4b6c14586db00660f4403f859310ce1a2c3b44067859e0b344f08067030a0cf40bf8839126d0b3e0338185059e0d8449d42cf92b20b3405c89e100ce18740c2833d137224c439d970328ce5bfc3fb8823269e104c49b42cd80ce23440bfc35b0309019e476818506ba27844dd819f02fe25fc4d7899d0f5e148439686bd042e256405c861d06d6019c487830711ba238c3f187950e1e0b349ed40678a42256405c861d06d6019c4b28723023e26ac3ca830911b9019e290895901720dac11a823100ce0bec4d188dd02421e520bfc185033e278419e8959107202e430e8231250e1cecb8194672dfe16bc2bb809d01461fdc3f78777257e1f743b092db051601342ee859304b60c2417d83070d7e05fc463898312d64f6c1478291248505fe4ac80b90c3a1cec0c2833d2dfe1fbc95f828b0fee1ddc3b0804d25b6208ca3380a3013a5c0c10b85212df64d3cac38381059e06040bf93e529090b3e4ac80b9030a0cf4b7f87ef257e0a2c3fb836b03f2202c48682cf1211202e08f81210b811afe10b8959017226444ec88cb101628144be89290302148435f872293770d3c0c242cf859e51a24dcc361030926de27e9397135126d64968172934b017cacc49a1814e4ac24cfc19b0da60d3cb18498f83361b4ca28845f066d) (ReplayFast.packedGroup 6 0x452c20a914698eb306cb508c74a207440c88654d9ad8a0cd41518339005e080c1028062a9af02c4057895aa20744242079102a9ab022405954d3a21a442420a8f3ea99f2d0460a833f17e153262bf95070475531e4e3845aa98b09acb3f54b784d615caa58c2b729ce0af256dcadb1d2552be0878702a513004c1e240a983fa02a2063c0c713512af658b82cd093e2c72166c2cd25122b2c19f8abc963b2c8c58e54ada23e1a4c89142f985f201ae035823a88ff11fc820548bae56522aa52c3d11d6d525e100820d02f10ed61da8062a91f5e3c3d0548da5ae0842a45d5d9077e56842d382e4a90747fcaae8eeca8ff4eac2b954718e4e168c341546f80265d6a331d30505551976331854b0cb93fa67f48f4ca8cf4cc41f45463875a10f2a30c61d25f14aae7fa92aaa8b750548a38fd9035a3d3aa2ccb4f185a0cfc5fc541b95520dec5ea8ca8963b506c5f3834318851e263c48b1d2a5630caa08d4110789484e90982712ef9512e6058c55068a2cda2e0c4670b811e263c48b1c94db29b450a849914e9510e1a79600a87715ec2c994d4a873179c6b84bc5823e2f12a1bd6d1169d50c66148c3109322b0a22cc4af08b1508e2c09208960b187430d8b04a6cf29b45388a1509264d9aa10c34117f5463685d918d23061f34840541f85424c3aa0ad4151ec606bc783541b96462cc2a0ac1b103563fb2a08c6d50b454d3e3a385e683ab080c9a741c983aa07241085405833213a20e8c7210e2e1aaa0e2c1d1038a084290dc71f24354ffe47d84c0a60b03cc98253f7a29645343709146a7d7435449a49338e8a24ca9f2c1fb2bdd3676ad685691b394b5e26e92d68be7102c2f7c5ef0be54f7eabe8acea7bb0dbc33b85e69ab3155c6ac5223a4463cfa9e8d3d122154f6630a8e10a7a30f2c880503fa07e41142088f1aa79f31445678b81176a1dfc60553bf8e821bf29dcd22d0a4d4ede5888b2b151a2d443bf8b06a0273e1c0d59012865b0cb49d9d4f905554e361ae8db8853f19dc14f538588a25df465d529d8dc64a729bfc71f0e3619544a14b1383562bd2549cb1315262d643bf8b08a6fb0d145ed4b1d963a2d541a08b2aa6cf294cab48a70a6bf2e0c6328c15177a1dfc56c535d8aae158470f53599d76256a9abcb4518f60d1460e4cbd8ad232f29a7c1fd03bd10de1e68436a54b07fc9524939843224e23bfc21f0efd02a60c280a8834300e40d052fd8afe5e4a278c4fb09e125c6279897082230bc408849518b8a5c7a366c68112a1189e36692fc87ff189c1ff40798d9601e29a0c4d10ab2102c012855b08c14cee010802e935f09044d747d7842e1f5a862c381218924e628e893899630da4658477f8c3a1dfa3b1c3690ec5044624c811081f303e4b9c429fac5e0a7a47ac59311e94bd64f5800a97172e2c581834316d90aa696c92f5169d064e017819305514c96a51826b2c410b8e171962f0269206620b88190a654c8e5b58b7d06862c027aecf5d240537e697f84e892b758bc4ad4adb879a4402493c9271bf1238e4718ada97730bac5e44ad397722b4c1758c0c855306141548338a56b4ad4108530581ee084297ec2a5066923b64768c9aa23b104c88e52f589fe3272974cc9d17f20d0461649738e0225cc2884d1bacb20074b2543379a36302a154c26b05520cda8a8d1511d5d2fbe19f8bee90cb104c43252e3812609ba96cc52b28365e424cec49b133945468b5978322a14b5e4db8594a5ab13e461952cf841a122a293c5270e4d101e04a8406a59b043c08b802ea5970454086802ea58f3ac41e58ea69b13362411d49af850e26ba962c5a30de935ee1c08d7aa587080c04c8134a57b257c1b852b78d52084295ac19914091f2606087c8a5630aeca0c82aaa55f26a408c52a3982a5a6463152a1853a45ca590cc6311a32c8446850b7a16e30c286ac67d21a901be01b806e9ac7358c6334067806a019a94fc49f2a4d4a6e027804d20694a5e94b8f4e97a714a45e98210a52f104c8a052938b3a1a0a944c2cd15314996031895e9407280c56a8aa705da2afa5ddc9bb0575194632882b6940753ec17582f11775244ea648a0312262b02501ca032989498e0a781551c8142be75d937e8627047c1899432a04f42bc8135261885e031a92ec47b0e4d115eacf845728b549660bf8b96a4a302342195243822a251a919c681129948c636686d10a9148b6390820d0911486e38c921aa4571214341522192ba1aaa2d0c5a10d5a19dc129521b8bf23aea909c6d32b911aa600e86a8a423271c97d51dd9f121a547c646f58a520f12378c6f10de9462e17f86ac91bb237463151818ac64bea8bac67705fe01a28b9c2fd26fd43b67ad8f65079e38ba870cc2b182a13b461650df94a628541758a38a1bb17a436685728a4f149c33e8572a1b728945298a712bfa29da86ac3b30b59434e5298a7505da28e26fccbad1bf230ea5d3cba7182250c455f50cb88fa0842277ca6f09de29da85cc221141d42de5a98c9b2bfa328a6b7cd6f1cae053c77647bda85e1ef2857d2e91c4e053c71b4f419e963d042078f46a117258cb1c506f897e1d04b96504f938e41064db92fa8deb1bd43935027a5d238aa7f4cf450d263d22501ca0305de2ea229dc1d50a7608ba7decc2f15d20bac5e54fbb94ea127c5384fb38b460f0a788cfef1c920f3c7f44ebb8cfe)))) (q (q (ReplayFast.packedGroup 6 0x1d0c37e86c30d8e2a4c98393b726be2524b008a6d0f4e029c4378afb1ec52f1e9af87891326451a5dac27b0576590c5da83e888f72f1c38f847b24212f1e2f396c324224b5c8654bb584fa10f45f283ad13d62524add47b3830a1854206c9350df90cce0c286150f650c160f380f1265232f497f42a784f609f419981e702da48649128255030a0c2408b82a7098a130c11581e512be018c1dc843a82bb25fc0ae8c2f1862294c6ca8baa82bb25fc182873102ba0d040368a44854f0ccc13d827504fa079c1578117021e0bec184816d2432489412a818505d20a9c206822b2af60792206c40d219213040f380fd2432489424681850bf60f6c24580630e32257cad181e52b7657041098c9d185a4ba4a0b8c90881b079c20684a9257249ea206d219244a0614260874708e611c4031895f005e079404c820109b610a421e42a784f609f419981e7055e045c17d830902da03f490c9225091a096412a81850bf60ba430a840d09820a9c5a3847100c6257cae081e5185a32645cb82132b9910360c287430dfa0f6c38c840c968f18540c28a930dfa1c4c38a865521aa25b24c9c4352bee13fc5a88b2b144a233c5a342e7826a0b9a3d9c6fd081b1c6c6e14333891a096413d827d0bf60ba418482fb060e264c3d9840d06664f3c9db9319151a5454a89830500da13dc5724a8da82a451a43cc1ab1f1d0cce13a827b05d20abcb2184c3091a17ec9e7887906665454a898a8d060a13dc3988ae5279a2f1a182cca119462bb41828335995e3632199d1470f120cd419987190406122c548cbe52bdd21e632784712b2d10363d98993060e0bec184848d04b209ec13e85fb05d2103415d967d152221e45eb8bb4951b2d445468b070efe2c425ebc43517ae4d7a5daca7f1fda5054b06918e90f32c7c86d88792bba4be447f861d16e9103617480fd055e590c625848d04ea09ec2fd8a91176a10d4206935f2bde2f5eb4395f0976b1234ae095dc9523451ca8a9591275e0e243f993eb216e2a442e58bc895f73d3c7b497651ebd29fe2c0857b234d1ece4c9830705f60c2412c827504f60ba47fa8a7f05760a3436787892eba2bec26284c317ae31545da8beb159e314c3d98b3697af0e1400284792d86150c2a089d1004a007c93093d695f709ec13a8ff50f12451c13d82751fea1e242fd8afb27d6130257dc4a9055129fe13d82751fea264c18382fb04b209f417496432bce1e242fd93cf070a451c7a7935f08222f948a0430594fe310c57e8cab17b20c145404a7f8b6e2f5c6208afb2a0e29faaf3cff52bce2c82afbcc331942321c4678a76abcf3fd42fd8789228e4fae21a95f726be13fc99acb51151a2cac582968326252c863c482a9228d264e183830904b2095413d81850c2a264c3a186fd0e321c6c49a95e70b59264e30a830705f60c24246825904aa09ec0c2827d0bf60ba426084c5054e2a4c4c9945b16422d3a4c9c6fd0e52123417480fd2b7657045cb8a711932264c5a74a938e364faa270d56915250a9e30a81850d8e1bf4389871521aa25b48458453055e0a9c270933524be01147848203062e00bab00d549047615ec05255fd866a0ccc38881fb0a8957de6198ca10212321aaf8cb07062b2cac5a88b41168e0c545a64e89938e4bfa3e6cee11d123abc73a87cd1dad57be85e9083231e1f348c255e787b6130c1db843a97df2fbc60955e388224502a1bd437168230545f8833f228950de27d8b21a75e2caa468c8d1286e2c82aefcc69182a0d045f855c3ab864512adcc7132b7157766168b4f068a3272aebd26d13d54ca699488868c9f3fd4b3e83350666193caee55cd8c3a4c4aae4c19109c5570e6319459169e3fd4b6855bbab76318aae0d3af17562b0c870933c85530aa4bc855bfa8a64ebcb1e55bb98ca305447f8a62ab6f56dc1f455b98e321c7c29355b7875e10f2625ccbd260d23b64768c4aab630dacbbf55ab814e0332ad4c61b197d56867fa8516ab3f574c5dd4a058e321c7c3908526933b17ac50248ed933a23b2367c6cf29454ad62f5842b2569566653b8c9d12063282653c29d25421c6419a4c3789f213b461b82f1194d22f60e981c711794c0e76184151c5d261e9818986ab2f1e241c2558f9d8a45fc1e791a6ab17258c274557da9fa16f42c98e5eaaf7257c1ed8062aa834ebc63154b78d2e1a6c7ca547f985a2f241768c9a936726cca5b947eaa6f5504a9b5579a9461b4cb3e555d845a5bc2aa5c9350df5551e2948211011e00baa9bc35b2a6d55164968062aa83044c981553f9d764dbaa9bc113130d4c0e05880af125a4c0a4efc08f13bd51fe4d9947ea4ef183493b89a4aa6b19d4aeb40678d2a15e4033552b878a1bd400e819caa4f39f4876841512cd54761df83c10ac2552aa8ccf611c5e0f447b25515965630ac27b8c32aa27289453784f714ed541e39b93cca9f72f341758c3095b711cc26d4a6595b6441a509ca6514a20bc45094bc3885608420e4c1c90a312b866108bc305d62b82471c8e3183530fe2c88c3ea9f3578c89e86e522691ba639886e8a96704eca7c487fa96621fa328c651296149460439250a53f19a494f54f9818a59da62bcc57181953de52f82f11421216642c8b0d15120bbc59854f598a62b3c1788c0a84c3442c1308e92a9d700bc061840101314b0e10592c2a9d3024410854e79e9e) (ReplayFast.packedGroup 6 0x8430987410d0e48828c6d18d0881300e27b95f697ef4d3c30b4be787ae0f849fd4a4b97ee2f9c60188cf14952d2e5148b3116ba233c5a54bc380420f5c5e1843c956f49ec0c88ab698bb5b6c77744ef89de29c260fcc1f18f2233c62e518d87ae3642865c5410e8d432623a8473291942de1ad8444a07f024caa341df8456077a742c6431b8752d411c491980fe0dfc06d89189b3300fc652c307023131de63b84f5194935de65e92932871064e0c28cbb012e064a3e8c7330fa1358608b892509a5042e085892d062d2876aa2802e941b0f9c8a2492f96562d4c5a78b51093e23fa3fdcae7132e2ba21d9c7fb125e294c5388a6307664cac53a492f9452289c94f8a1c8ff7285c5038a0d141e0cfc3fd4221844224ba4e3c117257918d6399863482bb271c0ae43f187e24d7a68fc22b03ca4bc49714c738a7a179c30b4c7191625892625c7430a6e0f6c199465b8d26196a4e6c241050e158caf689cc9837134ca374447860e111a5f7c0af016200ba5f5cb150e36504a5f2c241050e52ba085c229021626d2572ccd324da355255bd2ff24f6158c51e475f956e2b9c5728ae90ebe2a7a5f0c3b328b25b3c11293af28c230ba5ecc04f11e52c5658a843c979b08140ff81de94df31fc5378c2b119e324a5c8c5190552465a547c4a1092a2a3a1cec39d17de4df4187834307392c1630d861d17c62c141a28b90978f10d4a334bc3930a10ca297c52f275e4c4c6394445888a4ac2397c9ad0e5e1ce46554985818626125a3c5e72d861c9a3bdc7150ef52c36aa48581047651b44864afba60a2742297cc1d16e6518460d44e1963e13849d7852f10b621743ea922f1f6e029c5988b0d2bea2a22270cb1f15f6033c05384e116592bee3b9922f0faa1fd4a0d8bad187657d456242778e2609da549d6bf24e92a36ac28bc294cf281424344d3839e070c108447b84b20fa2182c21d2d950a9e2ce89d482bb4c1c269925d1d1102a60e1811715f6084203cc0a9054e09d413d827d0bf601e412c830905f60c1c9e7965d2a324d7c23d8cbd060a4f3c17484410a7e111495880fd055e43244bf815d094257fc6188b9b0efe2f3223dc5fb25de4edc1f8c0a712550c5654696cf062a086419f8a3917f501e605482a709d609d413d827d0bf60ba403c825906120bec18383e926be0fc465e847b045610d4284844525620abc8648a8d1256088c5338a392bee505c649492b92562852546cc2b16ea2f849c58c2294cf28e4a108ca094734c4c30e861b171924ae5298a7314721dfc518447b89d6143c21e8ff5075a27ac9b3914525d208945e343f187d2061430986f3203a142cb61843d2b6e109c1d6896d13d6002ca6383f080f302a4153827504f609f42fd82e904b20c2417d830726be4edc00280790a32145c21a8ff50f12042608480a71e9d04265298a730212299a03cc3e904ea09ec30986ef0de601e4b6184350c26185413d81850b46149c4b683c728de567a03cc3e90c265b0c37981850a2210f4adb822f085e109c1d6896d00f227ac005847b07e326ec54643b394a6289419f8a44815302a415383092a5d0c165a38516815302a418282a704ea09ec13e82e904aa0c2417d8307033e123427581850a6e143c1f884c11fea0ecc02282bb03be24ac367821301aa2a4c2ba8bc728f23f625e3d2e912fe55a46388c308767043c08b892a81530c14153827b030a09d413e86150c261bcc286825504b20c2417d830709820ecc502804505761b3c1ed843d091652cc0544bb594a629dc1a28a24860b0a9c6a182a70a6e0c12229cb4118ca30546338bf10e660dda182c3070612096412a827b030a185415386f30c261304502851104fa0f6c21e830508a60abc2458045040624942008d1e968f3fd43c44afb81322492549cd592942562a548c6932c912a368c691449257143c21e94b329d519560618098876709ec0c286150c261bcc50286ef0a1a1b5c0cf83c904ea09f415781c3021e045c1d98255087a107ca59802f0186026421489d529fe53bc11d82870f421e9c92687eb2aaa36646b095331aed0ece23b8471076619544b643058de61bbc30986150a6e0f6c21e84c10a22114c50286550609114e30a845308e60c164b689430b590b1665e843d2ef64bfa153c2a704b2095413a827b04fa0ba418482fb060e2a340f38117055e4324182827b04fa079c07e85fb279e5974495897f02ba1284162492ba03a1102182c27b04ea432413e81e701fa48940c285fb07920fa41828a9104564ae421a944503ca4d7c93a87290e26257cb008949090e011c3d087a314fe50c453687ad10e640fc052822306f6164cac987f5125616f2548c27b0bf62a4454991452c82571c46f93130c3a4962549d2e912fe233411095bf2c82571c24f817f06f629d40138ca2952309ec13e85fb168e10f49af89eb084e2522182c1e7060a4ae480e8c4a860b0fa491281e7030a2a443a3946306092a461f48615087a56dc18b83ad084e3a1493d4a8d95260c1c17d82a704b2095413a827b04fa17ec54882af276e4f3c546965d03625462548c5fb0576590c22095fd276e4f3cb2e95190f1206c43a186fd0f661c6438d86c30d8e16b49838a9095270c1c17d8309054e096412a827b04fa17ec1748a93055e516c9db4a9387d209ec0c2827504fa17ec15d9643176a57f45f28bc70c2a)) (q (ReplayFast.packedGroup 6 0x145612b933304a5114e28a946f11a2094c8a3825b2bba2e445da85af132e571a1d9ccbd1ab24b749d58d711452096a097c10905ae0af4a13827d04ea04bc08482d7057a0adc07780fd28de206c99788c51e7e0eccadb89f487671b3c30a85fb004216bc2e4896d054a19341d984eb11a22be42728a930406230c4f594372b850ece22983b30ff6029c49748c58212206c13e88c50de6249c48988590c1213ec7b1412f8c2a184c08482d7057a0adc0778021025e24ae09884059d76254a097c10905ae4b7413a92f3292e0adc2fd94b1265e1b3c32692e5025e139446891472602465c884947f21a6124434d8997191504be28889d5071610a4ae9410982120c540978405057a1d3c15b94272c8600fc506829d07ce096c120892b0a6e43d42348b1d10421ccc2fd843529c63c249118b8a925709042fd8537125645242fd83db086a3c244c98a13229a1a5460f4993949a264c8a84a4da29a2efc34a95e3233d24ae2348b1d059a208449582f10e6610d45f194e3160a02ec1998b00925724ac58e4a0d880a0c5415e812f021251bc6ac85ed84a65a72084c31502120af21c4c7132d19042618a812f080a17ec15b81090e5228342f6825b04fa0904526829d086a295c58e8b4b07122e3c60f80a71eaa3d4c79e8e2d26f213fc0aa8aca94af2da42348821059a2c14a71863511221fe4b319322949b04bc2028d5928de094a525cf6f1f1e5e0c71c4a39a95a446a515d13722561a4c89946099416029c42c45ed941a04243888315025e101465e85fb0b9e35c4a5085ed1456509c15b829d086a0f749fd93510c1128aea5892171fea4a0c21a83e32be22f5c1f88f62941b14f4084495584ae5762084c315080a04bc084854503f610d44aa825b04fa2832514d4b104a64eacb6b9332941b10d46ac85fb284e51bc5e382532c12283458e8b4b07123d3c0538c66941b1e245b44955997a35642fd80210b9e35c44a083e3294226cc2f484e70c131e24af88a6f1806451a084c405197a0c54a7994270212096c1f48bc7086a3554304815d24d9179e8839101205e17048824109886a101418a8d710bda509c27582b701de0a3407e812f0bf6145cb128ff50212179c58e8b4b14960e247a78217014e4fbc63e41098f124cd408484529257305417882cc8bcf1e245068697229904be2028cbd00420c5425b822d02f204bc0bb88f72962490c90b82692b424c22202c5e7062a24ac98686130a0e10d4202802104ea09f40bb811512aa4cda495c315056e0af407786150c261d0c010881b284e51bc9978435000a2cfc12d85c917822eba462c315056e0af407780fd0bf6206ca13946f1226282c42c80d3265e085c05386fd2a1e13ac59f825b0b5e18cc44787910eee4c8240dc315004259c44b6864f8b92093c12d45e78c2a184c01085e71d761d0c1f385371896093c3d945e7862a1d0c15e82b701de4cbc29b86fc8a5f355412d4445ac9a31da18ac2d7062a08ac13d827d00f2509c0f3850d197a0bec2224469ad22287c526833f14550c5618a841da6da01e21c4ca2914fa28cc9bb8a568667085c053920a862b01e41f0830700f2161c18a861704ea09ec9a5923d002e0e24199864f2756080c1eb848486670ccc15d438984f601e42c3934b062a185c16b827504fa17ec17483891fea510c9d5851703f61514394874508d20924a18959106f61fdc40d93b717ae0fc420e44698a2e4edc5eb83f11f0d0e2603c8587247a005c13d934b05760c54199ccbd05f60aaa18ac2d70e8609ec03c8587269648f415d8017062a1bf417d932e862b09ec03c858726960aec16b85072cfa13ac91e80310e86184c36b8275004217ec17483e1086a496418a8333288e231410192e114ce11a4124943107121fdc49589a1266911a68af951b22d10cce13d80790b0e4d2c15d82d70a0e59f403c8587247a00c400b827b26960aec16b87430dae14bc6cd951b1b410c5603c827b24b20b5c21a83e10b0e4d2c15d85072cfa13ac91e80310e86184c36b827504fa00842fd82e9062a511c462817d04064b845338333049250c4ac88a391732320c649846919150cce99a83f11f1a546c7be431585ae01e492c843507ae0f84183827b00f2161c9a582bb05ae141c275923d002e1d0c2fd82e905f614bc15587210e4a002c1998315049114be17d959f05550b5e220830905ad0cce5dd8653259d02660c6809885af01e41f083330e8e01e42c3861704f64a7c15d82d71ab232f4b40978704ea17a41eb918d040a082c10783390bce528c91542d786de0b5c2f3433384f6008403c85870c26095412c852f04ee2f643a0922107b20cca5ecc07907c20c1c13d852f0ef609dc12c82550c261b5c13a827d00f2161c2fd82e9253e079c15d83c9004210f41eb841f0b5a15ccb10863b0c4e120c4f59249229e3ab48b28bd922d149264f58be08a5f184c03c86f324ba01e41f0852e963f504cb1b44e18c321382297c07907ae10f4a13861304ea09ec2c385fb05d20bec18382bb24921c7c30c86292c42120c27589eb0a5e30b446f9313193114be9d79565185d138658f852f256224ac05c84e0a5632c7c5cb93af25f22de2924c07907ae1bbc37986130042161c9dc9427249227ac00b800b1776274401594130a214a7ea138078a4c333c4059525d8042161c465844107c6488292cc5871a8e) (q (ReplayFast.packedGroup 6 0x32ba4c9c23b2ca2508a4c4c211260a024a498d2c707a20f348a948df91be24c24c0c8df1302087452a498191be24c456246db8c861b6a4bfcec31d72104c7174969a28613248a04953985a4b5460a493f843e088c50a4931844a42e2497cc9d09e63242484ca53275e29c246dd5911511233640a87ab046d231613d80c49187082cb0d46ed89fe1bb2196c9af04a505a61968ff882c705a401f81630226535245cc26f25c6023c95b48b38f3e4a1240dc7330e5a2d8240cc613180d031618a80c48ebb1d9c00480748aab497c2ef44ef8af653c42df40c5818a02641f8c5d10d61031eb2180c702310426021874e818b09f404c85d1097612d408480c5199e4efc2fd83db0552174466793bf0d0a454452582b70f120a741f893b6821309f404c85d1199e031413a94132d3a09041ed8ccf095e0adc22f95a3243248949df94e12d2a12d434285fb197a2c54a5883eb021226fc10987290aaa1d742778c6f11b6538c5c2475dabbe45422aac55521c213b49748c9111663272276c4ed09f2325a2aad15110324ba2062c0210132174416284b5018a1462162c6130eb90316b4e8099096a10f42e89695199e09f42aa8b15040a082c0628bcd0b421d0428782c509d1155604c85d1004217ac2aa875d8de64f622aac099096a10f4b4e82750ba2333c58f850f197a100415e94b1022e093414f4065813e0194b6e44f1881e1552222c6e30eb90cb6278844481db03b4bbc409381260cb214fc2ff053d1cbe295872e8ff71d14a9a46d18da253123dec4eb113508d611a8b1a86370d9c18d45cb85de172a3ccca03174d115e2ad84568db70dfc3cc42338afe1b6a00dc23300351d7e33b918a8ebb15f448446cd811a2622329c75d130119360c289688bcf0ba43de45c181764f2a2d6cab70ab64bfa292caa316f5135e16b81b1035e3c0a1acc03b155d0b764af81e485af3f1487c81ad1e7903ae075848a83eb3a048a4413f887a261427041358e86141c3f04109933a53a42ef4099862a0424b23809881534864912926503c9026608482bd022e0264010827d01520d6480e87430a1a04fc32886fc8153042404c82750456356465e94f3015252c40c793ab138635c412d40a984fa042415e809925720b1ca138117056e008414e82bf25720f2421a813f24da07d42d7825707ba179c0548581233a412c8bf85c1232902a6054813504721e843d682d70d2e328c64f8c950c62321216bd1771f7e410a0fac13f24da2f1c12d413f845614dc1ed921903ca253c4af41358492577c8a240a9a09645fc498823881330adc09a810904ea4f1413e82bd284e045c2fd8021027e07d4150843d021e045c4c28099005e0ec421986190e4a1dec27581cf015213044f582d7220d07d630a861312da52c433f92c312a504fe0848135056e09d49e2827d0c2a184c15e9427021e00840fa82a10c9a194c2929275027e4894b4584c113d6441c8cb947f1226282c87084ed0ebe24fc64a413f856e008408482bd021e04d4309861504ea4f140fa82a10ca614942ef801d24ea1b0c0e786f3027d0b5e493956501a504fe2b182530042096c09f820d07ce299c97a413f8042045c0878985243e10a409f41f5a9620b5c36681f524e904d6084827d026a486413a8cbd057a043c08b802105ba185ca5085e90132504c01794b1066210f216ec10904fa04d490c8275197a0af4a13810f022e00842c182dd013200bc12d824d26662faca5842dd8ab2042409a8275197a0af408b8021243e0b747fa94b127fa2534200843c85bb160c15b8cbd1ab2509c16392750bbe007416e94b10b5a49b44f59145232e0e44974897f186e577a16ec29d13e904d613e8275197a53cc15e81090042070c2878ff5296204d465e8d5929422fdc4b186811bf104d665e850f1fea52c4a7982b70e8e043c08b8021026a1a0c269413585ba0b6426b81348e07090414387028d07261421e45ed8e2628122d6c4c1075a4ffa270c43d09630f7421943b3a6022d4c6188c9b0fb2319a198c24d02720c5a16bcebb0ae6250c2e4824f075e16b2097c2252c25042608482d7056e04bc14e83b3057a1464a138b20825f042416b83b3025e0af413a8cbd056e03bc1558ff529e63564468833128de17b2198ccbd01de0aac28c87471ab2509c07e85fb02d612c46bb868304b6270c0be8331040e18648a39109176a57747d388cd10364d5a1d9c12f02120084309861507663aec3668953026213021d9c27d04ea1854309810905ae0af40979427056e03bc36783b3098251bc46284e104ee0f9c12d83db04a6122c2b18203288e0aaa270c22f09820adc367932f091a0a342fd802109d61bcc58f8a052962158c129825b07be122c101820b041a138409f43b3856e1b3ca13848d01de03f408a816502d60ecc39487150e2e1bccb4e85fb0042355421e8985086608440be80950bbe51443fd881b17c243d240dd47f21a6114c05388b88ff7533c951445396222d4c1768b2a8767050415b80ef265e509c24685fb0dfa2c7ca58969d0ac62c7c27583c90482095c129828714fe011c4dd861907663cfc2298be11d21114e0199454876751fcab295ce825f042416b82bd284e042409782d708a60eca26bc2e52586135c200964f0e4d114e15b829d0a322c821d9c109025e09d416b8cbd1ab20af415b80ef0bf60aac7fa83b308a5) (ReplayFast.packedGroup 6 0x5caa22ec59f01e251dc238845d0ab61b2ca2f842d135511b6861846d1e761a7c86886b987ae4e5234fc6b9205611b479d933f21e2164c74090f30afe20dc3d188730f521d9c3d0924d07321a7c7e1934321d22e2c747949312d51a7e35c902b106e1e843d68fbf00aa11b479d933f21e21ea43b38e8f2f060f3c6fc897d13ca1ccc33488050d3e57d2236ce8f1a063a0487988370f42493c05090d908da41c4138938488db361c6c588370f42493c681803b0f521db474090f30afe028486c875721a211b487894ab1f861eb435c902b017e0dfc02680110f6e5214a4481eb2f1e0a041418da10302085c06b88249d03430c747827d1e76340c9b64da18d7240ac9268d8b1b0e11b4aaa90f1079a52a48744d039b16361c1eb83e321a243c4236c46d12f920de41b8f3b007608da41bc64521e24cfc86146b99d1e368412b90f11b16361c740846d1a064342236d4c10f42493401b857b06fe164402795db2f0637e4aaf947d01960324399861b0cce1264090807d111e21aca1a85d900221e7435c936080fb20dc0fc807d08d93a0612a8f3b1cef09e415b4da184ae43c412a90b11d1e53043d188731b4125f62bd94c1079e25f26fcc57b079e370e0278ba69a07054c6814da184ae43c42bd973b21d201846ca90d09b374fb444a4d95879e53f26c8c67700d101862d5806102a60f6c1e24d8997ca5892681ccd307ae430a3b5c07f246a1dac9459485015a0d0cbc94b159d8a469c1e8919c8acf340c469451587b613121d8cb1508810ebea6b922505c90dc69aa92da86630cc41b082bc866335dc953811706c2061408783af005e063409f8aa108820dc42b0843d04b6159c1988514875f0d846bb81d916360dc60c68361027e2a846bb938d039e11040e1810f022e061421e89850ace0fa41d683b1075e27ac00583710b1259c42b945678a1606341b0813f1aee4e340ec844107b6130447d85672b1a09fa2b3c361030a045c087818d087a26140e781c3027e10cc2b3825a979b52440f34aa195422a6e462936c8a4b149454d8b7495430d840c68b110e02362413f958d179a4d2cb74855907ae3644021818d244e503c0778bc2942f285c5628aa128122bca5e6c3611622362413f8bcd0e0256340c68d9106c21c041eb92ee9b1336249548361195e4e541e48701268a074c0ec81c7015e02c4aa7813f030a06340cf83d707c2585c9f889eb08b610f420f8273001615d42ab86d71b2a57ec4e14d9595a2365411c87a1249a366caaa803d23824ce48da4d9ba02a405c80c8fab12de40326cace6120c641747cf8037267136261b093950e02074c0ec80af016206141f089b4827f0d846bb8701027e076412c82bc827f0d846bb8701162206140c6827f2b1a096415e810f022e04fc9774ca9830a1d042e385cd2a952e7e0678fb7130129e66548c3b14f250245cf4d7786c2063406284408b8b06142e24caf816248f264bd41d2cdd32162bf8d8898df0e3c91f855725111bfe56c8c4518ce298c5f18c1489171ea43c08102831b122c0c6450d86c24f0a245c48b0a1a0d8413e81e6891731bc1b08185203a150c28681131aea045c6428caf244a0b740c686ff00c209dc24580c509851bfe1b0850d203a150c0c282dd01520f6c64b418d86c2143480e8543195e07940c6940d0e861bfc36293c0995f143413e92a6992f130ca59843a98df31bc1b087430a1a09dcb7180690b8e1eca054c185015131be28692a718de01e264ad69d098532163a1850d265131de01d9495252131be9a1901c9897122424287130e32139c2ca447f88fe084261bc117008925be1c1896e983f12e42204997932e234a603c25d04820a12601d2310ebd2fde090849725ed2fae05c861d0b85189630d8624866b0bc419a4be3843a01b4250873705e25c8ca004be1a6261fdc3bb88232b7a033a2e2c5c519f12f662ee82668fa71f4c9b54bd7a85a1e325e7c5811b8525862c0910e868f0d1c12185832a3e2584bb44bc1a32e4f248cd4bbb8b06301ca8f46d98b3e0f7436c4bb78a1251125d7d2fb25fe03d40ba4ba7806e5152568cad12ca646f25abc49716ad2e466188bab185e294c6ca8ac2971f4a0c942944494af0fbc75e447994ae11e481f41b5842e029c0da4b8b97160f2c1e88ed09717472c1e68ef8970b2e14a159012970b3f847a981ad22c52d3663384a115b11c2e385931c89e713ccb438b4c878f40ccab78ea487870f0c25483c696c333ec7624b4b87c2131259fce771db239544308ef8967b0f441e691c896732cf459c849915152cee33a93f0964311d48204ad18b22166482f4aa7976e2b440958aa6963f38a40088e8c963709b413f4b118e2a1c6c37d4b05a7a606d255bc6c9155f1d0c37d44dfa70a09fa07cd44901f23a0a103c5a307890256219809509be081a551c0812e6d115622a838a95272be44b195b513a523ee47d927c94fb0f849ca44f18b3213c2537cc33179e0bb46514a67977a319c1768c1494af08c4030802e94ab090414396f12616270a26fc4df081529360c28935277d17b659d9699164913662f6848a880f13642034a298826461a509d297229528367b291a5082a467a502c69b2c7d27d6669825a93b344cc74e83cf2225062e4ec82ad03c6062c17e82aa8cb715e432d4649a13a458c87191fb23d2177432449d5882a10448ed49978b6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe848f59395268a0f241eb8eeb237a013c1f98749010a09cc84f43f39dd646f402794db225a035406d92fb08c243949fd827300550e86007898107e6190406e803d070221246bd87a10b16209c3a4844d008e11941d091bd07ae0f1248ac00f0826103c8cf8f8f122a29f48fc4915801e103c48a92071de2384c0aa91330566262c96986e30f4e21bc157890d21d5384e007840f233e104c7c7857f14521ae46e191c294530f249ca4915801e103c80d8ef1029a481c007840f08263e3c48a919f008215fc01e8e131c2e176c11d87a90f4e1e0443781030cc219740cf863f0c7a1a44059808b214a32144f0cdab10c101bea3d800900dd24560078413081e3e3c371827922d5112606d864327210fb69268827074a0fb4224471781ba5274a86455fa4524fe428c835d2a9d003e007855f1ef610548ef8a290afe2f347bd803b23ca1ac411d87a90ece447c8ec86971ef600ec76c843702aa46bc1eb96e902ee2baa007c55f1ef610548ef8a29001e1c5cb74804326960acc1e483d723ca15d42ad8ed922b646bc37192d3009e1e843d3924d10de5ad48e8966b260e4bfc284846529be0e9238bc55f1ef610548ef8a290e2e2f348ec47178abe3dec803857f1db200e4007814d23ca212448a95570f52003400487810e2e040c15681ab22b5003e0a0855f1ef628a476c800f2dd24d2c1e483d70aea2782007c55f1ef610548ef8a29001e2f361f08d82801f157c7bd841523be3b64803857f006605046f6937125c2479442487b92aae1ea48e8800d001e00243c087170206117c05381ab248a14fc7844717a00e435c06d93a88abf461c0209395247a29f41e483d70aea157c8ec8ed9235e013c5e68717191f05345d34717a3ca477c37091d91bda17ec8038e85033e075c0df81cb0e02456c96987a7021e044c057886f0fd62bb438b865d069a04446474e859bda22c47428118979b46bc02791d91bda2f3480381d9250a590c742c58702c6447a5e6d1d9029a27866e191ae93035544935492b8f562122417c7a710de1ea401e8641105e55c222bc56908ad241e4838bcc864b1b0419246d3830a3a3a1c1c38329d906ee2bf81ba8b3717c42cd4209841224aa07cc4ad01f119ee33d96728ae315c436946c78e861b1a46fc2e90661030e061971881ef260429588de812703dc04942278396042c4f0412f844e04ba4e3c113138d35260c294d886370c6418d4b8fa52a506a56dcadb242126ce0c289b288af15c422b42dd830a0b72189c5811d090bbe1778312939b35544e647b38f661c02369c563171d066e0cd86d32cfd1be617d948b27f51b1e36386f898b30c241ae8e80979b19dc4a6497587ce547a313c5cf12e9135e399872d18b1085610a82170432283a16bc4d705ae3d1c0d58fd08a474a94219441d918a09f420e86271812312452d873b0bf6148cb7f87f5111651ac5bf462786ba0cc40898bcc8a4709d41ae81850c2a533c31394471fea25b4102899d0876250c2198523088130862bf814d2ae92e7e112938f173d0df6175837c936f26dc39d873118f526de60e872d184116e66a484d10ad216e423095a5136d39661f38d82860b3fcc18283e3294e0c161828e588377104c04093470376176c2098c7709ee4d8279dd50b10290c1681088cb20460c141748f1784f60af243bc3cf12890c161828fd68e9b0f443a68877073d232e8108fa51e2e53043d0924d249e3fe41f088cb1ffe3cecbc1955328f93fe681094c10f42493c7d28f17060a3f5c80c815511963cea7d2d021293e0c1612a83049a830dfcbc74945809e00dc5d3823b0eca5e0c4be821d0f421ccca7297428b0f05545d343059f4a0c142c38f170d723fca2c3cfa5060a00dc11e87a1249e161c8118ff311970f5c3ab80a120150c162c9804d006e08f43d087ad04961ea43b3924d1ffe3cec1e7978312fa0ea4aed89450609161e7d2857b0b0e40644658ff28bbf52842ef81350881161e7f9803704761ea43b38587073e0c547eb45878b0e35041e483d1079a0e548108fff002600642cf94732b3a547c33a893d28723f163a284409f8717ac26895ad2576009423085950ab61bcca504dcb809e372ca3e4c3d987a0f9421987192edd3ede7bf84711f0d36662099002854f160cb1685d3054e3562646d0bf234e56cc7f74c4b84820a1ca5e805900ba32325c7c6792115136649284d88e4b4dfc2194717805e14a4492959b189504e609c82de8d5702e4067939302b5083e1f3843a821700149a18fc307ae48b400586ab1f6e0a1c1208725041e00fc9a5855f0e2e46344f5843d11ae023408547178e2e08042a28b8f03b200946cc4fc3807e48fa355cfb70e2e1c849a182590d553ede1438241267e096a7cfd4f921fe43e437090fc9a5734ac137432583120c927bec3d10a9e152ca814f6f8e5a1cec1a44f55849e54fa79dce591bf23ffa0bac22902263aec1868175045200841aa9419262a02c44964f0994e24e5c52949578042255a75dc4bb183d07d60fa90f49d1f065c97946a98d52277a741c8c50b8b17146dc4e81995236e26d0c549199d362e12e827e87f74d1c3d4876d0f42493c01d85db01020fec9b080ad098e4f526c3d5b90905340e1878cba935705ac0b294d4906f054c66948258b024b42365c0352a350c7618e829a863f52eca7e955f28fa0c7ca6e469f87b6) (ReplayFast.packedGroup 6 0x36c32184871bba35ac1bf807f1b95121e1438593009a0014085838f0aea11846b48dd30bba1c3a230c1ad041b10545a041d1800a010459f82871966341c6898d0b19de343c67a804d0c861b841e788f280170db41b78017000a042c1c7855b0556010c0208b3f041a1c8400581d1155a1224243880b2a9a118420f84c70bca32cc6898d0b19ce52fc67745e5806208dc1b6836f002e0014085838f0ab60aac00a855904de4db459f87a710de17946f68d7919f637d22f2c7a1249e042c04080a107fa17946b54c219842042c22348f18b6e23c2610c00500862cfc085820d0402002c0b981d128392f162c083a2967f001408594a691f315fcaba48db8b2625ba085c3c9000a0f8c1f083d70016042c46d827b056623e246dc00507c6545a085c8c5178a00141eb83e107c60f24143824104b60ba4390820d0912002c002836d11f203f4085827f03a232ec9a582490aea156c59f823925fe1e8492689291bfa332c46d978291f30a1c47c8e1b19b6308469c48f999d60a1c2c9823d24d21e843d4924d0ece323c24c87fd198623e46934c8f99d60a1c2c992690d2615ecaba8ce2978b00141f08307292d236e3498ce3128a378210ac2152d06236a59fcdc71bba104c67a49e18a6e07924c8c6952975262e779920507a247ea4c0c3d1100924561b486692ab521e637188788edf104c3b74901882a3da2465cd570add21fe209928e90f30c4443c444989a2114201ac14d006a1122306c5790c5e1a3c43f860c90f354c4ad9476f8bb6020494c876f2f39218643081af035a3d5a430c87922d51d763ae8f528f933ab477786e31dd91e5e0908bc48ebb3e343718f8a8e3b0864a9646918dc615f448045c1a2a61a4c8aa45bf8f6e1f2c32187968a5f0dfc4c8452d8b5e18ca1f9c61d05150bfe17f852c87db0d7413f43ab86121ac21d4c591079616fa1d0c86f11550cd6045800f0eae003c20a83a907420cd42be91c326964d048dc92910c8210548e187a10f4e209c43788ab22a6076c15880112a7a4a0448643a1801e0e843ab8ecc8743105400783a107561d5c8de91c323724d046a343ab87421054007814d0eae470c8dc84d12cfa555c06d80108743003c6df83a087531d5c8e543a18f0a1d5c1f091bc866b1d5c7fd4265a68248f400a80171b39024604889850811022e007808b1e261d5c7b8857f04ca013c71d42658eae3dc49a18f89066a0fac9a596e91c7615641e4803704761e843db924d074a1ff41d4841f0a9a18442048f2b00f64dd4132433588ca119c7c0871d25fd022e00787571ee238ec027808b1f120f843c2923f071e3e547c08015002e15642ad934108124bec7c7841f08ca2124112c7a10f4e493443780b38756153c457408b8afe003c3ab8f711c76013c1e68c8e80e3013c1e683a6801f003c209808b1eca24542bf85db00e23c4cb74934307920f5c7c48f951c763dc402785871e920abc79b86431c7600dcb2887a710de15fc7c485871e920acc4558f5680e32f347c48f951a123434424882f0f421ea47c0924f0f0221040a28e3b029a22dc000800d01b2036c79b845f2cfa119426383fd083e02cc2528071044a1702059c3c9079a202c7b8408b811600c42bf800f122a0e8401f8fef04761e9c43787a10f9649348d38ec1002609e48a4950d232202cc8cc85371b0610f41e483db083e45ec0279555074a0e9c82384650b16117c12990bf057e2272059c57f04761e9494585db2e621b8c3d3886f1b7636dc455865d0c7e18f4348827324a62184842408b8742469c00783a1122a176c1f68fef1d82022c0cf81dd22924b4c37187a90f4e1e943c0886f0fd64a2c081865d069a5cc40a683348117003c1d083ed1fde245476088490f421edc059807b011642145ec830f0f521e0492780050afe0fcc29f853729aa466441788b72322036c85f845f294611f49fd43f38bb6144426394df07f90fb61d0891503b222c40ec8005023205044d5816323323b048858037104a1a5c3d487a70ece1f6c21b82f722f60afc29743a3807a2124a3d875d0f510e8648a857f07420e8c77c83ed272a0f241eb8dc323950fb60a0814d1166232a1d1c00f122a0e841f686b910921e9494587a710de1e8492685fb0afe0fcc02085db13021b8c45597310cba153c31f863d0d22262c0a6849909423b3413987fd07461f2459f498b90921e9c437865d0d221ea43c080010206067c059808b13c2262c66e8cd91b562cfa4f0cddb1bae278484848618c3a21824c5c3cd174d260613c91531d6224c40a68dc28abf15fc417884887db1ae42fd857f122a0e841f98e550bf615fc48a83a107e63fec007804f07da035401b838104e63ebc042949925a50fb648a9345074217ec2bf83f314fa0fb40cf81dd1fca4b4c37187a710de1facb5a834b201e0c3c97d93fb29460aea1f6c915241e155c9a283a10bf615fc1f98ffb079a29f402083ed08ca4fec01b823b01661e8400e924d0ffa094c7d043ed879a013c01b800f25f6403c320846707da1e8411f43f394fa0104b74810b03b24d141eb88b10232058c358855f25f60fcc8dc8ecd222a190401b975687e7260402783f293033a7c34b92fb1aa23b8a1f9c14107922e9a1d0c91514fa010490083a1202a5ba40ec83c907ae22c477591bd0232013c0a09456874329f4900857f001e0e0401e88490f42)) (q (ReplayFast.packedGroup 6 0x4e62d28a3081f33164bb9867312d9015e0148a3116ea256402b971b2d322174445819902ea2c1c9c18b9d0e8231642fd86150c2614b4708405796ea00a402b8b81091e2e4c33a8133091a5dcc5ce9383160e044c119405796ea00a418688c5173228c44ac8c592a6e2e742d28b0680532dd45cc8029173628c4462805701f22a7c09c8b9709ea2e340bf88ff114212442758b83172613e49f3850d173913d65188b9900ae03e454f8b7502fe0dde4748b8282ff25641749536827303e454f805714622dd41118b99005212dc0c68b9d1706181c09c8b8d0176186c31288cf197e0ba419e809b115903e65c18b9b17322dd41788a31028205fc5cb80f90051015e5ba8b99146213d402b814106ee2e5c0bfc17f11fd0dde27a8b9916ea28c40148b8301f323a407c4057953e2e6427a802917361ccc1838b7514622c1c02b8377173a16968028b8286ef23141bb8357172d0dde51888d30fee217c9a484fb1705015e5ba8b0716de5b3c2d28b9d00ae2e5c3ec8b8280af015c1bb930c8b4b28c446987f70f2206e45c1437781fa13ac1bb44f5960e00a44628b75173628c417482f105da2a7c5b288f70c9e2e5c9c18b9d06ba0e6cb67935309d61c021cdd6190ca64a8209cc435005103e621a8b8c80532e6c5188b8101f22e3405d8029153e170c5cc402980522e6c5c08b97093613d2014c0f917362e045c68b9900520e6c1749229172503e65cd8b810272128454f84951726126c5cb8b8301f228c45ba8b990b6e48a417488d30fea222c3198259001d03e6099822d084e10ac07c821082732e045cd8139172e13d65cc85b714621cd4a2088630ff22174445885b113e2dd4b8a96990d3a18cc2d28a9f067a17ec3718b65173a553c950819990d25b3a0cbcb7516de5b3c1a0818d173904e65cc8b7514622e045cd873312b22f8c4cb8a9f05d20bb41168b65026248a4b3d87b5160e0454086898513f6065c1268139129e0eec146829d0562330c5b787d3026a2e720cbc17d022a256407e8b071462065c0cc96cf172a1f5c27a8b8297732ee45734a8f97ae2a0a383c57f0e0e08ea4c9ca8f167108f611e899296af3e4c1e88f8a95bf2d5c54b402996ea2e645c68029146116e6a60803715bd001600285b88cc700143314cef800a3f0a675c005255d1aa600286a8854f0014153445d800a11724d5c005135511fe002847e93bf00144ef4ce7800a361a5ddc0051775081e002820688f3001423c4163800a058a549c00515252c860028b20931300144c440c7800a031a40cc005103122e600288b899c700148644cdf800a358266dc0051d11271e00289c69837001460d4c73800a31ca66cc0052b3d0576002815c839300140e444d3800a134a66ac00525692bee0028afa95b7001456d4b47800a2d1a546c0051519332e00294c699870014a9548bd800a22f265bc005282132ce0029438991f0014a384c21800a48422f9c0050be52f860029040838b00140e245ef800a17ba293c0050a4d2f4e00292c4976700145e946f1800a1bc237ac0050de92cfe0028e0695d700147d946a5800a1a924f9c00513e527a600289e88a53001429445a3800a168a26dc00509b51656002859493a700144e94167800a059a4e8c00513a1273e00289ce939700144e54089800a02224e2c0051389270e00289c2937b00144de49bb800a26ea49ec005127926a600289a88e4f00143934211800a0842555d3df15ce125c6444aa7800a413a1becaa7189230245d9837d1599246e00281bf259a072c2944919800a277c13748f3843a4e622e1c61b0b8523a6111861b01762f8446948ad822636ca385ce310b6e1c2a3f4c28d2be91f9e11687b48e430c241a78e4284cf109ca8e40ff81b606ac07f4003862215fc37385dd06961f9c3f587b70f4e099c001823a8cbb00f43f445e59fb217943438fe48bcb3f642f28fe71c8e19747f188ad1e0a4d1c0dd87a10e423f7492687571fb61ad635a955e915b19747f18e47006e17947f3857f1fb208f43d087a50e42493494592670ab20c14370925b1fba1d5c9598da71fb5197672380371fb21974782823d0e424e5232ecfd91c8e17947f393470f42493492787211b0602847f0865d1fb91c863d188730f521d9c3d0924d1c8e00dc2f28fe70afe3f641f083d71fc21b6c7ed470faada1e8236dd47d2a0a1264a5d465d8eae09947ed978d1fbd1796462936d1fb112260c2874122ea32a49ee8548890f190406e955886af0d5c55b4461982a30cc3038c2e86df29dc539860714c50db6955827e850f0a1ca908aab05da2b0a143d4fb15d508ce1149582844b003c8d2420191d21e9c437869503a31b8432e410b8d2a0c12002cb3f000a545a005c8ad12350016005810b247e0012005cc21060e002c1b7800502160e3c2ad80430082080418484c3216e119408580050f0a4db402180410a6e10ec20f81d108e237ec7008cfd08c234ba0e8c36d06de005c002810b071e156c15580150ab209bc2ba936d00862cfc14381d11a7232dc69383051a32347469e8593009a0f3c2ee86da83a30014085936d06da0dbc00b838f0ab60aac0e880150ab209bc018822519aa118466f4225800a042c9b68b3f050e013424382331bb238544c982251c35121e1438d6d1bc224642364233800a042c9b684871ab635fc6c286e10465121e002810b26da) (q (ReplayFast.packedGroup 6 0xe3c91f88491bde156c66480170f421ea497d924d1082557c34e84710b86189634983d109450fde29683bb0a1a0efc1fb8de52ea220c43d596e9109234b21fbc52d0a1a0efc3ab86250a3e529c3c28dff07ee3332312c80710061eac416975110925ba4698452d877636a41ca850d077e14b420a8db50c4a36b4268864f2cfa35ca327c3bf0a1a0e541dd8da90a5a18946d684151b6a4d1c3d3886f09a214744868607192514b62968dad0c4b5d4467688308a5b14b46da974f0acf33b4429452d8a3a13442b3852d188e36c42138da5079a33021ddc3bb0729170e2908db12dd2099469a8de90e1e21222d2c5210a3e2862281c521268e1e84926924f0efa37ac3ab86871baa385caaf8cd687ef51f46e64395878216947078dc10a1a147c28d85c31bbe1d5c6f983951c3214dc644878508e2380a1cac08107820efc290851d0822140c1fb8d3f1022010c41683952ea2156cbac45c38782170c70e85211b5e3382281c0810a42147428145c38782169470794a91b81140e20897470a0516961e085a519c10f2e28f851b07961a4c5428d4e8b4b0f046e085a51bbe0efc290851f0a360f3402783a5100620fc25184a50d26053470e94ab1a7d16961e08dc10eae37cc67083c11b8214342d283d1294e38722d2c08107820efc290851d0a3e146c1c785750b0a387434984a3107620fc92788752ea60ff2286c3c10a1a37041e483c1077e0f5c1f183e11bbe38742e18e0e8a1b0f241df85210a3e146c31283d707c60f842d2850d0c9e1a4c251883b107a4934927884d1a9e1df436a869c8c9f148428f8ddb19ba013c1d28807100620043d5884f101e1df432786d5882a5d3a286c5210a3e1b5440187230a1a376a391c51f0a361a4c6a784a32e9a373236ac51f0a3620b441f975109461a4c6ff45a59ba21694704469d9b9209946ea464f8c9e530470b464f84ca53046f74625877e15f41e485210a3e18941ee8cc11b4a013c1d288070f564a42312cdbb19820efca6083c90a3e146c3d087a9249a21046a78da507b636c434984a28b87353c2bc8693249a21c41d445a599a2530c6a745678a3a146c268853718d914b62908c5a8a1b0e940278cdc8a07147428d84110a05138e1ed847104cd0f06462827d26da33cc1df84e3118a4db447587a1104e00ec13a9751078233bc6d644f58b0220ba271c8c504fa0efc9b68db504f6138c6cb81b119e5138e6cb851d0a361b9428288530f5623ac67944958f56214a1e0cd5f1b520f04937449389561d1439143bf89260efc712936d1b89124e1df88c51c490f069399744877f371467280370afe0efc68a9279267e3884290924d2abe1ae46f143bf877e1a1c71043bf99ca1484a6087a1249a493caaf877d1bc61d5c6fb43bb8a421df4676881486ef12b497293f9045a1d144f98e0c82b301b4479939302b10d5624e848f15c509de162827700d1071602e824d1311065e370890c83173b4c7738ee51c9e38d43b78eaa82af532c22d405782ae14dcb7e8279022602bc058802100ae055c49685370452078c678895f2e0a018a0b8c9cf199610c421d412d84f25e0202bc1570a6e055c25b84ad045204b4102842f00ad04b60ab84b7095a099c2a08113031a08a40b88211176614a40f1812d085a30842718355196d05c60ab8541096e12b40c6818f032205c41df86d5138905c608982030452055c25b8541095a06340c78191196e05c4174826706ee15a40cb8157096e004c91f80790452044c44d818b03890dde0ab84b70a8212b40c6818f032232dc1dd842d0226080c114817105d2004c91f826700420ddc2b986171376071444d8196838b044c0e282ba86ef10b408982030452055c2a084ad031a063c0c881710972156c3ba8301191d065e25b84ad0972065a1b9cc33194223a464342338452008498a89b48333088cb79419798be311460a8c6718ca298c24a899682ff5a9c03a415fa5d6057c1e683cb1d81057ea52917a82af044c183817681f3261421d40578a520f02014ca3100ae2a7c10e802912b203e41748b7505d62d9433b8b990e76055c2d785c70b9a057c5ce8cc70ea224f424686192d2618dc5cb8891032e1fe4b7f415f82ae16bc5cc8a3116ea015c54f80f900520bac5b2872116de1f943fa888b02be18ca0abc02900ae2a7c07c8b7505d62d948ba8b9d0e422dbc1a0815682bf181c5c14157805203e402b8a9f16ea0bac5b2867705d21ab43588745091a5a645cb413980da087442d885d0f0e48bc0af81f711e503e65ba8a3100ae2a7c10e802901f20dcc3f987f70fe21e1c3bb888302721d140bf8b8100da2fdc5c984ab019a2e0c0538b07031a2edc5ce8b9512e22e6209cc057153e2e5c09c8157172504e602b8a9f14622e5c4ff8b81043a03e401489590cea12bc5cc8139173a1d044a893f10e4e16bc46a415789264eba09cc7e3170503e607c87f70eee1fcc3c38a3100ae2a7c10e8b9902722e5c0cb817f170201b4068856703ee026c0ab80fd03562c1c115941882ff04e45cb8b99086a2e341bb8a3082732e6407c87f710be28c402b8a9f043a27fc9a48b8109d62314b718b9d131a2e0a07cc057153e36345cc405780520c345cc8a3100522dd41118057172e1d1470684b909d603e45838175031a2edc0cb8b83173a2e543038efe81f300a425c8b7512b204e45ce82d301f1) (ReplayFast.packedGroup 6 0x31da0abd47b0f5200244634105817e0f241f183d707c2041489d40e981d20f241f183d707c244ec75180bf020b44c40a685b9223103a67518687227603a4898923f1a8e1e1400b855b298244a497d87a108ca11c4926947d223103a6343913b26da44f405f848d07a205340bb86b1159a2b543c2912904ca4e5451c84131e9902fe05f8f171fa902fe08280bf293e3c0a05fcfd30aee02fc7e38e45298203a43d0924f01423f2c13287851f9904163438fc6817f3f1c3638fd5020a3c0c7e8815703763f2c3ab8fc9268e1e8492680bf1fa61ad472240bf8d8e3f540828f031fa2055c0dd8fcb0eae3f241bf93470f421eb4926857f04ae5c3c7cc80171c8a02fc2cc8fbf05225b8403894a91f9d0a4615f87b70bba52143ce830f052218ec1558fb08d8f4db40abce451f8e0f8c7e9857b01d30f241f183d707c23f4c7e48fcf01d22512082cfc7272a04147e5933f1fa63f441eb83e11c8a05dc7e48fcf02ae0c143588693105a51f423293e31faa103c37089eb0d8e31f20abd33f1fa60f5c7e483e11f9e3914416978d28fa3f342328156905b4cfc7e994c31c8904169ca87571f924cfc7e983c91c8a013c082841f298621523c6c0210aae15847aa42d785ae2d02337c2e9275d0576593815d08df0c3425c83f1087505763a2830d1c1a12e435f846f11ca17dc0ae89f088df10d459a8a23168a2c0c0168b0f0e76088c5a1866f02561e34b7f8bd70fee11bc3bb83d10ec11e3618694cf097208b40bb811512ae229cb62446f8fe61fdc3fa88330eee222c2378761079e1e32415cb3f19d520963a193889023231413f480f8af20e8a406c693007a212493487a70a9e21bc43e4807970e2c0c9438b728d4b26fc352832d04b5200e0ec8cdb2c8a16b2400d1a507a23b0a3ffc7190cea081a3eccb4d18891f5e39389630be51ec60a580dd225e41d4a4793468f2b44bc89584151e891e0e0a687b08eab1e9c2a987548eeb1b84373914c8edf00dcb514595807a1dba26ecadb1842165451e847309b91dbe42487a90f021e84413951b24d613dc93841c580b207123b1c03f01de1c0cb4d475b9c6e3b5477681bb1dd11c8e11689fa835f3a9475f81af1c911b667f68ff1082a3c1a36ac42d2cad1a762a1822e8c9f104420a8eda8c4b1234aeb45c3891a5b54a0e45a5803e27422b3c0b9173d0016002891480fb001403e452d800a56c218dc0050635148600292408a3f00149e3451d800a32c228dc00524a514360028bfc8a0b00143b144a7800a51a2252c0052795128e00293e8889700143ca41f9800a07e2224c0050eb50ff6002886c87ef001443543f5800a219a171c23505c50f2e1848db88783063426243bf83ae061448d402385d6008a1cac8c508810dde33a83768713120c1c4848483c314240c8822b03c105be52e80a7166d02ce070853d0e4d0016290851d077e0e5400280b302de33a43438d0d196a53043d087a9249a209c420955f19ee0f5c91f838f0026155c1e2926b19fe11c41fa8d0482df02cc1ca8cb5072a02cc00294ab1a1a0efc1e08d110afa4d0cb748d0507920f5c3498cf70752492c1fb40b3800a29f40598005267e01041df923f07ae112c1e583fd02dd0f2e69d83cb1a510ff6224814d1bb60ff442194c0889714847048cd11b5e3742224c51f0a3605341e6844b07ed0ff628f851b0d26129a1fac51f0a361892059c005267e02cc92696e907920f5c1fa975f19b90fd600280b3249a5ba4020923d0aea0f5c1e49343267e0efc1fb83f51bb50fde290851f2e810fd628f851b1a9e374434992d10f52210425143bb87ae5ba2059c7a1000a4cfc02083bf2dd248f41eb857501664b440b741dd8d260ea20b7ccdd07963312059c0050f424d0c99f8cd129823822002c005072a0f041df851d0a3633cc6e08db50dc205bc6d480b30f42212c282819f0ad6212469240b3872a33cc1df83c11b8200146da816f1b521b8428e851b03ba14140cf856b1a4a02cc495889883bb214444b80b3877e49341e08dc1000a36d40b78da90dc23304290851d0a3602cc6d28427190231fc3638c868167148428f804f016505be20783f4800b05bc1fb94bd077e14346d880051a4a0f046e085210a3a147c28d88490f421ea49278781108233040a688b7094a00341e883cd1b76369436c8da90bb60ff2002c1dd02de0f046e083f7077e148428e8005250633046d4807b0bb60eec1fe41dd877e0f046e08dad0c825d44413889303ba22ac6cb41dd87ee077469283bf1b5a5d44415880f04e2357cba28d231b5107761df850d1b5a5d4441887831b62037445b8cc082df0efc1e08dc10afa0fdc28e81d903ba34946cb86e302de36b44bc926a82df0efc1fb81dd1b2e076469283c11b82067c0b78d5f10f235cc05880af030a071c0e9800501f636a40179745189614a44068d4d1b4a1ffc2d2416f8dc6148428e803d047e56043d087a90f4e36b4927878110de112408388ab1b5200340b7450d87ee140c69283bf0a3a14343d0924f104e49ac6d680051b525d141398d5e8a1b21241df4503807e07644d58c70892b109c36c8407087214fc29443f7872a33ca1ddd27310490e561fb852d07760e5428683bf0b865ba424a8d370ace1b5224ac3bf072a0eec296850d07ee170c2818395077e1b5424a88488b87148428f851b09d65ba41328d2d294e)))) (q (q (ReplayFast.packedGroup 6 0x202c41693ad119a206227bc4f718c120668418d21230919ee62c835d1031166e15b827f2766166c152894280d71d4403582570b8e17342e882e92bb2433422f8af12b8a082c35386770032005410787b108661c6c33d894280d719dc174806b0d59214e1388d1e909f2b045288c171812087405c812102b121366078a4f1826181c39694e28fff181ca71406b80861d4453f87450e821ca4174825b049e0afc2468685007e03f40188019002a004c75d844101ee23142c492cd0e42146403587d7067a533c15b8811283e226a035c06b05e91f5eb4c83790fee1fd44458c6305521ffc3eb8b5a8fff1e444d09327148d1f5e5ac87af161113e627c8af68ea30ba400c87d718b21d44309861512b91f5e0098019002a4b34965821505d2005c35885af0ba210ec22086bf114e1d14a2784930fae26fc3ff8c2107fe145c40f81fb0052437c7de86d10f122f5c60a8b2b280e30ca425cbdb15660bac5d248438e8a368a41fd67112d9206604c8a4c8faf1d142e689a68f6310a43eb45c586ba17122cec7510e820d7438c859d0c991e5633b895a879706c45a043b999520f2a017c925005e26141dc8d7d08651de61e88bb08ddb1cb430386ec8def1a6caf546f3829a0f4440746ef87a2279a0e6c47124f61354a3b8563039a51d402d8b3f18351b2e34a95ea8897112c3e282888b47079c98c8b4087ef07f4105922519d5026604c816f0dee061437988df04fa184c30a83f71b06269c9b682a710b2244c50580a72a310fde30a861302de026437b81850de6280c6c189a681331bdc37986ef07ee0264153825b2ce226bc326441d8c661de4ad543f78de61bbc6c889bf1cb21afa162c5d11b2105be46285a3083a0fdc37b8185058a4bbc220853704fa314c0b78fe88c5b1314a0e839087ef23141fb45d3825e14d459643f78de61bbc4de858307ee174a2d1c6f30dde0f2431685a30b06272a2d1c5a30a6e24122d1c62d07920e442d1936d27a1168e22086ef0dee1bcc2d1864d0a7e1b2c37986ef168d1b2e240867902f22ab2316c6f7030a0b141e486f30dde160c4de83f788821bdc0c285370d7e20621c8ce9b072244b434391068723363c421912f07221b2c317862d220e0f5c88887951e8a00cc2c8804f06fe15dca6095db2f0637e43d080c901964934a3e8667024201f445283f7284a1764af047958722441c1eb9111009e0dfc421912f1b1e026c1399075006e5304aed8df90bba1e8410e924d2e7e557ca3e80bb02421292365d10707220f5c4be91108723210c897884120620e4436583cf107e4444883911b2e56499c20f8f450efa00cc79d46cb9096441c421912f0b5e0e449338f450f2a104c88d91310f621b2a425c8410722441c9338f4503d2296c0bb80c918122dfc6248acd07e64b046c648439536441a420c5af2a2120fe1e791110eae441a365d13107224d2c13280bf0d9644923d8d12d1d361d5c888804f06fe17ec01983910dc61b8487b912b04e24d2c13280bf224a1ec46fc40b3886a02ca0e6c3df2b8907060e081cd042120f664f8c2f05d2573c1788ae90f1a20f464c88f72a3e095c98f829d17f60a34656805716a21f9c15887d3108120f6ae78c9f185e0bc4574813105d229cc1118737107a322cb0486812bb22fec0148241017220fa420d54f194120feb3d8b51067e0604b7f88c90fde1c24251483d993e124461782f115d2573c09882e92cf62d4441e883b067a5a6241ec29d17f60cfcb4c483b85d20ada41ac435190520ce2e88932902b1de4479480b93a6272a3d5cb89174228cc58581b916e11c3e39b87311955197605394070a5a06045f445b996f628bc5bc8b7d16e62c045b58733014e4dca2cac99315be2ce223bcdf1109111167a38f430b2a3d321ecc3d9224d10b60079204810f021c93043d99faa16e489e41c987b24e540e4853707b211020e4c3d926da0722148c5410e4d07261ec96e9085a0724222847723ee16047c19011035a1d5c14891d288ef0f643c24445885a07241ec878523e110b61ec847118dd07260e4865c878b1b8491d41c987b24e543c294a91016107c1c78557247e004c1e284710e1e11dcae296e9241a12343ab842f085a072441984450f5647447699001239e2c64a60444590663e042228fb6839314dc37881c88f571df440a87ab1e762124807465d87b20e3c2ab923f00260f14238880b083e52a43c293950cba1c3e8fa8f851dce53043ab87a12ada475232ec3d9272a1e141c78557247e004c1e284711016107c32e8f510eae4d1c38791568cbb0f649ca87852dd20e3c2ab923f00260f14238880b083e15d4371865d1e1a48ec3ab90008cbb0f649ca87852dd20e3c2ab923f00260f14238920d047e1e8492785750eae197405088351b063dfa32ec6e31eee06ac32e830f1076473c29b8447057920ee2fd84eb082a1c04aef4835807a20d2222cf851e1a38d4370820129823d0c22287a71ea221bc48682ad1e6520ce419840f082a1d5c7bb48339efe104c3ab91ce90632f9c4f54649a3f647f42be8648905f2ae49d58626905b48c44e9436986d20d941b38ba289f313e457341058ade04145d846c78afe31da2dcc59522690416349800f285d03a675182bd020a03a4a53913a81d304140749137017e15ec2dc91190d6b53043d0924d0d6916e63ab912304f23d340d682918822) (ReplayFast.packedGroup 6 0x61440183e10b12043c1e482af091a06fc04d80fd05d202bc5f28bef13ba011c173817b0cca1f343ba8ec28ccb2e9c3b2865d843a00a43cb86aa85cf486c173437381f2044c18484c1098610d40c682e918d20dcc53b4079a7c601e207cc1d7030a06fc0e5803f12f6084432e810f01f11976254810f039606fc0eb818512f6084401f8682846709c415e41d585560aea0b9c113045205cc11980b103a9194e2d695c888130fa49da84088c9b4b744e145e7a85e179c1c8464b87c2405a2bcc6430a5d0e6e1cd92a08607104c36342c586060b120aec05702b90ed6089890a827704ec1da447d8af2264222bc67908ad03d607a847c8c331cec387456f841615ba2b8c55b0ae10c06180878c8c131dec6f34479978611021fdc41307f5031ea3780c688bb0d3c6a4445586fe372a118c3db08b908161188478832b065422a4095840a02522dcc35d1d0516ce5c58c5c8b37338c553458b807e26aa23fc64b08fd15be0fe8b208adb20b432889d285bf0a7416f447d88fa4604b8945558aaa09e413e916c8aab3d5c13d8f928a4b1f0c96d450d8f5e2484442809b257e4e7c13f439b8cfe0e6a27bc02901722054a3544f389e62d52258cb4109ee31a221cc88f2471101e95f884687670d74b388cc70cfe194a193c14d017d0c8688a869322310b8634382e107c21ac2170c441247e005c1c7855b294e1d1435686772dd25812070c4270872101c070853f0a7a14a4575417181720546481971b0b5e054442b41618172088c39d96ff17ae1fbc2d78151a57e054412d406b8c3a1dc43bb92bf111e01ac1f941118ba22044603825a80d7090446c4019808600fc61b806b0032005400992cb050e0584150811082c30ba40b082572bb2004c00c8015259605c403580fd05c20adc2d7883d06ba0cf410a8321064e0bc45eb8a0915064014552432786ba08542dc865d16550c8610a83210b72197459843218e561fdc3c88bd70f550b8612b82e905c2199410a94cf10760d744db8c150e561fbc2c58c79171231f45fa861d094d044600b82e902c2095caec92fb0026006400a92cb02e216bc0358043007e03f414682b107660b94101820b09620c8460e8c6b18f2044456e4321807e01ac0b080130032005496581710962533c286827f04ba2d0410a832726b61fbc3ee832117ea0bc455a450d918a1bfa258c043007e005425888c5155a1432258c043007e00542584327808600fc00a9431064e533c28684b184fe4f0465d9659275a090c258889b0e4e14f421e450d918a0a9c2c182430986185c2aa8948864f50c4021803f002a0c9c46284c322890c9e13f825d19764eb42748a1318322d045288bdd16e6060c3608326876708542d787130e3219fc32681b504ba09d465d83b30a1a16e42928a131829149623487d11639143610a850d059a0bc4591450d94264d6c5a087ef14c64afc3ee92db06422db21d9c82114262d0460a8c7b0fa62fca0b8c34f02c2095c2d7806b007e05c408a82e9042a2804505852501a6182405c80cf0ee21ddc95f888f25b618cc0f9c25d0ad906d613f88112a3d05c60b0825700d60ba400c801500264b2c500891282c304540b0806b0b35058608a81f305d2096c0b8824f00d6010c01f801902c259c441f8589126a15cc557827f05d259c4987827f11be09ac2b783b30d2a08920b0c1f302e20ba412d824100d6010c01f8c3705d2390c10a80fd02c22c7423482cd10421ccc17885b90a1a1874a7188950c0e1f1c5f48b330f2206040da416182c214342d991488a1b2cac27f8c3282c3085407e81610b72143430c8b331442206c3ff46198ce6310c52c80a7177d14366208673165d07ce0b882e904b609040358043007e03f400c801500260cf413d835d25964b341a782b1042a49f4286859b0c3219ec0b0c6ed0e561fdc3f78791257e05840db9327014e07cc51683f314911cae1bc935b0e1d1bb634c8b550e620de43f887f51106222c4cd87af15fd1a665ae82f1152919ee10a85b90cba2ccc5108b31165e02e439588ee8cbb19cc5658c41186a2964090865c8ce730bc37694071481186610a824109d61ef450689ed07d6549c2d985b9109a4dd421a8bdf1652309c3768c248b6716cc5a9869905e22a0c5038a950ffe2a622d9c4ff19460bc4576459b982a319c2c5c2f115b1143628c84c113d62f0463a92d92622305226ec5372a4d05c60358019002a004c965828680d70ba4009806b02e2096c129867309ba14343a286ac89bb004c12d84dd04a5143602182e900d605c43a8859b0026096c129858b0ac2155c6aa964b0d0a00fc00c80150c2e4b2c96680f70c3209c4695867b088212bc4c7840b02d2226c1d88a4b1682238c5709357016a0d140d285b315822ea428688628cf71a148a8844111a212bc4c7461981fa09fc19e834f0b421ca424686850fae254c22083c909de467a2cdc01304b6094c021803f09ba30dc28c44dd8ce601a20b8c5d108821d4435186a70ba217342e385af00d612341748043007e03f400c8017002a004c25c84ab041e14dc3d892cd0cf60854659805302e22be431c84dd299e1864403884f17ae3ef20b8c7510026006400a803f008601ac2e886a70d4612e410785c70b9a1ec496682e90cf632cc0298b4109562b8420f85430a6e00c400b817109ee202c2cd82b126fd202e35385d10b9a)) (q (ReplayFast.packedGroup 6 0x16bc3b987710eee2024422888f0c6611840c68b2b035e13ac2838c2b03060de42668ebd07a6125c2508399185230c4221977686f31c143848636835f063459585fb02b601e413c8c71035d03363b98889019a18cc04d85fb00f10d8664c89ff18a10cee03689a285d707b43c984c91dfd0b8634986ee84532afc3e98ab282bb08a418a815c8453008497781bd06c24efa0dec6c50d8636820aed2ef254d056e53180290172319401382e9182a234c3f792bf07e61fcc3ea94090c3a1cec111830706120bec0ad8ad918ce2ef42e595f5069e0c6c5f8415b982a009c1748a6304460c24633952d0fe61f543f787f70e6e0bec5de830715b20d941c38d62804f00a460a802714c6088c6328aa90fea222c30e873b0c6e298c0138c650c3a30541118aa90fde4afc4208894804f009c56c8c1502b606f43fb87ef0fea217c3bb92bf111630540ae8c630e7a298c05c8c6504521874b8d8fb907e61d84a3586371682028c2bb874c82bb057462288f714ce10d423741bd94c6088c9ad8c6482b70574622802715b230544e0833d03e62d04a67834518d216e41cd8a66804f30540ae8c45118a087c0ad8c630e7a00a401392bf0fde0de4b8a837b18ce0bac5de85c50ce5009e60a815b0282057462280270482364c62d81bd091a23746b183ad0ba20b841f441bd982a056c63193af182a056c0ae8c45118a0bc41758c6706762ef2013cc1502b605040ae8c45118a009c5de95d911ba06f41788c670677171439095df254506f60a0815b2bb22374aa0402782b6318c1759295275e056c631814102ba311424688dd1ac619d463285d1105231a40138a6282b7087c1b2815d188a319439d815b091a06f45de82eb023e0dec3f987f70fde1f5495f83870ba21d144ed92e714c6317ca1f93f3051a00a430e80b925b60cec0fc4387a57e208c08f815d188a319463384990cd257d4a19843518b6186c1fa86b7070e580cac38a62870f0a3406093651b9e0cee12e831b02fa0cec5f841bd82b6123410f814102ba31144198c6704920bc4a9684352bb21fbc62d84070051056e0ae8c45043e0e1c63382f1072254b425487f30fde317c3c387dd0242056c07e81bd177a0af4a92944305720d745a08bf1051a4f6c63441bd8faa06f4afa438782ba31142e884b512660e441758bbc8453057462283b5022608a43da8a6682bb05746328c670b6e3054531822307660ba41c3861d00510ece01489050792057437f80571682319463385b7182a298c111861d0b5a2f5c1c38c69299e0ecc533415d98ca298c60a8905138213dc186815d09720b4c01485ad18d20d7462c859d04ed13de1848ad9182a298c0368c650e7619e45a0802909ee4ab42d685fb0b5e4e34634467994c601b46328c150e7624144e0818d18d219e49e68bbd08d62fc43f287f70eee1d8401446798612298c0368c15120a319424b8c5f0ff616bc95680288ce71c84aef46058c0a00a2336c28d056d188604780970865170696e86f48b2b21642ca83908aeb044c0bb44538d1a163c93441578afe05340ab9650853f231415340b1816202bc14f4337985a2b9c1788c9a850f29d450a82f114a5054614390d300420ba4a9b815108a61704ae7415198620a1c869802105d254dc22995cf066e29bc9d0885d11160ba401480b90c3a054434d9238866f434cae78c310e6a0ba41ae80290c4202e430e815101360cdc34d88110aea18da310d0d3005202e417486208cbb434c01480b905d2299c32e947f0cda1886ae787390c4119b614390d300420ba4053953708a5197653395cf050e434c02b8453014e085c01480b905d2033c03587330e7630c2324c0b900d64e8a2e0d38314de0d742e0809b00521cec05c862180d63ee22e0c73b044600a405c8161027601ac42e8fb9036214ca2d6c34502c115d6bb88884848f4afc1238288863b0d3c60240e381c60c72290c1810d7a148227cc57f2d7913ce34c8b2e89e35a1c279440d830a103223dc9eb0721022e0458f9288d70d4414e9633242a300a22ac25912a9113637d816f0df910263a086ae862f4b74952872283db4dac0f6936285cf02ec22482e70c36561c31b88c108d61152173c6410afa243c947862110f60fd4413866d089907ce08989868397015c616413b8c3a1f1444592db03e6300207ccaef08a101e69818ebe8007095405781d7030a246c1848003015e01e40eb81d9039600fc17482af01f24e549a593e31542156c139843d030a044c07e810f259a261409d831717c227ac08d864912a6186400593af09f22b6207cc00300f211ec2204003800601e40ec825903961514389944d015e075c0c28113013603f417482fb123603e40af83e9155a2b3c32e8a5c8007076403c81cb0a8a075c139827d04b21c4c394944d015e0614089819f007e026c07e82e905ce10ec1e483d72c2e0abc17d92cd269610242d680470aea13c40019431049208e43d3886f0b821d940cc8665817200a22e0c55d0f9a17047338e8d1d9e24dc77245c1801e103c373865b1db9000e32485c11d0e3bb40018e728b830ba433244f185d213c461f85c10cca3ab22e0c4ef0b821a4c4a28eb489e340e48a9916f22da456c8b084f122d50dce3498bce85cf00fc21a923e81f3075c0c2803f1236585a03cc079061203e408984c307ce0dcc0ec81d7098200fc1398541086a) (q (ReplayFast.packedGroup 6 0x1f540d7811d024506be0348c9f02421fcc3ea87f702662ba41b28ca102520476539806d16a2085c08e82fb035d04a65748a7300da2d4410b811d06ba04a40d7cbcb023e049c0fc4069826619d40d78ca10e8206cc184806906ba31642e380990f6506ce33a85d12e3906be18486d70366124c64c413380da2d44099830d0bee19d42218151194206cc3018c9919260626446837682a30c34204413394e601b45a88217193e1cdc09087f710be04cc1168151193104ce64f81210fee04cc64f873710be3264539806d16a2085c0a8c53309f6056a099c4ad02660c1c0bc412180da1c745a8406d831230bc53981af18a201b40908c99093a1812090cc2f035e3144539806d02a23284398802103e607dc64584970242087c2358bfb0682072c9c3421f835e314424b8c2f14e605446508731279a2f2a0fbc1f30612124a0f9cc2f035e31445398be3193d05460d78c51031a057464c8c9f093630bc9d7969905d2054419e8128835f06bc0c4cae900ae062464c41f18ba202c20d7c029031232640c6815b185e32843988a73043a02e41ad81af03320dec04d87f72572208c64993bd106906260ad8c2f035e4ebc3b48189194106e647e8c98836732843b4815a83131234295818915d2237cae395e906c2174459d418982261234bba88b5193e12446454187862a1132094cc2f00520dac0108a73044602e40c48ae90366327c178952d0fee0cc45a88187025207e20d9c74107720b140de80990df906261808c2f14e6088c17e86d700420e6c41f8bfb18b2327c09887372a5a1fdc3c881f300522d441bc8187067e095c87e936f24ee4f0c275945c830f05f40c095f917f504a664f82f1043e07dc0f8812119165764b048681048200a45fd833f2cda1fbc95f84a30e120a2a093c66514e50446539842102462ba4332811082471fcc3ea87f7068a29cc1118365023a048c5e5866503f2048464596090d020b3c5fd41238fde088c1b2811f0cca112208ec18103062fec649834f133e5df43f48bca822310843f987d50e6e037c08881f10302060cad38bfb19260a3490941118e6e037c21087f70f220d14539822306ca07e408881230256322c08e81b3287a03f44f88c98823b278c051809d2db9044608e812715d2037e0948bca816329cc01480b906d600844f18685053230bc650822301be04443988bfb06f60d0405887f70fde2f2c3bb87dd030e0d6c5a887d303024e749d1828f03f2097c05181272db9061e87d86450af61e8c43985bb0b1e1634253411181be29cc111802105323284398837b0fee1ddc342802901721c841a78bcb02222d441a290fb030e19142bd8ae90f4606e4439902d048a16ea088c72117960d3c06f8a730446008414c8ca10e620dec3f792bf0fe61f543c38029017205d4574818918a20ccc641811119165444a1f4111875a11644bd811083130f245fb83610ff6322a0c3d0fb0c8a1e8c43988f30a8d02c635e834104461cc41bd87ef0cee128ca3281810312061c5a88c9306b602c495c8f3d19321f8c1ac40df94e600a405c822300420ba40d7813116a20a64650834501be4dac7de87ef0cee1c845fd86bd0302128a14cd38d06ba09da06fca73005202e4174813101be2f2c1618bfb04b606e69b587ef257e00a45e582411aaa0a14472825d1916066c09589391925037e53982bf1a66364406f8028826306bc5a882e9193e20f4ae782f105da1cdc5748129826229cc01483791942037c98f82df051a0b4206fcca126d61fbc95f87f70eee1e441a280b904460d944f18241050a0a2c12e87090c3e0ecc1a78bfb0fa606040dc825f094607e434080df191604a49d180a32f1e1d4c43d87cf053255fc2a5860b0dd10ece650936b0fee1e446538bfb070f06e40ad437981725864180822300420d741cd896d17f60cfc0c096ff0fee1fbc3c892bf04b60904142828b04ba1c2413f84a301364f0c27593a4866754446c942d18fa62fea0e5c1cb0cca0b420e5c2e9026259ec0e58b5085a30ba47de8ae905e2327c33b81af0e422d445fd8181067e0b3c650835d2ce21222167c2230d7a1f9425187ee85874dac3f7821906ca1f4c0c082c30891072e39086771a664cb45fd8257051a1f4c0348ca0835f30bc1ad802105d206bc0f98fbc835f0d6c5398029017206bc5fd822300420ba40f98ae911be0bc46508c9f03961f9435e86770fde519425180b10312324c95c8c990fc6056a0d7c35b035d072e19e834506822d445fd81af835e044c0ba94432b9d06be1748e431f7903365298c2f0b5e056c167852b070e033456181cb165610741998460819b0b3c1688c0b070e1a1c0ad8c2f0b5e06bc2468537019a20241ea42cf82b630bc2d78441185a0f9c2e882cf2c820de2167c25902ee044c59582cf00510e1e0ad8c2f0a560b44605806d1586072c59583331866501c014433384b248a4614825705a2302c6178333097214dc61883871146222cb808028870f247432e8301195a25d498b43338a56072c595821702b6029c116817913ee046c61581830a5a00a2168c15b185e16bc1f384351846186c05d8333031a2cac0538217019e1dc440e842305a20fac61593e513ed0cce05d8c2f0c36056c61984610e5a18c491c83331856223c5958bb710461c44b444379920600a20d7c3c9088201b40d7866511e506be3438c2f0282) (ReplayFast.packedGroup 6 0x45240408173013601c2040c1731d6200cc07290fb062a45b46cf85e5036e456c00783810102176c8b7884910ca53249b087a10f52032c064924f05ce1db4b9b83f91a8a060c30d81f9087106de0f385e5036e45ba0f3c5e502e6026c07290fb062a45b48b5886103ce08320dbc0e521f60c548b6826522c2157c8b29247071a351a0b9c0e521f60c548b68f57036e07442f282ed22ca45248b7817304ca157c8b0417381ca43ec7ab81b703a21794176916522de4524758814d11ae2a840b9831522da4e6c8b542ed9eae29f48a441d1800615aa0dbc0e521f60c548b6800f02b5039607282e905790396072807180e2509c8a440e584fa0ba4758803722da15fc11d87a710de03948b59149268645bc5b481d081cf05342f240e580e245b48a4857f04721ea43b381d9007e3ac491f8037079231c435c814129ba454a038cf5701fa45b49a387a10f4a493494580e501ce41f48a4875726861844758915322ca107c0278931074a01c48b784670a9a22a48b0826522d5039e9a387a525161ea43b387a1007645243ab93431d62454c8b2837f009e10dc8b7978f21f654248b5826522c20abc07390b281cb4d1c3d2928b0f521db43d0924f0afe00ec8ad800f037602042ed80e51a8a1df443f860f2e6e085c0c1861b036e1e3c91c42eb95560d549ef42e78096035c3a44247847e091c3d3855307410b7e1b5844a85a3052c0d6848b10910b3e11b864500763d92133c65d04cd0b160a993308587130423d42a7862a096a14cc27b056d0a3e2c084f883d30c3414785d103d10a3e0f484bb0d6107a660f86b1183e16140f48176851706040fc426791da12f41c8425f8e2611cc61042478dc63212070c3c901c2057a122c267113508a62e386b0843f104c76b41f795ca120c93684850cfa080c4e141f385320d740c241f18d0e05a20f6c677289d072e5568390837305940b589df038a251a075c1192cd603ac26041b38aee495464241af8bba16fa0ced3ad0e4d05ce53e817283370cbc19582b68313165c28d41878d2e05f60aa82f682df0ae416c960482d33cfc1e4813f02d248740708d8314c905a68878e9300660f2409f816f0b060a9c13d827502fa185cb4090f520e629942ea89610476110421d87a10a7e31cc29e842f0f6e16fc33b92ed215a0c3c57d413fa9a62314a6992230bd610ec0c38d7108821d0c2148021177626f4364858302d2005412b827b027e0af432882b72a7e5a6a0c3d2231d26442c21d94c3030d05f6887827d1e7e09ec87a88c504ea41cc0c487a90eda05f478b87a710de360c21d84412212488c214842b0a861504bb289a915b644120c4c8eb221d061e20f84272abe44020bec03b2ae6360c884407d80fa223a0bac57b12ee153c32f416984f6177a0aec45f056d0546270844082771cec324413384522b5a098d2631acd04ae2e8844082530d6c13f41278172247c0cc82470fdd048e01b94cd12d5048627884b0823b286c53d849f1501037e59f810d033902c630e87330c6d01b60288e98804701b4011815d076a037a011c02317f200b46168a71193a04843f240858c0e056a036cc2d14e2008c5fc8b4f005a1e6c0368c9d0fee1e441c3406d985a00b40118bf914e22d3c3cd87f70f220604a2c874102b6517427596d106ba1f82011c02300da021464e86c906a6231467c408594e230b40168b4f26d61fd444587f111061fbc95f87f710461fb43bb8791200a0d1436b830f0e76088c1b2834f0162066c64881690a26060c0f6879313ae0bac1ba86bb20f61bac04280dd01460b9c3ac406d80da0504616802d023a327409181218242056a091c1411b1a1c845dc41218fea222c3d78028823b0d4446f87410d92061c67c40df86120cc2058c25d25b600a2036c023005a00a45738c2d0e7605d45a78a71069e0c2c2dc8c9d2bba4dac9bd87f500d3026c09d4023805a30b439d8a710042313c01480b906120d3c3908bc900462b9c0ba8b4f0b5a32743a086c907720a6418e89bd12d900b6617806d16a201a41748131016200b464581511942132c0a88ca10bee110c33a806d16a2217c3f68793192606240368b5127423262058c069026229cc0e58fbc805b01a40988a73005a326439e80b10fee217c06f812318a1037e2479440816301a409882e900da2d4453980212dfe4dac19f8ca117f6316414c8613063a1522016c06902620d94539806d16a2085c01684b9179604ac09382d301be07e43fb80b08223173435840b180d204c4174806d16a202c49b5859d1941037e034813105d201b45a8802102fa06045fd86d10a9202c2034ca7300d2322c0948c9f02421fdc42f81110cca037a088cc99092206e206fc129193e04843f987d50fee01a4645811d06ca29cc0368b51042e037cb648c5111ee2f2c09593f303f20a340c0818317f6484c64940df8252327c39b81210fe6227c0348c8b0cce1a842d787d5023a01b45a883070222037c65093f306ba19b2094c11d00d2322c186812318a202c42e685c70252326411684b90b820e3c5324129891e4eba091c30d03e1047608e8c9f0612047464f802102461d041ae81bd0899048e036811d193e2ba40348c8b16a229cc65084210fe61e1c5fb81f118a10476574836500da2d4409087f30fee1f5408e812902463282034c36500da2d440998ae900d2327c09087f30fee))))) (q (q (q (ReplayFast.packedGroup 6 0x6ae3438e9280db3a4c13881e704e638ac10c8043017e06ac1818e97043e3a74132806c843f13ac20a85a2843338ac0f3857f1d46077474b85db082603920eece930eae3a549a387a310e615fc751821903ba0e4210cd2471d25078e13280a11d2d060e2098aa282f30f241f0880d072100e60d6803929110436264815e81eb1df475c40df81be38e4719840f1c79037e327821f1315030e007808b085a10448f140a5860e009a04ac4dd02bd015e23d8224804f030c29b80c30972015c12180270b06547c6b895231c3e1d0c37e83010d9252c2013c0c300ae009c25384b9045a025425c865c812b059404a82431c86246413f40958562095c98f40578186129c08a80a500ae0adc13f802104b5015e04a80c30972009c052865d2c325ba402b865d1c860a9c1278341073a056c62a8b3709fe451a052c0c30972009c07a922900ae09ecb7485890562043408a83450cba4c7c1a78cd308760de41da83ff0806037a04ac0c3094e5ba491480a5012a4d740ad82452a4d025605280c3094e059408681152dd248a4116805713ea15841c290ed12ce06c42a08b412a4e10ec1bc8629042210cc04a83750b52018a052c0c3094e5ba402b8179014a0e14876896703621504ac786e50f662d52052c0a52dd248a466982a70b1105e605296e904f61622052c0270186129cb748183056205e40f1958f0c86056c1b1835d141a5284052418381ea030cb74922900ae060c10c8cd3054d08661c289670a8208642068788843351441a886fd0241060e06184a72dd2015c0bc838521da259c26e83ca82f348a44fa40f5818648a425c845f021a097c8b9865d004f030c25396e9004d030e08a96e9245208b402b92a502f24b7418b895703063834412938908761c4438a865d0186139409091088187273c07a80c2830708b408a8957099a13ac18b92dd02f25ba491480fd00ae14f421d829f070e27dc240815f0cba056c6298c0b166e2974626871d0432029c0c18b0489031b545e984810de21b2432844018cba57921c3c43b053e08b408a895700ae11bc914851713ea0c5c061964b04b50a7e116811512ae133402b846f2452548c14f9473175e138428b80c308021c6c1c344e180ae11bc9149473045a04544ab831709c20d7458844e1aa464a4c92886210de209fa266d2a5245208b43a284cd0d621afca278671087610cc201833e89b3226c0ad44cd8b82167c2d386b2899702ecad444c989ba3c448768537168206b44b34027827e009a237c013003a51bc116895685a70d740dec3090e823a040de8395118a1bf4249809908de08b425c86b10d7e08a4169833f0b8217ac29144bb8e761012256cac7158a283c54e891115621ce425644b18be222e2256c66b0a6511ae353846a88430d3c21044a9862a09fa0f7c1ef11c112561ee8494868f23141a3425f8e3e097a253c1130b150d7e6bb835e89472314a94431f879e0c7a250c9d30d49127e295856680cb00dc0324159843a056224dc27310a5126636e860c892f0e544b944918b025832247c5c313d5122e0a5947a891315fc9a3875526c1121652e8c4f11fe302a241cec7209a23e48d8447b8ef225fa239cae50909101e2b189c2825f14d409784070ba5026618a809888d71a8c6594345868a1972233c69d0421116632e8390889b117c97f82ba861732f46ac8d71036a0c2c2f489d288973fa4a5b91dc888728ac50292070d2e47e221cc22f0c56084209cc0f72e4e57cc48481391585108655c86d105d9042e08580be883b3eec50a41b3a9824ec40d944098a2e077c28744078446289a202c61d024d06e600791fe804300840dc41bd804206f21fcc0210ca50fd6010856c87d7008450e402f804200ba1f1c021105d0f560108bee87a700849664091804202421dcc0210c4d0ed601087248767008426c43af80424b2a1d2c02119cd0e86010860887370084549438f804248ca1c6c02108090e1e01094048703008466f4379804226121bbc021138d0dd60108cd486cf0084ac5436580422a1a1b0c02126b10d56010852686a700849614351804243721a2c021215d0d06010896c867f00842a443338042257a197c02112b90cae010894c863b00844a1430b8042250217ec02112690bb6010857285cf220497e42959c7e05347c6428b807e1d3a13bc7110ebd09be14a8ca2841b0d9c14541f39e82105488e41ef89da24ba0f3cea503ce2a6c75941e783ce38b40f78eaf082a17ec75a87012acd07be7528bcd1d5a08340f796e90876179475a826f109224c43d0924f03e507be75283d71d4e2f340f38e2d041a07bc03841f383ce38b420f842703e5079e7528a2904ee3ab410680711d6a09bc34985e503ce3a4412a89831cb509de53e8ea484df08344068070841b1a1c75241f38efa3aa20f7c03b0afe08ec3d188731d5a077475a41e79d5a3a9413e81e71d661e8c439857f2dd20f8c1eb80711d4e1a6c1d441e7934a08dc759803b04fa38b20f1d0bf216a0f3c73f419186b608ac0c8850903ca4ff40f141e586b607940f18d750e060eba0c2c185118a0c542fd861d29c65bdc5278a1103de1c343bf9313146e53dc72181f314860d045304185918a0c540c2873b0e5a1ccc60982771821075613780252c860752084c109057906deb21826e82e741bc262413382662a2a072d4b92531020615f8d5480e3) (ReplayFast.packedGroup 6 0x32e4b21827304ea58241c78cbb0212056409e8ad9003257920acc2c702b104f60a08cb90062096ca37964304e609d424680fd027a1ca429c822f0e9e042400c815d2c1232ec180415d84b60904275827304ea09740a082531a561584187843d05de046c5468300827b04f4129964b1a5616a41c9413dac121a040ce410f81720b7a034c5370062360c12d85031022070c0e789e907a6023c4ef810f04d2044c19880692d3e13043a3813d139a52c2087c1c3039e27a4257837705b20ada034c1cf0a06360c40881c30062096c4f483d313be023c04b81130662045c087850f00d20574260837704ee0f92034c20508ea30f2018c16d0612526c29b8031022e043c18482af02da0c5428184c100d21624110835f0a160c5413f8451087a0eb40ca4221862a143c2b8827f087a4e141d6831d032b0de4219418d935a18643978c3a80d300c408b92468063350c059844704aa0c240b684c1062a2c4486a82af0a0614442b8803100d24d0c2c44069a61e12a2018c0fd09d605b46a180b3092e14440ad82af061213042b88711088e0f2412a83151622435417d8503032a32940188043031a09741ed8357044a25fc0f18069044200b21e2c0b318a90676b2c819c840f1b8c1a441c1a1da096479f411f921212ec08f8c2c80bf482443b91cc80b719740284013897212ac25a87450612081c3a284b5061207046698013003a007ca37805f00b61e5411589b90daa274415b41c1840e51bc02f805b0381081ea398ccf040d0ede1e480a5060e0af21dac3c92dd10e8690091ff1f1247e48ec857d0789058e5298b2b014e00b45298c331846058c561438991361a1c06143718a6e28321aac0c90892050c06b874a84430acc01f811706e20e241d0830906aa08821d0c2b3022e0e2429583092c810e2618a82e9114213ac38092d886e314ac529866f06121072110cb7b153a088417d8b6286ab0c546c5811f86e25c6a034c2e914f22f5407b8355023e0e245c7800b0fee1fd4ae3877700d200a21c4c0f72c8230e45bb85cb0a490d5e50a82e905f60d5c51d88a114690d5e53888a12c824cf21aac39516ce2eb42028bd085df03dc1a39453001630ec1778bac868f03dc50b93af095901b620a806c868302cc22042d79002466a16ad1791d7e27948cf41d79ee65754af5418d8bf216241764067a3263b0c8d28ff100ce46a20b1c21d0995000e00181d7056d05669368515285104d66cd93da818b02e40ac40b381321d0c06280b3026a0b5415986fb0d8a0b5c0c6964302c64f0216ac307016704d4062853f031a02ccb748043086a031c062813501664d2c2ab868704b65ba429b853f11ee1932059c2d506ba026409a80c50a0e1d0c0c680b32a9e0294b2185f285ab0b5c04c81350e86063416a9643014a23dc1ae86510df50b5604c8135018a14dc29f818d250a078416a8301abca056a16bc09906ad0b5600c835d0e9d07860f083ae813304d406288c5014a026205dc0bb2bb507fe7138e4d0826395a0fed47d0ffa41a20f1c57b046e1ea43b38ba71bf205fcb548413090504fe0f380710246078a09ac18d018a141c09a813f06ba0c5455b87430df61b0c3628b11057614fc0fe827f11620bec4e841fd83aa18ac91382d5042104fe183813586ba0af2078d67d24fa273c461845a81670314180954f016503161ae870106ba06f43a1818d062a03143098615026a03c436684a308160094443813f271215141c48aad2c8607f45c2838d0b2904fe3a1813506ba184c078840b002a2674062843b08561b349b68315037a06342a1882b027e07fc261955d0cb907fe09a80f108a20d744ce92f309461854062843b05ae0c7430983150e8623ec328835481e318541ae80c508760b5c18e8135062a06f43a183cb068210cc1d081ff041615141da84c3068e221c078967d05750ed61da89fc86831b2438c835d018a10ec16b8341037a10bc1db83ff081a150c2618663076a0aea206c74306ba031418a81bd2712100e556845887ff0d74062843b05ae0d041db85ab062a06f43a1936f05ca130cb4643a1879618541ae82d706821d0c1d0824f0d920d7418a865087970d743a186fc85af0d743a18838826b0d7409a413f827e0b5a1dad30d01490e1e53a802d06ba0d6c6518c31200a2d4a11fd29d047d0dd61f988952c3902eeaf5955f28fa53f405d8667246e5bd4067403d8dc200f423b85530e0d0d8e37386e51df50d46320831e868b29dc0168c33269a321a0f0c013003a255a034c069274504b609681e086074304aa19192860310a495d850708790bf60268980854f16442bb94c112fa53443d0429f8172087428e429581964fba0b1c1631165097e17e85f905d9091611593f4816f02e405b95ae82cf059c233421f924641220f9c14d052a38d427a884883b7076c0f99134843335d41ea41e39bf240d20eecf0f1b32405a0edc4eb03e63d0420891208357076c59f853b105505e6097857501ed01b6370848880a33a4c0288a9b1d41014674980511c5629f41c881ab1d3e3a8c349827903ce1b8c5e7854f272a0f24277405183563a7c2bf8e93268e1e843d1924f10e601449238ea303ba0e4474b869301420ea41eb8e9480a34d1c3d4876d03563a7c0368e6b1d26010c05f80511d3a105401c405183563a7c7498043017e4d1c3d0924f1d4601440bc81e31d31)) (q (ReplayFast.packedGroup 6 0x66c2a089ae830f03bc0a8d643276503ae66796950e8a51bc25040b580de000413f8093028a096c11789c3038a158ca58819b04d226bc11a80b501d61c043a340b5837a0aa400c8519221101be0378145000202d472185af02a202cc0f6818703eb23146ac951e830f0c5c059814f163a0a2c059882108d200a413f825d0fa1054672182570b5e0afc0148395025e05ec11c87a70fb605440a08cad2a9e1e2487a82f317ae00b20a8c0b504ae0a2c1ca8e43005209fc65d814f01ae553c58882e50416054206bc0d7059a2c5c55e849d0ba20e720a7c17b04721e9c3ed82bf03ce43d48a28187229902d605a81f5016a02cc721814f032b09f40b9c2750615053e145814a824b04948a3914d229625a4280414b84fe32ec02994cf0e9e006487a40b5891a390c22a825700520e540bd80b5028232b4699954f097a035c1e483df03ce4a6c5d340b588aa239a037c14f028a00a4037831704b60b6c16c800105421d8c7218317042a02cc358825b048202d42fd88c50436597414440b5849e162413f838d261e17d42f887270a7a1362037c14f00520e5409780b502821624358825b05b2093412782bf0002390c150838d02da09b413f809b011a052c0378b1104bd052e53f82390f4e1f6c5b482f721e902d611783950b1204bc0a786b114fe096c16d82d9049a09040a280290002390c1c682390baa1e94945814b02e608d401f827f04ba32ecb2c85f509b21c9c2758729032a085c05a82850f8e2d7c212885f07d2123c2988c570c59085e11782110872135493680190585065658a82d700ae4a620a7c1450542096c16c80290002053c0ca81f5896e009a0cac0011c8603bc04e80b304b60b6c145964303ea065410d88c510224f04b2c85f505210656038819503cd07d6000825b049a390c077809d0e9e02cc12783c3003243d421a821a832b07d4bc1913e829f096c126824f072a162417685d5029e0ebc0b5817381122c6a0a7c3951c861234014814b01ae0b4cb71817301d60a2c408414b83ce00dc1ca828b04fe32ec509914b0e0e3d3c8a083fb27ed051600082bc8217197431641038cba098206ccfed05aa4422037c821163a01bc23440d7904211a40b88b1680030ac400040cf82be196432a972a800309e4000408585b60caa037c0b9019e1ccc03540679b062832000c2ad00ce231403383c90ede0a340bd823b0f521e043b380d900de035c4b580750002095c042400180023e6a042c0d702f61dbc11d87a90ece0f2403a87a710de1e0404280010215036603383e702f61dbc11d8067079203640a283db020605ec11d87a310e61ea43b387a1249a44348878f3f2202442c209837f054e0d44aed414580ce1dbc06c817b04761e8c43987a710de1e841e483db020644348878f3f2202442c244817506fe36542c88657122d040e3d3886f0f521d9c18e8fef1c4645ea06cc3c900a23b1476086cb07b63ada05bc30d1e0d019e13d876f02f608ec3d4878100ce05dc19e828d00de035c56c8a1506b602dc10a80290882040c2d7816904a6029c7838f610916051406c852c8207096c04a865900ad01be3b7817b04761ea43c0817700a238bc7248ebd00de053c2278a1481af4b24b5640b786ba0882042c76f233246940ab8fee80df1dbc0bd823b0f421edc3d480511c5e3b0c7248ec51d7a053c34b848915ea0be43e98271290a39ba033c27b00ce0a346c1819500de00b4168815b0c0e0f142204067851a360c0ca806700df3fc436c82330109019e6c1819505a21dbc0bd823b0f4e1f6c3d487810f421edc033815b02d2052c11990c7091601bc08180d901ae085c05384a5016e3c9a186c30d1ed10b468d4910d1ece0b448d0403980724222186c03d1ec506567178ec31d8a01b475f40858ede0c1478381951f51019e13d8067059e1ea43b38a7f010a469c760910b1fde536c0a58e23009a1ee48bd90470b6a4642042c067005a110418680b3010a315218ecd5302170c140858174861b44347f88d531d8508068d4910d1ece3b0c8c4869512ee1534a8041839b0601e2033c2cf0f42493c03391a7234a3d94760910b1fde01b40a5919f0f724644b3e84c709a2060c8c34067859e1e9c3ed80670876360c100842709b1019e73691a9221a3fc4761869500ce052c22082f709c611c429b82bf08c50806130958f1e2208044b343019fe2469447a9048843f087c78d42f1a332159482142ef86d600b462a84d70c3a181c386851f0d7a2f6a144c02d09ae1c34a718a4e84370e7458e846910422fac16640a385e2058450a409dad2a1d1442189d0806713f404e83430065027639c80b906d613f49d080330d163ed442b8181014602741aa821a8067187405c8fa70d1656249a485fd0066215c95f83f30512013497687bb00e90b7e9f693da852b0c3496e81110452108213bc015003a09a43694209860e0e54104936f04ae11e42c441e58e261c440f297112961094e10a8a89151e2a52112cac9152e2bf43e98aba84430ae414682bd2a4a0d3c09942058c0e31520e7c155064d06765e69066832b160411d87a525161ea43b687a10f6e0b9c4f794852912542414a416d875e05da0aec25904ae173c7cf83610cb905668cb86e1233904f6acc802881d751bcb21803104b613ac12e848d02b2094c6aa8d2b0b5203ac1878511027a00641a341598062) (q (ReplayFast.packedGroup 6 0xabc3b7823d0f4e21bc3d0817b0052000414694a3005e016c037863b17fd01be33088ab0dae287c36f93a71041016e3b7823d0f521e043d087ad060a469c8d48ec52096068cb248d6502460a7cb58402f80e2452c8a690772066236c8a1401d891a000400284a904ba0c5417480290037047c016401383ce17940388f4f078e45348198175174e068414f8d64800b00140a28117022600041988013003a006c115805b0b5e01bc01781d904e609f43cf81bf0a8a07942b495230cba057421a8344805f00140a28013003a006c037805b0456045c08980ef033e000495c967d005e0214a5885632a46115c0da88c500f6025c200891306b23cfa042c00504560004052818f04d208d42948364805f100c2e485cf10221aa4017406f845603bc08882290d7e207c3a281c30842274202dc0050456044c000825b0d621d8c6aa92b907d259f432e81f70395006e00e8013000a051408b81130052000407b805b0b5e006c139879f0d9e0efc1b28085005a008c1f8861d05d65a4a00dc1450026007402d8395000a044c0778029000209fc00d808500de17242e7802f264a09b41ee83a480df18b4a0e806e810b27ac161806f9416249c0b880d280b7001408983310002096c358876300dd00760098005028a044c01480011c860a8405481ed032208ac078926d003a095c02d81d913f2535a02dc33103ea552411b87a90ece067c13f8cbb00b6572c12495e5043e0e7c4bf401d84560644078926d022e044c000825b003a09043b1824d010a2f1c13a8333019e0612054c2a1000205147218013000a044c198819f072a006c00e85af04ae11544f5805b03b2535c0df93fd03de04f40ac91fa80b705ec13f8cbb029e2ec402d83b923361754072919c80b7090c9e0807b06b23d8200ec1170002016c12d401b87e21102009c005028a044c07780130036007412b80a9016a0f54b4e84c32966083a05ac005066200040b98005000208ac13f809313c102a60a28013000a006c00e82570226040a00ec00502260cc408b800104b601a43b18d5507ee4864037822b25724bc416e89892cfa52c400e88110ad2156c1d984c280df03bc1ca87470b1209fc049806f033626bc210406f9a36274200dc1130036095c22a8c948037045c089800104b601a43b1824d05ba08ac0374013891a00140a28113066203f40148001016a006c12b85d10d4e1a8c2e385cd07ea035c249801308be02a404d81d904fa1e7c1cd85f3041e10c4113811b018a440c066802d0276437a062cad914c603141be40a98456045c08980a901da108465984b104fd035e095801b800a051405a8117022603bc000825b00d2333cb4a87632432006ca05809c803700041ca858904fe006c00e8251005d006e049801b076102d608b82a1120e19dc05780b504ae1a9c19f82ff0bde09b41a940b5822e000412d884300df0e5402dc58905b60b64195838d015e2c6a017c09308424eca002c005016a05140378001005e4b7402d80d7016608b4914846f03c2117c0858273011a009c2e485cf07c60d9c090851701d5042e11681e1022a042c13483e3004d042e05986512962158c2ad9523036a064c46283670a2e136206bc14500de02d4002802f00b6000496e80d704e61b3c085833907c61c64972826682170e5400092dd0ad60e2c68b88d10e0203ae3c4914681af0e540a2806f016a0014017805b00024b7412b827f01ae0a949f08269077205b421f94b304cd035e1ca92dd000252c4a518cbb0ac6156c1b3851109b10266a6e95752079016e07785d10d7e0a547e289d0805f0514000828b00b602cc0178005016a0514037800101320a94052826b077219741c887d921ea05a4a2540a5816606d46ac827e81330004a5885630ad206dc0da405b828a00041458395005e02d40a2806f000209fc0c382a504d60ee4085402f800a02d40a2806f01de000408881bd0b8e1afc017944f0e8a0cbc4e889b304d63fd40fd8517103d00be0a28001051601bc1ca817b04721e9c43780b50b8e00040de800502221a14014827f01261084a5880d70c76197c8a64005828a00140178395118a009a017c145000a059408a806f000205ac0a080b504ae03bc0bd82390f521d9c04c827301121b3c1d78047014a016c01b807507920edc25e856b005e10fa052c0010ba20fd4259871b0daa11741f594b106f2574a04cc165022a00040b580ef04fe277c4c493b306f20a9413583b9014a10fa002c0b5000200141ca8099032900160a28001051602d40a2806f000209fc0498151000a17242e78421029500160a880b3000202d413f825d00de05ec075848d0052548ca58830f0cba443c0028c550a6e3e7a002d54904721e9c3f585af221a43d40b486e301ca0d2411f85530bae176430c9409179e001451f4151816a03ac12b8103ad3a1312075c0b5000206f42358001028a0a2c05a85cd0b8e051403780ef000209fc049842102a102d612d806f14fe08e43d487671aaa090401480b50d62057c1f4802d0cba18740288391006e0dd43e192bf0faa1fbc075814124fe53744698321182103ae32e821515521e6205ac06f028a000405a8395118a009c1ca825b1aaa090401480eb020606160c2802c816b051400080b5094e0a2a05ac25b028a000413f80b5022a008205ac06f000209fc049814504b6162405a81870842) (ReplayFast.packedGroup 6 0x27400ec3e10881004e13d80010d0e0ab4158833d04f20d3c1ae835b003a1ac400f80130cb9007e0bb80010d0e1ac4147828d00a202fc1c8814d142a089422580e90d26094c1d180a71699004e00e801f0052004c0008687055a0ac40bb86b106b60d7419e843502b600b41c380a302c5004e15682b1003a05dc0148279241a0d6c1ae834f04e20004343825b051e08e43d4876d04820a340098133005a31540988d6f204e187430397a303d604d4a44401384f200740008687055a096c16c82b102ee00a41ad835d069e0a3c11c87a70fb60cf4011967d08be1be49fd8757085e056c01980df01860f44009403389aa0404108402380021a1c12d82d902ee1ac4014828f04721e9c3ed84732b96004a00fc2ad056205dc00086870d6200a41ad835d069e0a3c12d8241051a007c02880bf0722073c50a8225017203a43798689074659e4b7c8af2803f00040148441003e2f9c22f401f80021a1c15686b1056205dc3128337005a05c4143401d85620d741a780010d0e0ab412d801d003e00cc1168022806727f452a85630cc5008e00083e1055a528c000868704b635540f487472d661c6438f85a50659007e1a7801d2946000434382ad04b6355401482b104f248341ad835d051e08e43d4876704820cf4146821500660144011801f010a02fc3438bcd13b203a41ec806d0889008e00080510d0e096c2468029241a0a3c11c87a90ece0904146890507c200b462a80230bda0b7c0524033803a0d3c0008687055a096c0198045091a0d6c1ae834f067a000414683e1026631544258ad3099e17b2019c01d069e000434382ad04b600cc022c65d003f02743a2801f0b4100ce1e4834f003a528c0008687055a096c6aa835b056208bc25f8329040604dc203816e803b1234014835b06ba0d3c0008687055a096c158833d051a093c00e806f028229543f3821300b600b462a85ed008a26546068033149d01be00e80010d0e0ab412d8029056209e4906835b06ba0d3c14782390f521d9c120833d051a0854037808300a202161f08084814b18741ba4085805a315430e84d706ea1f0495f87df0fde0dec5ed93db1649020e19e82ad069e0d741ad806f00020f84a7a406f80021a1c246884300de0f84242802c80df000434388430d0a0afc2468029051e08e43d387db051a0bd4022805b87c20002022cc5500461f4c2f6402f805a297c0b08c10804700b45f68171148500760008687055a096c12782bf091a00a41ad835d051e08e43d387db04820ac419e802f14aa1f9c1098023005a007430e8a751c6229c2011c1410d0a0bdc016802302e2436a017c48d00520d6c1ae834f00021a1c156828f04721e9c3ed833d00270004343825b04820a34009801d14a6289452287d314ed004e15f8012803b00b405c96f902c230c2009c8430d0a008c009969905e9004e0168139004500168218a572331000600282af062a0ba40148001051a0c1c12a82fb04b2004c0cf801d005e001418a82af0ede08f43d387eb02f60ba401480012cba2c5416b86e3069a24fc01688f12da500760028013062a0abc12c82fb04aa0c1c174802900020a3400e802f833e1dbc11e87a710de1ea43c087a10f5a05ec017804500b603dc49f808501661182017c76f03ce179403883c7206645345e2810702ea02e410e85051ac90076009800505f60c1c184831505d200a400083c9078200b45c8861d097624fc1b793128027001418a82af04b20bec12a830705d200a4000828d042a004c00e802f008b1dbc11e87a70fd621bc3d487810f421eb40bd836b005a016c30e80850dc622acb69863f0c7a1ccc1fe87f906f60d241a68a5317562b0c0c0829e803b004c0028307042a0c5412c82af0ede0ba40148001008a0c3c00e40458002004c00282592cba2c5418a82d70dc60f241838215061205ec1748029043602cc01696d30e165162017c76f03ce17948a281572295007611e87a70fd605ecb2e8b1505ae1b8c12396d311e20d22009c005062a0abc12c82fb04aa0ba4014828d003a02cc037802f04ba09cc0098083061e1dbc11e87a70fd61ea43c087a10f5a05ec0168bb500b650241038084802700141578045062a1dbc11e87a710de1ea43c087a10f5a05ec0148001051a029415182692676011c00940a58a56001418a82af0ede08f43d488510002528c65d8537024900be0598005062a0abc3b7823d0f420bec174802900020a3425486cf013600bc041830f0ede08f43d387eb0f521e043d087ad02f600b45da805b1ede02e404286e303320d22041c0b30f1101be00e80b3000a0c54157876f04b208f43d3886f0f521e043d0882705f60c1c184817b05d200a400083c90986020c05282730d9e01bc0168b91015312ec5da406f879201ba052c2a3000a0c54157876f04b208f43d4858905f60ba400080450952024c134842126760ef478881c109ba2c4c1c240838792528c10d806f8bca45342439142803b00141838215062a0abc12c82fb04aa00a4000828d003a09cc22386cf079201bc1878ff50ede08f43d3886f0f521e043d087ad02f6020c02d80850dc65ad428888d1231d02163b78ff1234a0c0476190490346203c6b2829f2add020e3b7823d0f4e21bc3d087ad0f6e05ec0f385e500e2452c8a69077078e40cc0ba8bc517b202e46b280830a3901be04d8005062a)))) (q (q (ReplayFast.packedGroup 6 0x350485440639eea0f3c05d405d862a09540ad805b03921a1c159920d047a1e9c43787a1060e0c2432188af00ba01645e6905280bb190c2c98d7b04e20d6c1ae8059179a07248d6908f07c21a74865896f087646dc21584290b35016e0e4800100223cc41f086b480b30dfc1534047a3fe43bcae8901e808341ac18282fd240500ae1828f8d05fa3c92012c0011e021bcc79a401f862a0acc906823d0f4621cc3d087cb0f5a0a3cab1801e80471a1c80f8f9301b62f34a409204803f0acc12a83151f2e3c54791889d2b6623d41f781232ad655bc347821d0c3a02e418d82711e59007610a801b85060c6a00bc3d7106d00562b283a91cbd004e77e82e11e1d00367d182e1202d00060098001005200741748315055e0954184830705f60054020827300362a84657855b001a021c00b801f048a08ac331401f805a18740c6841d024e590200bc0011b024e540578aa1033e010404d8687051e0f5c031933b04320354151822b28f2063448485e5093e4ba2006c001272a02bc55086cf14fa010404d8029001a005c1b28a6d286202e430c8198802f074c0e380af005214a499d80f3117a0eb41248a6d04de50c4111850d005900360e98001272a0f24657855b0ab2067c3678a7d07ae008c000868715a20a3c11c87a1249a003418782ab0cc60354b059479083e01647fb400d803e08e43d3886f0f421edc00b92df001a51e4801402386da4acc2158662803f428c84b84911f55006e00a82730026007417d86cf000229f418a8687051e08e43d3886f0f421edc15788d7241e5e14458855b00f60aac015830f04ee145c09080170036426400f907b1f5a42a438b90a6804325bc8da401f9cf6390427a8e7080372f6496f900923ce3b6c37991e2802f005c85190972142543483c401797b24b7c8ed4015803a0bec183830904aa0abc18a8029002600042548093002a006cb7188bb00420f241eb801701f659f4abc84e70c2210a42158435045e1d1c23f84da802f085412e920d00021a1c14782390f4e21bc01480f902b6007c061802303c6009400b402189520974000868705d2011a00dc01d002612a412e8315060e0c241748029004202cc00d402180520074184830705f60c5400984a90126097415782e90042077c00d4059aaaa0e9c0278e608043007417d80130952024c1578409005209541848307062a0004343828f04721e9c3f5801500b20f24174851907ae10d429e861119b2016ca51830f0042005c016815b176a18747b7812702c50086016815b004202a40b1405ba70213a42fa81d480b30abc17480130682102402c812d08810166009800104ba1a1c023401b805a006cb2084bb0839011e01680472812297453a8bb50b6e01c2023cb911815011605c80bd015500961478025029a0c14019800f203d00ce3498174804b062c0ff80dd1e1607ca00bc687002e04fa011d20d051e08e43d188730f4e21bc3d487670f022b440ee8f5d037216f430e80210346009401181e2804b062c3e496b48047599c0a1810e804345648b384131ea5005e07381e6802b007400082af002e004c00e84a900020c5400a82fb060e0c2401096e3004618e4b3e83e10d0e0a3c11c87a1249a130c23281c902421e1477091ef28fa46da011c2a5012603e4308856f0856059a010cbcd0001005e5e688ba802b0bec00b8015004a0e5c155401789520bec18a93b32782005c2ac9256803f079c98d818b0b4658340ff401d80022a6c000868704b6007c0288033051e008400e8763241e05041da85572aee2e9a00ec0010d0e096c010801d00660a3c0778043003e0144009827f0126008c13493e12676011c0228141076a2e9a022c68704b6017402c83ab072200a40848c1b1542126c7cf811d2b8e12ecb204021803a0004343803301de010c00f825b00260a7412682db05b20b8c0108be5011a1e7c18b80830f120aa428c90f8804301ec34383ab051e014401b82370f521d9c12d824100520dac13f808504ba32ec1368179071a00840a083b524fe01d405c804b050a1f1c95f81f90fde2e3c6188b690bce112c51c81a508260d62010c39113d62f9c64b401d8002007c343825b002629f413f80330086008408480692432489400e8045131208ac1f0862c803b0004343825b00860084084806914fa489490c805b003a262202dc0010d0e333c3428f9f033e0a3c0218051006e08dc3d3886f04b60a7412682db05c632ec03d936903b60b1c1ac8f4d2d4a3d0a00fc01f0cba00043438013003e016c15e80ef0086096c14e824d05b60b64171806f062e3624042c31704fe277c115810880df010c343825b049a0b8c15f828f04721e9c3ed806f17ca0224046822f02820bdc5b4878901072c4423c406f80861a1c12d824d05c609fc65d808f13be01bc550886909a6110441886870eb610f41eb8be7083e0fe41d08daf03de46ea037c0430d0e096c12682e304fe09b465d82bf051e08e43d387db045e050417b8b690f122c44104405b803e0004343825b0052004c2468a7d04fe00cc02180210e9e01a490c9225008a034c505898902e208ac493404580021a1c53e825b04fe010c010874f00d2093416e822b169500ce00982bc803f000434386b1002600043438a7d057a010c0f4874f00d24864912801f13720076115801c804752c49d985631a95007e000868701de) (q (ReplayFast.packedGroup 6 0x55f42ff8021002a1a4c7348edd1da209942ae852e8043398477785791d91007e0f3800102b62c7c20a8ee900463bd2007c055001a002c0f380011c6e38a40118e3e8017003412a8687062a000401b800b00e208dc3d087a9249a1e0400790ef1f2641a402391ff00d2407c9a596e90ab60f5c8e483c9125207f48f984650899003e01b8687001a002c11b87a90ece1e843db8071060e0c24000857f00aa007c010815b001e0cd4008826506fe013ca4382bb00864d2cb748559079201d43b2809f00ca0e0c06a91eb23ea426c08c80910dc6025c550838104dd008601b82370f4a4a2c3d3886f0d0e0c5404586911f29007e02a80370d0e003400582370f4e21bc3d0924d0f6e01c412a80010042007c0088415001e0cd4a4391f920ca4294308804f079a1664702401f8d0e002c0068071006e08dc3d3886f004215fc3d2928b00021dac34890ab270a007a010c0011f1e3cdc0cb8f94803f481c0dd91e4801700dc12a8687062a0ba42bd94c10f421ea43d1924d0ece21cc0ad805500f603f400f805b00165ba41e480210db60f5c02f8a9120a900861e487ad0af600dc000906121ce382c9018d6507de1594ab583d70c8619a430e868f00c646fc28f85e10a5d002e07e868700160eec1e894c10f4e21bc2bd831505d200cc02f400b862a0954a6087a90ece1e8c439800d00ba1e9c3f587a10f5a00dc34382e9000247ec83090e7240627540d886e51aca0c4c3ab834d05921a3ca41800b02fd007e03d80fd00aa056ca6087a310e61ea43b387a1249a1edc2bd8037001a095418a82e90002007cb7483c90042004420983d700c61b6c01a9487004a415c011c6e30045009617091b3270a424a011c64306e50086926857b006e00041eb80410db6365443b8f351e3e17fc2bc401fa9821e8c43987a90ece1e84926857b006e1c0400f8415082600841e886db00461d5c1eb91e100561b8c62a4023a38e2a44829402188261054000801123ae47f43ab864300b246ea00fc70129821e8c43987a525161ea43b387a1249a15ec01b801f00420f4436d802500821d5c011407b801a01be00082ba80d3053407f4063a49a5994b33809f07060c7c8d582652369017681d917105c2459a02dcf8b1f2e0b847914055801a0004023d343057501067ba8f1d05c23db201ad155152240d2015d15d152240da012cf9115223c82011c6e724b631541eb8f6a804353043d18873003e1e9494587a10af600047c38f8d1e6a1d7492d81af1ef24e14794401f9e323d4c1708f58801b09e418a8687051e0acc19e82550002483411e87a10f4e1e8c4378873001a007c011815b163e00847328ef9066a190c2978601121900860008b1f0d0e008c1478021082a104c0128e691dde3bd476e82650eae3b9c4b28ed0804b209c3e5802519f656cc7308ee91daa164c1328edf24d625bc192402583fe39443ab86930752392a011c0011df63bdc7468cfb1dd900860008e3f1c5233ec71b401f801a1a1c18a82b3241a08f43d3886f0f420a3c12a800102b62c7c0e4801f1cce38f472b8ecf01b60dfc02a978f04e239e200fc01f1c7e10545e68ef4803f07243e5920d0c86007c20a802101b656cc1878bcd1cc63b2c1bf80550a5e5e3cb6e85d52a7639d2010cbcd1ca5007e4578bcd1c71003634383150566483411e87a310e61ea43b387810f421f2c3d6828f0002056c00f8021008e0acc9068255060e0c540008041001a1bcc8308f8b21ce382c0268d6507de036cad982c9290209c41ad90c52142085401284168043007c0ad8687062a0acc906823d0f521d9c147825500020084045833500220e64027802324020c142d9880480471ea43c087a100463e84ae8905e8047190c29785dd0c0209c47d78035213d008600f815b0d0e0c54159920d047a1e8c43987a710de1ea43b387a10f961eb492687a5051e095418383090002004c20a841300220084182802320c6416c36d875720ad008e02689811eba47f4132827123da428c03f83828043000400884130c860164010802300561bcc3ab905880571d5c7ce402390fa4142010c413082a1f2c3d6859305c235941f7827106b60d7410a80232b6600841eb875708824254295828305020c6c30c86dd0c5e1a3c39f4021a37646ac84682650041008e0ee87571fed004e159825500560acc011920d04aa0c1c3218013297e2274ad988af1a023c7c164859307de09c41ad8d7b1e52085420c802585020c64224881680470004012846c803f056c34383150566483411e87a90f021e8414782550002007c045805b004643ba02dc7ad0d0e0cd420a801106fe013c02e8fbf00b6190c14982712f1e42aa02ec687179a419202dc6870a5e17741388bcd2149007e0ad81c90d0e0c54159920d047a1ea43c087a10f5a49341478255060e0c2402d96a7003e01740318fa320aa036c1bf8df900ca576a031c1c9067a35941f782cb069e0d6c1ae821500c6036ca4090c5082e205c40e93bb2abe2f348e24063839212347fe864b079e0bba02ec7a310e61e843d6831505d200047e09029219e35941f7837f1bf236bcaed94bb043a03042828064803f0c54000801f1e71016e0ad825500ba016c79284150339016e34383150566483411e87a310e6056c0e4805d00b60c1406d848d0f424934147830705d20134138835b042a018c20a8bcd238e) (ReplayFast.packedGroup 6 0x15fc001800104e200742d782570882009c0ad81f10056028400880330bba00d40aa8253014e285201ad19d2086460c5e086430a5e12548bb403380024224812908120da00948394031806e59443d4876d008a0dac3d2928b0f421eb43db857f290a522494682e713de1af40c0861d24721cb406588850a364afc3ee83f306460c6c2cb9402805700047b48f1b1e7e3cbc7b080258d2e0554a9c401d8792000c000825b106e057a00dc3c906b60014007800304f209c400d801d1b0610ec22080270a86056c0f883890032008e2158cea804315fc7b48f271ec61b84173401f9e363cfc7978f5b127607347af401d80520f2400780372ca21e9494587a90eda15fc001800104b6090441b826120fe43b4033807f008a522494682e713de0cecb7c85ad05f1006e1e480372ca21e949458003000216bc1e7825b106e563c7ad907f2a12360c4b3400f801e0034005800300020adc00186870052096c12080372ca21ea43b387a1249a0cf41ad835d04f21ac4009801d02b60cd4209801b009e53749ba96af02820e9c053862309e65654597401d806e000c016802f014a1efc05840138f4e1f6c3d487671e923e24225843702aa3dc404082f6801f003400580030002003c15b80030d0e096c0148241006e59443d18873067a0d6c1ae827902b6006c2a3844b0026104c28c9375086a29a40538b4880371a1c00186b104b6090430380150896004c209851926ea10d45358161184d00560018a8102c2310a009c44b082a110a007d6e9000900361da800480174d0c002c00300020ae2001c3150016001476180370002430412c82552d764694824823b009a1e843d487a30f6e49343d687cb0ece21cc6b283ef05960b24001800d013609e4139914b210e558418882830502462420d830303a2205c7f8881d1302108c8cd955f09c645f2006d1a52d763b0c01b8dbd000243047b3800d28761594ab7861d0e6618d406580c90a3e223c32380e303f1000e18a800b000a3b0c12c80372d7600048608307001e09e4139914b210e0c44181806f007e000cb35400f862a002c0028ec304aa412412c91a5006e5aec11d87a310e61e9c3f587a90eda3d9c00782b3229612a48d482e1233600c48d081b10aa21b948c48d030695003e0058315000a3b0c12c91a5006e5aec11d8255209201347b387a10f5a0fbc000830705d243047f880db0576204c1388215210e5e3c14189c926262662002c0050566003c0f389a50f42002c0008e7f1d8a06bc7378273000a0acc00781e700163b140008e7f0c861b8c18a825902b63b0403c837300623af2007c259000a0c1c000800f000631c2007c255062a002c0ad8001034e0014159800f00e2469c3718b0c801f0c54000800b02b6069c00282b301fa15fc174800f229a3da443b917f11963574844400f801e0c54005815b0002069c01b96510f4621cc3d3886f0f4200141598643002606bc371865b17624e148404013a0660b848a2400f862a002c0ad800d0002069c00282b3006e59443d2928b0f421eb42bf82e90062095450694e70e0200840d786e30c8606cc18985ff0b62007c3ce83ef2ade50244d8400d8792110421d8095084e014c02b400580de09e400082bb000a002c12c82550ede59443d3886f000200347608b611cfd00363b796510f4621cc000800f001a1e0c85f400d8ede59443d3886f0019003e7f7830505c23e6a002c00b04b200148cc8259001e0954005876f2ca21e843e5830706120c540009047191a42fc8d3889d04e204a41f680130052421410a83710502063400d401384b2002c8d38001217e09548238f652ca21ea43b6857f060e0c5413881290052421410a804505ce1b7400d400f80163fba002c00b000a3af4002825500161dbcb2887a310e61e9c437857f062a00040ad8079163e25fc0c18263079255f4303890d1d890016007825504b2002c3b796510f521db43d087cb0f5a0c1c18a8015003a003c00a802304aa0964005876f2ca21e8c43987a710de1ea43b387a10f961eb42bf831500022ec407082f12086069c009919d000a1a3c6b295752ade56cc0a480c9061e32ec00d9080803b000482190bb1ec246740028d65008a190cad9849904e204a400e90808047002c18a8bc1232e00f48ce401f804241144548f1a802b003c18a827102520fb46a182fb069e0da41838271062a04a410a802904aa002c3b79651002a226c3d3886f0002069c0108643003e22bc2c99044804324048d1401f8f4e21bc3d08643115e420c4b78059231e138c8bc4015aca21ea43b687a10f960004186801f00da42f482280151139007e01c91a2802b01142bf800100da42f484186432b660b2c16482e729120a0c24c8520801f002c7f58271062a002c3b796510f4a4a2c00783ed0252350a007c6d9060a02dc7d495091fd900361e8803702ae00cc182400b801601ec0008003060e31c2005c00d0d0e0c54000800b03ce003c7458ef70afe26943d3886f1df21b8cb5b400f862a003400582550d0e000432287a90f4e1db43f5800f2baa399c71e8e8d002a3bec00f80311dda0ed4548401f83ce3bcc0d8855106c63b6c1a5830f062232ec73c40158002002c18a800f1d1a38f4006857b03ce395c06d8f0a801f0c54006800b0c8a1e8c43987a10af609540008055001e01ec00f815b163e104cb7483c907ae))) (q (ReplayFast.packedGroup 5 0xadc13c8010803b000c12d80150002018200ac00d001e00dc0018001003e00dc00696bb04761e8c439800f002a46948d4847d22f900560068003001e4432006c00300021a1c12d8017001a003c00186870016179c01b823d0f4621cc3d4876700020adc19e828f002a0074a5d854724d246fc00dc58d02aa01dcb8182f8800f001c009c003000239da003c0130036001c12b800f0002000c01b817b04761e9c3ed8009a21a4304824919b004a46a2003c00f006e000c00096bb05ae08ec8cd87a10f521e8c88690c11ece46940aa85870d361f2c3b3876d10e601dc00380090092012c2a3926905f23df406580ad053608342c6888f1801006e009801b0042095c01b817b04761e843e5800f000a0004118802b2182412449d91928057000c8864021801e004c01b96bb04761e84927800304b6006c01091a507b61a7c32c841f04010086000800304b60f2441b401b891a004c00780370006000400d801f84ae05ec11d87a10f5a4434860917d1296412200dc00f006e000cb5d8e7d04761e843d487a3221a36f47b3917d234a49343b38873009e576c00d8d94803b47fc21b91c8802b00dc00182370f4621cc3d487670f42493400791390af6007a009c01d07ae00a40008003056e0d7419e800b0d0e1ac400785e7006e096c11b87a90eda0904009804518f25bdc3968014803f44e488b86db072100760008003056e0cf400586870d62003c2f3825b005220dc0178b3d2905004e0078b570025006ea6e955f2bd651f406580c908a6051c30d807d0c69004e0008003056e0cf42aa8f4b0bc6075a008c20f0882109c029400f8006000415b8279003a006c1ae800f006e59443d387db00060004138815b003e004c20980110042095c1f493330b56054c6aa88bf057e2ec4af2810502f9008600780372ca21e9c3ed87a90ece1e842bf800304b600cc1ee85dd013200d40aa9101221e15e48174013803a000c1ae801b067a056c00f83f1005200dcb2887a310e6008412b844b0026151c30380148043007400780372ca21e9c3ed80030055007600d835d06b60cf400780372ca21e84926827904e200a400e824104ae056c00f8021082610549ba83db1a862834aaf91788043007c00780372ca21e8c439800307b63da479f8f6508fa3d6a00ec00f000a000c00e969d003f0814016401d86d600dcb2887a70fb61e843e587ad0006000412d85af003a00c4844906d20e64094b4e8643009a0b040168c55052e092c0d4861d0d7a062200ec00304b659443d087cb0afe00047b48f2f1e4e008478d86430bba14bc00f401b84f2006c1e4835b000a0cf400780372ca21e9c3ed87a1249e) (q (ReplayFast.packedGroup 4 0xae4003805106b60064220843b004e056c03c897f0202008a004c003000e01440008e5d1cfe252c75b400580060024001825b000e0004002800b059e1e8492782c5083e109c76180f51c5d002e001825b0002005c002c00b000a55240af8003000e014475e8eb70dee3b02002c00b000a000c12d8001056e010c1ad835d2dd2003c28c853f086a006c063400f8006001400586b104b60a3c11c87a10f96000415b835b2dd20f24021800700a2004400a801b02b6197458f82bf0f1659ac0078e3480370c5c116923d0aae193200ac00100060adc1ae835b05510046001800700a238e477a8ef11d9600ec365400f882a3b92005c00f0016000c0038051000200640ad807912fe14dc039843d085606ac26f400f8016000400182b5059e1ea43b3800706b6003c29b8079168238bc72481ad01b1003e005800100060ad41ad801106ba0b3c3d188730f521db4aa496bb000e146403c89b71c5e3adc760800f29f900461e4810d0881003e001800706b609c4014812f1cde01144f7806b01a1001e003800d800600260008298800f000c003800d001e004401b817b04761e9c3ed800104ae0022008c00d0006001c000800f0bce0b5c01b817b04761ea488687a310e61d9c15b833d234a466c2a3801b24d1001e00680070006000400a801d07be) (ReplayFast.packedGroup 1 0x9800d000a1a1caa4825702f608ec3d087ad00020f740044001800a1a1c0008003056e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36241 : (runProg 6 (evenMask 217) (s36241,get4 s36241 0) p36241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 51] [30] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 51] [30] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h34 h42 h68 h82 h84 h86 h88 h90 h102 h104 h106 h122
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s36241 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,Z7146,(R u1 Z3 1)⟩,⟨(R u79 Z745 79),(R Z4724 u120 120),(R Z7847 u122 122),(R u79 Z745 79)⟩,⟨Z1912,Z5704,Z1912,Z1912⟩,⟨Z2761,Z6666,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z201 1),Z3817,(R Z7448 u34 34),(R u1 Z201 1)⟩,⟨Z1141,(R Z4903 u72 72),Z1141,Z1141⟩,⟨Z2235,(R (R Z5819 u42 42) u106 106),Z2235,Z2235⟩,⟨(R u127 Z3063 127),(R Z6809 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4046 u72 72),(R Z7643 u34 34),(R Z481 u42 42)⟩,⟨(R u84 Z1428 84),(R (R Z5091 u87 87) u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2369 u42 42),Z6081,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R Z3228 u122 122),Z6888,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u15 Z621 15),Z4476,(R Z7742 u34 34),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5466 u42 42) u87 87) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6437,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3418,Z7024,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3684,(R Z7171 u122 122),(R u65 Z26 65)⟩,⟨(R u15 Z765 15),(R (R Z4757 u72 72) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1993,(R (R Z5724 u96 96) u102 102),Z1993,Z1993⟩,⟨(R u63 Z2823 63),(R Z6707 u122 122),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z256,Z3861,Z7481,Z256⟩,⟨(R u90 Z1265 90),(R Z4962 u87 87),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2262,(R (R (R Z5851 u42 42) u106 106) u120 120),Z2262,Z2262⟩,⟨Z3096,(R Z6827 u68 68),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z519 15),(R Z4110 u120 120),Z7665,(R u15 Z519 15)⟩,⟨Z1468,(R Z5135 u120 120),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6122,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),Z6928,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z676,(R (R (R Z4528 u42 42) u96 96) u106 106),(R Z7764 u34 34),Z676⟩,⟨Z1785,(R Z5508 u87 87),Z1785,Z1785⟩,⟨(R u113 Z2624 113),(R Z6530 u122 122),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3488,Z7065,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3730,(R Z7356 u34 34),(R u65 Z68 65)⟩,⟨Z917,(R (R Z4838 u72 72) u96 96),Z917,Z917⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R Z5751 u96 96) u120 120),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120)⟩,⟨(R u49 Z2920 49),(R Z6733 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3886,(R Z7595 u34 34),(R u15 Z320 15)⟩,⟨Z1343,(R (R Z5003 u96 96) u102 102),Z1343,Z1343⟩,⟨(R Z2291 u106 106),(R (R Z5991 u34 34) u68 68),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u63 Z3140 63),(R (R Z6845 u34 34) u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z565,Z4168,(R Z7689 u34 34),Z565⟩,⟨Z1504,(R (R (R Z5158 u42 42) u102 102) u106 106),Z1504,Z1504⟩,⟨(R u104 Z2497 104),(R Z6166 u122 122),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3291 127),Z6974,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z703,(R (R (R Z4594 u42 42) u102 102) u106 106),(R Z7790 u122 122),Z703⟩,⟨Z1813,(R Z5623 u102 102),Z1813,Z1813⟩,⟨(R Z2672 u20 20),(R Z6563 u34 34),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3538,Z7105,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,Z7390,(R u65 Z130 65)⟩,⟨Z1038,(R Z4867 u72 72),Z1038,Z1038⟩,⟨(R Z2134 u106 106),(R (R (R Z5797 u42 42) u102 102) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6774 u68 68),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4007 u72 72) u96 96),(R Z7622 u122 122),(R u1 Z421 1)⟩,⟨Z1389,(R Z5028 u102 102),Z1389,Z1389⟩,⟨Z2342,(R Z6023 u68 68),Z2342,Z2342⟩,⟨Z3194,(R Z6870 u68 68),Z3194,Z3194⟩⟩,⟨⟨Z591,Z4422,Z7720,Z591⟩,⟨(R u86 Z1546 86),Z5192,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2530 113),Z6314,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3341,(R Z6996 u34 34),Z3341,Z3341⟩⟩,⟨⟨Z719,(R (R (R Z4662 u42 42) u106 106) u120 120),(R Z7814 u122 122),Z719⟩,⟨(R u104 Z1855 104),(R (R (R Z5656 u42 42) u96 96) u106 106),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u49 Z2717 49),(R Z6598 u122 122),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3593,Z7123,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3654,Z7150,(R u1 Z9 1)⟩,⟨(R u79 Z750 79),(R (R Z4736 u72 72) u87 87),(R Z7852 u122 122),(R u79 Z750 79)⟩,⟨(R Z1920 u102 102),(R (R Z5708 u96 96) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2775 u22 22),Z6679,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z225 65),Z3828,(R (R Z7452 u34 34) u122 122),(R u65 Z225 65)⟩,⟨(R Z1153 u24 24),(R Z4910 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2240,(R (R Z5839 u42 42) u106 106),Z2240,Z2240⟩,⟨Z3074,(R Z6814 u68 68),Z3074,Z3074⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4070,(R Z7648 u34 34),(R (R Z485 u26 26) u42 42)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z5098 u87 87),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2378,Z6089,Z2378,Z2378⟩,⟨(R u63 Z3238 63),Z6892,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4500,(R Z7746 u34 34),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5479 u87 87) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2593 u82 82) u122 122),(R Z6446 u122 122),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3437,Z7028,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3699,Z7330,(R u65 Z30 65)⟩,⟨(R u79 Z785 79),(R Z4766 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z2006 104),(R (R (R Z5732 u42 42) u96 96) u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2849 127),(R Z6718 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3866,(R Z7485 u122 122),(R Z268 u22 22)⟩,⟨Z1280,(R Z4982 u102 102),Z1280,Z1280⟩,⟨Z2273,(R Z5869 u120 120),Z2273,Z2273⟩,⟨Z3116,(R Z6831 u68 68),Z3116,Z3116⟩⟩,⟨⟨(R u15 Z530 15),Z4118,(R Z7677 u122 122),(R u15 Z530 15)⟩,⟨Z1478,(R Z5140 u96 96),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6135,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3264,Z6941,Z3264,Z3264⟩⟩,⟨⟨Z685,(R (R Z4542 u96 96) u120 120),(R (R Z7768 u34 34) u122 122),Z685⟩,⟨Z1789,(R (R Z5599 u96 96) u102 102),Z1789,Z1789⟩,⟨(R u113 Z2635 113),(R Z6539 u34 34),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3495,(R Z7072 u34 34),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3739,(R Z7360 u34 34),(R u1 Z89 1)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R Z4846 u72 72) u120 120),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R Z2104 u42 42),(R (R Z5758 u102 102) u120 120),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2932 49),(R (R Z6738 u34 34) u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z354,(R Z3963 u120 120),Z7600,Z354⟩,⟨Z1355,(R Z5010 u96 96),Z1355,Z1355⟩,⟨Z2300,(R Z5999 u68 68),Z2300,Z2300⟩,⟨(R u127 Z3154 127),(R Z6851 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z576,(R Z4180 u120 120),(R Z7694 u34 34),Z576⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5169 u120 120),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2510 49),Z6250,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3317,Z6979,Z3317,Z3317⟩⟩,⟨⟨Z707,(R (R Z4611 u102 102) u120 120),Z7794,Z707⟩,⟨Z1818,(R (R Z5634 u42 42) u106 106),Z1818,Z1818⟩,⟨(R u84 Z2683 84),Z6571,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3543,Z7109,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z150,Z3769,Z7395,Z150⟩,⟨(R u86 Z1057 86),(R (R Z4880 u72 72) u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2193,(R (R (R Z5801 u42 42) u102 102) u106 106),Z2193,Z2193⟩,⟨(R u63 Z3025 63),(R (R Z6778 u68 68) u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z429,(R Z4018 u72 72),(R Z7626 u122 122),Z429⟩,⟨Z1394,(R (R (R Z5039 u42 42) u106 106) u120 120),Z1394,Z1394⟩,⟨Z2347,Z6031,Z2347,Z2347⟩,⟨Z3199,(R Z6874 u68 68),Z3199,Z3199⟩⟩,⟨⟨Z603,Z4432,(R Z7726 u122 122),Z603⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5441 u87 87),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),Z6334,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3373,(R (R Z7000 u34 34) u122 122),Z3373,Z3373⟩⟩,⟨⟨Z723,(R (R Z4672 u42 42) u106 106),Z7833,Z723⟩,⟨(R Z1868 u68 68),(R Z5662 u96 96),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2731 113),Z6611,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3601,(R Z7128 u34 34),Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3666,Z7161,(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z757 79),(R Z4741 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1933,(R Z5715 u96 96),Z1933,Z1933⟩,⟨(R Z2779 u22 22),(R Z6686 u122 122),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u65 Z233 65),Z3832,Z7458,(R u65 Z233 65)⟩,⟨Z1248,Z4916,Z1248,Z1248⟩,⟨Z2248,(R (R Z5843 u42 42) u106 106),Z2248,Z2248⟩,⟨Z3083,(R Z6818 u68 68),Z3083,Z3083⟩⟩,⟨⟨Z496,(R Z4079 u96 96),Z7655,Z496⟩,⟨Z1452,(R (R Z5120 u42 42) u106 106),Z1452,Z1452⟩,⟨(R (R Z2396 u102 102) u106 106),Z6095,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3248 127),Z6897,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4510,(R Z7756 u34 34),(R u79 Z648 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5487 u87 87),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2597 49),Z6474,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3456,(R Z7033 u122 122),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3706,Z7338,Z35⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2013 104),(R (R (R Z5736 u42 42) u96 96) u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z2880 u40 40),(R Z6722 u68 68),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u86 Z290 86),Z3875,(R Z7577 u122 122),(R u86 Z290 86)⟩,⟨(R u90 Z1320 90),(R Z4991 u96 96),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2277,Z5935,Z2277,Z2277⟩,⟨(R Z3121 u122 122),(R Z6836 u68 68),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4146 u96 96),(R Z7681 u122 122),(R u79 Z544 79)⟩,⟨Z1492,(R Z5146 u96 96),Z1492,Z1492⟩,⟨Z2477,Z6147,Z2477,Z2477⟩,⟨(R u63 Z3268 63),Z6962,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z691,(R Z4551 u96 96),Z7774,Z691⟩,⟨Z1798,(R Z5607 u96 96),Z1798,Z1798⟩,⟨Z2652,(R Z6551 u34 34),Z2652,Z2652⟩,⟨Z3501,Z7095,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3747,Z7365,(R u1 Z101 1)⟩,⟨(R u84 Z953 84),(R (R (R Z4850 u72 72) u96 96) u102 102),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2109,(R (R (R Z5771 u42 42) u106 106) u120 120),Z2109,Z2109⟩,⟨(R u113 Z2956 113),(R Z6743 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z3978 u72 72),(R Z7604 u122 122),(R (R Z378 u24 24) u40 40)⟩,⟨Z1364,Z5015,Z1364,Z1364⟩,⟨Z2326,(R Z6011 u68 68),Z2326,Z2326⟩,⟨(R u127 Z3165 127),(R (R Z6855 u68 68) u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z582,(R Z4324 u87 87),Z7701,Z582⟩,⟨(R u90 Z1532 90),(R (R (R Z5175 u42 42) u106 106) u120 120),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2516 49),Z6270,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3322,Z6986,Z3322,Z3322⟩⟩,⟨⟨Z711,(R (R Z4624 u42 42) u106 106),Z7805,Z711⟩,⟨Z1838,(R Z5647 u120 120),Z1838,Z1838⟩,⟨(R u84 Z2693 84),Z6583,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3561,Z7114,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z163,Z3793,(R Z7422 u122 122),Z163⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R (R Z4885 u42 42) u72 72) u106 106),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2217,(R Z5810 u102 102),Z2217,Z2217⟩,⟨(R u127 Z3045 127),(R Z6787 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4026 u72 72),(R Z7631 u122 122),(R u65 Z441 65)⟩,⟨Z1413,Z5050,Z1413,Z1413⟩,⟨Z2352,(R Z6062 u34 34),Z2352,Z2352⟩,⟨Z3213,(R Z6878 u68 68),Z3213,Z3213⟩⟩,⟨⟨(R Z612 u68 68),Z4452,(R Z7732 u122 122),(R Z612 u68 68)⟩,⟨Z1619,(R Z5452 u87 87),Z1619,Z1619⟩,⟨(R u113 Z2538 113),(R Z6410 u34 34),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3392,Z7006,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z731 15),Z4704,Z7838,(R u15 Z731 15)⟩,⟨Z1879,(R (R (R Z5673 u42 42) u102 102) u106 106),Z1879,Z1879⟩,⟨(R u113 Z2739 113),Z6622,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3615,(R Z7135 u34 34),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,(R Z7166 u122 122),(R u65 Z22 65)⟩,⟨(R u15 Z761 15),(R Z4749 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1946 u34 34) u40 40),(R (R Z5720 u96 96) u102 102),(R (R Z1946 u34 34) u40 40),(R (R Z1946 u34 34) u40 40)⟩,⟨Z2806,Z6695,Z2806,Z2806⟩⟩,⟨⟨Z244,Z3849,Z7475,Z244⟩,⟨(R (R Z1259 u17 17) u26 26),Z4920,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2252,(R (R (R Z5847 u42 42) u106 106) u120 120),Z2252,Z2252⟩,⟨Z3089,(R Z6823 u68 68),Z3089,Z3089⟩⟩,⟨⟨(R Z507 u106 106),Z4098,(R Z7659 u122 122),(R Z507 u106 106)⟩,⟨Z1464,Z5126,Z1464,Z1464⟩,⟨(R (R Z2400 u102 102) u106 106),Z6110,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3253 127),Z6921,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4519 u96 96) u102 102),(R Z7760 u34 34),(R u79 Z659 79)⟩,⟨Z1765,(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2610 49),Z6498,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3463,Z7056,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3724,Z7350,(R u1 Z40 1)⟩,⟨(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R Z4831 u42 42) u72 72) u106 106),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R (R Z5747 u96 96) u120 120),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6727 u68 68),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z3881,(R Z7591 u34 34),(R u15 Z308 15)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),(R Z4999 u120 120),(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨Z2287,(R Z5966 u68 68),Z2287,Z2287⟩,⟨(R u63 Z3125 63),(R (R Z6840 u34 34) u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4156 u102 102),Z7685,(R u79 Z555 79)⟩,⟨Z1497,Z5151,Z1497,Z1497⟩,⟨Z2492,Z6158,Z2492,Z2492⟩,⟨(R u63 Z3272 63),Z6969,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z695,Z4572,Z7784,Z695⟩,⟨Z1809,Z5613,Z1809,Z1809⟩,⟨Z2668,(R Z6558 u34 34),Z2668,Z2668⟩,⟨Z3521,Z7101,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,Z7372,(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z4858 u72 72) u96 96),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2128,Z5788,Z2128,Z2128⟩,⟨(R Z2986 u42 42),(R (R Z6747 u68 68) u122 122),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4000 u72 72),(R Z7611 u122 122),(R u1 Z411 1)⟩,⟨Z1381,(R (R (R Z5022 u42 42) u102 102) u106 106),Z1381,Z1381⟩,⟨Z2330,(R Z6017 u68 68),Z2330,Z2330⟩,⟨Z3182,(R Z6860 u68 68),Z3182,Z3182⟩⟩,⟨⟨Z587,(R (R (R Z4342 u42 42) u87 87) u106 106),Z7707,Z587⟩,⟨Z1536,(R Z5187 u120 120),Z1536,Z1536⟩,⟨(R u113 Z2526 113),(R Z6290 u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3326,(R Z6991 u122 122),Z3326,Z3326⟩⟩,⟨⟨Z715,Z4646,Z7809,Z715⟩,⟨Z1846,Z5652,Z1846,Z1846⟩,⟨(R u49 Z2705 49),Z6590,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3582,(R Z7118 u34 34),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3800,Z7439,(R Z167 u20 20)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4899 u72 72),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2224,(R (R Z5814 u102 102) u120 120),Z2224,Z2224⟩,⟨(R u127 Z3056 127),(R Z6791 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4038 u72 72) u120 120),Z7639,(R u65 Z450 65)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5054 u120 120),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2362,Z6069,Z2362,Z2362⟩,⟨(R Z3224 u122 122),(R (R Z6882 u68 68) u122 122),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R Z616 u68 68),(R Z4460 u120 120),(R Z7737 u34 34),(R Z616 u68 68)⟩,⟨(R Z1630 u24 24),(R (R (R Z5461 u87 87) u96 96) u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2543 49),Z6418,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3399,Z7011,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z741 15),Z4716,Z7843,(R u15 Z741 15)⟩,⟨Z1894,(R (R Z5689 u42 42) u106 106),Z1894,Z1894⟩,⟨Z2750,Z6654,Z2750,Z2750⟩,⟨Z3619,Z7141,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,Z7147,(R u1 Z4 1)⟩,⟨(R u79 Z747 79),(R Z4726 u120 120),(R Z7848 u122 122),(R u79 Z747 79)⟩,⟨Z1913,(R Z5705 u120 120),Z1913,Z1913⟩,⟨Z2764,Z6667,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z211 1),Z3823,(R Z7449 u34 34),(R u1 Z211 1)⟩,⟨Z1142,(R Z4906 u87 87),Z1142,Z1142⟩,⟨Z2236,(R (R (R Z5820 u42 42) u106 106) u120 120),Z2236,Z2236⟩,⟨Z3068,(R Z6810 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4047 u72 72),(R Z7644 u34 34),(R (R Z482 u26 26) u42 42)⟩,⟨(R u84 Z1429 84),(R (R Z5093 u87 87) u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2370 u42 42),Z6082,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R Z3229 u122 122),Z6889,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u15 Z622 15),Z4482,(R Z7743 u34 34),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R (R Z5474 u42 42) u87 87) u102 102) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2568 113),Z6438,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3420,Z7025,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3686,(R Z7172 u122 122),(R u65 Z27 65)⟩,⟨(R u15 Z766 15),(R (R Z4759 u72 72) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2001 u40 40),(R (R (R Z5725 u42 42) u96 96) u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2824 63),(R Z6710 u122 122),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z258,Z3862,(R Z7482 u122 122),Z258⟩,⟨(R u90 Z1267 90),(R Z4964 u87 87),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2263 u42 42),(R (R Z5852 u42 42) u106 106),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3105,(R (R Z6828 u68 68) u122 122),Z3105,Z3105⟩⟩,⟨⟨(R u15 Z524 15),(R Z4112 u120 120),(R Z7666 u122 122),(R u15 Z524 15)⟩,⟨Z1470,Z5136,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6130 u34 34),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3260 127),Z6930,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z677,(R Z4530 u96 96),(R (R Z7765 u34 34) u122 122),Z677⟩,⟨Z1786,(R Z5587 u96 96),Z1786,Z1786⟩,⟨(R u113 Z2632 113),(R Z6534 u34 34),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3489,Z7066,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3732,(R Z7357 u34 34),(R u65 Z70 65)⟩,⟨Z934,(R Z4839 u72 72),Z934,Z934⟩,⟨Z2083,(R Z5752 u96 96),Z2083,Z2083⟩,⟨(R u49 Z2921 49),(R Z6735 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3889,(R (R Z7596 u34 34) u122 122),(R u79 Z341 79)⟩,⟨Z1344,(R (R (R Z5005 u42 42) u96 96) u106 106),Z1344,Z1344⟩,⟨(R Z2292 u106 106),(R Z5994 u68 68),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u127 Z3151 127),(R (R Z6846 u34 34) u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z567,Z4176,(R Z7691 u34 34),Z567⟩,⟨Z1510,(R Z5159 u102 102),Z1510,Z1510⟩,⟨(R u104 Z2498 104),Z6234,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3293 127),Z6976,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z704,(R (R (R Z4596 u42 42) u102 102) u106 106),Z7791,Z704⟩,⟨Z1814,(R Z5624 u102 102),Z1814,Z1814⟩,⟨(R Z2673 u20 20),(R (R Z6566 u34 34) u122 122),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3539,(R Z7106 u122 122),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3764,(R Z7391 u122 122),(R Z139 u68 68)⟩,⟨(R (R Z1044 u17 17) u22 22),(R (R (R (R Z4869 u42 42) u72 72) u102 102) u106 106),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2135,(R (R (R Z5798 u42 42) u102 102) u106 106),Z2135,Z2135⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6775 u68 68),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4010 u72 72),Z7623,(R u1 Z423 1)⟩,⟨Z1390,(R (R Z5036 u42 42) u106 106),Z1390,Z1390⟩,⟨Z2343,(R (R Z6026 u68 68) u122 122),Z2343,Z2343⟩,⟨Z3195,(R Z6871 u68 68),Z3195,Z3195⟩⟩,⟨⟨Z594,Z4424,Z7723,Z594⟩,⟨Z1553,(R (R Z5432 u87 87) u96 96),Z1553,Z1553⟩,⟨(R u113 Z2531 113),Z6318,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3342,(R Z6997 u34 34),Z3342,Z3342⟩⟩,⟨⟨Z720,(R (R (R Z4663 u42 42) u106 106) u120 120),Z7815,Z720⟩,⟨(R u104 Z1856 104),(R Z5659 u96 96),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2718 49),(R Z6599 u122 122),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3594,Z7124,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3661,(R Z7151 u122 122),(R u1 Z11 1)⟩,⟨(R u79 Z751 79),(R Z4738 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1922 u102 102),(R (R (R Z5710 u42 42) u96 96) u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2776 u22 22),Z6681,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u65 Z226 65),Z3829,Z7455,(R u65 Z226 65)⟩,⟨(R Z1154 u24 24),Z4911,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2241,(R (R (R Z5840 u42 42) u106 106) u120 120),Z2241,Z2241⟩,⟨Z3079,(R Z6815 u68 68),Z3079,Z3079⟩⟩,⟨⟨Z486,Z4072,(R Z7649 u34 34),Z486⟩,⟨(R u90 Z1436 90),(R Z5100 u87 87),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2384,Z6090,Z2384,Z2384⟩,⟨(R u63 Z3241 63),Z6893,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4502 u120 120),(R (R Z7747 u34 34) u122 122),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5480 u87 87) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2594,(R Z6447 u122 122),Z2594,Z2594⟩,⟨Z3451,Z7029,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3701,(R Z7331 u122 122),(R u65 Z31 65)⟩,⟨(R u79 Z788 79),(R Z4767 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2007 104),(R (R (R Z5733 u42 42) u96 96) u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6719 u68 68),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R Z270 u22 22),Z3868,(R Z7487 u122 122),(R Z270 u22 22)⟩,⟨Z1287,(R (R Z4984 u42 42) u106 106),Z1287,Z1287⟩,⟨Z2274,(R Z5872 u120 120),Z2274,Z2274⟩,⟨(R Z3118 u122 122),(R Z6833 u68 68),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4132 u87 87),Z7678,(R u15 Z531 15)⟩,⟨Z1482,(R (R (R Z5141 u42 42) u96 96) u106 106),Z1482,Z1482⟩,⟨Z2454,Z6138,Z2454,Z2454⟩,⟨(R u63 Z3265 63),Z6943,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z688,(R Z4546 u96 96),Z7771,Z688⟩,⟨Z1791,(R (R (R Z5601 u42 42) u96 96) u106 106),Z1791,Z1791⟩,⟨(R u113 Z2636 113),(R Z6546 u34 34),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3496,Z7077,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3742,(R (R Z7361 u34 34) u122 122),(R u1 Z90 1)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z4847 u72 72),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R Z2105 u42 42),(R (R Z5768 u42 42) u106 106),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2952 113),(R Z6739 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z364,Z3971,Z7601,Z364⟩,⟨Z1356,(R Z5011 u96 96),Z1356,Z1356⟩,⟨Z2317,(R Z6006 u68 68),Z2317,Z2317⟩,⟨(R u127 Z3162 127),(R Z6852 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z579,Z4186,(R Z7695 u34 34),Z579⟩,⟨(R (R Z1525 u22 22) u26 26),Z5170,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2511 49),(R Z6254 u34 34),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3318,Z6980,Z3318,Z3318⟩⟩,⟨⟨Z708,(R Z4614 u102 102),(R Z7795 u122 122),Z708⟩,⟨Z1826,(R (R (R Z5635 u42 42) u106 106) u120 120),Z1826,Z1826⟩,⟨Z2687,Z6578,Z2687,Z2687⟩,⟨Z3553,Z7110,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z156,Z3771,(R Z7397 u122 122),Z156⟩,⟨(R u86 Z1058 86),(R Z4882 u72 72),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2204,(R (R Z5804 u102 102) u120 120),Z2204,Z2204⟩,⟨(R u63 Z3031 63),(R Z6781 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4020 u72 72),Z7627,(R u65 Z434 65)⟩,⟨Z1400,(R (R Z5040 u42 42) u106 106),Z1400,Z1400⟩,⟨Z2348,Z6038,Z2348,Z2348⟩,⟨Z3200,(R Z6875 u68 68),Z3200,Z3200⟩⟩,⟨⟨Z604,Z4438,Z7727,Z604⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5443 u87 87) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2535 113),Z6342,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3375,Z7001,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z726 15),Z4678,Z7834,(R u15 Z726 15)⟩,⟨Z1871,(R (R Z5665 u42 42) u106 106),Z1871,Z1871⟩,⟨(R u113 Z2732 113),Z6615,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3602,(R Z7132 u34 34),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,Z7163,(R u65 Z19 65)⟩,⟨Z758,(R (R Z4742 u72 72) u102 102),Z758,Z758⟩,⟨Z1934,(R Z5716 u96 96),Z1934,Z1934⟩,⟨(R u86 Z2788 86),Z6689,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z237 65),Z3842,(R Z7460 u122 122),(R u65 Z237 65)⟩,⟨Z1251,Z4917,Z1251,Z1251⟩,⟨Z2249,(R (R (R Z5844 u42 42) u106 106) u120 120),Z2249,Z2249⟩,⟨Z3085,(R (R Z6819 u34 34) u68 68),Z3085,Z3085⟩⟩,⟨⟨(R u90 Z497 90),(R Z4080 u96 96),Z7656,(R u90 Z497 90)⟩,⟨Z1454,Z5123,Z1454,Z1454⟩,⟨(R Z2397 u106 106),(R Z6098 u122 122),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3249 127),Z6898,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4511,(R Z7757 u34 34),(R u79 Z656 79)⟩,⟨(R Z1761 u102 102),(R (R (R Z5488 u42 42) u87 87) u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2598 49),Z6476,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3458,Z7034,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,(R Z7343 u34 34),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4811 u72 72) u87 87),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2029,(R (R (R Z5737 u42 42) u96 96) u106 106),Z2029,Z2029⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6723 u68 68),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3878,Z7585,(R (R Z295 u72 72) u102 102)⟩,⟨(R u90 Z1326 90),Z4992,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2278,(R Z5954 u68 68),Z2278,Z2278⟩,⟨Z3122,(R Z6837 u68 68),Z3122,Z3122⟩⟩,⟨⟨(R u79 Z545 79),(R Z4147 u96 96),Z7682,(R u79 Z545 79)⟩,⟨Z1494,(R Z5147 u96 96),Z1494,Z1494⟩,⟨(R Z2478 u40 40),Z6150,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3269 63),Z6965,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z692,(R Z4554 u102 102),(R Z7775 u122 122),Z692⟩,⟨Z1799,(R Z5608 u102 102),Z1799,Z1799⟩,⟨Z2653,(R Z6554 u34 34),Z2653,Z2653⟩,⟨Z3505,(R Z7097 u34 34),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3749,Z7366,(R u1 Z102 1)⟩,⟨(R Z969 u87 87),(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2121,(R (R Z5772 u42 42) u106 106),Z2121,Z2121⟩,⟨(R u113 Z2958 113),(R Z6744 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z3980 u72 72),Z7606,(R (R Z379 u24 24) u40 40)⟩,⟨Z1366,Z5017,Z1366,Z1366⟩,⟨Z2327,(R Z6013 u68 68),Z2327,Z2327⟩,⟨(R u127 Z3166 127),(R Z6857 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z583,(R Z4332 u87 87),Z7702,Z583⟩,⟨(R u90 Z1533 90),(R (R Z5176 u42 42) u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2518 49),Z6274,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3323,Z6987,Z3323,Z3323⟩⟩,⟨⟨Z712,(R Z4638 u120 120),Z7806,Z712⟩,⟨(R (R Z1841 u34 34) u40 40),Z5648,(R (R Z1841 u34 34) u40 40),(R (R Z1841 u34 34) u40 40)⟩,⟨(R Z2694 u120 120),Z6586,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3572,Z7115,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3794,(R Z7424 u34 34),(R Z164 u20 20)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2218,(R (R Z5811 u102 102) u120 120),Z2218,Z2218⟩,⟨(R u127 Z3049 127),(R Z6788 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4028 u72 72),(R Z7632 u122 122),(R u65 Z446 65)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5051 u120 120),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2356,(R Z6063 u34 34),Z2356,Z2356⟩,⟨Z3217,(R Z6879 u68 68),Z3217,Z3217⟩⟩,⟨⟨(R Z613 u68 68),Z4454,(R Z7733 u34 34),(R Z613 u68 68)⟩,⟨(R Z1627 u24 24),(R (R (R Z5455 u87 87) u96 96) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2540 113),(R Z6411 u34 34),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3394,Z7007,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z732 15),(R Z4710 u120 120),Z7840,(R u15 Z732 15)⟩,⟨Z1880,(R (R Z5677 u102 102) u120 120),Z1880,Z1880⟩,⟨(R u113 Z2743 113),Z6623,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3616,(R (R Z7136 u34 34) u122 122),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,Z7167,(R u65 Z23 65)⟩,⟨(R u15 Z762 15),(R Z4750 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1947 u34 34) u40 40),(R (R Z5721 u96 96) u102 102),(R (R Z1947 u34 34) u40 40),(R (R Z1947 u34 34) u40 40)⟩,⟨(R u63 Z2814 63),Z6702,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z247,Z3854,Z7476,Z247⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z4953 u87 87),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2259,(R (R Z5848 u42 42) u106 106),Z2259,Z2259⟩,⟨Z3091,(R Z6824 u68 68),Z3091,Z3091⟩⟩,⟨⟨Z512,Z4100,Z7662,Z512⟩,⟨Z1465,Z5128,Z1465,Z1465⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6117,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3254 127),(R Z6922 u34 34),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4520 u96 96) u102 102),(R Z7761 u34 34),(R u79 Z660 79)⟩,⟨Z1770,(R (R (R Z5492 u42 42) u87 87) u106 106),Z1770,Z1770⟩,⟨(R u113 Z2621 113),Z6510,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3464,(R Z7058 u34 34),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3725,Z7351,(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R Z4834 u72 72),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R Z5748 u96 96),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120)⟩,⟨Z2912,(R Z6728 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z309 15),Z3883,(R Z7592 u34 34),(R u15 Z309 15)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),Z5000,(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R u90 (R Z1339 u82 82) 90) u122 122)⟩,⟨Z2288,(R Z5970 u68 68),Z2288,Z2288⟩,⟨(R u63 Z3127 63),(R (R Z6842 u34 34) u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4158,(R Z7686 u122 122),(R u79 Z556 79)⟩,⟨Z1499,Z5153,Z1499,Z1499⟩,⟨Z2493,Z6159,Z2493,Z2493⟩,⟨(R u63 Z3273 63),(R Z6970 u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z696,Z4576,Z7787,Z696⟩,⟨Z1810,Z5615,Z1810,Z1810⟩,⟨(R Z2669 u20 20),(R Z6559 u34 34),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3524,Z7102,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,(R Z7376 u122 122),(R u65 Z127 65)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R (R Z4859 u72 72) u102 102),(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨(R Z2130 u106 106),(R (R (R Z5789 u42 42) u102 102) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2987 u26 26),(R Z6768 u68 68),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4002 u72 72),Z7618,(R u1 Z414 1)⟩,⟨Z1382,(R Z5025 u102 102),Z1382,Z1382⟩,⟨Z2338,(R Z6018 u68 68),Z2338,Z2338⟩,⟨Z3185,(R Z6861 u68 68),Z3185,Z3185⟩⟩,⟨⟨Z588,(R (R (R Z4344 u42 42) u87 87) u106 106),Z7709,Z588⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5189,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2527 113),Z6298,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3327,(R Z6992 u34 34),Z3327,Z3327⟩⟩,⟨⟨Z716,(R (R Z4652 u42 42) u106 106),Z7810,Z716⟩,⟨(R u104 Z1849 104),(R Z5653 u96 96),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2706 49),Z6591,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3585,Z7119,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z194,Z3810,Z7440,Z194⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4900 u72 72),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2229,(R (R Z5815 u102 102) u120 120),Z2229,Z2229⟩,⟨(R u127 Z3057 127),(R (R Z6792 u68 68) u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4039 u72 72) u120 120),Z7640,(R u65 Z452 65)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5055 u120 120),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2363,Z6070,Z2363,Z2363⟩,⟨(R Z3225 u122 122),(R (R Z6883 u68 68) u122 122),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R Z617 u68 68),Z4464,(R Z7738 u34 34),(R Z617 u68 68)⟩,⟨(R Z1631 u24 24),(R (R Z5462 u87 87) u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6426,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3403,Z7013,Z3403,Z3403⟩⟩,⟨⟨(R u79 Z742 79),Z4718,Z7844,(R u79 Z742 79)⟩,⟨Z1896,(R (R (R Z5690 u42 42) u106 106) u120 120),Z1896,Z1896⟩,⟨Z2753,Z6658,Z2753,Z2753⟩,⟨Z3620,Z7142,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,Z7148,(R u1 Z5 1)⟩,⟨(R u79 Z748 79),Z4730,Z7849,(R u79 Z748 79)⟩,⟨(R Z1918 u102 102),(R Z5706 u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2765,(R Z6670 u122 122),Z2765,Z2765⟩⟩,⟨⟨(R u1 Z213 1),Z3826,(R Z7450 u34 34),(R u1 Z213 1)⟩,⟨(R Z1150 u24 24),Z4908,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2237,(R (R Z5821 u42 42) u106 106),Z2237,Z2237⟩,⟨Z3071,(R Z6812 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4052,(R Z7646 u34 34),(R (R Z483 u26 26) u42 42)⟩,⟨Z1430,(R Z5094 u87 87),Z1430,Z1430⟩,⟨(R Z2371 u42 42),Z6083,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3232 63),Z6890,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4488 u42 42) u106 106),(R Z7744 u34 34),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5477 u87 87) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2570 113),Z6442,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3432,(R Z7026 u122 122),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3688,(R Z7297 u34 34),(R u65 Z28 65)⟩,⟨(R u15 Z767 15),(R (R (R Z4761 u42 42) u72 72) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2002 u40 40),(R (R Z5729 u96 96) u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2826 63),(R Z6711 u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z260,Z3863,Z7483,Z260⟩,⟨(R u90 Z1268 90),(R Z4965 u87 87),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2264 u42 42),Z5865,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3107,(R (R Z6829 u34 34) u68 68),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z525 15),Z4114,Z7673,(R u15 Z525 15)⟩,⟨Z1471,(R Z5138 u96 96),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6131 u34 34),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),(R Z6931 u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z679,(R Z4534 u96 96),(R Z7766 u34 34),Z679⟩,⟨Z1787,Z5588,Z1787,Z1787⟩,⟨(R u113 Z2633 113),(R Z6535 u34 34),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3491,(R Z7067 u122 122),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3733,(R Z7358 u34 34),(R (R Z87 u68 68) u82 82)⟩,⟨Z935,(R (R (R Z4842 u42 42) u72 72) u106 106),Z935,Z935⟩,⟨Z2099,(R (R (R Z5754 u42 42) u102 102) u106 106),Z2099,Z2099⟩,⟨(R u49 Z2927 49),(R Z6736 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z344 79),(R Z3895 u72 72),Z7597,(R u79 Z344 79)⟩,⟨Z1349,(R Z5008 u96 96),Z1349,Z1349⟩,⟨(R Z2294 u106 106),(R Z5995 u68 68),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u127 Z3152 127),(R (R (R Z6847 u34 34) u68 68) u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z569,(R Z4178 u120 120),(R Z7692 u34 34),Z569⟩,⟨Z1516,(R (R Z5162 u102 102) u120 120),Z1516,Z1516⟩,⟨Z2503,Z6242,Z2503,Z2503⟩,⟨(R u127 Z3296 127),Z6977,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z705,(R Z4606 u102 102),Z7792,Z705⟩,⟨Z1815,(R (R Z5632 u42 42) u106 106),Z1815,Z1815⟩,⟨Z2681,(R (R Z6567 u34 34) u122 122),Z2681,Z2681⟩,⟨Z3540,Z7107,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z146,Z3765,Z7392,Z146⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z4874 u72 72) u102 102),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2189,(R (R (R (R Z5799 u42 42) u102 102) u106 106) u120 120),Z2189,Z2189⟩,⟨Z3018,(R Z6776 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z424 1),(R Z4012 u72 72),Z7624,(R u1 Z424 1)⟩,⟨Z1392,(R (R Z5037 u42 42) u106 106),Z1392,Z1392⟩,⟨Z2344,(R (R Z6027 u68 68) u122 122),Z2344,Z2344⟩,⟨Z3196,(R Z6872 u68 68),Z3196,Z3196⟩⟩,⟨⟨Z595,(R Z4426 u96 96),Z7724,Z595⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5436 u42 42) u87 87) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2532 113),Z6326,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3352,(R Z6998 u34 34),Z3352,Z3352⟩⟩,⟨⟨Z721,(R (R (R Z4664 u42 42) u106 106) u120 120),(R Z7816 u122 122),Z721⟩,⟨Z1858,(R (R Z5660 u96 96) u120 120),Z1858,Z1858⟩,⟨(R u49 Z2719 49),Z6607,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3595,Z7125,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3663,Z7158,(R u1 Z12 1)⟩,⟨(R u79 Z752 79),(R Z4739 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1923,(R Z5713 u96 96),Z1923,Z1923⟩,⟨(R Z2777 u22 22),Z6682,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u65 Z227 65),Z3830,Z7456,(R u65 Z227 65)⟩,⟨Z1235,(R (R Z4914 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2242,(R (R Z5841 u42 42) u106 106),Z2242,Z2242⟩,⟨Z3080,(R Z6816 u68 68),Z3080,Z3080⟩⟩,⟨⟨(R u90 Z488 90),Z4074,(R Z7650 u34 34),(R u90 Z488 90)⟩,⟨(R u84 Z1440 84),(R Z5116 u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2390,Z6091,Z2390,Z2390⟩,⟨(R u63 Z3244 63),Z6895,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4504 u120 120),(R Z7754 u34 34),(R u79 Z646 79)⟩,⟨Z1754,(R (R (R Z5481 u42 42) u87 87) u106 106),Z1754,Z1754⟩,⟨(R u49 Z2595 49),(R Z6454 u34 34),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3452,(R Z7030 u122 122),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3703,Z7332,(R u65 Z32 65)⟩,⟨(R u79 Z791 79),(R (R Z4801 u72 72) u87 87),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 Z2009 104),(R (R (R Z5734 u42 42) u96 96) u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2860,(R Z6720 u68 68),Z2860,Z2860⟩⟩,⟨⟨(R Z272 u22 22),Z3873,(R Z7568 u34 34),(R Z272 u22 22)⟩,⟨(R u90 Z1315 90),Z4987,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2275,Z5891,Z2275,Z2275⟩,⟨(R Z3119 u122 122),(R Z6834 u68 68),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u79 Z539 79),Z4140,Z7679,(R u79 Z539 79)⟩,⟨Z1490,(R Z5144 u96 96),Z1490,Z1490⟩,⟨(R Z2475 u40 40),Z6139,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3266 63),Z6944,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z689,(R Z4548 u96 96),Z7772,Z689⟩,⟨Z1796,(R Z5604 u96 96),Z1796,Z1796⟩,⟨Z2645,(R Z6547 u34 34),Z2645,Z2645⟩,⟨Z3498,Z7078,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3745,Z7362,(R u1 Z91 1)⟩,⟨(R u84 Z951 84),(R Z4848 u72 72),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2107 u42 42),(R (R Z5769 u42 42) u106 106),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2953 113),(R Z6740 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z3974 u72 72),Z7602,(R (R Z376 u24 24) u40 40)⟩,⟨Z1357,(R Z5012 u102 102),Z1357,Z1357⟩,⟨Z2318,(R Z6007 u68 68),Z2318,Z2318⟩,⟨(R u127 Z3163 127),(R Z6853 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z580,Z4187,(R (R Z7696 u34 34) u122 122),Z580⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5173 u42 42) u106 106),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2514 49),(R Z6255 u34 34),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3319,(R Z6981 u122 122),Z3319,Z3319⟩⟩,⟨⟨Z709,(R Z4616 u102 102),(R Z7796 u122 122),Z709⟩,⟨Z1827,(R (R Z5636 u42 42) u106 106),Z1827,Z1827⟩,⟨(R u84 Z2688 84),Z6579,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3557,Z7112,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z159,Z3773,(R Z7413 u34 34),Z159⟩,⟨(R u86 Z1059 86),(R (R (R Z4883 u42 42) u72 72) u106 106),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2212,(R Z5807 u102 102),Z2212,Z2212⟩,⟨(R u63 Z3035 63),(R Z6782 u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4022 u42 42) u72 72) u106 106),(R Z7629 u122 122),(R u65 Z437 65)⟩,⟨Z1401,(R (R Z5041 u42 42) u106 106),Z1401,Z1401⟩,⟨Z2350,Z6042,Z2350,Z2350⟩,⟨Z3201,(R Z6876 u68 68),Z3201,Z3201⟩⟩,⟨⟨Z607,(R (R Z4444 u42 42) u106 106),Z7730,Z607⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5445 u87 87) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2536 113),(R Z6346 u122 122),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3378,Z7004,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z727 15),(R Z4682 u120 120),(R Z7836 u122 122),(R u15 Z727 15)⟩,⟨Z1873,Z5668,Z1873,Z1873⟩,⟨(R u113 Z2733 113),Z6618,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3613,(R Z7133 u34 34),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,Z7164,(R u65 Z20 65)⟩,⟨(R u15 Z759 15),(R (R (R Z4744 u42 42) u72 72) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1944,(R (R (R (R Z5718 u42 42) u96 96) u102 102) u106 106),Z1944,Z1944⟩,⟨(R u86 Z2797 86),Z6690,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z238 65),Z3847,Z7463,(R u65 Z238 65)⟩,⟨(R (R Z1256 u17 17) u26 26),(R Z4918 u120 120),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2250,(R (R Z5845 u42 42) u106 106),Z2250,Z2250⟩,⟨Z3086,(R Z6820 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4095 u42 42) u106 106),Z7657,(R u90 Z499 90)⟩,⟨Z1455,(R Z5124 u120 120),Z1455,Z1455⟩,⟨(R Z2398 u102 102),(R Z6099 u122 122),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3250 127),Z6899,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4515 u96 96),(R (R Z7758 u34 34) u122 122),(R u79 Z657 79)⟩,⟨(R Z1762 u106 106),(R (R (R Z5489 u42 42) u87 87) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2606 49),(R Z6494 u34 34),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3460,(R Z7035 u122 122),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3721,Z7344,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4827 u72 72) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2061 104),(R Z5742 u96 96),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6725 u68 68),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z300,Z3879,(R Z7588 u34 34),Z300⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z4993 u102 102),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2285,(R Z5955 u68 68),Z2285,Z2285⟩,⟨(R Z3123 u122 122),(R (R Z6838 u68 68) u122 122),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u79 Z550 79),Z4152,Z7683,(R u79 Z550 79)⟩,⟨Z1495,(R Z5148 u102 102),Z1495,Z1495⟩,⟨(R Z2479 u40 40),Z6151,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3270 63),Z6966,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z693,(R (R Z4564 u42 42) u106 106),Z7782,Z693⟩,⟨Z1800,(R (R Z5610 u42 42) u106 106),Z1800,Z1800⟩,⟨Z2659,(R Z6555 u34 34),Z2659,Z2659⟩,⟨Z3506,Z7098,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,Z7368,(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4855 u72 72) u96 96),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2122,(R (R Z5773 u42 42) u106 106),Z2122,Z2122⟩,⟨(R Z2961 u122 122),(R Z6745 u68 68),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z406,(R (R Z3992 u72 72) u87 87),Z7607,Z406⟩,⟨Z1370,Z5019,Z1370,Z1370⟩,⟨Z2328,(R Z6014 u68 68),Z2328,Z2328⟩,⟨Z3175,(R Z6858 u68 68),Z3175,Z3175⟩⟩,⟨⟨Z585,(R (R Z4336 u87 87) u102 102),(R Z7704 u122 122),Z585⟩,⟨(R u86 Z1534 86),(R (R Z5177 u42 42) u106 106),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6282,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3324,Z6988,Z3324,Z3324⟩⟩,⟨⟨Z713,(R Z4640 u120 120),(R Z7807 u122 122),Z713⟩,⟨(R (R Z1844 u34 34) u40 40),(R Z5650 u120 120),(R (R Z1844 u34 34) u40 40),(R (R Z1844 u34 34) u40 40)⟩,⟨Z2700,Z6587,Z2700,Z2700⟩,⟨Z3575,Z7116,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3797,Z7429,(R Z165 u20 20)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R (R Z4887 u42 42) u72 72) u106 106),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2219,(R Z5812 u102 102),Z2219,Z2219⟩,⟨(R u127 Z3050 127),(R Z6789 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4030 u72 72),(R Z7633 u34 34),(R u65 Z447 65)⟩,⟨(R (R Z1416 u20 20) u26 26),Z5052,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2357,Z6066,Z2357,Z2357⟩,⟨Z3219,(R (R Z6880 u68 68) u122 122),Z3219,Z3219⟩⟩,⟨⟨Z614,Z4456,(R Z7735 u34 34),Z614⟩,⟨(R Z1628 u24 24),(R (R (R (R Z5457 u42 42) u87 87) u96 96) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2541,(R Z6412 u34 34),Z2541,Z2541⟩,⟨Z3395,(R Z7008 u122 122),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z734 15),(R Z4712 u120 120),(R Z7841 u122 122),(R u15 Z734 15)⟩,⟨Z1892,(R Z5678 u102 102),Z1892,Z1892⟩,⟨(R u113 Z2744 113),(R Z6626 u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3617,Z7137,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,Z7168,(R u65 Z24 65)⟩,⟨(R u15 Z763 15),(R Z4755 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1950 u34 34) u40 40),(R (R (R Z5722 u96 96) u102 102) u120 120),(R (R Z1950 u34 34) u40 40),(R (R Z1950 u34 34) u40 40)⟩,⟨(R u63 Z2815 63),Z6703,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z249,Z3858,Z7479,Z249⟩,⟨(R u90 Z1262 90),(R (R Z4955 u87 87) u96 96),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2260,(R (R Z5849 u42 42) u106 106),Z2260,Z2260⟩,⟨Z3092,(R Z6825 u68 68),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z517 15),Z4106,Z7663,(R u15 Z517 15)⟩,⟨Z1466,(R (R Z5131 u42 42) u106 106),Z1466,Z1466⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6118,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3256 127),Z6923,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z669,(R Z4522 u96 96),(R (R Z7762 u34 34) u122 122),Z669⟩,⟨Z1773,(R (R (R Z5493 u42 42) u87 87) u106 106),Z1773,Z1773⟩,⟨(R u113 Z2622 113),Z6514,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3465,Z7060,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3727,(R Z7353 u34 34),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R Z4836 u72 72),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,⟨(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R Z5749 u96 96),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120)⟩,⟨(R u49 Z2914 49),(R Z6729 u68 68),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3884,(R Z7593 u34 34),(R u15 Z314 15)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u122 122),Z5001,(R (R u90 (R Z1340 u82 82) 90) u122 122),(R (R u90 (R Z1340 u82 82) 90) u122 122)⟩,⟨(R Z2289 u106 106),(R Z5978 u68 68),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3128 63),(R (R Z6843 u34 34) u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4162 u42 42) u106 106),(R Z7687 u122 122),(R u79 Z557 79)⟩,⟨Z1500,Z5155,Z1500,Z1500⟩,⟨(R u104 Z2494 104),Z6162,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3274 63),Z6971,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z697,(R Z4578 u120 120),Z7788,Z697⟩,⟨Z1811,(R (R (R Z5618 u42 42) u102 102) u106 106),Z1811,Z1811⟩,⟨(R Z2670 u20 20),(R Z6561 u34 34),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3525,Z7103,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,Z7383,(R u65 Z128 65)⟩,⟨Z1023,(R (R (R Z4861 u42 42) u72 72) u106 106),Z1023,Z1023⟩,⟨(R Z2131 u106 106),(R Z5794 u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z6769 u34 34) u68 68),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4004 u72 72),Z7619,(R u1 Z415 1)⟩,⟨Z1383,(R (R Z5026 u102 102) u120 120),Z1383,Z1383⟩,⟨Z2340,(R Z6019 u68 68),Z2340,Z2340⟩,⟨Z3188,(R (R Z6862 u68 68) u122 122),Z3188,Z3188⟩⟩,⟨⟨Z589,(R Z4348 u87 87),(R Z7711 u122 122),Z589⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5190 u120 120),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2528 113),(R Z6310 u34 34),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3328,(R Z6993 u34 34),Z3328,Z3328⟩⟩,⟨⟨Z717,(R (R Z4656 u42 42) u106 106),(R Z7811 u122 122),Z717⟩,⟨(R u104 Z1850 104),(R (R Z5654 u96 96) u102 102),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2707 49),Z6594,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3589,Z7120,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3813,Z7441,(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z4901 u72 72) u120 120),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2230,(R Z5816 u102 102),Z2230,Z2230⟩,⟨(R u127 Z3061 127),(R Z6807 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z459,(R (R Z4040 u72 72) u120 120),Z7641,Z459⟩,⟨(R u90 Z1423 90),Z5056,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2364,Z6078,Z2364,Z2364⟩,⟨(R Z3226 u122 122),Z6885,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z618,Z4466,(R Z7739 u34 34),Z618⟩,⟨Z1659,(R (R Z5463 u87 87) u96 96),Z1659,Z1659⟩,⟨(R u49 Z2546 49),Z6430,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3412,Z7022,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z743 79),Z4720,(R Z7845 u122 122),(R u79 Z743 79)⟩,⟨Z1897,(R (R Z5691 u42 42) u106 106),Z1897,Z1897⟩,⟨Z2755,Z6662,Z2755,Z2755⟩,⟨Z3642,Z7143,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3651,Z7149,(R u1 Z8 1)⟩,⟨(R u79 Z749 79),(R Z4733 u72 72),(R Z7850 u122 122),(R u79 Z749 79)⟩,⟨(R Z1919 u102 102),Z5707,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2767,Z6678,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z221 65),Z3827,(R Z7451 u34 34),(R u65 Z221 65)⟩,⟨(R Z1151 u24 24),Z4909,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2238,(R (R Z5822 u42 42) u106 106),Z2238,Z2238⟩,⟨Z3073,(R Z6813 u68 68),Z3073,Z3073⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4064 u87 87),(R Z7647 u34 34),(R (R Z484 u26 26) u42 42)⟩,⟨(R u90 (R u84 Z1434 84) 90),(R (R (R Z5095 u42 42) u87 87) u106 106),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨Z2377,Z6086,Z2377,Z2377⟩,⟨(R u63 Z3234 63),(R Z6891 u34 34),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4498,(R Z7745 u34 34),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5478 u87 87) u102 102) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2573 113),(R Z6445 u122 122),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3434,Z7027,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3697,(R Z7322 u34 34),(R u65 Z29 65)⟩,⟨(R u15 Z768 15),(R Z4764 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2004 104),(R Z5731 u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2846 127),(R Z6713 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z262,Z3864,Z7484,Z262⟩,⟨(R u90 Z1271 90),Z4981,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2265 u42 42),Z5868,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3114,(R Z6830 u68 68),Z3114,Z3114⟩⟩,⟨⟨(R u15 Z529 15),Z4116,Z7676,(R u15 Z529 15)⟩,⟨Z1473,(R (R Z5139 u96 96) u102 102),Z1473,Z1473⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6134,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3263 127),(R Z6936 u34 34),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z682,(R Z4538 u96 96),(R (R Z7767 u34 34) u122 122),Z682⟩,⟨Z1788,(R Z5598 u96 96),Z1788,Z1788⟩,⟨(R u113 Z2634 113),(R Z6538 u34 34),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3493,Z7069,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3735,(R Z7359 u34 34),Z88⟩,⟨Z936,(R Z4845 u72 72),Z936,Z936⟩,⟨Z2102,(R Z5756 u102 102),Z2102,Z2102⟩,⟨(R u49 Z2930 49),(R Z6737 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3943,Z7599,(R (R Z349 u72 72) u87 87)⟩,⟨Z1350,(R (R Z5009 u96 96) u120 120),Z1350,Z1350⟩,⟨Z2295,(R Z5998 u68 68),Z2295,Z2295⟩,⟨(R u127 Z3153 127),(R Z6848 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z573,(R Z4179 u120 120),(R Z7693 u34 34),Z573⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5165 u42 42) u106 106),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2509 49),Z6246,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6978,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z706,(R (R Z4610 u102 102) u120 120),(R Z7793 u122 122),Z706⟩,⟨Z1817,(R (R Z5633 u42 42) u106 106),Z1817,Z1817⟩,⟨(R u84 Z2682 84),Z6570,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3542,(R Z7108 u34 34),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z148,Z3767,(R Z7394 u122 122),Z148⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R (R Z4876 u42 42) u72 72) u106 106),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2191,(R (R (R Z5800 u42 42) u102 102) u106 106),Z2191,Z2191⟩,⟨(R u63 Z3024 63),(R Z6777 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4014 u72 72) u102 102),Z7625,(R u1 Z426 1)⟩,⟨Z1393,(R (R Z5038 u42 42) u106 106),Z1393,Z1393⟩,⟨Z2345,Z6030,Z2345,Z2345⟩,⟨Z3197,(R (R Z6873 u68 68) u122 122),Z3197,Z3197⟩⟩,⟨⟨Z601,(R Z4428 u96 96),Z7725,Z601⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5439 u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2533 113),Z6330,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3357,(R Z6999 u34 34),Z3357,Z3357⟩⟩,⟨⟨Z722,(R (R Z4668 u42 42) u106 106),(R Z7817 u122 122),Z722⟩,⟨(R u104 Z1861 104),(R Z5661 u96 96),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2727 113),Z6610,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3598,Z7126,Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3665,Z7160,(R u1 Z16 1)⟩,⟨(R u79 Z754 79),(R (R Z4740 u72 72) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1932,(R (R Z5714 u96 96) u120 120),Z1932,Z1932⟩,⟨(R Z2778 u22 22),Z6683,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u65 Z232 65),Z3831,Z7457,(R u65 Z232 65)⟩,⟨Z1247,Z4915,Z1247,Z1247⟩,⟨Z2247,(R (R Z5842 u42 42) u106 106),Z2247,Z2247⟩,⟨Z3082,(R (R Z6817 u68 68) u122 122),Z3082,Z3082⟩⟩,⟨⟨(R u90 Z491 90),(R Z4078 u96 96),(R (R Z7651 u34 34) u122 122),(R u90 Z491 90)⟩,⟨Z1447,(R Z5118 u102 102),Z1447,Z1447⟩,⟨(R (R Z2395 u102 102) u106 106),Z6094,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3247 63),Z6896,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4506,(R Z7755 u34 34),(R u79 Z647 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5486 u87 87),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2596 49),Z6473,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3455,Z7031,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3704,(R Z7333 u34 34),(R u65 Z34 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R (R (R Z4802 u72 72) u87 87) u96 96),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u104 Z2010 104),(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2870,(R (R Z6721 u34 34) u68 68),Z2870,Z2870⟩⟩,⟨⟨(R u86 Z281 86),Z3874,Z7573,(R u86 Z281 86)⟩,⟨(R u90 Z1317 90),(R Z4988 u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2276,(R Z5915 u34 34),Z2276,Z2276⟩,⟨(R Z3120 u122 122),(R Z6835 u68 68),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u79 Z543 79),Z4144,Z7680,(R u79 Z543 79)⟩,⟨Z1491,(R (R Z5145 u96 96) u120 120),Z1491,Z1491⟩,⟨(R Z2476 u40 40),Z6146,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3267 63),(R Z6961 u34 34),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z690,(R Z4550 u96 96),Z7773,Z690⟩,⟨Z1797,(R (R Z5605 u96 96) u120 120),Z1797,Z1797⟩,⟨Z2647,(R Z6550 u34 34),Z2647,Z2647⟩,⟨Z3500,Z7079,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3746,Z7364,(R u1 Z92 1)⟩,⟨(R u84 Z952 84),(R (R Z4849 u72 72) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2108 u42 42),(R (R Z5770 u42 42) u106 106),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2955 113),(R Z6742 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z3976 u72 72),Z7603,(R (R Z377 u24 24) u40 40)⟩,⟨Z1361,(R (R Z5014 u42 42) u106 106),Z1361,Z1361⟩,⟨Z2319,(R Z6010 u68 68),Z2319,Z2319⟩,⟨(R u127 Z3164 127),(R Z6854 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z581,(R Z4320 u87 87),Z7700,Z581⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R Z5174 u42 42) u106 106),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2515 49),Z6262,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3320,(R Z6982 u34 34),Z3320,Z3320⟩⟩,⟨⟨Z710,(R Z4618 u102 102),Z7804,Z710⟩,⟨Z1828,(R (R Z5637 u42 42) u106 106),Z1828,Z1828⟩,⟨(R u84 Z2689 84),Z6582,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3559,Z7113,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3774,Z7418,(R Z162 u20 20)⟩,⟨(R Z1075 u87 87),(R (R (R Z4884 u42 42) u72 72) u106 106),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2214,(R (R Z5808 u102 102) u120 120),Z2214,Z2214⟩,⟨(R u63 Z3037 63),(R (R Z6783 u34 34) u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4024 u42 42) u72 72) u106 106),Z7630,(R u65 Z440 65)⟩,⟨Z1404,Z5047,Z1404,Z1404⟩,⟨Z2351,Z6050,Z2351,Z2351⟩,⟨Z3211,(R (R Z6877 u68 68) u122 122),Z3211,Z3211⟩⟩,⟨⟨Z610,Z4448,(R Z7731 u122 122),Z610⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5447 u42 42) u87 87) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),(R Z6409 u34 34),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3380,Z7005,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z728 15),Z4686,Z7837,(R u15 Z728 15)⟩,⟨Z1874,Z5671,Z1874,Z1874⟩,⟨(R u113 Z2738 113),Z6619,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3614,(R Z7134 u34 34),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3671,Z7165,(R u65 Z21 65)⟩,⟨(R u15 Z760 15),(R Z4747 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1945 u34 34) u40 40),(R (R Z5719 u96 96) u102 102),(R (R Z1945 u34 34) u40 40),(R (R Z1945 u34 34) u40 40)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6691,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z239 65),Z3848,Z7474,(R u65 Z239 65)⟩,⟨(R (R Z1257 u17 17) u26 26),Z4919,(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨Z2251,(R (R Z5846 u42 42) u106 106),Z2251,Z2251⟩,⟨Z3087,(R Z6821 u68 68),Z3087,Z3087⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4096 u42 42) u106 106),Z7658,(R u90 Z502 90)⟩,⟨Z1457,Z5125,Z1457,Z1457⟩,⟨(R (R Z2399 u102 102) u106 106),Z6106,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3252 127),(R Z6900 u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4518 u96 96) u102 102),(R Z7759 u34 34),(R u79 Z658 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R Z5490 u42 42) u87 87) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2609 49),(R Z6495 u34 34),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3462,(R Z7036 u122 122),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3722,Z7345,(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R Z4828 u72 72),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),(R Z5746 u96 96),(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6726 u68 68),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z302 15),Z3880,(R Z7589 u34 34),(R u15 Z302 15)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u122 122),(R (R Z4995 u42 42) u106 106),(R (R u90 (R Z1336 u82 82) 90) u122 122),(R (R u90 (R Z1336 u82 82) 90) u122 122)⟩,⟨Z2286,(R Z5958 u68 68),Z2286,Z2286⟩,⟨Z3124,(R (R Z6839 u34 34) u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z551 79),(R Z4154 u102 102),(R Z7684 u122 122),(R u79 Z551 79)⟩,⟨Z1496,(R (R Z5150 u42 42) u106 106),Z1496,Z1496⟩,⟨(R u104 Z2491 104),Z6155,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u63 Z3271 63),Z6968,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z694,Z4568,Z7783,Z694⟩,⟨Z1808,Z5611,Z1808,Z1808⟩,⟨Z2664,(R Z6557 u34 34),Z2664,Z2664⟩,⟨Z3517,Z7099,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z113,Z3758,(R Z7369 u122 122),Z113⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4857 u72 72) u96 96),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2125,Z5784,Z2125,Z2125⟩,⟨Z2966,(R Z6746 u68 68),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z408 1),(R Z3998 u72 72),Z7609,(R u1 Z408 1)⟩,⟨Z1371,Z5020,Z1371,Z1371⟩,⟨Z2329,(R Z6015 u68 68),Z2329,Z2329⟩,⟨Z3177,(R Z6859 u68 68),Z3177,Z3177⟩⟩,⟨⟨Z586,(R Z4340 u87 87),Z7706,Z586⟩,⟨(R u86 Z1535 86),Z5181,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2525 113),Z6286,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3325,Z6989,Z3325,Z3325⟩⟩,⟨⟨Z714,Z4644,Z7808,Z714⟩,⟨(R u104 Z1845 104),(R Z5651 u120 120),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2701 49),Z6589,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3578,(R Z7117 u122 122),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3799,(R Z7434 u34 34),(R Z166 u20 20)⟩,⟨(R u86 Z1111 86),(R (R (R Z4888 u42 42) u72 72) u106 106),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2223,(R Z5813 u102 102),Z2223,Z2223⟩,⟨(R u127 Z3051 127),(R Z6790 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4034 u72 72),Z7638,(R u65 Z449 65)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5053,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2358,Z6067,Z2358,Z2358⟩,⟨Z3223,(R Z6881 u68 68),Z3223,Z3223⟩⟩,⟨⟨(R Z615 u68 68),(R Z4458 u120 120),(R Z7736 u34 34),(R Z615 u68 68)⟩,⟨Z1629,(R (R Z5460 u87 87) u96 96),Z1629,Z1629⟩,⟨(R u49 Z2542 49),Z6414,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3397,Z7010,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z735 15),Z4714,(R Z7842 u122 122),(R u15 Z735 15)⟩,⟨Z1893,Z5685,Z1893,Z1893⟩,⟨(R u113 Z2745 113),(R Z6627 u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3618,Z7140,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3682,Z7170,(R u65 Z25 65)⟩,⟨(R u15 Z764 15),(R Z4756 u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1977,(R (R Z5723 u96 96) u102 102),Z1977,Z1977⟩,⟨(R u63 Z2821 63),(R Z6706 u122 122),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z251,Z3860,Z7480,Z251⟩,⟨(R u90 Z1264 90),(R (R (R Z4959 u42 42) u87 87) u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2261,(R (R (R Z5850 u42 42) u106 106) u120 120),Z2261,Z2261⟩,⟨Z3094,(R Z6826 u68 68),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z518 15),Z4108,Z7664,(R u15 Z518 15)⟩,⟨Z1467,Z5134,Z1467,Z1467⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6119,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),Z6927,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z671,(R (R (R Z4526 u42 42) u96 96) u106 106),(R Z7763 u34 34),Z671⟩,⟨Z1774,(R Z5504 u87 87),Z1774,Z1774⟩,⟨(R u113 Z2623 113),Z6521,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3467,Z7063,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3729,(R Z7354 u34 34),(R u65 Z66 65)⟩,⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R Z4837 u72 72),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R Z5750 u96 96) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u49 Z2917 49),(R (R Z6730 u68 68) u122 122),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3885,(R Z7594 u34 34),(R u15 Z317 15)⟩,⟨Z1341,(R Z5002 u96 96),Z1341,Z1341⟩,⟨(R Z2290 u106 106),(R (R Z5990 u34 34) u68 68),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u63 Z3137 63),(R (R Z6844 u34 34) u68 68),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z562,(R (R Z4164 u42 42) u106 106),(R Z7688 u34 34),Z562⟩,⟨Z1503,Z5156,Z1503,Z1503⟩,⟨(R u104 Z2495 104),Z6163,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3290,(R Z6972 u34 34),Z3290,Z3290⟩⟩,⟨⟨Z702,(R Z4580 u120 120),Z7789,Z702⟩,⟨Z1812,(R Z5621 u102 102),Z1812,Z1812⟩,⟨(R Z2671 u20 20),(R Z6562 u34 34),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3536,Z7104,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,Z7389,(R u65 Z129 65)⟩,⟨Z1037,(R Z4866 u72 72),Z1037,Z1037⟩,⟨(R Z2133 u106 106),(R (R (R Z5796 u42 42) u102 102) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6770 u68 68),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4006 u72 72) u96 96),Z7620,(R u1 Z420 1)⟩,⟨Z1388,(R Z5027 u102 102),Z1388,Z1388⟩,⟨Z2341,(R Z6022 u68 68),Z2341,Z2341⟩,⟨Z3190,(R Z6869 u68 68),Z3190,Z3190⟩⟩,⟨⟨Z590,(R Z4364 u87 87),Z7718,Z590⟩,⟨(R u90 Z1545 90),(R Z5191 u120 120),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2529 113),(R Z6311 u34 34),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3335,(R Z6995 u34 34),Z3335,Z3335⟩⟩,⟨⟨Z718,(R (R Z4660 u42 42) u106 106),Z7812,Z718⟩,⟨Z1852,(R Z5655 u96 96),Z1852,Z1852⟩,⟨(R u49 Z2713 49),Z6595,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3591,Z7122,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3814,(R Z7444 u34 34),(R u1 Z200 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z4902 u72 72) u120 120),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2231,(R (R Z5818 u42 42) u106 106),Z2231,Z2231⟩,⟨(R u127 Z3062 127),(R (R Z6808 u34 34) u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4042 u72 72),(R Z7642 u122 122),(R Z480 u26 26)⟩,⟨(R u90 Z1424 90),(R Z5090 u87 87),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2368,Z6079,Z2368,Z2368⟩,⟨Z3227,Z6886,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z619 15),(R Z4470 u96 96),(R (R Z7740 u34 34) u122 122),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5464 u87 87) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6434,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3417,Z7023,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z744 79),(R Z4722 u120 120),Z7846,(R u79 Z744 79)⟩,⟨Z1911,(R (R Z5692 u42 42) u106 106),Z1911,Z1911⟩,⟨Z2756,Z6663,Z2756,Z2756⟩,⟨Z3644,(R Z7144 u122 122),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36241 ok36241)
