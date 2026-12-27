import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s28778 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117660831105068) (lf 8560181064089500958776) (lf 57349)) (node (lf 11363716799950966136882) (lf 1135030259721961500) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1126021967331868826) (lf 9150566957436944203852) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1007727) (lf 14966161500) (lf 1007727) (lf 1007727))) (node (node (lf 3154255887) (lf 1117002669690388552) (lf 3154255887) (lf 3154255887)) (node (lf 33538661785629) (lf 1117010363385823276) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892455) (lf 14966423588) (lf 1892455) (lf 1892455)) (node (lf 3473693) (lf 8560199052099731406856) (lf 3473693) (lf 3473693))) (node (node (lf 188431) (lf 7527055287578597376016) (lf 188431) (lf 188431)) (node (lf 4899528713) (lf 981894675969933364) (lf 4899528713) (lf 4899528713)) (node (lf 110016382146554406048989228) (lf 14966161444) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3162443) (lf 1098986070614114372) (lf 3162443) (lf 3162443))) (node (node (lf 25841543503883) (lf 136347495268380) (lf 25841543503883) (lf 25841543503883)) (node (lf 16174932169) (lf 918844280247222336) (lf 16174932169) (lf 16174932169)) (node (lf 16712130775) (lf 1099000916973879352) (lf 16712130775) (lf 16712130775)) (node (lf 3449251) (lf 1099005860212703268) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483101701) (lf 1080959579020197934) (lf 891816087560699964) (lf 2483101701)) (node (lf 9076653869361651925142) (lf 112155286732844) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778331) (lf 9298167937122211463254) (lf 778331) (lf 778331)) (node (lf 1958111) (lf 882782501905924104) (lf 1958111) (lf 1958111))) (node (node (lf 1224996691971784712) (lf 1008923977362178134) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1564847) (lf 1116988373152989230) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 111063493345354) (lf 15503777959) (lf 15503777959)) (node (lf 3162411) (lf 765703205513674790) (lf 3162411) (lf 3162411))) (node (node (lf 1564815) (lf 8264961079325340647440) (lf 1564815) (lf 1564815)) (node (lf 1044945627757707400) (lf 1135020364117164084) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040714415) (lf 1004418176765280294) (lf 16040714415) (lf 16040714415)) (node (lf 3277139) (lf 134149814780012) (lf 3277139) (lf 3277139))) (node (node (lf 33538124898341) (lf 131948911951900) (lf 33538124898341) (lf 33538124898341)) (node (lf 1008919579920498832) (lf 1117005965339246656) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 8121032761) (lf 945863680263340100) (lf 8121032761) (lf 8121032761)) (node (lf 10939293724) (lf 6936804527508742930474) (lf 10939293724) (lf 10939293724)))) (node (node (node (lf 1122313) (lf 1135014320695902262) (lf 1098986069003436100) (lf 1122313)) (node (lf 94905178124558541550665754) (lf 918836583665713196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 105012487553032) (lf 942187) (lf 942187)) (node (lf 17249050865) (lf 1098953083654012936) (lf 17249050865) (lf 17249050865))) (node (node (lf 1237127) (lf 1117024662070427760) (lf 1237127) (lf 1237127)) (node (lf 11953832472922519257092) (lf 8265060175009817395246) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136904835899593) (lf 134149814779999) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309875) (lf 93467884355626) (lf 3309875) (lf 3309875))) (node (node (lf 417827) (lf 8265042144118633463824) (lf 417827) (lf 417827)) (node (lf 8634058124478226456770) (lf 7527109351664846848054) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577896691) (lf 122606955757610) (lf 16577896691) (lf 16577896691)) (node (lf 3408225) (lf 97862709297188) (lf 3408225) (lf 3408225))) (node (node (lf 11745452175) (lf 112155286831132) (lf 11745452175) (lf 11745452175)) (node (lf 2007251) (lf 8855355999663247949896) (lf 2007251) (lf 2007251)) (node (lf 8255135803) (lf 945864786217418822) (lf 8255135803) (lf 8255135803)) (node (lf 1116982327450206224) (lf 1044928579286925354) (lf 1116982327450206224) (lf 1116982327450206224)))) (node (node (node (lf 11476770955) (lf 117660831105088) (lf 11476770955) (lf 11476770955)) (node (lf 35738222026805) (lf 1008916274136809516) (lf 35738222026805) (lf 35738222026805)) (node (lf 8929278100447367282850) (lf 1004413776705437704) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3482023) (lf 828737105475076104) (lf 3482023) (lf 3482023))) (node (node (lf 6107389979) (lf 1134986279256293392) (lf 6107389979) (lf 6107389979)) (node (lf 113812943986823) (lf 102258876825652) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846250187) (lf 122608834625572) (lf 16846250187) (lf 16846250187)) (node (lf 3473729) (lf 1044936278015803448) (lf 3473729) (lf 3473729))) (node (node (lf 11745419399) (lf 9298140877041540218896) (lf 11745419399) (lf 11745419399)) (node (lf 112713499443340) (lf 8265123229802647207990) (lf 112713499443340) (lf 112713499443340)) (node (lf 13724936101522781798452) (lf 1098983324385181746) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3244397) (lf 103361341259812) (lf 3244397) (lf 3244397))) (node (node (lf 92487031319405306755432466) (lf 963882476215304220) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8120967255) (lf 8855446071655795523656) (lf 8120967255) (lf 8120967255)) (node (lf 68727329235005) (lf 1044946177043005514) (lf 68727329235005) (lf 68727329235005)) (node (lf 123158389325852) (lf 9002920932959310135346) (lf 123158389325852) (lf 123158389325852))))) (node (node (node (node (lf 548869) (lf 131952334995500) (lf 1098979471933538360) (lf 548869)) (node (lf 31339772698647) (lf 819750793317302316) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725987057755) (lf 9298167931624653324364) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105595) (lf 127550597431391) (lf 2105595) (lf 2105595))) (node (node (lf 9731956875) (lf 1135017070347386952) (lf 9731956875) (lf 9731956875)) (node (lf 1548474) (lf 1117012562409111596) (lf 1548474) (lf 1548474)) (node (lf 7047274535) (lf 122606956150826) (lf 7047274535) (lf 7047274535)) (node (lf 3408159) (lf 93467883946020) (lf 3408159) (lf 3408159))) (node (node (lf 1319067) (lf 819734300642934800) (lf 1319067) (lf 1319067)) (node (lf 57729259970569) (lf 1135017065582231604) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 1004396186532397094) (lf 1957999) (lf 1957999)) (node (lf 3293515) (lf 111060070400074) (lf 3293515) (lf 3293515))) (node (node (lf 90068884478223274941366282) (lf 918829986595848220) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16174932113) (lf 1008916274136809536) (lf 16174932113) (lf 16174932113)) (node (lf 16577781975) (lf 1004411581171810364) (lf 16577781975) (lf 16577781975)) (node (lf 3277179) (lf 6936777503711955402790) (lf 3277179) (lf 3277179)))) (node (node (node (lf 1543577607) (lf 123158389325876) (lf 1044938474623041596) (lf 1543577607)) (node (lf 35737953558581) (lf 123151745187884) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827035) (lf 9150593986731289870426) (lf 1827035) (lf 1827035)) (node (lf 2105473) (lf 76974941503496) (lf 2105473) (lf 2105473))) (node (node (lf 1187983) (lf 1008926174237950042) (lf 1187983) (lf 1187983)) (node (lf 11806492703664705601568) (lf 1008901980485582894) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642341) (lf 115458116935762) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309867) (lf 882796795825520678) (lf 3309867) (lf 3309867))) (node (node (lf 4362346525) (lf 8264979093723850162192) (lf 4362346525) (lf 4362346525)) (node (lf 99740291233317385855918146) (lf 1117010363385823284) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1657386792662171752) (lf 1044957720237375526) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3178841) (lf 882796790993436708) (lf 3178841) (lf 3178841))) (node (node (lf 1351112876580225060) (lf 918834384642424860) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 1080987069563076752) (lf 1008926169741606976) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 136905641238713) (lf 1044942878508122180) (lf 136905641238713) (lf 136905641238713)) (node (lf 783715955024183312) (lf 9002839863767970807850) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 1188989884648439812) (lf 963877535123947578) (lf 8560235117180634153034) (lf 1188989884648439812)) (node (lf 138001394393267) (lf 109955995140140) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990885) (lf 860280996443275272) (lf 1990885) (lf 1990885)) (node (lf 17248952545) (lf 7305676339897124077576) (lf 17248952545) (lf 17248952545))) (node (node (lf 14429642887) (lf 1135043458626453624) (lf 14429642887) (lf 14429642887)) (node (lf 13758963909) (lf 9150512897748741242926) (lf 13758963909) (lf 13758963909)) (node (lf 16712081641) (lf 105014769303588) (lf 16712081641) (lf 16712081641)) (node (lf 3359031) (lf 828760197366743090) (lf 3359031) (lf 3359031))) (node (node (lf 29140078338053) (lf 7600977371862391160848) (lf 29140078338053) (lf 29140078338053)) (node (lf 8634058124478159274122) (lf 1080963973643763766) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880275) (lf 860288695843356722) (lf 16577880275) (lf 16577880275)) (node (lf 3539297) (lf 909828284765110308) (lf 3539297) (lf 3539297))) (node (node (lf 1433745) (lf 123151745286172) (lf 1433745) (lf 1433745)) (node (lf 5839151175) (lf 8855365006862502707272) (lf 5839151175) (lf 5839151175)) (node (lf 16980599003) (lf 1044943978019749958) (lf 16980599003) (lf 16980599003)) (node (lf 95668450738204) (lf 828760194145517618) (lf 95668450738204) (lf 95668450738204)))) (node (node (node (lf 11476885643) (lf 123158389325888) (lf 11476885643) (lf 11476885643)) (node (lf 33539064504365) (lf 927853678659469356) (lf 33539064504365) (lf 33539064504365)) (node (lf 7047258181) (lf 122604674056200) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 7453331357280361742344) (lf 3211529) (lf 3211529))) (node (node (lf 119859250946186) (lf 79169132527632) (lf 119859250946186) (lf 119859250946186)) (node (lf 127008023109831) (lf 109955995140148) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930667) (lf 115461539381284) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178821) (lf 891816089708183612) (lf 3178821) (lf 3178821))) (node (node (lf 1515687) (lf 95660598984732) (lf 1515687) (lf 1515687)) (node (lf 12322920488879339913230) (lf 9298276005921082507318) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980549875) (lf 1004410481391730744) (lf 16980549875) (lf 16980549875)) (node (lf 3408241) (lf 107758314094628) (lf 3408241) (lf 3408241))) (node (node (lf 133053122240674) (lf 1117004865827602460) (lf 133053122240674) (lf 133053122240674)) (node (lf 189122443133000) (lf 9298239987019668127816) (lf 189122443133000) (lf 189122443133000)) (node (lf 114852675792889672121417788) (lf 122609103372362) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (node (lf 138551552344092) (lf 9003056040948131495986) (lf 138551552344092) (lf 138551552344092))))) (node (node (node (node (lf 286739) (lf 95668450787374) (lf 7305793462074738245692) (lf 286739)) (node (lf 93696104730989123407757334) (lf 927837185984806956) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605853) (lf 8265105228598277226574) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105535) (lf 1099005867393450088) (lf 2105535) (lf 2105535))) (node (node (lf 11745222791) (lf 981897979403911246) (lf 11745222791) (lf 11745222791)) (node (lf 2064573) (lf 1135030259721961516) (lf 2064573) (lf 2064573)) (node (lf 16040927463) (lf 105015709630520) (lf 16040927463) (lf 16040927463)) (node (lf 3195173) (lf 107761535320100) (lf 3195173) (lf 3195173))) (node (node (lf 1826977) (lf 918813493921480720) (lf 1826977) (lf 1826977)) (node (lf 110514274869385) (lf 1080976068271767604) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449731119) (lf 1004403883113906214) (lf 7449731119) (lf 7449731119)) (node (lf 3359055) (lf 115458116911186) (lf 3359055) (lf 3359055))) (node (node (lf 129205167055019) (lf 102258474123292) (lf 129205167055019) (lf 129205167055019)) (node (lf 16175079629) (lf 927853678659469376) (lf 16175079629) (lf 16175079629)) (node (lf 2039929) (lf 105015977803836) (lf 2039929) (lf 2039929)) (node (lf 3506557) (lf 7231970444888118886438) (lf 3506557) (lf 3506557)))) (node (node (node (lf 11208302727) (lf 138546787147828) (lf 9003056046445689634876) (lf 11208302727)) (node (lf 1405189058732695606) (lf 100059853537324) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 6510321697) (lf 9150666047623862812768) (lf 6510321697) (lf 6510321697)) (node (lf 8658067521) (lf 765686706262540296) (lf 8658067521) (lf 8658067521))) (node (node (lf 1187981) (lf 1135026963804553306) (lf 1187981) (lf 1187981)) (node (lf 614467) (lf 7600959373956556062766) (lf 614467) (lf 614467)) (node (lf 13282196222757368004680) (lf 14966423644) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3359023) (lf 91268861231142) (lf 3359023) (lf 3359023))) (node (node (lf 6510092321) (lf 981863889644290064) (lf 6510092321) (lf 6510092321)) (node (lf 99740291233317385788735498) (lf 1117012562409111604) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974511) (lf 1098983323579875366) (lf 1974511) (lf 1974511)) (node (lf 3391835) (lf 882798990016725028) (lf 3391835) (lf 3391835))) (node (node (lf 1433647) (lf 1135007169977434140) (lf 1433647) (lf 1433647)) (node (lf 12470512451469747699730) (lf 1135030259721961536) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1121531563521933496) (lf 107759388057668) (lf 1121531563521933496) (lf 1121531563521933496)) (node (lf 107212047908880) (lf 8560136020396645777450) (lf 107212047908880) (lf 107212047908880)))) (node (node (node (lf 1122439) (lf 1135009371618508858) (lf 1099005860212703324) (lf 1122439)) (node (lf 138001260109995) (lf 119852807749676) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990887) (lf 860290892048072712) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 6936777487219280986120) (lf 3195139) (lf 3195139))) (node (node (lf 1319049) (lf 79169132396560) (lf 1319049) (lf 1319049)) (node (lf 1630279) (lf 9298167915131978907694) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 105015708942372) (lf 1925227) (lf 1925227)) (node (lf 3359035) (lf 1044932979480920114) (lf 3359035) (lf 3359035))) (node (node (lf 88255274414894044026257412) (lf 9298077826646756917264) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 59929625469003) (lf 8265042165009354391606) (lf 59929625469003) (lf 59929625469003)) (node (lf 16309182643) (lf 882803389875388466) (lf 16309182643) (lf 16309182643)) (node (lf 3260771) (lf 101162317971492) (lf 3260771) (lf 3260771))) (node (node (lf 1466419) (lf 927851479636181020) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 8265105225299742343240) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250203) (lf 122608834936902) (lf 16846250203) (lf 16846250203)) (node (lf 13086752796) (lf 7231970451485188653106) (lf 13086752796) (lf 13086752796)))) (node (node (node (lf 9664831626) (lf 136352529055808) (lf 9664831626) (lf 9664831626)) (node (lf 68723570860077) (lf 1080976068271767596) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315693605) (lf 105012488142856) (lf 7315693605) (lf 7315693605)) (node (lf 3375377) (lf 9002857859474782650376) (lf 3375377) (lf 3375377))) (node (node (lf 10478164998020239958042) (lf 963849490866208784) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8486430125394151096454) (lf 119852807749684) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129722662957) (lf 6376095780) (lf 62129722662957) (lf 62129722662957)) (node (lf 3293509) (lf 1044938477039059004) (lf 3293509) (lf 3293509))) (node (node (lf 15637733513) (lf 4295327772) (lf 15637733513) (lf 15637733513)) (node (lf 13893165199) (lf 1116994970222854202) (lf 13893165199) (lf 13893165199)) (node (lf 16980549861) (lf 122607895281720) (lf 16980549861) (lf 16980549861)) (node (lf 3539313) (lf 108857825738788) (lf 3539313) (lf 3539313))) (node (node (lf 64325255864371) (lf 1117010363385823260) (lf 64325255864371) (lf 64325255864371)) (node (lf 67626072694859) (lf 8265069198701746569292) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609606975676) (lf 1044950575089516626) (lf 1153060609606975676) (lf 1153060609606975676)) (node (lf 102265520603180) (lf 7748479288848530505784) (lf 102265520603180) (lf 102265520603180))))) (node (node (node (node (lf 1597575) (lf 927837191689322542) (lf 882808888305942588) (lf 1597575)) (node (lf 135801968418983) (lf 100059182432300) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718491165) (lf 9150566962934502342742) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056383) (lf 765688911594078216) (lf 2056383) (lf 2056383))) (node (node (lf 1187857) (lf 1135020366734786638) (lf 1187857) (lf 1187857)) (node (lf 516151) (lf 837765192095268910) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 122608700981316) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 9395994660) (lf 3326245) (lf 3326245))) (node (node (lf 1826971) (lf 1080943082922737680) (lf 1826971) (lf 1826971)) (node (lf 15638012101) (lf 981897974504865844) (lf 15638012101) (lf 15638012101)) (node (lf 16040943823) (lf 1004410480183771174) (lf 16040943823) (lf 16040943823)) (node (lf 3539279) (lf 9396125788) (lf 3539279) (lf 3539279))) (node (node (lf 1053944579064422562) (lf 113254932578332) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 15101141137) (lf 1080976068271767616) (lf 15101141137) (lf 15101141137)) (node (lf 66528306077753) (lf 891820491177246788) (lf 66528306077753) (lf 66528306077753)) (node (lf 3408255) (lf 9002893904764476096550) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11208417415) (lf 1008906383028650038) (lf 9002902928456405270596) (lf 11208417415)) (node (lf 2039993) (lf 1080963973643681836) (lf 2039993) (lf 2039993)) (node (lf 876645) (lf 12818571300) (lf 876645) (lf 876645)) (node (lf 8657969249) (lf 882780298319003656) (lf 8657969249) (lf 8657969249))) (node (node (lf 3422773267) (lf 1117015863829921888) (lf 3422773267) (lf 3422773267)) (node (lf 1663171) (lf 8855337970971087274030) (lf 1663171) (lf 1663171)) (node (lf 136904835915977) (lf 12818940012) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522863) (lf 846770197829746730) (lf 3522863) (lf 3522863))) (node (node (lf 1335331) (lf 7527172381168909221904) (lf 1335331) (lf 1335331)) (node (lf 120410282221707) (lf 1135030259721961524) (lf 120410282221707) (lf 120410282221707)) (node (lf 7852679251) (lf 882810541734133802) (lf 7852679251) (lf 7852679251)) (node (lf 3244381) (lf 93465736462372) (lf 3244381) (lf 3244381))) (node (node (lf 11142328850567594852390) (lf 1008908577555300380) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16309248211) (lf 7600977402648716738632) (lf 16309248211) (lf 16309248211)) (node (lf 8389615707) (lf 1099000917779185732) (lf 8389615707) (lf 8389615707)) (node (lf 963859940119330832) (lf 8560172049193664806954) (lf 963859940119330832) (lf 963859940119330832)))) (node (node (node (lf 2885902347) (lf 112161125400640) (lf 2885902347) (lf 2885902347)) (node (lf 9224227824150620029082) (lf 138546787123244) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925315) (lf 891817738707189768) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 7231952413996934955016) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 963849490866077712) (lf 1269787) (lf 1269787)) (node (lf 98531217785703672605851654) (lf 927841584031383604) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8255266859) (lf 107764957872164) (lf 8255266859) (lf 8255266859)) (node (lf 3350935) (lf 882806691430170680) (lf 3350935) (lf 3350935))) (node (node (lf 10846928735012479320070) (lf 8265105194513416765456) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13758980293) (lf 8265060179407863906358) (lf 13758980293) (lf 13758980293)) (node (lf 13724936103172250681444) (lf 1044940128856637490) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3211625) (lf 909830483788398628) (lf 3211625) (lf 3211625))) (node (node (lf 63225878454323) (lf 1080973869248479260) (lf 63225878454323) (lf 63225878454323)) (node (lf 1108007568553951382) (lf 8265123239698251857992) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727732084845) (lf 945866978798223434) (lf 68727732084845) (lf 68727732084845)) (node (lf 117660831105052) (lf 9002857882564526833714) (lf 117660831105052) (lf 117660831105052)))) (node (node (node (lf 13691388045) (lf 963880284506996808) (lf 13691388045) (lf 13691388045)) (node (lf 68723839311925) (lf 1117005965339246636) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443580645) (lf 1098953083654496264) (lf 16443580645) (lf 16443580645)) (node (lf 3522833) (lf 9002893888271801679880) (lf 3522833) (lf 3522833))) (node (node (lf 270351) (lf 1116971880478507024) (lf 270351) (lf 270351)) (node (lf 4899528773) (lf 138546787123252) (lf 4899528773) (lf 4899528773)) (node (lf 68726792429613) (lf 127558314950692) (lf 68726792429613) (lf 68726792429613)) (node (lf 3227975) (lf 909834886264209476) (lf 3227975) (lf 3227975))) (node (node (lf 15637880969) (lf 117653515894812) (lf 15637880969) (lf 15637880969)) (node (lf 15101190349) (lf 9298059835337991585850) (lf 15101190349) (lf 15101190349)) (node (lf 8121147447) (lf 105015709368376) (lf 8121147447) (lf 8121147447)) (node (lf 3309941) (lf 111057922768932) (lf 3309941) (lf 3309941))) (node (node (lf 33538930286629) (lf 1117012562409111580) (lf 33538930286629) (lf 33538930286629)) (node (lf 138003407855819) (lf 9150548943038434689100) (lf 138003407855819) (lf 138003407855819)) (node (lf 140754468896956) (lf 122609640243282) (lf 140754468896956) (lf 140754468896956)) (node (lf 109964249595948) (lf 9002857885863061717048) (lf 109964249595948) (lf 109964249595948)))))) (node (node (node (node (node (lf 90117) (lf 119857706909740) (lf 8560199078488010473528) (lf 90117)) (node (lf 11363716799950966136868) (lf 1135039055815114780) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1126021967331803290) (lf 9298140910026889052236) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 974959) (lf 134148203995228) (lf 974959) (lf 974959))) (node (node (lf 5301739535) (lf 1117002671837872200) (lf 5301739535) (lf 5301739535)) (node (lf 68723570810925) (lf 1135024762163740716) (lf 68723570810925) (lf 68723570810925)) (node (lf 7449944167) (lf 91268861124646) (lf 7449944167) (lf 7449944167)) (node (lf 3490077) (lf 1044909887589253128) (lf 3490077) (lf 3490077))) (node (node (lf 516111) (lf 8043564121643404345360) (lf 516111) (lf 516111)) (node (lf 57729259986953) (lf 1008916274136809524) (lf 57729259986953) (lf 57729259986953)) (node (lf 110016824881924623630434348) (lf 134153237332004) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3195211) (lf 108861047144518) (lf 3195211) (lf 3195211))) (node (node (lf 58827026571307) (lf 138546786959388) (lf 58827026571307) (lf 58827026571307)) (node (lf 13893181585) (lf 927851479636181056) (lf 13893181585) (lf 13893181585)) (node (lf 16712130743) (lf 882810542942093372) (lf 16712130743) (lf 16712130743)) (node (lf 3539321) (lf 134148204101668) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630585349) (lf 10939269172) (lf 909830484996472892) (lf 4630585349)) (node (lf 9076653869361651826838) (lf 113254932578348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778327) (lf 9150666042126304673878) (lf 778327) (lf 778327)) (node (lf 1958079) (lf 891789701160681480) (lf 1958079) (lf 1958079))) (node (node (lf 149535729000456) (lf 1117010366271782998) (lf 149535729000456) (lf 149535729000456)) (node (lf 11806208975238779568160) (lf 900815587818078254) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9076870068535266164902) (lf 111060070424650) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195179) (lf 801732002532704294) (lf 3195179) (lf 3195179))) (node (node (lf 1826959) (lf 9150404794865009737744) (lf 1826959) (lf 1826959)) (node (lf 1663051) (lf 981902372551442484) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 105014501277734) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3293523) (lf 765703198936973348) (lf 3293523) (lf 3293523))) (node (node (lf 59926403964965) (lf 136347495333916) (lf 59926403964965) (lf 59926403964965)) (node (lf 1080977173958426768) (lf 1135020364117164096) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 113643749955258445950943288) (lf 1004418178778546244) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 10939293740) (lf 828755796099006506) (lf 10939293740) (lf 10939293740)))) (node (node (node (lf 40133315338245) (lf 102265520652346) (lf 1098987168514932806) (lf 40133315338245)) (node (lf 94905178124558541550600218) (lf 1008908577555300396) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106994141370981130044981282) (lf 74773166325768) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050849) (lf 6789167505832317108232) (lf 17249050849) (lf 17249050849))) (node (node (lf 1499287) (lf 1135039058432458864) (lf 1499287) (lf 1499287)) (node (lf 97926681079912863791333380) (lf 9150503890549486485550) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16712016101) (lf 134155385012340) (lf 16712016101) (lf 16712016101)) (node (lf 3326259) (lf 1044928581434409002) (lf 3326259) (lf 3326259))) (node (node (lf 1368227) (lf 8855337954478412857360) (lf 1368227) (lf 1368227)) (node (lf 8043708269824413548682) (lf 900819985864589366) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846332147) (lf 1044940128319766570) (lf 16846332147) (lf 16846332147)) (node (lf 3473761) (lf 1098976173398310948) (lf 3473761) (lf 3473761))) (node (node (lf 16040452267) (lf 113254932676636) (lf 16040452267) (lf 16040452267)) (node (lf 2007237) (lf 9150503904843137646664) (lf 2007237) (lf 2007237)) (node (lf 114248065300118170422165562) (lf 945864779774967878) (lf 114248065300118170422165562) (lf 114248065300118170422165562)) (node (lf 1134996725959720976) (lf 9003056036550084984874) (lf 1134996725959720976) (lf 1134996725959720976)))) (node (node (node (lf 13624254603) (lf 119857706909760) (lf 13624254603) (lf 13624254603)) (node (lf 35738222026797) (lf 1080973869248479276) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876069) (lf 945830694914506760) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 9002839845076273135624) (lf 3547567) (lf 3547567))) (node (node (lf 12550627467) (lf 783705503087034384) (lf 12550627467) (lf 12550627467)) (node (lf 127008023060679) (lf 963872580610506804) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846250155) (lf 111063492804644) (lf 16846250155) (lf 16846250155)) (node (lf 3506497) (lf 101164465881144) (lf 3506497) (lf 3506497))) (node (node (lf 15503581351) (lf 9150593946049359642640) (lf 15503581351) (lf 15503581351)) (node (lf 1695823) (lf 9150593966940080570422) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250566708) (lf 1099000916571226162) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3342701) (lf 1098981670956531748) (lf 3342701) (lf 3342701))) (node (node (lf 133603213631667) (lf 981896874993221660) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120885321) (lf 9150593976835685220424) (lf 8120885321) (lf 8120885321)) (node (lf 68726792364093) (lf 1044957722653294666) (lf 68726792364093) (lf 68726792364093)) (node (lf 131952334995484) (lf 9002956961756329164850) (lf 131952334995484) (lf 131952334995484))))) (node (node (node (node (lf 90119) (lf 136350381572140) (lf 1044936275868319800) (lf 90119)) (node (lf 30239992635415) (lf 95661806960684) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555816989) (lf 9298239989218691383372) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105591) (lf 127558314983528) (lf 2105591) (lf 2105591))) (node (node (lf 9731956871) (lf 927853684363739212) (lf 9731956871) (lf 9731956871)) (node (lf 16912982202) (lf 1135026961187029036) (lf 16912982202) (lf 16912982202)) (node (lf 7449927719) (lf 105015306977330) (lf 7449927719) (lf 7449927719)) (node (lf 3473695) (lf 97865930522660) (lf 3473695) (lf 3473695))) (node (node (lf 1319063) (lf 837748699420852240) (lf 1319063) (lf 1319063)) (node (lf 7047028745) (lf 963882476215304244) (lf 7047028745) (lf 7047028745)) (node (lf 7584211051) (lf 860285396503117862) (lf 7584211051) (lf 7584211051)) (node (lf 3342667) (lf 1044946173620453450) (lf 3342667) (lf 3342667))) (node (node (lf 90068884532266470469812234) (lf 981880382318559260) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15101173961) (lf 1080973869248479296) (lf 15101173961) (lf 15101173961)) (node (lf 16577781943) (lf 105015977672764) (lf 16577781943) (lf 16577781943)) (node (lf 3375485) (lf 9002812839971183280166) (lf 3375485) (lf 3375485)))) (node (node (node (lf 2617319431) (lf 131952334995508) (lf 103361341521980) (lf 2617319431)) (node (lf 66524279136309) (lf 131948911951916) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827031) (lf 9298167939321234718810) (lf 1827031) (lf 1827031)) (node (lf 8658067577) (lf 1044912088491556872) (lf 8658067577) (lf 8658067577))) (node (node (lf 9731940489) (lf 1008926176385433690) (lf 9731940489) (lf 9731940489)) (node (lf 11806492703664705568800) (lf 1116988373153087534) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528037642313) (lf 122609640505426) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326251) (lf 891803995080278054) (lf 3326251) (lf 3326251))) (node (node (lf 6509830173) (lf 900799095143661584) (lf 6509830173) (lf 6509830173)) (node (lf 99739700883462732043010058) (lf 1135024762163740724) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657395039200723052) (lf 105014501408806) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3211609) (lf 91266713174052) (lf 3211609) (lf 3211609))) (node (node (lf 1351139264859291684) (lf 963870381587218460) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1728595) (lf 1135026961187029056) (lf 1728595) (lf 1728595)) (node (lf 1153058410315284712) (lf 1044942872669577284) (lf 1153058410315284712) (lf 1153058410315284712)) (node (lf 89619861766160) (lf 7231970447087142141994) (lf 89619861766160) (lf 89619861766160)))) (node (node (node (lf 1188989885118226438) (lf 1008908582051905594) (lf 1044946171204436042) (lf 1188989885118226438)) (node (lf 103916399583387) (lf 112155286831148) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876163) (lf 860285394489851912) (lf 1876163) (lf 1876163)) (node (lf 1157563659344281824) (lf 8560054936911655288840) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 14429905047) (lf 79167790219280) (lf 14429905047) (lf 14429905047)) (node (lf 15369576645) (lf 9298086850338686091310) (lf 15369576645) (lf 15369576645)) (node (lf 16175145161) (lf 122606955348004) (lf 16175145161) (lf 16175145161)) (node (lf 3424567) (lf 846774595876257842) (lf 3424567) (lf 3424567))) (node (node (lf 10773348927599370608674) (lf 8043699229632225706000) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1679437) (lf 1135007169977516086) (lf 1679437) (lf 1679437)) (node (lf 16577880243) (lf 1004403883919212594) (lf 16577880243) (lf 16577880243)) (node (lf 3162467) (lf 945857082320945188) (lf 3162467) (lf 3162467))) (node (node (lf 1974447) (lf 136347495432220) (lf 1974447) (lf 1974447)) (node (lf 7986667603) (lf 9150512912042392404040) (lf 7986667603) (lf 7986667603)) (node (lf 16980598971) (lf 1044957722384859206) (lf 16980598971) (lf 16980598971)) (node (lf 10939170844) (lf 8560118010396182773810) (lf 10939170844) (lf 10939170844)))) (node (node (node (lf 13624369291) (lf 131952334995520) (lf 13624369291) (lf 13624369291)) (node (lf 33539064504349) (lf 963882476215304236) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047258149) (lf 1044940126038065160) (lf 7047258149) (lf 7047258149)) (node (lf 3260681) (lf 846751502910849032) (lf 3260681) (lf 3260681))) (node (node (lf 1279055281669775386) (lf 900799095143497744) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 118211393151111) (lf 112155286831156) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129722712109) (lf 115455096930340) (lf 62129722712109) (lf 62129722712109)) (node (lf 3195205) (lf 909830488217698364) (lf 3195205) (lf 3195205))) (node (node (lf 1368201) (lf 3490021404) (lf 1368201) (lf 1368201)) (node (lf 13893198023) (lf 900822184887844922) (lf 13893198023) (lf 13893198023)) (node (lf 139104933028069) (lf 1004411580903374904) (lf 139104933028069) (lf 139104933028069)) (node (lf 3457393) (lf 1044942872669356068) (lf 3457393) (lf 3457393))) (node (node (lf 133053390676130) (lf 1135019264605519900) (lf 133053390676130) (lf 133053390676130)) (node (lf 189124053745736) (lf 9298276015816687157320) (lf 189124053745736) (lf 189124053745736)) (node (lf 139105067245757) (lf 1098989367538212938) (lf 139105067245757) (lf 139105067245757)) (node (lf 95668450738220) (lf 1098976173398786098) (lf 95668450738220) (lf 95668450738220))))) (node (node (node (node (lf 77978150488493595035746308) (lf 95668450885678) (lf 7453367414664683094076) (lf 77978150488493595035746308)) (node (lf 101717107957927) (lf 1008901980485435436) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057741) (lf 9150548944137946316878) (lf 68725987057741) (lf 68725987057741)) (node (lf 2056439) (lf 134148204101727) (lf 2056439) (lf 2056439))) (node (node (lf 13892706439) (lf 1008919577168183374) (lf 13892706439) (lf 13892706439)) (node (lf 1564735) (lf 1117024657037197356) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 122607895674936) (lf 16577798375) (lf 16577798375)) (node (lf 3227941) (lf 108861046964260) (lf 3227941) (lf 3227941))) (node (node (lf 1269911) (lf 963849490866274320) (lf 1269911) (lf 1269911)) (node (lf 15638012103) (lf 1117004865827602484) (lf 15638012103) (lf 15638012103)) (node (lf 16175194347) (lf 860290894061338662) (lf 16175194347) (lf 16175194347)) (node (lf 3408207) (lf 1044950571666964562) (lf 3408207) (lf 3408207))) (node (node (lf 129204361715851) (lf 4295393308) (lf 129204361715851) (lf 129204361715851)) (node (lf 15101173905) (lf 963882476215304256) (lf 15101173905) (lf 15101173905)) (node (lf 8121147497) (lf 122608163848252) (lf 8121147497) (lf 8121147497)) (node (lf 3539325) (lf 846767995585265702) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13355786375) (lf 138551552344116) (lf 1098981670956924988) (lf 13355786375)) (node (lf 1515703) (lf 900819985864507436) (lf 1515703) (lf 1515703)) (node (lf 12987084341976450695200) (lf 9298240000213807661152) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034801) (lf 801715503818375176) (lf 8658034801) (lf 8658034801))) (node (node (lf 10805715081) (lf 1135026965952036954) (lf 10805715081) (lf 10805715081)) (node (lf 680003) (lf 7896107279136445759534) (lf 680003) (lf 680003)) (node (lf 13282196226605860044872) (lf 127556167762024) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3408175) (lf 1098969577939697702) (lf 3408175) (lf 3408175))) (node (node (lf 1319057) (lf 1008885487811166224) (lf 1319057) (lf 1319057)) (node (lf 120410416455883) (lf 1135026961187029044) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974505) (lf 1099000915765919782) (lf 1974505) (lf 1974505)) (node (lf 3490139) (lf 891806189405683748) (lf 3490139) (lf 3490139))) (node (node (lf 25841409253391) (lf 102258876825628) (lf 25841409253391) (lf 25841409253391)) (node (lf 12470512453668770955282) (lf 1117024657037197376) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1153058410315186360) (lf 122608700719172) (lf 1153058410315186360) (lf 1153058410315186360)) (node (lf 900809545336029200) (lf 846770195682263082) (lf 900809545336029200) (lf 900809545336029200)))) (node (node (node (lf 1187977) (lf 1135014320964337722) (lf 1099005860212736104) (lf 1187977)) (node (lf 138001260044443) (lf 123151745286188) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892547) (lf 882810539452432392) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 7305712368694143107080) (lf 3219847) (lf 3219847))) (node (node (lf 1515681) (lf 900799095143366672) (lf 1515681) (lf 1515681)) (node (lf 47834058006599) (lf 837769590141796404) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742795) (lf 122607894986788) (lf 7315742795) (lf 7315742795)) (node (lf 3391803) (lf 97865930997810) (lf 3391803) (lf 3391803))) (node (node (lf 1368103) (lf 8043708236831480463376) (lf 1368103) (lf 1368103)) (node (lf 59929625468997) (lf 9150485880549023481910) (lf 59929625468997) (lf 59929625468997)) (node (lf 9224480056519836713138) (lf 1004410480989077554) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3309923) (lf 1098979471933243428) (lf 3309923) (lf 3309923))) (node (node (lf 32439284441139) (lf 963880277192015900) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804116066455) (lf 8855401035659521736776) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250171) (lf 1098987173548294214) (lf 16846250171) (lf 16846250171)) (node (lf 109964249595932) (lf 846774592655032370) (lf 109964249595932) (lf 109964249595932)))) (node (node (node (lf 112159850864778) (lf 138549404860480) (lf 112159850864778) (lf 112159850864778)) (node (lf 68723570860061) (lf 1117004865827602476) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564549) (lf 74774039224328) (lf 7852564549) (lf 7852564549)) (node (lf 3408145) (lf 7305793433487435923464) (lf 3408145) (lf 3408145))) (node (node (lf 1279072875734867994) (lf 981863889644126224) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 8486466154191170060422) (lf 123151745286196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727060930637) (lf 14966030372) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342661) (lf 103363489136700) (lf 3342661) (lf 3342661))) (node (node (lf 1515657) (lf 109955994976284) (lf 1515657) (lf 1515657)) (node (lf 113813078204559) (lf 1135009369000771642) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135043461982863588) (lf 1044940129259290680) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3178869) (lf 1044943972181000228) (lf 3178869) (lf 3178869))) (node (node (lf 33538661834789) (lf 1135024762163740700) (lf 33538661834789) (lf 33538661834789)) (node (lf 104575551798932480008470554) (lf 8043744298613848326220) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153060609606975676) (lf 1044950569250971730) (lf 1153060609606975676) (lf 1153060609606975676)) (node (lf 10939269164) (lf 846777891189915704) (lf 10939269164) (lf 10939269164))))) (node (node (node (node (lf 1335435) (lf 981880387217866798) (lf 9002893916859104002108) (lf 1335435)) (node (lf 135801968418967) (lf 102258474123308) (lf 135801968418967) (lf 135801968418967)) (node (lf 12839492374438441861196) (lf 9298140915524447191126) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2023663) (lf 801717708613107720) (lf 2023663) (lf 2023663))) (node (node (lf 1224996691971784712) (lf 1135020368882270286) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 516143) (lf 95661807009838) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 108864470089798) (lf 16040911015) (lf 16040911015)) (node (lf 3162407) (lf 127552744914980) (lf 3162407) (lf 3162407))) (node (node (lf 1237135) (lf 1116971880478572560) (lf 1237135) (lf 1237135)) (node (lf 13490495625) (lf 1008919572671742004) (lf 13490495625) (lf 13490495625)) (node (lf 16040943791) (lf 1004411579695415334) (lf 16040943791) (lf 16040943791)) (node (lf 3162451) (lf 134149814779996) (lf 3162451) (lf 3162451))) (node (node (lf 1053937981793255562) (lf 117653515960348) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16174882961) (lf 1117004865827602496) (lf 16174882961) (lf 16174882961)) (node (lf 8121131065) (lf 1004411581708681284) (lf 8121131065) (lf 8121131065)) (node (lf 3473791) (lf 6936777505910978658346) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13355901063) (lf 1008913531129298998) (lf 8560199085085080240196) (lf 13355901063)) (node (lf 1531963) (lf 1116992771199516716) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 105012756807688) (lf 942181) (lf 942181)) (node (lf 8657969217) (lf 891787497707962376) (lf 8657969217) (lf 8657969217))) (node (node (lf 5570453523) (lf 1117015865977405536) (lf 5570453523) (lf 5570453523)) (node (lf 1728707) (lf 9150485876150976970798) (lf 1728707) (lf 1728707)) (node (lf 16712016103) (lf 9396125791) (lf 16712016103) (lf 16712016103)) (node (lf 3162419) (lf 882798994848776234) (lf 3162419) (lf 3162419))) (node (node (lf 303139) (lf 7600959357463881646096) (lf 303139) (lf 303139)) (node (lf 129206375243915) (lf 1117024657037197364) (lf 129206375243915) (lf 129206375243915)) (node (lf 7852679219) (lf 882798991828877354) (lf 7852679219) (lf 7852679219)) (node (lf 3277149) (lf 828760191729549348) (lf 3277149) (lf 3277149))) (node (node (lf 11142328850567594852366) (lf 1116994970222805020) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089990970954113218) (lf 7896125307828606435400) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389615675) (lf 909835989198389318) (lf 8389615675) (lf 8389615675)) (node (lf 981874338628845584) (lf 882798992701292586) (lf 981874338628845584) (lf 981874338628845584)))) (node (node (node (lf 5033517067) (lf 112163272884288) (lf 5033517067) (lf 5033517067)) (node (lf 9224227824150619963546) (lf 918844280247222316) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925283) (lf 1004411577682149384) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 7305739390291907379208) (lf 3318163) (lf 3318163))) (node (node (lf 3959660571) (lf 981863889643995152) (lf 3959660571) (lf 3959660571)) (node (lf 98531217821732469624815622) (lf 1008906378532012084) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7181262891) (lf 122608700391460) (lf 7181262891) (lf 7181262891)) (node (lf 3375425) (lf 909828289194442808) (lf 3375425) (lf 3375425))) (node (node (lf 10847144907794593103878) (lf 8265123208911926280208) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758980237) (lf 9150503894947532996662) (lf 13758980237) (lf 13758980237)) (node (lf 112434676557187077582389300) (lf 1044957721042681906) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3309929) (lf 945859281344233508) (lf 3309929) (lf 3309929))) (node (node (lf 63225475784723) (lf 1117002666804314140) (lf 63225475784723) (lf 63225475784723)) (node (lf 1108007568553853078) (lf 8855419050058031251528) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926889558125) (lf 1004418179181199434) (lf 70926889558125) (lf 70926889558125)) (node (lf 119857706909724) (lf 9002893911361545863218) (lf 119857706909724) (lf 119857706909724)))) (node (node (node (lf 1171471) (lf 1008916278633300040) (lf 1171471) (lf 1171471)) (node (lf 35738221912093) (lf 1135020364117164076) (lf 35738221912093) (lf 35738221912093)) (node (lf 15638241477) (lf 1099000913752653832) (lf 15638241477) (lf 15638241477)) (node (lf 3375389) (lf 8560181037701221892104) (lf 3375389) (lf 3375389))) (node (node (lf 778273) (lf 1134986279256424464) (lf 778273) (lf 778273)) (node (lf 57729259987013) (lf 918844280247222324) (lf 57729259987013) (lf 57729259987013)) (node (lf 59930162339885) (lf 7248273444) (lf 59930162339885) (lf 59930162339885)) (node (lf 3260743) (lf 107761535516740) (lf 3260743) (lf 3260743))) (node (node (lf 127555698213000) (lf 119852807585820) (lf 127555698213000) (lf 127555698213000)) (node (lf 16174932173) (lf 9150503897146556252218) (lf 16174932173) (lf 16174932173)) (node (lf 7986667575) (lf 101162318291000) (lf 7986667575) (lf 7986667575)) (node (lf 3342709) (lf 127550328897572) (lf 3342709) (lf 3342709))) (node (node (lf 64325524332597) (lf 1135026961187029020) (lf 64325524332597) (lf 64325524332597)) (node (lf 120410684874907) (lf 9298122895628379537484) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056891) (lf 127556167467100) (lf 1056891) (lf 1056891)) (node (lf 112161125400620) (lf 7305793459875714990136) (lf 112161125400620) (lf 112161125400620)))))) (node (node (node (node (node (lf 155653) (lf 123156241842220) (lf 1044936275599786040) (lf 155653)) (node (lf 1499191) (lf 1135043453861691420) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 8855446073854818779212) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 909407) (lf 134155384815708) (lf 909407) (lf 909407))) (node (node (lf 3154239499) (lf 1135017065582231587) (lf 3154239499) (lf 3154239499)) (node (lf 68723570810909) (lf 1008926169741606956) (lf 68723570810909) (lf 68723570810909)) (node (lf 7986815079) (lf 122606687715366) (lf 7986815079) (lf 7986815079)) (node (lf 3522845) (lf 9003056017858387312648) (lf 3522845) (lf 3522845))) (node (node (lf 778255) (lf 8264925050528321617936) (lf 778255) (lf 778255)) (node (lf 7047028805) (lf 1080973869248479284) (lf 7047028805) (lf 7047028805)) (node (lf 110016824868412175078228012) (lf 134148203995172) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3244363) (lf 1044943974597197894) (lf 3244363) (lf 3244363))) (node (node (lf 58827831894059) (lf 95661806960668) (lf 58827831894059) (lf 58827831894059)) (node (lf 16175079631) (lf 963880277192015936) (lf 16175079631) (lf 16175079631)) (node (lf 16577880279) (lf 1004410481660166204) (lf 16577880279) (lf 16577880279)) (node (lf 3187075) (lf 6936741474914936373286) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 117660831105076) (lf 909830486070214716) (lf 4630814725)) (node (lf 9076653868811560468630) (lf 117653515960364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 9298276023513268551766) (lf 778319) (lf 778319)) (node (lf 1827007) (lf 909804099670196232) (lf 1827007) (lf 1827007))) (node (node (lf 9731956877) (lf 1117010368419266646) (lf 9731956877) (lf 9731956877)) (node (lf 11806492703664705601592) (lf 918829986595995694) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1908841) (lf 122609103634506) (lf 1908841) (lf 1908841)) (node (lf 3244331) (lf 828753600296976422) (lf 3244331) (lf 3244331))) (node (node (lf 8191210140627507527822) (lf 837748699823554576) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50033081294923) (lf 1008923970718318644) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974385) (lf 122606687322150) (lf 1974385) (lf 1974385)) (node (lf 3342675) (lf 828753594659684388) (lf 3342675) (lf 3342675))) (node (node (lf 59927477723179) (lf 138546787024924) (lf 59927477723179) (lf 59927477723179)) (node (lf 1080987069697327248) (lf 1008923970718318656) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 136905775554793) (lf 107758515617860) (lf 136905775554793) (lf 136905775554793)) (node (lf 89619861569552) (lf 8560118005998136262698) (lf 89619861569552) (lf 89619861569552)))) (node (node (node (lf 1188959098322862084) (lf 918836589504331834) (lf 1044943972449714246) (lf 1188959098322862084)) (node (lf 103916399648939) (lf 1116994970222805036) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892581) (lf 122604673597448) (lf 1892581) (lf 1892581)) (node (lf 17249018097) (lf 6936741458422261956616) (lf 17249018097) (lf 17249018097))) (node (node (lf 1761431) (lf 1135039060579942512) (lf 1761431) (lf 1761431)) (node (lf 11953940559313576148996) (lf 9298077843139431333934) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241481) (lf 105014500835364) (lf 15638241481) (lf 15638241481)) (node (lf 3375413) (lf 93467884486698) (lf 3375413) (lf 3375413))) (node (node (lf 1400995) (lf 9150485859658302554128) (lf 1400995) (lf 1400995)) (node (lf 8634004080183119200394) (lf 918834384642506806) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443662547) (lf 1044957720505810986) (lf 16443662547) (lf 16443662547)) (node (lf 3490145) (lf 846777889042399268) (lf 3490145) (lf 3490145))) (node (node (lf 16040452263) (lf 117653516058652) (lf 16040452263) (lf 16040452263)) (node (lf 16376283332) (lf 9298077857433082495048) (lf 16376283332) (lf 16376283332)) (node (lf 16980599027) (lf 1004418178912763974) (lf 16980599027) (lf 16980599027)) (node (lf 1135014318145765392) (lf 6936804531906789441586) (lf 1135014318145765392) (lf 1135014318145765392)))) (node (node (node (lf 11476787339) (lf 119859854393408) (lf 11476787339) (lf 11476787339)) (node (lf 35738222026781) (lf 1117002666804314156) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315726437) (lf 1004418174752014344) (lf 7315726437) (lf 7315726437)) (node (lf 3383707) (lf 7231970428395444469768) (lf 3383707) (lf 3383707))) (node (node (lf 14698111115) (lf 79168327221264) (lf 14698111115) (lf 14698111115)) (node (lf 118210990497927) (lf 1008908577555300404) (lf 118210990497927) (lf 118210990497927)) (node (lf 15772246187) (lf 111057050353700) (lf 15772246187) (lf 15772246187)) (node (lf 3522881) (lf 1098979473544347704) (lf 3522881) (lf 3522881))) (node (node (lf 15503646887) (lf 9298167898639304491024) (lf 15503646887) (lf 15503646887)) (node (lf 12322848423038629232654) (lf 9298167919530025418806) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104933028083) (lf 860290895269298232) (lf 139104933028083) (lf 139104933028083)) (node (lf 3285391) (lf 891820483057057828) (lf 3285391) (lf 3285391))) (node (node (lf 102266796662946) (lf 1008918473160097820) (lf 102266796662946) (lf 102266796662946)) (node (lf 8120967241) (lf 9298167929425630068808) (lf 8120967241) (lf 8120967241)) (node (lf 114852675792889672658419772) (lf 111063493083210) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (node (lf 136352529055772) (lf 1044932977064902706) (lf 136352529055772) (lf 136352529055772))))) (node (node (node (node (lf 155655) (lf 136352529055788) (lf 9003056044246666379320) (lf 155655)) (node (lf 65424633258023) (lf 900815587817930796) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605901) (lf 9298276018015710412876) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105583) (lf 1099005865245966440) (lf 2105583) (lf 2105583))) (node (node (lf 11745222795) (lf 1080976071694614604) (lf 11745222795) (lf 11745222795)) (node (lf 16912982202) (lf 1080987063388209196) (lf 16912982202) (lf 16912982202)) (node (lf 7986798631) (lf 97865930891314) (lf 7986798631) (lf 7986798631)) (node (lf 3490079) (lf 101164465455140) (lf 3490079) (lf 3490079))) (node (node (lf 1319055) (lf 79169132593168) (lf 1319055) (lf 1319055)) (node (lf 13490512069) (lf 981896874993221684) (lf 13490512069) (lf 13490512069)) (node (lf 7584211023) (lf 1004400584578973734) (lf 7584211023) (lf 7584211023)) (node (lf 3457357) (lf 111060070531146) (lf 3457357) (lf 3457357))) (node (node (lf 90068884532267569981440010) (lf 1008901980485435420) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16174915785) (lf 1117002666804314176) (lf 16174915785) (lf 16174915785)) (node (lf 16577650871) (lf 1044940129527726140) (lf 16577650871) (lf 16577650871)) (node (lf 3391869) (lf 6936804525309719674918) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4764803079) (lf 138546787024931) (lf 1098981670956793916) (lf 4764803079)) (node (lf 66524816023607) (lf 136347495333932) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827023) (lf 9298239996915272777818) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 76974941634568) (lf 8658067569) (lf 8658067569))) (node (node (lf 9731940489) (lf 1080983768276009050) (lf 9731940489) (lf 9731940489)) (node (lf 565315) (lf 1135002771931004974) (lf 565315) (lf 565315)) (node (lf 108807751488355205487820872) (lf 12818939996) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3391789) (lf 909818393589792806) (lf 3391789) (lf 3391789))) (node (node (lf 4362346513) (lf 918813493921579024) (lf 4362346513) (lf 4362346513)) (node (lf 99740291179273090748661770) (lf 1008926169741606964) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657395039200723048) (lf 91266713640998) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3277145) (lf 828755793682972708) (lf 3277145) (lf 3277145))) (node (node (lf 1351139265865949226) (lf 1008906378532012060) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 12470512453668972421186) (lf 1080987063388209216) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 9445854497302812360888) (lf 1044957722250641476) (lf 9445854497302812360888) (lf 9445854497302812360888)) (node (lf 837759150552727568) (lf 7453331375972059414570) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 1188989885118226436) (lf 1008913531397734458) (lf 1044946171472969802) (lf 1188989885118226436)) (node (lf 138001394393259) (lf 113254932676652) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876131) (lf 1004400582565707784) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 765686710691774472) (lf 3162371) (lf 3162371))) (node (node (lf 1237129) (lf 783705503086903312) (lf 1237129) (lf 1237129)) (node (lf 15369609413) (lf 8265105211006091182126) (lf 15369609413) (lf 15369609413)) (node (lf 16712016073) (lf 105015306240036) (lf 16712016073) (lf 16712016073)) (node (lf 3473719) (lf 882803392895287346) (lf 3473719) (lf 3473719))) (node (node (lf 10773348923200854310916) (lf 8265060158517142978576) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 51132458688581) (lf 7527172402059630149686) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846315731) (lf 860290894866645042) (lf 16846315731) (lf 16846315731)) (node (lf 3195235) (lf 101161244229668) (lf 3195235) (lf 3195235))) (node (node (lf 1974417) (lf 138546787123228) (lf 1974417) (lf 1974417)) (node (lf 5839052823) (lf 9298086864632337252424) (lf 5839052823) (lf 5839052823)) (node (lf 16846315739) (lf 108864469827654) (lf 16846315739) (lf 16846315739)) (node (lf 102265520603164) (lf 828760195219259442) (lf 102265520603164) (lf 102265520603164)))) (node (node (node (lf 13624500363) (lf 131954482479168) (lf 13624500363) (lf 13624500363)) (node (lf 68723570860085) (lf 981896874993221676) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852630117) (lf 1044909887320743944) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 8560136001704948105224) (lf 3293449) (lf 3293449))) (node (node (lf 1279072873855819802) (lf 918813493921415184) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 8486466157489772093634) (lf 113254932676660) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68726792478797) (lf 122609640030244) (lf 68726792478797) (lf 68726792478797)) (node (lf 3227973) (lf 945859285236727868) (lf 3227973) (lf 3227973))) (node (node (lf 1908903) (lf 100059182366748) (lf 1908903) (lf 1908903)) (node (lf 13893197967) (lf 918836583665762362) (lf 13893197967) (lf 13893197967)) (node (lf 16980582645) (lf 1004413779926663224) (lf 16980582645) (lf 16980582645)) (node (lf 3482023) (lf 107759387836452) (lf 3482023) (lf 3482023))) (node (node (lf 33538930286643) (lf 981902372551442460) (lf 33538930286643) (lf 33538930286643)) (node (lf 189124053827656) (lf 7896134317226884448332) (lf 189124053827656) (lf 189124053827656)) (node (lf 141304224719037) (lf 115455097012306) (lf 141304224719037) (lf 141304224719037)) (node (lf 10939170860) (lf 7231970454783723536440) (lf 10939170860) (lf 10939170860))))) (node (node (node (node (lf 1138823) (lf 900815593925050414) (lf 882808887232200764) (lf 1138823)) (node (lf 135802102669491) (lf 1116988373152940076) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555702301) (lf 9150593980134220103758) (lf 53332555702301) (lf 53332555702301)) (node (lf 2056431) (lf 134155384815724) (lf 2056431) (lf 2056431))) (node (node (lf 13892968591) (lf 1008919579315667022) (lf 13892968591) (lf 13892968591)) (node (lf 532543) (lf 1135039055815114796) (lf 532543) (lf 532543)) (node (lf 15638257863) (lf 107764958462020) (lf 15638257863) (lf 15638257863)) (node (lf 3260709) (lf 111060070252580) (lf 3260709) (lf 3260709))) (node (node (lf 1269903) (lf 981863889644191760) (lf 1269903) (lf 1269903)) (node (lf 13490512009) (lf 1135019264605519924) (lf 13490512009) (lf 13490512009)) (node (lf 16175194343) (lf 882810541465698342) (lf 16175194343) (lf 16175194343)) (node (lf 3457359) (lf 1098993767195508818) (lf 3457359) (lf 3457359))) (node (node (lf 129205167022219) (lf 109955995041820) (lf 129205167022219) (lf 129205167022219)) (node (lf 16174915729) (lf 981896874993221696) (lf 16174915729) (lf 16174915729)) (node (lf 8658034805) (lf 1098983325056270396) (lf 8658034805) (lf 8658034805)) (node (lf 3359103) (lf 846767996659007526) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11208351879) (lf 100066497396790) (lf 8560181070686570725444) (lf 11208351879)) (node (lf 16711622839) (lf 927841584031383596) (lf 16711622839) (lf 16711622839)) (node (lf 140752589668512) (lf 9298276029010826690656) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658034785) (lf 828737101985251336) (lf 8658034785) (lf 8658034785))) (node (node (lf 1187977) (lf 1080987066810892384) (lf 1187977) (lf 1187977)) (node (lf 1614019) (lf 8043681231726390607918) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860028488) (lf 127552744915039) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3457327) (lf 801734201555959850) (lf 3457327) (lf 3457327))) (node (node (lf 1843361) (lf 1116971880478670864) (lf 1843361) (lf 1843361)) (node (lf 113813212455051) (lf 1080987063388209204) (lf 113813212455051) (lf 113813212455051)) (node (lf 2105585) (lf 860285396771553322) (lf 2105585) (lf 2105585)) (node (lf 3539291) (lf 909820588183601188) (lf 3539291) (lf 3539291))) (node (node (lf 61026049810471) (lf 900822184887795740) (lf 61026049810471) (lf 61026049810471)) (node (lf 14698602707) (lf 1135039055815114816) (lf 14698602707) (lf 14698602707)) (node (lf 1153058410180968632) (lf 1098986074036666436) (lf 1153058410180968632) (lf 1153058410180968632)) (node (lf 918823943845543952) (lf 9002857878166480322602) (lf 918823943845543952) (lf 918823943845543952)))) (node (node (node (lf 1646729) (lf 109962102112320) (lf 1646729) (lf 1646729)) (node (lf 7010609527555859234970) (lf 131948912050220) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892515) (lf 882780300131205128) (lf 1892515) (lf 1892515)) (node (lf 3252619) (lf 9002812823478508863496) (lf 3252619) (lf 3252619))) (node (node (lf 1515657) (lf 918813493921284112) (lf 1515657) (lf 1515657)) (node (lf 98531217821735768226848834) (lf 100059853537332) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315742763) (lf 105015977410596) (lf 7315742763) (lf 7315742763)) (node (lf 3440955) (lf 1098976175009464370) (lf 3440955) (lf 3440955))) (node (node (lf 30239724199943) (lf 8265069165716397735952) (lf 30239724199943) (lf 30239724199943)) (node (lf 1495245658989871172) (lf 9298059833138968330294) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 2007157) (lf 891817741525762098) (lf 2007157) (lf 2007157)) (node (lf 3342691) (lf 882808885621522468) (lf 3342691) (lf 3342691))) (node (node (lf 30240126951443) (lf 981894675969933340) (lf 30240126951443) (lf 30240126951443)) (node (lf 1108007568553951430) (lf 9150548940839411433544) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846119099) (lf 1098987168514957382) (lf 16846119099) (lf 16846119099)) (node (lf 112161125400604) (lf 8560136024794692288562) (lf 112161125400604) (lf 112161125400604)))) (node (node (node (lf 112159850864778) (lf 138551552344128) (lf 112159850864778) (lf 112159850864778)) (node (lf 35738221977645) (lf 1135019264605519916) (lf 35738221977645) (lf 35738221977645)) (node (lf 7852564517) (lf 122604674187272) (lf 7852564517) (lf 7852564517)) (node (lf 3457297) (lf 8560172030501967134728) (lf 3457297) (lf 3457297))) (node (node (lf 1279072875734892573) (lf 1008885487811002384) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 8486466157489704943750) (lf 131948912050228) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930605) (lf 127556167467044) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162439) (lf 1098981672567603260) (lf 3162439) (lf 3162439))) (node (node (lf 1908921) (lf 112155286667292) (lf 1908921) (lf 1908921)) (node (lf 8781650092016033906830) (lf 7527172404258653405242) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023543) (lf 1044936275599810616) (lf 2023543) (lf 2023543)) (node (lf 3195253) (lf 108858899480612) (lf 3195253) (lf 3195253))) (node (node (lf 64325524299827) (lf 1008926169741606940) (lf 64325524299827) (lf 64325524299827)) (node (lf 104576584825608357357961242) (lf 8265105227498765598796) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140754468946108) (lf 1044957723190165586) (lf 140754468946108) (lf 140754468946108)) (node (lf 13086752812) (lf 8560136028093227171896) (lf 13086752812) (lf 13086752812))))) (node (node (node (node (lf 1597579) (lf 1008901984982138926) (lf 891816086486958140) (lf 1597579)) (node (lf 7010591510958326464662) (lf 4295393324) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12839492372788972978204) (lf 8855446079352376918102) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 2023647) (lf 828739306377379848) (lf 2023647) (lf 2023647))) (node (node (lf 149534722342920) (lf 981902379597906006) (lf 149534722342920) (lf 149534722342920)) (node (lf 1564859) (lf 900815587817979950) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 108861047169094) (lf 16577781959) (lf 16577781959)) (node (lf 3211559) (lf 9396125732) (lf 3211559) (lf 3211559))) (node (node (lf 1564823) (lf 1134986279256490000) (lf 1564823) (lf 1564823)) (node (lf 128106595131529) (lf 1080977167783411764) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911055) (lf 909818390569893926) (lf 16040911055) (lf 16040911055)) (node (lf 3195219) (lf 127552744947816) (lf 3195219) (lf 3195219))) (node (node (lf 1053944578863022218) (lf 119852807651356) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16175079569) (lf 1135019264605519936) (lf 16175079569) (lf 16175079569)) (node (lf 70926621024313) (lf 909834883244310596) (lf 70926621024313) (lf 70926621024313)) (node (lf 3506559) (lf 8560090984400371990570) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13356032135) (lf 1116992774085738550) (lf 1044942872938086468) (lf 13356032135)) (node (lf 33539064487979) (lf 102258876825644) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 76974941528072) (lf 876647) (lf 876647)) (node (lf 8657838145) (lf 1044909887320260616) (lf 8657838145) (lf 8657838145))) (node (node (lf 1237015) (lf 1135030262339436640) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 9298059828740921819182) (lf 1613893) (lf 1613893)) (node (lf 15638257865) (lf 14966423660) (lf 15638257865) (lf 15638257865)) (node (lf 3195187) (lf 891806194103533610) (lf 3195187) (lf 3195187))) (node (node (lf 319523) (lf 7896107262643771342864) (lf 319523) (lf 319523)) (node (lf 120410416439435) (lf 1135039055815114804) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986896947) (lf 891817740988891178) (lf 7986896947) (lf 7986896947)) (node (lf 3318163) (lf 846774590507466788) (lf 3318163) (lf 3318163))) (node (node (lf 11142328850567594819598) (lf 1135009369000722460) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443400389) (lf 8043699260418551283784) (lf 16443400389) (lf 16443400389)) (node (lf 8255332411) (lf 909835982755938374) (lf 8255332411) (lf 8255332411)) (node (lf 1008895936393117712) (lf 8560181056392919564330) (lf 1008895936393117712) (lf 1008895936393117712)))) (node (node (node (lf 9597722763) (lf 113260637044800) (lf 9597722763) (lf 9597722763)) (node (lf 9224227823600260169882) (lf 963880277192015916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 909832137216704520) (lf 1990851) (lf 1990851)) (node (lf 3416479) (lf 828737104401334280) (lf 3416479) (lf 3416479))) (node (node (lf 6107144219) (lf 1008885487810871312) (lf 6107144219) (lf 6107144219)) (node (lf 98531217821735768159698950) (lf 1080963973643681844) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943819) (lf 108864469516324) (lf 16040943819) (lf 16040943819)) (node (lf 3408193) (lf 945857086213472312) (lf 3408193) (lf 3408193))) (node (node (lf 10847144912192639614982) (lf 8855419019271705673744) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713566560397) (lf 8043744286519220420662) (lf 112713566560397) (lf 112713566560397)) (node (lf 13724936103172250681396) (lf 105015306715186) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3342697) (lf 103360267517988) (lf 3342697) (lf 3342697))) (node (node (lf 32439284424723) (lf 1135017065582231580) (lf 32439284424723) (lf 32439284424723)) (node (lf 9076798001593970114710) (lf 9150566955237920948296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366109) (lf 111057050501194) (lf 68727329366109) (lf 68727329366109)) (node (lf 119859854393372) (lf 891810588928819250) (lf 119859854393372) (lf 119859854393372)))) (node (node (node (lf 1140973579) (lf 1008916280780783688) (lf 1140973579) (lf 1140973579)) (node (lf 68723839311917) (lf 1008923970718318636) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443547845) (lf 12818939940) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 891787500258377736) (lf 3391773) (lf 3391773))) (node (node (lf 221207) (lf 783705504295010320) (lf 221207) (lf 221207)) (node (lf 40136939708425) (lf 927851479636181044) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792233005) (lf 12818677796) (lf 68726792233005) (lf 68726792233005)) (node (lf 3293511) (lf 1044942875085570116) (lf 3293511) (lf 3293511))) (node (node (lf 1400875) (lf 123151745122332) (lf 1400875) (lf 1400875)) (node (lf 13893214353) (lf 9298140900131284402234) (lf 13893214353) (lf 13893214353)) (node (lf 16712130803) (lf 122607895412792) (lf 16712130803) (lf 16712130803)) (node (lf 3252619) (lf 134148203970596) (lf 3252619) (lf 3252619))) (node (node (lf 64325255864357) (lf 1080987063388209180) (lf 64325255864357) (lf 64325255864357)) (node (lf 1126021967331868874) (lf 8265123241897275113548) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1056879) (lf 127558314950748) (lf 1056879) (lf 1056879)) (node (lf 113260637044780) (lf 8560172056890246201400) (lf 113260637044780) (lf 113260637044780)))))) (node (node (node (node (node (lf 286725) (lf 123158389325868) (lf 101162318266424) (lf 286725)) (node (lf 31339772796967) (lf 95661001654316) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555817037) (lf 9150593979034708475980) (lf 53332555817037) (lf 53332555817037)) (node (lf 115457138689183988937637950) (lf 127556167499880) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5301985295) (lf 1135017065582231619) (lf 5301985295) (lf 5301985295)) (node (lf 68723570745373) (lf 1080983764853276716) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047274567) (lf 105014770106410) (lf 7047274567) (lf 7047274567)) (node (lf 3359007) (lf 91268860657700) (lf 3359007) (lf 3359007))) (node (node (lf 86441664369572614215221262) (lf 9150368766067990708240) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 4899512329) (lf 1117002666804314164) (lf 4899512329) (lf 4899512329)) (node (lf 110016824881924623227781164) (lf 134155384815652) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3260747) (lf 108861047275590) (lf 3260747) (lf 3260747))) (node (node (lf 90067113590792198824411146) (lf 900815587817930780) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15101190289) (lf 981894675969933376) (lf 15101190289) (lf 15101190289)) (node (lf 16577880247) (lf 891817742196850748) (lf 16577880247) (lf 16577880247)) (node (lf 3219847) (lf 765703203366191142) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 123156241842228) (lf 945859282015502396) (lf 1105927)) (node (lf 1515577) (lf 119852807651372) (lf 1515577) (lf 1515577)) (node (lf 1843423) (lf 8855446081551400173658) (lf 1843423) (lf 1843423)) (node (lf 9445859000902036996286) (lf 945832896689225736) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 9731956873) (lf 1135024766928781398) (lf 9731956873) (lf 9731956873)) (node (lf 96718788228421268288241696) (lf 927837185984954414) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642343) (lf 115461539856466) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260715) (lf 846767998806491174) (lf 3260715) (lf 3260715))) (node (node (lf 2214830097) (lf 8043618164838932889616) (lf 2214830097) (lf 2214830097)) (node (lf 58829174317131) (lf 1080981565829988404) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129856946281) (lf 1044940128051331110) (lf 62129856946281) (lf 62129856946281)) (node (lf 3359063) (lf 846767993437601828) (lf 3359063) (lf 3359063))) (node (node (lf 59927477723173) (lf 100059853537308) (lf 59927477723173) (lf 59927477723173)) (node (lf 1080987069697294480) (lf 1117010363385823296) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 141303956283625) (lf 122608700588100) (lf 141303956283625) (lf 141303956283625)) (node (lf 89619861700624) (lf 828755797172748330) (lf 89619861700624) (lf 89619861700624)))) (node (node (node (lf 9740205138888510980100) (lf 927843788759089210) (lf 9003056051943247773766) (lf 9740205138888510980100)) (node (lf 103916399648923) (lf 1135009369000722476) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925349) (lf 1004393985495842824) (lf 1925349) (lf 1925349)) (node (lf 17249018081) (lf 7231889363602151653384) (lf 17249018081) (lf 17249018081))) (node (node (lf 12282159239) (lf 1135043456478969976) (lf 12282159239) (lf 12282159239)) (node (lf 11953940561512599404548) (lf 8265069182209072152622) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136905372803273) (lf 122606686879780) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424565) (lf 1098971776962953258) (lf 3424565) (lf 3424565))) (node (node (lf 1466531) (lf 9298059812248247402512) (lf 1466531) (lf 1466531)) (node (lf 8634058123378647646346) (lf 1008906378532094006) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16443662515) (lf 1098971775352168490) (lf 16443662515) (lf 16443662515)) (node (lf 3514795) (lf 882806686598234148) (lf 3514795) (lf 3514795))) (node (node (lf 8781505959233624260750) (lf 119852807749660) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 8265069196502723313736) (lf 1761367) (lf 1761367)) (node (lf 16980599019) (lf 122608834805830) (lf 16980599019) (lf 16980599019)) (node (lf 10939105308) (lf 7231952437086679138354) (lf 10939105308) (lf 10939105308)))) (node (node (node (lf 13624270987) (lf 123156241842240) (lf 13624270987) (lf 13624270987)) (node (lf 68723839311931) (lf 1135017065582231596) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852597349) (lf 74773166784520) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 7305757404690416893960) (lf 3178761) (lf 3178761))) (node (node (lf 14698373275) (lf 819734300642869264) (lf 14698373275) (lf 14698373275)) (node (lf 127007083520135) (lf 1135009369000722484) (lf 127007083520135) (lf 127007083520135)) (node (lf 1126030764498567338) (lf 122609103093796) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3547567) (lf 882808890453426236) (lf 3547567) (lf 3547567))) (node (node (lf 8486322024707295297670) (lf 9298275985030361579536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12322920488879339945998) (lf 9150666024534118629430) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712114419) (lf 882810542673657912) (lf 16712114419) (lf 16712114419)) (node (lf 3375473) (lf 909834881834975268) (lf 3375473) (lf 3375473))) (node (node (lf 1089973376620322978) (lf 1080976068271767580) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1549304248956272712) (lf 9150666034429723279432) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 114852675792889672658288700) (lf 111057922941002) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (node (lf 138549404860444) (lf 1098976173398655026) (lf 138549404860444) (lf 138549404860444))))) (node (node (node (node (lf 155659) (lf 138549404860460) (lf 1098979471933669432) (lf 155659)) (node (lf 93696104730989123407855638) (lf 918829986595848236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398229021) (lf 8043744299713359953998) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105567) (lf 1099005860212703327) (lf 2105567) (lf 2105567))) (node (node (lf 13892706443) (lf 1135019269370642508) (lf 13892706443) (lf 13892706443)) (node (lf 16912982202) (lf 1117015860944044076) (lf 16912982202) (lf 16912982202)) (node (lf 6912794663) (lf 122607493021746) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 103363488743460) (lf 3178789) (lf 3178789))) (node (node (lf 1564833) (lf 900799095143563280) (lf 1564833) (lf 1564833)) (node (lf 128106595147973) (lf 1008918473160097844) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584210991) (lf 860288695038050342) (lf 7584210991) (lf 7584210991)) (node (lf 3490125) (lf 1098989369148997706) (lf 3490125) (lf 3490125))) (node (node (lf 102816082649227) (lf 100059182432284) (lf 102816082649227) (lf 102816082649227)) (node (lf 13758963857) (lf 1135017065582231616) (lf 13758963857) (lf 13758963857)) (node (lf 9150697582724241866934) (lf 1044957721713770556) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 3416479) (lf 9002839861568947552294) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4765048839) (lf 138549404860468) (lf 1044938474891575356) (lf 4765048839)) (node (lf 66524816023605) (lf 138546787024940) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843297) (lf 9298276025712291807322) (lf 1843297) (lf 1843297)) (node (lf 8658067553) (lf 1098955284020101128) (lf 8658067553) (lf 8658067553))) (node (node (lf 10805715085) (lf 1117012567442522202) (lf 10805715085) (lf 10805715085)) (node (lf 581699) (lf 7527172397661583638574) (lf 581699) (lf 581699)) (node (lf 13282160193960349040712) (lf 9396019292) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3457325) (lf 1044926382411153446) (lf 3457325) (lf 3457325))) (node (node (lf 6509830161) (lf 927820693310537744) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233316286277107722) (lf 1080983764853276724) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1657395039200706664) (lf 122606687453222) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3359067) (lf 846770192460890148) (lf 3359067) (lf 3359067))) (node (node (lf 1351139265865949220) (lf 1116992771199516700) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 12470404365078690807826) (lf 1117015860944044096) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1153058410315284664) (lf 107764958199876) (lf 1153058410315284664) (lf 1153058410315284664)) (node (lf 89619861864464) (lf 846770194608521258) (lf 89619861864464) (lf 89619861864464)))) (node (node (node (lf 9731907719) (lf 1080966176089964602) (lf 9003056054142271029322) (lf 9731907719)) (node (lf 102816351084699) (lf 117653516058668) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925351) (lf 1004403881100640264) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 6789203534629336137736) (lf 3187075) (lf 3187075))) (node (node (lf 1515671) (lf 79168327090192) (lf 1515671) (lf 1515671)) (node (lf 1026932878649893058) (lf 9150593962542034059310) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9150666052579048063176) (lf 122607492284452) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3178809) (lf 97865930866738) (lf 3178809) (lf 3178809))) (node (node (lf 10773348927598900822020) (lf 9150503874056812068880) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928551710789) (lf 8043681236124437119030) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846315699) (lf 882810542271004722) (lf 16846315699) (lf 16846315699)) (node (lf 3228003) (lf 1044936275599491108) (lf 3228003) (lf 3228003))) (node (node (lf 16107552912) (lf 918844280247222300) (lf 16107552912) (lf 16107552912)) (node (lf 103367511432038389123694614) (lf 8043744296414825070664) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16846315707) (lf 108858899685446) (lf 16846315707) (lf 16846315707)) (node (lf 10939269148) (lf 9002839868166017318962) (lf 10939269148) (lf 10939269148)))) (node (node (node (lf 7453250302387237781643) (lf 136350381572160) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33539064438813) (lf 1008918473160097836) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315693637) (lf 1044957718224109576) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 846751503984590856) (lf 3326217) (lf 3326217))) (node (node (lf 10478164998020239958042) (lf 927820693310373904) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 7896134315035445444742) (lf 117653516058676) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 59930564993069) (lf 12818546724) (lf 59930564993069) (lf 59930564993069)) (node (lf 3260741) (lf 103363489005628) (lf 3260741) (lf 3260741))) (node (node (lf 12416508041) (lf 102258474057756) (lf 12416508041) (lf 12416508041)) (node (lf 16040714439) (lf 1008908577555349562) (lf 16040714439) (lf 16040714439)) (node (lf 16712114405) (lf 1004418177973239864) (lf 16712114405) (lf 16712114405)) (node (lf 3506545) (lf 1098986069003108388) (lf 3506545) (lf 3506545))) (node (node (lf 31339638579237) (lf 1008923970718318620) (lf 31339638579237) (lf 31339638579237)) (node (lf 51133398278219) (lf 8043708269816829296716) (lf 51133398278219) (lf 51133398278219)) (node (lf 140754468946164) (lf 122609640112210) (lf 140754468946164) (lf 140754468946164)) (node (lf 100066497314860) (lf 7305757431078695960632) (lf 100066497314860) (lf 100066497314860))))) (node (node (node (node (lf 1335431) (lf 918829992434565166) (lf 8560172059089269456956) (lf 1335431)) (node (lf 100617327796375) (lf 1135002771930857516) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057693) (lf 8265123247394833252438) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056415) (lf 76974941044744) (lf 2056415) (lf 2056415))) (node (node (lf 7600842263877932630150) (lf 1080977171206242382) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 516155) (lf 1135043453861691436) (lf 516155) (lf 516155)) (node (lf 15638257831) (lf 107761535541316) (lf 15638257831) (lf 15638257831)) (node (lf 3309861) (lf 115458116829220) (lf 3309861) (lf 3309861))) (node (node (lf 1564827) (lf 1008885487811067920) (lf 1564827) (lf 1564827)) (node (lf 128106595147913) (lf 963883575726948404) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175194319) (lf 882796792805621798) (lf 16175194319) (lf 16175194319)) (node (lf 3490127) (lf 127552744915036) (lf 3490127) (lf 3490127))) (node (node (lf 837765199679471754) (lf 112155286732828) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16175079625) (lf 1008918473160097856) (lf 16175079625) (lf 16175079625)) (node (lf 8121131113) (lf 1099000917242314812) (lf 8121131113) (lf 8121131113)) (node (lf 3383707) (lf 9002857875967457067046) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355835527) (lf 963877534855512118) (lf 891820485607211076) (lf 13355835527)) (node (lf 16711622839) (lf 1008906378532012076) (lf 16711622839) (lf 16711622839)) (node (lf 843877) (lf 9298276037806919712880) (lf 843877) (lf 843877)) (node (lf 8658034753) (lf 846751500763168776) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319057) (lf 1080987068958376032) (lf 1319057) (lf 1319057)) (node (lf 1630403) (lf 8265042160611307880494) (lf 1630403) (lf 1630403)) (node (lf 136905372803303) (lf 127558315245672) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506479) (lf 828755799320231978) (lf 3506479) (lf 3506479))) (node (node (lf 15100813457) (lf 1134986279256588304) (lf 15100813457) (lf 15100813457)) (node (lf 129207314784459) (lf 1117015860944044084) (lf 129207314784459) (lf 129207314784459)) (node (lf 1990771) (lf 860288695306485802) (lf 1990771) (lf 1990771)) (node (lf 3178845) (lf 1044928579017981988) (lf 3178845) (lf 3178845))) (node (node (lf 11142112669538808283150) (lf 918836583665713180) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16309215443) (lf 1135043453861691456) (lf 16309215443) (lf 16309215443)) (node (lf 2056315) (lf 1098986069003329604) (lf 2056315) (lf 2056315)) (node (lf 927831143100301328) (lf 7305793452179133595690) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 1138699) (lf 109964249595968) (lf 1138699) (lf 1138699)) (node (lf 9224227824150620029098) (lf 136347495432236) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990891) (lf 1004410478170505224) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 6936804508817045258248) (lf 3285391) (lf 3285391))) (node (node (lf 101165808402568) (lf 927820693310242832) (lf 101165808402568) (lf 101165808402568)) (node (lf 98530627489893313900199942) (lf 900819985864507444) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960491) (lf 122608163455012) (lf 7449960491) (lf 7449960491)) (node (lf 3506491) (lf 846777894411141176) (lf 3506491) (lf 3506491))) (node (node (lf 56628540203047) (lf 9150512881256066826256) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495254455082893380) (lf 7896125297933001785398) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 68727597867061) (lf 1004411580500721714) (lf 68727597867061) (lf 68727597867061)) (node (lf 3178857) (lf 891816085010481188) (lf 3178857) (lf 3178857))) (node (node (lf 63225610018867) (lf 1008916274136809500) (lf 63225610018867) (lf 63225610018867)) (node (lf 999917328870719638) (lf 9298122893429356281928) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072701) (lf 1099000917913403462) (lf 2072701) (lf 2072701)) (node (lf 113260637044764) (lf 846774593728774194) (lf 113260637044764) (lf 113260637044764)))) (node (node (node (lf 13691363466) (lf 963880282359513160) (lf 13691363466) (lf 13691363466)) (node (lf 35738221977629) (lf 1008919572671741996) (lf 35738221977629) (lf 35738221977629)) (node (lf 6778560549) (lf 1098983321566609416) (lf 6778560549) (lf 6778560549)) (node (lf 3490065) (lf 882780301003620360) (lf 3490065) (lf 3490065))) (node (node (lf 270363) (lf 1080943082922672144) (lf 270363) (lf 270363)) (node (lf 1646665) (lf 136347495432244) (lf 1646665) (lf 1646665)) (node (lf 62129722466349) (lf 127550328922148) (lf 62129722466349) (lf 62129722466349)) (node (lf 3211591) (lf 891820487754694724) (lf 3211591) (lf 3211591))) (node (node (lf 1908873) (lf 113254932512796) (lf 1908873) (lf 1908873)) (node (lf 13893214409) (lf 7896107285733515526202) (lf 13893214409) (lf 13893214409)) (node (lf 8121147479) (lf 1044957721445335096) (lf 8121147479) (lf 8121147479)) (node (lf 3277173) (lf 1044946171204288548) (lf 3277173) (lf 3277173))) (node (node (lf 64324987412517) (lf 1080983764853276700) (lf 64324987412517) (lf 64324987412517)) (node (lf 104576584825608357357895706) (lf 8855401037858544992332) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105000128700) (lf 115455969452114) (lf 139105000128700) (lf 139105000128700)) (node (lf 109962102112300) (lf 846777892263657528) (lf 109962102112300) (lf 109962102112300))))) (node (node (node (node (lf 106663500660870) (lf 1008913530592428078) (lf 8560181066288524214332) (lf 106663500660870)) (node (lf 9076653869361651925158) (lf 109955995041836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794719) (lf 9150593984532266614870) (lf 794719) (lf 794719)) (node (lf 2023615) (lf 846753704886894600) (lf 2023615) (lf 2023615))) (node (node (lf 149535729000462) (lf 1008923975214694486) (lf 149535729000462) (lf 149535729000462)) (node (lf 1564855) (lf 1008901980485484590) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 122608835199046) (lf 16577781927) (lf 16577781927)) (node (lf 3309863) (lf 134149814779940) (lf 3309863) (lf 3309863))) (node (node (lf 1826967) (lf 819734301314039824) (lf 1826967) (lf 1826967)) (node (lf 15638012041) (lf 1117005965339246644) (lf 15638012041) (lf 15638012041)) (node (lf 16040911023) (lf 1004413778718703654) (lf 16040911023) (lf 16040911023)) (node (lf 3227987) (lf 1099005861823414376) (lf 3227987) (lf 3227987))) (node (node (lf 8633913991695749628042) (lf 123151745187868) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1080987069697327304) (lf 1008919572671742016) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 8658034745) (lf 1004413780731969604) (lf 8658034745) (lf 8658034745)) (node (lf 3539327) (lf 9002812842170206535722) (lf 3539327) (lf 3539327)))) (node (node (node (lf 7305658333200028598407) (lf 1135007172595253302) (lf 9003056050843736145988) (lf 7305658333200028598407)) (node (lf 67623924949035) (lf 900822184887795756) (lf 67623924949035) (lf 67623924949035)) (node (lf 942183) (lf 122604942852104) (lf 942183) (lf 942183)) (node (lf 17249050873) (lf 74774038741000) (lf 17249050873) (lf 17249050873))) (node (node (lf 5838921751) (lf 1135030264486920288) (lf 5838921751) (lf 5838921751)) (node (lf 11953940561512800755778) (lf 7600977388355065577518) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 136905372803301) (lf 134153237528692) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227955) (lf 909820592613048362) (lf 3227955) (lf 3227955))) (node (node (lf 352291) (lf 8043681215233716191248) (lf 352291) (lf 352291)) (node (lf 129206509461643) (lf 1135043453861691444) (lf 129206509461643) (lf 129206509461643)) (node (lf 7718199347) (lf 1004411579963850794) (lf 7718199347) (lf 7718199347)) (node (lf 3375457) (lf 882803388063301668) (lf 3375457) (lf 3375457))) (node (node (lf 11745452199) (lf 109955995140124) (lf 11745452199) (lf 11745452199)) (node (lf 1728709) (lf 8265060189303468556360) (lf 1728709) (lf 1728709)) (node (lf 8255266875) (lf 1004413780866187334) (lf 8255266875) (lf 8255266875)) (node (lf 1080953530431176720) (lf 8560199070791429079082) (lf 1080953530431176720) (lf 1080953530431176720)))) (node (node (node (lf 10403029131) (lf 113262784528448) (lf 10403029131) (lf 10403029131)) (node (lf 1548349) (lf 981894675969933356) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 909801897895477256) (lf 1990819) (lf 1990819)) (node (lf 3449251) (lf 8560117987306438590472) (lf 3449251) (lf 3449251))) (node (node (lf 3959644179) (lf 1116971880478375952) (lf 3959644179) (lf 3959644179)) (node (lf 118211393167559) (lf 1135007169977434164) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943787) (lf 108858027065380) (lf 16040943787) (lf 16040943787)) (node (lf 3440961) (lf 101164465750072) (lf 3440961) (lf 3440961))) (node (node (lf 12282355879) (lf 9150566924451595370512) (lf 12282355879) (lf 12282355879)) (node (lf 13758931085) (lf 8265105215404137693238) (lf 13758931085) (lf 13758931085)) (node (lf 13724918087124272316468) (lf 122607492759602) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3178861) (lf 1044938474622779428) (lf 3178861) (lf 3178861))) (node (node (lf 92487031301390908245950482) (lf 927853678659469340) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510272585) (lf 9298140907827865796680) (lf 6510272585) (lf 6510272585)) (node (lf 68727329366077) (lf 122609103241290) (lf 68727329366077) (lf 68727329366077)) (node (lf 123156241842204) (lf 9002902918560800620594) (lf 123156241842204) (lf 123156241842204)))) (node (node (node (lf 1140973575) (lf 1080973872671359048) (lf 1140973575) (lf 1140973575)) (node (lf 68723839311901) (lf 1080981565829988396) (lf 68723839311901) (lf 68723839311901)) (node (lf 134155989721284) (lf 9396019236) (lf 134155989721284) (lf 134155989721284)) (node (lf 3440925) (lf 9002902895471056437256) (lf 3440925) (lf 3440925))) (node (node (lf 221199) (lf 7379481334988652527632) (lf 221199) (lf 221199)) (node (lf 7047028807) (lf 963880277192015924) (lf 7047028807) (lf 7047028807)) (node (lf 110016824881924623630630988) (lf 7248535588) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3342663) (lf 107761535647812) (lf 3342663) (lf 3342663))) (node (node (lf 32438747504683) (lf 131948911886364) (lf 32438747504683) (lf 32438747504683)) (node (lf 15101190345) (lf 9298167921729048674362) (lf 15101190345) (lf 15101190345)) (node (lf 16712130791) (lf 1098983324787834936) (lf 16712130791) (lf 16712130791)) (node (lf 3424633) (lf 127550597431332) (lf 3424633) (lf 3424633))) (node (node (lf 64325524299813) (lf 1117015860944044060) (lf 64325524299813) (lf 64325524299813)) (node (lf 999919527894007962) (lf 8855419052257054507084) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1056863) (lf 7248535644) (lf 1056863) (lf 1056863)) (node (lf 117658683621420) (lf 9002893914660080746552) (lf 117658683621420) (lf 117658683621420)))))))
set_option maxRecDepth 524288 in
private def p28778 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12142468159088a119401084830c9e165c33085dd1d31122e24684890bb61a6c34e869f0c9e194c32d87570e3a1bf432f848a8d4b181c29687950d471e5c3b346658ee6198e3c287008cab193c37a45db800e0004244815a8bb31bd426cc7850ead040e26c810306be176a2e1c7850d41136601180211eda008401181030b86020404180990012000c23285db079f0d2c1ad83cf1ed2134c19687010e12193c32d875f0d5217640118021000e000c7aa84d9031a08ec14445db813201e408145d98bc614140d284d88207008474e802100463a442e180430106040c0ac848587863a7a0acc4650042008c7488009000605641a583591d2a3a64269832d0bba1c0438187050c9e194c32a87570ebe1bdc38f84ff0cbe122c253866082b3119401080231d220ad40048001059e0c347498e99090e0b642cb85dd0cc9040e01080231d2211f474f84450b8611940ac8e870086020c241864f0206177c2cb8660820703fc07c80eb0d4a1a1408186630f3d120e01080231d220ad400480030dea1c0432f8e93007a0c34178836b1d2a1a8c74c410388ca041408187570cc212c42ed85d90906121430346a58b3205a474646658cca1bd2351c4d306a20cb233fc0c50249199632786618eae1dcc21f46578cae1c8232fc0090002197624382d88bf7194c3ac443f896210fc2ac45c382b2020c04c85c2846311ec11845c3891a008c010807906be3ca40b68f6a8b3f194c37b41598102010c0418099004600840048007000205642ca848902b61a6c34e869f0c9e194c32d87570e3a1bf416c84d90917008c0108009000a3a4474982b5061a167c16783bf07860d6474b8e991d3e3a5429c848a8b3f118c23e84b10b2e3a7a2cac0230042123426cc07900e201841af8f30891b008c0108009000a000c2ca8e911d360ad418c82cf077e0f0c1a583591d2e3a6474f8e951d3a14e41f784d3065a0ecc1f8c7050efa1c7a0acc081008604140818007000600040ac848d0912056c34d869d0c9e194c3ab86a307e20622246c1590102020c04c848d0046008400480070006170c03c84db0696062419684d787da1aa2246c0230042002400185951d223a6c15a8319059e0f0c1a583591d323a7c74a8e9d08da177426d832d0a0a1c043c2875e89170fbc1d943558f0e1a72118c2b506320d7c16741598102010c0828103000e000411881590912056c34d869d0c9e194c3ab86a30e9a0d541f8c43909aa135c26c84af096218cc29587670cca1e542c9860686ab020408180ff01f2008400480070006063413780eb0cf61a0433286610da21abc12081af0b7a119422141598102010c0418099004600840048007000600040ac815b0d3a1a7c329865b0e061bf416c835500f201c41a58063079e136c19643558046008400480030b2a3a4474d8e931d3a0ad418984d5059e0d2c1ac832d1d29056604080830132008c0108009000e000c21e815904de06940c686a90cb61c243538e9c82b3123c246848b087e10f421b82310102020c04c810301fe03e401180210012001c00180eb0cf619f434086650cba198436486d10f2a1da435781af02b20d5404180230042002400185951d223a4c1e182b5061a3a7c167859b06960d641f88e950ef20cb41f6c65b0e110d5603c80710696018c1e7832d0e021c24327865b0ebe1aa40c682410bf616ec29684fe82b3123421e80810132040c08080230042001c001800107da083c11d8159031a1a743c386a2846308c4040809900460084003800106aa056c34e86530cbe167a1aac0810132008c01083550cbf08ec11e83ed87da01e41af82891ea9167e35e86a3000e001400181e1088206322cace9108f63a6a27dc7850d350d5621f843d000e001400181e1031a1afc3be86a48463020407f80f90042001c0018001050203ac34086610d5e06bc26a835502b21a7432986a3031a08ec11f81d90002020400381590d3a194c3a6870300420a0407f80f901d61a0433086af035e020c04c80230012000c118844309f60cb42e183ed85123a3a118c0010102001c0ac869b0c9e1dcc39486cf00420a0407f80f901d61a0433086af035e19fc32f86c70cf619943ca8043020a040c21b848b091a181c2ca83f1040608c431e83ec87e30fc42ac45958b3e1654101470d891212c2353c07906960cb42e1c07900e2018c1e7c35f1ecd0d56010828101fe03e407586810cc21abc0d784d50e1a19fc32f86c70cfa19743b487410cf619943ca872f0e4e020400380030002083410381d703a6080c0c6846d0d421a8c35386a90c9e194c32b865b0e521d7c3b9869d0f121c240ad84890916123c1e7835507e213fc29686330ab10fc608281030bb61764303435588da0414081802306aa13f420785c320cd0f3e23680430106041408080ff01f20024001832d066213f41a883f107ea0f3c2fd843307d10fc6082810307e2419e30385950ab1419605190638e8619d63b68674a0c3030400f505f8102028282ec2950551416e179837705e941662a381e89f9f40240ff8f4c9e773bcc1a98eee829b04ec0a640399e763f3c01c50579d963a3c0fb8ef49f9f3f3c7b181ef1fb13cee79d81fb03da07e47a14fcf83e207f479e403980723cee7e781f503fe3cea7e7cf5303e63f3a01ccf451f8a07dc7fc4035806a00e409242c1855a0b0282ac131054d) (ReplayFast.packedGroup 6 0xec615983b085af0abc16b42d9855e0b6216ec2af05b90eb615983ac875f0acc1d743f388420fca1fbc42107ed0d9e21283668dcb1b9c37246b98dce1ae233cc6e70cf1041e3a381068d071d1c341470f8e8e1c3a38bc7470e2d1b663a387328cef1d1c33b46998db21a62337c6d90cdd1b0e36c86c280271cf400947238e7a1c8a3b5c76d0ed51c563b687148d6b1db435a46c78f021b1a3bbc78f0f191cc63c787308da71e3c36946ad8f1e1ab23a8c7970ea119663cb86588e5f1e5c39747118f2e1c42368c7970da11b263cb86c88ecb1d943bb473b8eca1cea396c7650e591ce63be87388e0b1df4382472b8f0e1caa3a5c7850e9519363c2864c8e371e1438d46078f36181a3cac79f0c0d1d563cc86068ea71e7430347518f2a181a221c75108851d3e3a784428e9b1d34221474b8e96110a346c75508851a2e3a98442820f1a3408346878d16041a32cc687020d004e32c80128ca31944009464d8c9a004a33ec12b083e10cc3a0878f0cfa036c0774241852e0902121c29704850fd621083f486cb10941b24369884a0da2195c2b106550cbe158832e86530ac419443b385660eca867c145219d430e14e90c28ca710a432946ab884e1aaa84ec42b21392dc60a28b70a1730a7485c50d9825e424a7b4c63d1ed1426e26d909aa1030ae484043bb8aa20eea834c2b920d11a6e0a3869a9ecf0a5c7b34761855e1d82833c42920cd136614e84d8838f0a840e34375885a0dd20cbc145032d066e0a2819a833305140cc42cf856a0b3a1fec42907f90d2615c834886870ae41a1434185720d0210fc29f043d088e14f8222844b0a7c112425d853a097212bc29d04ad095614e825482cf050c0b3419d828a06720f2c14703c907a60a381e8a1af0aec1dd42f3856e0bca1eec42b07b90f6e21583da87b310ac1ec421d853e0872110c29f0441079e0a381e683d7051c0f5419f828a067a17ac2b705e90bc615b82f085db0adc17642ef856e0bba1a2c2b906890d1e15c834687ab10ac1ea43d788560f5a202c42908091006214840087ff10a41ff44038852100a865c2b72195432611b90c8a15705148554661885619823b4c1470ed11afe14f86bea1ab11e42b950d381fe03aa7a5c3bf1e951a263448106a1a311442b946cb8f021b2a867c1c100ca066a866c031007a0c82865c03d09420bd2048c091011a007a162c2ad0589432614f85830186088285dc0c52175431e0728089024943163a480ef0d0b1b9c34250c38b96095a860d07101d942fe28a851308c142f614f80c304391dfe3c0877e9e1f0d3c7874a458c16184c2f749bb948a272c4dd8263130142ee215858905c60f6a5b8c2b909ca1182522cb7114ae09945224435884e04d4321843484b30a7412c46ab826a10d224fc6d90d55126e24f849b0c4d077e0a081de96e309bc13d8b70a173172c12c4f298c823ca285bc487005a42d625890b380921d6c336c73d0cd942c609980d6a15f02040de425b853a096a856c29d0b96096a855c4e500da0672854c62b0aae179a853c4690961428e28f851b08c1416e190836f05e93bee82d83209df33be48518efb069e3c62851cef921460d3477f50a5861211a416250a386a23be67868f0906a63be2850c6130c1216ca84fc62d0bcd427606283d8a13704fc02d818a858f11bc16346f18e7a1bc284cc1090226035a84bc3531c590aa63178295026209f415450958c620a9a849c41f0c7210ca848c46d0bbe1412847c5c50c7e189a846c2b7085a10ac17a508b838e019c04a8344a113016c0c446bb8f0a1aea843d08709ea13dc604508794de13cc5485041a10e11d42389040a10f3db42368f6e841f0a6410750858cd21baa7b4c2951ed1420e01182c2a103018c1a1507f8db61ac63cb86b0a0fb107c21980ed20f71d0483cc78f0cf941de06280d6a0eb18e420f850d06d241ce29686a38d461c422e2c5c70b8a1182838c0ff013d41be2e485f4a0db03741fb506b8a1e14b2834c063068d419e2e683b90801416620f81311ed210cc37187458e8e1d127b4c13105553d9e2e080e104813cd614e85d31e53144c3134789884e10d23bcc429053a175431347698aa207a23b3c46b029d1d86247802f05b51d6602387278d2219a63c386688e4302c403a45b58b96189a2d8c5b50c1616c2384c6410bdd1c063578692857f0ab415f46fd89a6140237bc2ad058d1bd605680748d5f1df43b046a18d5e1a82367c1a30299196e378865b0d2e053235fc58d01960882353c05f0d4d1af638086af8f0a1ba2354c7010f0a1a3a353c05d0d3b034406681248d37153c2ea81ea8cc3163406583d88cbf16942d386268ca7172420045db80c201c2283c2b90bb5140e28384390a05193e06985f9819e04922edc4e500da0d1226cc5d304ad002603081bf0335001e04c80070012165401180211ed9056624485db0962040e26c869a8013008474e4007820602040218083013201ec0ac80070b2a00222fbc42d0a420dd21e7cf35034a3d62004c465004600840048003079e01e2003c0070b2b0d7c03c448d8bee18242fc448b828e4162003c02100463dac003816d1e51001e01180211ed6054c0038f650626122c0be85948917008c0108cd9130e274429081c6800f00240038001091e056c16c84858d3e120e39e86fc82b30204021808300460084748848b1d0e)) (q (ReplayFast.packedGroup 6 0x71a8c5c0bf231546ae267817aa353079401c51a78486417436986dca2bb457416151a5a0fe06ea87cc13121f1248e1148922a19f0454867825aa0e3049c33b868320e14566093913722b1246e31c812f12351a1e343809ea3470ed41ec50e1824e438407551a1805605728cfc4e3033946760959158a33716e42f446d78dae03ba8ccd19913fe10646035199882e104c4f451978e2a1d0a8cac1d31ecd464e0e98240a323032c1ed518f818a0f6a564c08301022b22863c62f218d463615d82b907fd462e2bd820ea3130ce48c3c0e50805460e8c19185a0c2035a8c1c051003d45ce28686710cee1c443b79172a30318b40939140a2ff0104050517da24603c236bc6830dad45ee36986b2a20713d4881467d882e19f28bcc0c520d945de2fd874c87db0da41b3848707da0cba8bac3b50cc1457625891518bf61baa89ac27b1625449683c80f096770f0c2464b378336065c2729124963f45841b34b13a0ba2c1e0788af78d061b8a516c083013d268e8a482c4923714340419082873b246c583839d166e2bdc0988a2d12362c1c1ce8b37072a2c4c4d1841504f64252583d13512362cec57b863b160e0e1c58f850d07262c4c51684f70a561dc4372910104f6268a89acaf70252268a583cb37226a2c1c5898b3722ba268a583cb37160e44d60988af6960f2cdc48d837d163e2c1c0439134960f2cec48d838f160e0df458f917513462bdc8a890f8a2eb143431c86e30dc21c5c3b5917386d20bfc29646878cea1a1a389c7310e2545c61e18360a2df0b441b4516d810244de89b8742a2d7182c30985f4a2d318c413e912ea2cf19c428683250e220d9a8b2c5850c4d457e19290af8a220d9a2a5c54b0c4d2cfe28881ba966317ec34843ed87da1a2a594c5d304b52a861da84010c260f6248dc91b13462ca4589915f22ca14d41c28b1f1662072c5504b31824e020c04f86750dc219c438890af0a220d9c1928b3115ee44548378b3ea2cb457c5949165086a2cfa8b2cb13167613cc4d190af145a01e41438ef2a2c7036c13280f0a22b09fc88a5161a1c6027a8afc91b13462ca45898127166e457620a8af722a242528adc081013d2ca659489a2a2b3105c82ac62f08652ca648d8b2915ee0e4459d81270c7641548a891009653246c0938b3715ee18f459481cb145a2a8413d913096532cdc57b913b167e2ca48a8c27b145944ee13f913a9653246c59b863d024e42542058b310b922ca4583837722a119fe215867ea2af18c482e85e90eee1b728aac083225f04b4897515382fe090a8a8cb1f010644ba8a7c6430f1144d60e48aa0a0ab1b843b586e30e2e19dc1bc913520a9449e0989094a20b0ed484e50af852242bc21a8b36a15f268c12f812b215e2cec0e681cb15ee246c550863d226142be4d1812b0522097c8828b13215e246c0e4828915422bdc2e5850f220e4254371840b0e2e2cc489380e7163e100c043832306cd42be4d1863905224414589812b04be453c2058b310b9242bc57b514f9346097c89c512b8c7644aa8a6c5c92225452e07f912ea15f0a248979127215d452634c86f2a28f1ac433851458b820c941fb5143810e0da2594cb3705ee0f7c59483a6a28313d4841513fa0fa027a89ec417227144ee0948417212910162ea8404a27304ac86c90c50e8603fc89bc675013d08860618220a1eb143487a513587160de45838b1f0a1a44ce0418369060614b2898c081225f4174896d0fb013d44ae8839129a1d214aa893c333224b039c2014689a0f21a22891c6850f25448607085c1048543f635886d121fa06ea88fc681013d44762b485eea237030c111511986660ffa863d0c70865445e87d905ca22b18c482e4b2996520ccc889c3b507f944462868366a21f128417950c582564312881c62d22064362886c6b10375442e199910981ce1754201452f8c360f6a294c52f0bfa14a2883c1292201441612f812b082a425457b51038e821d0c3bb876b21fd440631d905ca1ff17a4300852aa1fb180412150fb8cee1b8a87cc63d20b943de2b885eea18b431486c50958c7a425287ac08306cd43ce3b5852ca1e3018c03b50ef81e241ec21950ed8b92100a875c50d05a60da2874c6e50ee106be27b81aea1cf10cc872c7450edd438e3888670837b14440de50e181461a0633a8680a1bf195c37750dd8b720fd286dc11b01ad431e2f487770e81430686c90b7a0c6028284ad09520b942be0418b1ea14b0a9c84ac6e30e8a10ca845c0130d1541c683880f0a0cb419486c5089820e1d4a841c09f0a5641f633c8770a0db0b7c1ed50598b721d1a82acb1f1e53020c050479f8aa207aa3cec127218110fe233843e8f370c0c85b4799825641f23cbc2b921151e3e14a90588f1b10a48634787804642923c2c5c71e511e0614d90ae8efb0a5484a42c7855a0b1a3b6c2ad21051d9e26d90888e8f1084836465d855e197239ec13b0ecd00260a2800885570a5415541bb853606ea0c5c13f0315063609f818c831304fc0c4433185620cc2399c12d20bd10ce20f843285ab0abc16a42db855e0b6a108c2990421057609e815c82b704f40ad41bd853606f20dbc29b036d0cb6158832c83730a6c0dc414f8276053a0a5c13b0295061e09f818682a304ec0a841e182820782373c29520a90a9e14a82a6854b0a5415242a3852a0a8a161c2ad0585) (ReplayFast.packedGroup 6 0x5ac66244ed88ae15ca0ecc3c119d100c66ae803123d207642768cf503ee3562276d1e9242e317466e8cfd199a14ec2764c5da3d207dc0fe81691a91076666c81f71a9d00c66ae9217006236646d48cd9090e05ac62983030042053c34885fb096216640b48d668063357490b80310a7648dc6718cdd1b9a076418492451bca36ec34b834f0de21db20ecd2171b9a07649238c5d09aa45dc69e4ce3a46e338c67e8025246231c40b78d79029e166434885fb1a55338e91b853b1b6a13b60b58c41090e0504156924119c645dc66484d524721a2a018cd5d006233d47038025029e1a5c3788dfb058d00c61569217006233746aa8dcd027600946988dc10a72053c34786970d2a1bc43b28787058e158492584ed0e9500c60188c4a8cbb00946c340319a620a7414f82a11b6a33a429c803102ce11440f3403185f60ab414e829f0542009c00a803103ce310422b8787033e1ba4664813f0cb936d601282fb1b0f268c0a74d5d9b0e342c7064d35805a0122625d2171a9e3554666802518961cf2685d217053a0a846e98d0b23d233346ae80251a6a113c625814d0346486a625d22302d6312a69ac025053a0a7c1508167002a00c46259223029a068c69a4d0b853a0a7c6da8d0b1a9d374e14e829f1aaa342c6e94b4185f60c245a04e0d853a0a7c7068d0b1ab1361e6c38da9246f33d4703816b18d6485c6e482fd004a48dc6f0834f0eda1bcc34c8169029e07bc6b95237a2ee350c0d192171b920bf4012814d0d2e1bc43b68dfb86a637ea6c3cd87246e490c924c16b18a5490e921816b18e1490e0ec924318bb05ac62e5243a2ee009490b816b18b2312417d9242a48f0094156924b02820a7434686990e7a05340f781a3248e42ac69b816f1891076601282ad24960504191834f09a6491c92481d90d1a1a640a6524ba42e0a7c1508481090e059c0188c58a48f186414e8623053e0a84923844f09ce059c00a8196a4930d3c012921702a21a5c37882c305f62d060b58c5883b30a7414f81d903ae2d02923c29d0542068c0cc816b189148de6c3816b1881361e90b829d246e366466e8dcd004a0c249228dbb069e0b0c37986990e7a07cc1448d86a48b0c24012921722ee34f4921c1a3247f268c0a65237a46e336491f8cfca483008c181802d069e48f291fc023060600b491d923da4560b0a91dc35319dd48e601183030de20b12911c023244548de181802d004248c4393829d0e7a07cc91ac2891b0548ce0108487060600b415086f30dd619bc2fd8047095e026429281cea4630084181802d055e1e1c915c6f30cde0122911c30323cb00b43934d91853a1cf40f982891b2145de14e82a11be31394036819e98ef488c1658c769bcb00840fb873c8cbb121c157865c98ef3314911846308f611f4150829f088a059c018829d088e005422481e718ed197632a874b0cba136c26a8363068a379263bc29d0542067c90b8df118ee31c462c8c6b1882312462584d5055e121c17f8597027614ec8bb84b09be3485c30f811d07b6479491583010c22187c2d58bd5079248c41df8df0a46348c41df8ce8a46300843cd51e59b9233746aa8dd3004214ec0fb85970abe479439e522f82da3312916c4db065948ae0b48d7ea453195c37d522780421cf2912c47503ee053a911ccc5059e0c6c08e810f02d2035a393c72700914886393814ca43f119c2cb879aa43b109404381069a6b065c69a521b833234d290cc4751c19485e14f82a1242b128401e81669aff35fc2d0859b1c1935fe6b985971afd484e26385aaa423113c00a8166a41f0054039520d8d32053a903c02108ee0c1c903520b86d6141a904c46b004a0c14903c9a302a1481624382d4a40700cc179520180b6136c19751ff84e628f28fbc6950eca156a698c29d053e15440f3431d863a0b3a689c533039d343e14e82a123ed342e2a381e6998b33148f48d0b1a1e07cc6898d15853a0a22687cd0f02ea3452693c30705893456693846b1a6234548fec0250e7a1a5c3788305058947ee4c9899104ce2692698cd270c22187c1e18d3123f316ac2cb839ca3ef01840cb51f5861612d2853c4ab0739348e1818487005a0b6a687cd231a2a429c1ce8d0f0b360f0c69850a78c22187c1e185ae9a570bec24390a69a4711dc012814f0d2e1bc469586f706a6348a8f9c025237147c624a82f2a3df14fc05d83b0a3db184430f85b2a3d7184430f85aea3d30a7414f81e4a3cf157c8f2c7650d29478e13380bf0af6074c114820f0efa1b2436d51e18c7644ba8efc0250cb60afa2a5c54f0a95477623e82cea3b715a42b890a2a3b304d406287890c160f6a8bfc4a522fe0c82857c087215d475e32b8442a3ab1d1436c843301ee0fda8e9c305214d4746010847503fa473e0248727029d473601580230092421416051cb81ce175420051c98c7e15b42d740898112022c00f51c7a1f60aaa8e2c0db0b7609028e1c62f081210ca8e0c6470f1146fe0978a2ca37b15ec05f8210a3771b4c3aa51b988ee0b128dac50d0a55421e8da9087151946de2bc8210a36b421c61984fd1809402e8da900b0b36414a8dac5970b42403a8d9d1b31516102c4c151b38812105c4bd4c25984a46cc1f08bdd08122faa8d9c9d3082e2f5a612c3e507be30642048c24a36316e486349fb8826105420389faa35f0ed41ea51ad82be))) (q (q (ReplayFast.packedGroup 6 0x382c65b8de312b2185c30784270c3a10a42d58dfd0bde0fbc2ee8c2f07c230aa6e5c4d306a20fbc1944311885610b41884c1f983e0be46e5521b961e265c2058b0c862300cc18882eea42f0c6c1675211885610a4216834108ae435a65bc429085a32dc8ddc35b21014656214842d1aef01b427283489a53151c0f54c6f802a01c260fc42b085a0bdc18382ef006631ba608c3690bfa10ca5afc42b0852374a59fc2450511196e012865a93e7021c59f495992b237f46bb811f085604442148b5f13e6304460f8e110ada035c694840b18320f9402a8bce9a5327c41f2805513a5304621584291646102c4cd49f3982210ac21489f296bf35dc213842b16be2c9260fc1fd19f12d7e08f860f084e10ac088861d0b66035c60f822b16be05ac11149f39836102c4f9495992b246541a58d290a4a382c6fe8cb706be0d6c6d68de308de134c8dd82c70dda1abc60884fea377009467c4c11885610a4204841713d925668dd8427085625646fe89ef085a109c2158c11010610a460b82270c2e183c0938411013e308433a85f50dc2097c1518ba4a41b0fa48f2c72b0dd546ee8ca83951a514696043851123494656213842b085210b48ca8c1123ca305a8cac42b085246548dd8bf2a32b37f4203920c9a5334a48ca842908562fcc6fe920d885610a42138c17082a27b28cacd29084e10ac214842d232a30448f2cbf5064a378c8408cb6a32b34a42158429085a32dc8408de3232a0c948ddcdfd081627828cac42b085a2fb42038dfca29718ec286812d221f383415550f38c724364872852c9bf717048dd91949a530d2c7058cb701620d7c6d6846f085a109c1d382f700aa05a46378cf91a5200843b6802b210a37ea870c63b0549383687986e09bf7109c2168049008a0bdc6f2c099074d374e15d83ba9b9b327c8658c849b9300cc1774b138832049c316827f22962c4a6e0c5d501ce096a6ddc03d221d36d632285b28b6b19042da4da98466088a6ccd151095d3126182846918913646017815a9b0f12541784d7988ae0672681c3b1001a0b6a67ec5c907f933be235814c99d3156427984ac999b13941a34cc9891200ac0ad4cb9890e0c0c01682d8995b134c1964ca789124682650c487060612c261cc447088a0dac1788b7f802a0d12569c0211c411b3e6458cad0d9e0f0465346cf88ee00945698cb90d9e0d4c1498b7da1be1bda367ccb908ee00941f786cf19412b4e34b86f10dee0d4c65c4a998c7a10ca485c477004a053a0efc4750a76053c0ef86bb0d1d196632c86da8f0704a458946c3816201e2149c0bb05251a3623b80250299196e32d86f6852714fc1d941ed84ce28720ecc6e50f0502e68f48d1519aa333430c8611053e02e40ec826d03a609842fa8b4a83b333540fa8d030c320a74308810f022e0f042008cef0f1207642fa815683b30a7413c82851365055e5be8b7f081626f205cd1e9199a02e429d853f03b2340a05ccd1519aa47a46668cd918fa07b46688d0f199208f40ba8d31055a00c4150829d15320a7c569820b02ae06cc5708c7d187204f414980b119fa242c26a812d0d0e02e40f086c30d191c8e31b82aa8d8309fc52341ed9af23334360829d03da0a2466a46c1844e184430f86c1017633a41e08d030b5e166c1ce46c18062081c63e80b11b22361c67480230a7e077c360872307660a7414f8ad315aa2424070898f04ca43826c3c031040e3644674853f03be1b043788d869b2300c410383c11a0614ec0ef86bb0ee6166c2af4d878dee48ec67e4d7988de33f269ec4d50a0134ae1628d0ba1be0ec2671c4230761337624a8c4a998b135428282732135326e906877a98bb13cc8414c4b8a66133a620c02b00912d060588c76806347a40188b41188233742358cc5189631746854031968200c41af91e91915321e0a58c598e021402629c3031a692d060188b4106be331490b8c9b198a05ac61d8c591882314c66e846b029a1a442fd86970cda121c181802d095e1494023809918ef0a840e74c718e4e053262ccc59198a31dc6208c87034632e262ccdb5168131262d084b09683314c6628c491682492466e8cc5242e3664620846b060647940a64b419892314c6208cdd08d605346208cdd08d600c41a58cc5242e1a5c3788b4105853126662816b18a6338c6628c771882337423580310696485c62c82c31a5631240d18c709a571bcc34c8cc518ee314c6208cdd08d6485c9198d3d03463642671ccc518ee310469c81a31b5d314e662816b18820084012803118a60d7c61d4cdd998a05ac9178e07188248bc6628cdd034635e266ed22f18d6361c6958da919c61bcc34c8cdd188134ae6958db586be00c26c3cc41245e11c47034d7998ee350a671cc41004200c41a58ce29a5748bc6594ce39af20b0a66ec0210299310663e8ce319ba00c46208d2a99bb31f466e80311a570d7c66c4ca1990e45dc6504cf5890e12ba66ed22f19ea11a4018834b198a485c0b58c5905861bac2fd816919ba33442d08d2a9af348bc662921706120bf46e44d67829e45241614031998a05b40184c41804a008c620419f88ae067a6aec1fd029d355601182c5210a011a6a4c6550dd20b12350c6a10585316617d830918b131de14e829f054206649088196806331dc0188d319a6211ac2348cd89a6336a423b8cf4806331dc0188cc499c7) (ReplayFast.packedGroup 6 0x19dc38b876b2266028228cc51908c134ae095863d22691e3e31e878e9a4b13d4316852a9a43020c28683689a3701840ce4d118c1a18542f74d0b8c7e16aa684c40721b1323e28690f298cb03746264c5b825e470a626c12b01e1307e09491628e9704a4041911f22c50c9e32a874b064e32e25f9c42708522f644ea841717bd05061e1814097ab10ac21484150777102c5f942b3884e10ac21489e113da101c4f741419a220f04684846905660bfc0a08c8f1956320429f80bb0792009469541419a2212941e082b305fe342423483bb05a2356c5ea8321183e050401282c50dd21bac38d85fb02de0f046ad91d30b4235bc6b68d4b196e35c20a0c2af199e33b46808ce702820f2429f80bb09a6316a5eac2b305fe0eec1578bd502de31346678ced1a360f2429f80bb1a1531362348025058a1ba4379871b0cde34d46328c4d1a3f0f248f74d1b8f0e311268cc6170232176c12e4d1185660bfc68483bb0916084c68884691ab6320464980250b423462688c2b305fe34241dd848b04260f042348d5b183e346c6698d6f1afa35b401283c909a60d3c16286e90caa198c16d800b1a220cba68dc2b3094a342417f83c10776122c1098c1f0c3a183c2d98d1b19da339c92483ef19e5346e2d084691ab6009468cd15123a52f5630e84a50c1e16cc17f842b08522f542d08d6f19260f2460f8bcf1ada34461f78d7097ab10ac5ea83c91bfa37ba686c42b0852151486b4d0985660bfc1dd82d1094a32641e08da30792369c684816b064134262158429179e0fbc60f8d9e9a07151c2b94c47a32a068c6444c13848a34a2268c74b09a249121ddcc4705660bfc6098d1908d2340c16286ef0eca0eea2afc41113dd0eee1e08d251a660eec2af4d03804a331a623cc131a3211a415982ff1ab634841e48c470e3a195c2cf86ef05b6321600082c4988f34846098d19188e347c642834f1a5d32161598c13079234642348c471a3e0bfc6ad82bf0dd2195433182db1a06002c19783ef1a49304e6238d1f05660bfc307861d094a0efc1e18d210b560eec1e48c1298b7475c1d84c47983e32121ddc5971a650ace159842b085a48ba159c46b085610a41598dc505760eec1e083bf1a1a363c6d681f723f90ace6e68c5b188e0084235813b1ab60acc69f8d8f0a72342468d8dd70e961a3c0a78d1108a2494a6ebc4d1248a375c6df4d09885610b48658d3f1b1e14e41598dcd18b6311c010846b0276356c69792230e961a3c6848ceea447134426992451a3d34fe1598d3f078636b269fcdcd18b6311c010842b085a1e1c379869919de34248658dd1034647e469f4d099b9a34bc0d18d0923f302c42ed4dad885610b46d64c5b98b60c549254dd789b6002469f4d1183ee07f46868d111b13084c0f44d5b890212242439251188e488c68d8d5b1a1a497c92e4d5b890212242439251188e488c91891f9086e4964688925703f2363c1e18d891a52375c6ad8245060a48dc69f83530346477a92cd22324b149760b78d10a4a31204244848724ba346c9288dcca4bb1224243925d1a1a0c2c8fc8437085610b4865923103ee363c6e692371ab60f0c6eb8021058a0d4c37991df0cde068c0268d3f0132176a92fd1f903de48c292ec041023e044406b8487091212046e6925d1b1e122c10992511a3549769188489090e47e424092529a1b10ac2168d0ca4af47e40fe9230a3f3121c244925723f2363a92dc56d0521495e1e19256a4b305bc68d52579bae10dc8fe9230a4ab1bb435784fe9aaf015406b4d0d9aae432c6864dc5885610b469090cb1b89316e0b58d1a988f10ac2168c5b2196311a8fcc5550c1e187425291f8a4a737340fe8d1124a205a468d5251885610b4176908d002a01c41c780769a2310ac2168d6b219634426e6c42b085a3732927c4fb0ccd056e01584b10206056a918c42b085a48c2926c0610335492e215842d1b91473e01591cea49310ac21485a1248f0f2460c5245885210b40318348a0cb02c41d24e05825e4192616ce151c0a178c6cb4a0383d20972274cc2d140512b627484aca48717742ac5241860a457291bc42b085a12242439236985b30b42058c32a477073c0b481c6a2a34544162523986121db291bcdd1219634ba919c1fd073948c62448487245f331c8658ce0a37727a42058c069c23109c21584291852306460083df05922f72705c5970b4236026fec427085237d65ee8de397c6102c4ed4d03888210f46814dd7885610b424484871b5b34648658d9a9b1f10ac2168d332196375a6afc42b0852435a2afc469085610a415d83bb21ae14dc2ac855f0bba34040fb8d5e982710ac214842d18322f5460982c9064a2fe26adc42b085a12242438d459a4a432c6e34cf9837e059a65bc3ef0525307e214842d23752566017848f05b11c7e05883a08a0b32dc6f18e0b09a625646d6834f1bfa307c6fa83ef0e3e141470885390766003c002832f0d7a0b1a282c50519f11c7e1a784d30e3e195c38286ef065e000c163450592b236b46fe8c1f1bea32dc6f183ef1c1611bc1a784d3004a0b1c37486ed0cc61c6c357832f0526016c6ad8d450a8e07ac1228d8f0bc6069c2824c1f885610a415d83bb1ab637f470589591b5a11bc65b8de3069e0f0486b8e110a6e177460f82bf0dde1d942b081f719f1488e019908c92b30efc6fa83c31c22)) (q (ReplayFast.packedGroup 6 0x4b8e52592e312e94bf60d281a71d114bee74781a31d711ce608984008ddb1ce437643fb80d60fec0744d6788ee00946b350e78c72439c29552f3a5e64b6297cca490f1e29825b7c49906de148a4dcc9b916dd4bde9799100a5eb388c17d8e2aa08f0c2417e9046a5e743a496a52f180b648b24d1c477004a268a829c46b20a53dfe23784691efd4bbe235847108ee40f2976c5390ac14b9613292e49c3338640d18e169f773db47dd81a1203149063b6802324813aae016802b1d554bae2379040a5d339bc8178f612032008c6e691490e792dbe5b789c89c87390c0d18e34a5cf4b9c4df8a4904de2daa706c63b1c1a441a8cbd197215d2dbe5b7826f14a54b9e973827b04ca28fa973c97304c626d2972c0db0f054b8e132827b14812db61378b6ca5c3006c03b52df82fe27ca96ec4ab0a594b6e3f1840b11594b6631d82aaa1cb11dc8ef4a4384f60a8a366d0e50a51084617e8f048373084436681b89373290c4dc826312f94b5e8749100948709ec1328a42a5ab18ec29552d3856e0ad419052d18b72037420883f4a57f186c95f52cf882610ca966c113023601bc83040fd841e03f412052c9825e4b22965c41912994b2620a90eea58f24dc142890c8eab074c3aa86d320454b16135826d13994ae631b92b8958f020c0408ac68d9b1ad43665123850a448a946d28d17394476933911d217d42de57c822b1695248e20489c6923f42dc21949099212247c49a4909924608bc11689089247248c1ce525d805e4972961c62f1b454b06960827904fe233a960c8e104ee2472175c2eb007d4afe1b7918ea57b006c03952bb86be0e8288ec6150c1a447295cc62b17614ade8a286e2854f18dc15352b588162e52959c6350c6e2eb2045c08b007d4ac65848b0308122c02957d2af060a0c2c73252afa02e0c1c73652ad88f249e24dec49905d904de09b8788910727342058baa90fb098413b8279137921e6441887d255a0f8443c4883910622ea956c3e510f92d4e1178b52a55718dc31d8be6a0b7416c24c832095670f941f08ab293e30f7c4f84883914a0f7c441487d91420f8c43e52a987ca0f845c24ba787be2e9a953c41908222ff28e9c27923a54a960948277250e4a8e57b80eaa543017c02e8124a53f091c0f2529d806e0bc294dc4df03354a660e9918a984701a40924bd397a6308c1ef8be697a70f941f08bd2a52f0aec15a83c4a52b05140a388632486210a949c01505e14a4605e8224a24716e420880dd22454a3e26f8198a51b10445ca47f989ea13dc58a47f78ff21fdc2304017802e0bc2945c053018608cc8585289826a18343c45287825209dc153528581022842941c45108ae148a891c0ef224642a2940d28112d6099450d528184ee09844b7527f8ae600e293ec257236209621dbc3b707b149ee08986528daf185430685f284e7408c13980db0dad49e624884ce8eb300843ac8cee8a33147428c527792fe09fc54a5275850a25c2938c23924e10f5615d82b707a949ce0a382bb0aa21182938c60d0c3613342d9480d901620342304807900a201c2304a81a4e22a3c1ef8a80a4e30f941f18a7ca4df3dcc17e8f6aa4db0edc84e526b8256234289ad1350e271c4c89e517d8b7203748be85e6a4d309fc4be52678ae23442932c41501e537ee2bc84211bf5032e06582249bf70a646fd466982260892328c6690ca1429631e90a4a4c70c241818f64a4c3009437b525f9dc63b641a78eda8bbf178c2ef9008a4bb123c16e42c7869e0b1a92cc0cb0445466e78e8eff05f63c1a822ce83207a0bf48224d91891e36423bec12904fe1df2398c7310db940de06e917d233503d607a8e7d05f239da07ac307060240da079c0f301ee03d292bc3b523953b4e0fb8ed2a0f7105c8ce907b01e919f6317867c923f247c115890ca4a73dfc71f83091ed9494602f8070a49313d45ce524589ea13dc5e2524381ce0972920d085009948e62448cc9246f040c25752319cfe3a1417d8e78a45f091c0f55221876a0f1251dd221147608a452b5223a44638e417c8e3aa4470c041838f64a44308ac1178a30a43b28bc2798a20a3fb0c0c1849036a3af057c1114d8782be36a2023c023008d0c5e18b80331b0d011e02390850ed9474e2ab822f1ff1291e8e9827904c2291a8e9ca3d04da2962775ceeb069e3b9a74ace91069e3a528e2c06100e9470e01982f09b33366416151b180d2066a022c021008946462349240990f11c46434d71825a35c2367d1e90d9d458e236924283bf07dc0ef515f881246c2898c12d226119f6136867c8f2f0a843cb4c65881631928a8c0ab00e116d614e85b49893122462451458536487289ec08722bd44d60709144a26704b48ad511f850e44f284ac12f212937f623b8dfca22b09ec8834cef804233ba6d4c0c31b512b4e0128ad2a04709cc8e25013825244523c3c13520ed1d9e1568786827f04fc3b346e78c7a1b9a6fec0250585375e6eb8dfd10a209943f34dfd84ce09fc3e64dd7908621cc13987ce9b9b11a491c4dc586ba43c2693c4731a4d36b62c69190892712442498626863b11ec18e420f8af2083a6d1c433232e0da26c7c03b05dd35f601b812486cb020c1b24d71854641fc3c04045a4420112367c6cf192934fe2a581ea9a6734cc1a9834f204534ce80a8351202508060e982009a5f143404186e30dc2) (ReplayFast.packedGroup 6 0x13b622384ec9eff186c30685b29edb4bbc7bf8f6d08ca3daa2b5c5650ad6118291fc025247d4d3624e858105e90626005818885c70adc171926d08c14c965cb83e117254c5623484891b314b1623782bea5773d3c2cb8f5289af4bc426b813e8cbb11dc32e5235818a16041ec51fb8256102c2194c1181063042065c58d01951afe25081690d7e059a8efc36b1b1d45961d081cd073d33a603684e50335193632686fa895b019c1b6834285b7114422484ce80230f2424382af0b2e14e46748011001a0b6c37d86550b3e1d943ab874d095a156261ccc39059d33a629c848708da0f242cb83b10e3a1c6c2fd877319d13eb60948fad25b1355e09a80c30466355a883c58326493eb63718677025a28b275dc12d04f63eb2700d0fb013937be13291069bbf15b42f7487da3f621f496289b29b8f074c7e24c5d885645921e9c62d18b903e61e982f4814713dc96a409d813a03e40514daf8c62037420887829b4f020c8f04d55871a01e2366c46906123552136c6cd21b103f613680fc9847065c0328c229b07216c42c801e9a9f12ec26184608d9f1b3c63e4d459d3a06847624d41888a0bca69cc44f088e133a68ac145262933ce2648645046a16ca658cebb1dfd3256658829d192a47a46878d4f1a7208f491a4cd982ee043e08e810f01ad32c614e8cb119b247a46a78d151b0607cc50d4cb1853a48d466c81a71b5d31a61b583168ebb1224257475999e6109c2168cb11bbe369c3ae835f073e0bdc70085050eba377c6d38cb11a82109c216835f06360e9463480991a8a1d623aed3590a4a32c46ef8da723be1d7411885048ebb377c6d38d411ab612bc3ab875d0caa1a640a68cef000231a418883bf1b8e37bc1e482daa3bf32c46ef8da7084e10b417b80b1257538066588ddf0462369a6efccb11a8211dc9aa8c69269a477c214842d069642046ef834f1c014d5623b8025196235049aa85051ab6053434b86910de217ec9ad82c3095e0d2c2928427085a02b41d2535b85ee0bec9258dc6863b0d6418e535988e238026a2c42b085a00ac0168d44a6af0f246915355863e109c2168cb1015a14cc1d3534d85ee10ac216830905fa14149a68dc6a64f0d7c8ee4d41a6aa4c9c6a04c9b88ea326c9765355a3f232c29a9c0b100e14c9e0d18e00a25318c427a932722512cc629c83b28d9311dc18391de8d8b11ac6778b31194103f611581d30b76155c07e86c5040103f636486d101f94d462b7856708c1147e150851f0c4d4d3e70d8e2f03ee385a9a6c49505d915162a2909ca697039400f47938f2617929a4c0e70baa09623c9c7930dca41729a3c58120d94d160ec85a2866f0cdc1fe440581ce10122e6c5cd0ba2118299fc42508424cfa9a1c3b517dd016e212842100b6136c198418ba672062c20d53238c8a4c8a354c6a906614d060318074a67f1be432a87050dd20cac00182c2a67b14e421084230759106e210841f0bba106a99dc72d0df54ce6212842109a60ca2902c42508464812326c72d07d1062e331873681bf00b416b40598b8601640c580df0c9947d62d091f4809f013c858432f89a60cba99bc6470d55429609890a4a4df15942b585189f6f0a7c2c18626999b01b466644bf807a4ce225bc4bf096e118201ac03502cd391e7db8fb90606391a767ce9903ee3b3a931d33724c649ba99cc4a105e14cde71e8e3905f638ea99ac58907b5467e126919e8b0b152c0f3454d883210344ce45498a9a152431343dd8b0a189c2a683dc8a83150c2a0862681e3049c14380f0a667172c12e5331825a4cbe13e905ca65b049c841532b825a098c82e41bd810e06f2994c57f0afa1182835c63b0e6641f483553278c0217928e3c12d238d4c9611b911aa64716042d55321898e36d28e3d1c7014113062c18d86897312e4260531f8c26252a98ec33d06e9130626085c4a63718fc2f7404d8b020f6a025c04d0002012a4dec2ed137a4c6624e8626a62f124c26753158286071a989d0ab038d4c46096905ca61b04b431d930ca61f04b4986cd2f20b94b7631992dca617471c04f51ab8286115422691aaa22f04b488b809a802f115400b5309838e073a8d3d069143e292413c8a66a0d341a4574827d161141a613a8283171d40de28692f69f5b445c0514c1f834a3d7a0f6ca1b03da28ba4afc127050e40da4aec4e10681254e2b6848c91e71724479893092071afc3cf866091e7172448188f2929715b46854927897e12dc2e249038b92240c7d685c90b6e172c49380f712ba14cc4a540f784c605fc31d850f01ee06ec07c80ff234d03de35986b10da61b6c12180f72201252e2f585c90b96249c131817f20d2252c4af895313e64c1c35b86b30d061ab49848c1f11b54c261a881ac92bf17243098381070a24fc4ad83e51a16257a983c9f3215e469638b86b69f5b171c2e581990b92240c493826302fe3ecc0e790691f5a3eba834c39106f6256c4a991a521f13eb64a583511f5a41a475c414182821412894c63b22520a92980c2b726012ea64e48bb108222ea2982cc27186610444fe4f7f88ee3dfa95cc63525710ede2c283b6a56718cc95951438a22450a693c0231a4d49b62c2926ca4b3163492c4cc5834a331277dd2d31df5416e969905aa6072f845ed840b13b14c0624c8460a37746ec60052ffa5f63bca75dcebb03463a4297dd2fd25f5)))) (q (q (q (ReplayFast.packedGroup 6 0x20541678017068a32c474a919b069e068c75f47a9a5c20e5640d881110260e541c8837b0f52207440c863d22a9206e44788150f92206c3f58813028a208431d91150dc21dac42d88950f52206428692d50a5a0c2c05a8e18912b216c1be87a8911f2044409838d10420e3c1bb888f0f5121e628692d49037006c038881110260e4c40e8ecf003601c41c9881d0f9221e44088c6510361f84144488f9b4e2062444c37b039d21e640887eb1026051497f888910f2073a444c811028a1fac05892fe90f31ea495e8391103a43e43718677237e0dec40c48118fd6204c13a881090eb40b47ae81f71fa503be20880ee90bf104465b4853882a449a426c62d09ea17923f0c0e70fc1146e28d81c6909318dc8e344b9803215b430984b91a152106271924c887b10f492a483b97ca275c2088bd8906f4d6c88d44b1891211ac25848338c3618342d548298afe128a412cb030f1e2ba2400c27913d51f960958129024e24ca3f0c147028a175412e47d9876a48d23e9c129024e1eba3e2c12b082a247a3d8c019011e024c00f47818c76443a3aac7551cca0c0c80b475585fa0bec73647339a5e4b62373c47305891b661818ffa8dab191490946899cb60bec72f465185fa0c2480045e79c8639822ecc361074515ee32284c90b59117670c8e2c88b31ccc8a3878088a70c247de444b81021a2407843d5804648f21e5c0dd081e0aee13d878285733c847878f00856f34cc8129019069a40aa15ac65100910a562ec8ca084e719dc399420184f208bc373401d82ce05ea00cd36f056a0aec00e82b7266e1f841e293670aaa20a445f828504021ec445582730d061e4465b801884e703bc00c4201803a0adc99b8273116e4d9c45f87e110520a1415d82b5078a155422e82b9080a0ff442681eb219220ec0e990230daa1b1c100822709924282139c01d056e4cdc9b388bf10520a543f082730846117415c82bb112a18b41e5840507fa21340f585b7219220ec2bd87548797007415b933726ce22fc31688950fc220a414282bb056a0f142aa829504e6108c3d888ab01ba16e484f87910f161b641e58750856f007415b887510510ade13982b70aee007415a82bb078a21d42aa87e110f2015496984a50996217c00c812904ee08bc9a282a6856f007443a88ba803b09cc22e844b08b20ad422982bb07c200743f283c5073a15cc9b288af056e0a0440642b781ba232400c401d84e60f7c00e8f090fa5007600e83d5003209dc9b38832803b09cc1ef82b50576179c9b383c50aaa1f6444485e705760ad41e285550fb2102c06e8c4d20f21d049b3812b003a424c462839b0f8a0e341c08073111e0adc44d47d9881604ac317917c8bcf4a5c2f3863d0031179e2b6827307be1f642f384171e1222223ecc12b20f622ca2f3c55505720aec202918d07fa34a406c85b72192313433d86830da21e442f3883310a6464c4204273856a0ae415d87d9078a15544128875114204ac400856d114e105c317828522fa227420288491a5209cc86481d3106d20063ec8875114204ac15d82b5104a0f1422e844b114a15cc31a9365113a037420590ef0502200243ac2bb056a0f1422e844b10e9416613f8dae9e1301549b942c1a3ca0b02781c4cd0b61207e31891c687ab09fc00c4295852a0a6c1ea881e85a70b4c8a148958a1a143c44a9363103d3b3e83c86dd21f1360e583931099e70c9482c40ef825203740774cb78b7218c42f34b7d8b36497a464c63d26b123060128477069a2df465b421f8b06087a32dc4770cb521d621a93370ae51a6e34d83fc90e300842388c59029921b6269834f0a0121a62c18cf290b702640e7485783fa1972295c6130c1216ba03ac4072269006642d80b107aa073c00c801d00ea360c1c88869071a14ac42b407590b60d2c03a43f5825e027a1e5c3cb07e91fd609787e9a26e10ca3d8c7b10fea1fa21eac1c907a9216e15a82b906c23be442d4861825e439a340c68118c9217e42f88bb0c72230242fc6330c6a22da3fac8bf081622ca3eecf7d1e8207c47a647d19d9e3c6a15bc2b705720aec20a92c91e123c4478186350c5e0c941e488c91166229c2c091ae8f631ec4208841711551ec63f084090fb901d600e80748a570aec1f283df10e248d443043d583964d8c1ea83a307aa216c9b1885f10da14343d887d126d621943b787f50a5521960418677013d1f4604186330c5a21c443a84cd25a61f44020812726ca02848b388648feb13dc3fa43d5a6c61ec41ea90eb074e01049b89373899a4b4a9b8c86910e24dbc1f08860a6df0adc15d936d818a0f5a875d36310be21b428680830fa210d443a91810fe90f5643687b121d618e41ea8868a1d71ec4436936d26c6217c04182b726de21a49b580a10ce21c441c5885723b243ac430536f810604bc050917300aa215a9b6d36310be143404182b5056e0f54434812f014219dc3b7852d22e61294190885687ab4d8c42f850d01064dac050838b0ce219dc42b87110ede43ac96e886110e216041ea536b824e1f429b4c67701394d9e2b69296a6cb0ae415d8cfca6c7148415b82b9012a0dd29b0d1bf228e27ca2fbc0950bed131e2639322a6bf13cc8734e959d2a3a729aec22326b712742c69202a6b304ac20590eea18f105c09590c6a6ab12742c0920298730d6461c523f88ee48fa977c63f0b65) (ReplayFast.packedGroup 6 0x11540bf81cd072911563e684171095090e1218059028a4b8497f43958416090c10f8059028a3ecc27a882111690e261058243043e01641c48843072a13d427e884f108a0e44893884a872b090c81543898486016400b814502fe3eba106c3890fad082e22d87e1043e1154970820b07260e5420b820c8417051c0a2825508aa4b8422d820b043e18c406c82570b6e1f8412187830b76073440e45bba2ae04c41c987de88b70164225c1450486006c03892fe872b1f6c20487de841b1044454420b828e051412a80d90cd21f84121821f00b2005c14d801b0286218c41a87cf0842104410687af00e21f4c2258ea704163b2a106c147028a1f3c10f87e110c610442108669106a095c2db824300b2050c1ca8243043e01640a2820d1f6613d40e6886a841b005c121821f00b20a6c0a381b5039a21ac31684f50bd23f5c106878a88ab090c02c8261828a4bfa121c21f00b209f414387ce843f0164439821f04f61f9a10fc059002e117c0a3844d028a20bc10f885102fe3e6c79781d303ee20fc7da82350ae5087e10f822710e6005c0a381450fce04a415186db0fc222c42108669107e095c2db82430f860a6c11c88c70c6e15e43a8850f039a230a10fc059002e21cc0a3814504c205fc42887e104aa19a445880d9107e1f9c2108129105e08a410f86e3054509860a38143028a3e147cd8fa1040e42f441f424380b2005c439808104c22144131817f08aa20fc11a88c70c6e4cac36d86b10da206ec300824301b61f9a22ac01700b20514439826110a2098c0bf81471f36074c417426190e604b400b80810132016414d81470036050c0a287e104aa19a445880d9107e01c43f3842104f63a9c765820704161964151424184c2226210fc0170536051c0a1814504523f147c68fa1041606cc083405980b21fb20c2c0db01d501663f9880f112a1f1c02c90130dba1ddc0a38143007222442aa821f10be1fbc40188990fc21fc202cd0130dba1ddc36d86d108be051c226845b08aa05140b981750fda01643f887e104ae200c30985b70c12104442f90a90aaa16ac40640598b761e8c44b8017028e04e40a1814503a63e6c79e8f891faa0904728818502aa33bc01080590d1d22661148dc6912f08cc3f748958fe609fc3e3420d841a1d42448c45f028e113493f4235828e050c11a821e902f15d494847a98aee1d42334c1470286051412b82550c2619a21cacf851e4e068c7ca4267a57a205a03dc7172285005e133807b10ce005c0e580170392099c03d88b5002e0e5444987a91b4e1ef23d4c07b04ce005c12f87a91096219c131880480f7005c0e4807a9037031402648118ada16c23f5c6390a1a226a3dfc2c906c101ee44a81310f7e005c1ca801b028a01ec3db87a70a1a1fac3d6826325ee01c414492fa8fd7225c00b407b802e0e5440d87eb224e204403d87e11122102c3eb407b802e0e543fe84f511321fac31c912f00f634543068615051217d2408c017103620443f5c39504be1ea43f5481b802e206c6d348958f7e005c1ca826703960e941d388950f5d227685e8834912b005c02a839510ba143431c8143112a05ec252889b8a5a1dbc33b91be912b005c02a839510ba05d4164832105a21fde69087c98e3219e48df47bf802e072c3df8017112a072c133886b0f921f843d4825f0fee449a3e4c86b0c7a020c3e4912e912f1f843d487bb04be449c20587a4912b0e540e58896911f08fc105820d211122369998288911718c4998485b8106471a410c86b0c7a230c42787e3082e4b923fbd2db1169099e13383930fed207640e87e3118636bc456481d8c7620743f388b101ba1e0a40ec4f50f8e36bc4014733825a18ec399481b84be1ea440c87f30f9e09bc421481990321f1c13287f09033098c13d87cc902f051422e4815825a4b623fbc267002e0e2c1c887f6902718542fa47f7803601c41ca845f028e113422d814308aa051435584350c52182430681c7022a09741468dd725fe1e9c3fe88090fe64c3c3fb47eb8ffa098c42347c9901221ac131884e8f53051c0a2825504ae045430a8d1484cf005c3d481cb04cd1d2e096903684cf072422d839500360d1495e82670e961f2440988150fd61f1a40ac395024e1fac3fe88030a1a020c1928b1e90271e9c3f5c4f7072a05147868ec51d3a06843f583250f6e2174408c12d102647823f5ce9d028a3b140d0839511221eec6d388628f93190c2e48ef907fa0ef42f7474b88b6006c1a28147028a1efc44b914f0fc60424876933310d622b4427840f0e95099e1ca87eb072a05143e4826710223b1474e81a1102a22646d38872902b0e5440a885d0a1a020c8c087ce902b45a4096881380f64bdc2848d1490231edc3d787c30a1a09f489587a484cf1f241ca87a70ffa203c041862d236a1dbc3b887170dca444419288030fc21fc43f9826726211fae3df889710d62024461808322d11f2627b84f3101d1ea600b81c9002e1ea40e5839507451ea63da92bd0f521f2431d88588f931f5400b83951116143404181450ff64cb497e91e110b11ea61cb888c872b02542908d14802f1ea41ca8017039e1f2440e881708b6113400d838707320d141678ef88f93204c1ca881710221f2200bc395102e20444098017103a1f2689384150f91005e3f58395102e1ea4226801b08b605141cb8533070a)) (q (ReplayFast.packedGroup 6 0x15b452241dd83d608920edc2951a45060e2cb8305057e1bbc37587650bf610fa0a1c0e70baa370412c8ce90ed21012042c99f08222cb2009c0130f56004c04288230ff618ec31e882b070a209a065c6490d55004e0ee80cb028e050c00982270306076c1c4822f217a20f20edc2050456076a0c1c227030313242d841398826449a009c04504be005c00987a70fe60204096912d0545004e0ee8085019611340a28727257a08d40b9817504ce0e041678f6d19620ab40118713002e051c0c081830e62004c0d18ed28027051c09c81431d0e3a2c74d802b0912004a398ce9f03463c8211ac0cb046a3b92393c1dd06f60212389c147028a3ad476381f71d110d567468ee503ee3b2211ac2351d19076e41e822910dd075e2c085ae8027004c65381d503ae422a009c69f06aa004c0ed874c8b8333bc0108726846b051c00d81f700e23b22065c1dd010a032c1c282350f7a1f041f283810f6508d6022808503ba032c12f82350e26449c022837b051208ec3f085c10fb6101c3ea4713810a21bc1c083e510a908d61c28867002e0204022825f070a22e431b912e81970774042804504be005c11a84c9070a0dec1c087130196219c41c812d04520a8c87d915a8197005c097873122b619d42b68743019641544394731825e005c040804504be050c87c86e30cee0284020823902f51c4e95e844d059e011412f81450f5e1e9c3d987bd0f6a449c6588353060a3c72369c4f325e51ace208873087af049c89143cd876a0f5a042c017079a02040428713008a097c35985c10fe21f3a2e0c12f008a097c00b85c122b619d43a186e1233a43e443988430b964a52359c0170102011412f884b10ce44bc31486310c6e22f445c85cb1bbd1a0683c80f08b8304bc022825f002e1a048ad43cd810a1c4c3d287bd0f5a1f843dd840b008a097c89387ae810b0214389804504be005c3d287b70f7a1e9c09580db02fe4c1c4f983230d6e1acc38b91450da6450c8a985b70b821eec1e683fd076a1ee2042c713002e021444988050fbe05fc09389f3228e456a042c0170102011412f80850fe22172042c04504be005c40180850fe5200e00b817f26c11ff63a18675237d1fee022825f2262005a3f8c63d225d1c4e21a87128fdf18c48974713852201120dac71303691fb677c87fa8fcf00ec6be47e38822257a3ebc56d0c7e06ca3e9c1530936125c0a047cd9f363cf40d18fd68f9709ec89342a7845a0a9a3e1c3b524f6468a398c0dd21ba1cc43be47a9825e43023d1c03f003d12d6209935e896712d421b84b28933126498c4485890a36422b5c16d038d006600c856a8f4300646a7478b80324d422e6c0190b991e0e00c934a8ea3006449346bf80324ca2334c01924dd12de00c84b68cb300648c245e980324b322e2c0192239146600c85188b7f00648ed4089803202222dec019214516ee00c918288c3006485f445b8032423a22ac0190b89112e00c9060803f006400f4395803211821c4c14702862272130c261110221ec1f0887684c309841f283df1145098645c83e3113d08360a18145041a090e0d18ea0847f102c695420d82863ac2105c12d0555082613f885e836b1034679403d807a1afa0d9c5c90bdd03e624e80f8809f0304027415580c2467a07bc30d1871024600c81b1002e0242065c87308262162042c63d2261016627b9082808b011421a805880a7190c837404581ee01140a3814500b2430c40c87f2808b03dc40287c70256051c0a2805921861fc406d8085008a051c0a2805921861fc479e823f002e050c79381b3036a014c3f787f3083e005c14d8147028618f487c86e30db6041c40b875080a7005c0d981b5083e0a6c106404581ee20143e3812b028e051402c90c30fe2036c04280cb008a1f1c3f9801721f21b6c35881bd0ffa214c1be87fa808b026420f8147028a016486187f1002e0a6c0da81b304161fbc0aa87f30c7a43e444786e3020e08247e2805302ea39447ea846b0089082e00b81b3028e050c20f801705361fcc87c86e3020e02f4119821c819703dc40287c70256051c0a2805921861fc406d8085003601c41058ecb002e06d43d38081083e0a6c11f80cb0fde0836447863d0fe5032e20f80170536051c0a180cb0ffe1fcc31e90f9046a1b6c3d4880a8417006c03881431d4d03de04280f700364d4c13040f7828e051402c90c3002e05fc3e6827b10850216042880501ee02140a3814500b2430c00b820b039a1fcc3e38809103237bc42986db0ff61ac44f9837d0ff9082e0a3814500b2430c00b87f30f8e1e9c40c80db010243e487e86da83bb005c0d881ce81ef02140a3814500b2430c3f84085828e051402c90c3002e02143e6884b1086206410590f90db61ac44f9884710a60df44224085810a090c058814504de4bfa042c2430fbe021413187ce810b0e240a28017041a1f8c0a18f850a1e1e840b987cf1c8a43e407b802b0db616fc2de81dd0d6202140dd4389828a3cbc0a38f9b1f4207bc3e541dd828a3cbc0a38f9b02863e1409c817502e63ec4722848908d60084345874d00260d540ee91a0841b051c0a280592186005c3e7881921f21b6c35889f30419090e00d807104161f3c0a2826f1d71082e00d8071028e051402c90c310324bfa02cc0590416112a10fc6312261082e12183930712082c10f8059002e) (ReplayFast.packedGroup 6 0x147e008851e87bb00441ee4627802234fa312c011262d187600892a08a9300442a445418022150230bc011137900d600880348c1f00447db45f980221a72249c011092516d600885b48a9700442a545ad80221e1224dc0110935116e008845a8a0b004432f44d180223cd2215c0110d4d10a6008864e884f00442fc439b8022189a092c01102490d7600887e705e10c9e4fd839a862333a488442ad96060f8457f41e18a7e0782133c0dd26b108f61f0839c82af00848e74141804246e48428118823f0c1c91f411980423102088c2ff064d00463ac82670232187408f8157022205040a982230a0a08f4235813b1ab600441a583c30782122c6498d691ade352c1569261118214fc37484d11ad9099e08c861d023e055c088814102a6088c282823d1ab600441a586170786122c2d0839d03de354c012919082230c44088823d085610a41ae81fd03de099c6b1435d82ae141411e83110222187408c860f0b5a11ac008834b0f4e18946dc43118222055c282823d08d60464008834b1ad2360401292610de61a6418892251a950c46215842904cf374c1e2411182220c440ab861d0232183c2d6823d0a0a382c1ce81570c3a046430785ad077e1414705826703fa109a133c119002235ac6498d6f06ba099c6b6411182ae187408c860f0b5a08f40888505189e31ec0fe86258b320e72213c01106be330a11ec23d19b61e94640423d82ae1414234801106960c1415f811919a61bac2fd81570a0a312408c8cd30dde1d940ab85050282341c2cc823d084d1886184865c8223010408c811f0222035a30bc1570232183c30e85b28b53054c0bd442d8042326a042c085082e10244ce4427a2c63402193c3c90ec248a48f741578232047c088817701ad048e23b81ef0f4d04660b48119198e1ebc21381570246336c19385052496338417c8011069611a415f86e90caa1d846868cec864f05e4213412382321ebc213924b19c2055c00883bd19da0f2419382ff0a0a0d642d4812319cd0c9e008842b08522f3c1ac8326884f04640ab84270786336a213c119188a331c18380110696473208cc11902ea1412091c427085610a41e483ef04ce0f9460b41198f5e055c1e18119060a0bfc215842d1b360c2c6e48c568233055c1e1846b1ab61ebc008834b0c2e183c3d982bf0dd617ec2578525024604642fa8624824700441a58361232a1c9a08cc1570c42185c0918119051247e40e3825d039e4a2c24547b382ae1ebc1e186170c1e32641198625091617d414480b11a31170601585c08f5f00441c6838f0592188409181cf038e46542ed83608f5b12f41ca476187921d82393ccbd193232240d190e48c4b109c214883b17e6102c20489dc8ac3289c5148409145d0cbe197800f166111361f283e117ad055e0ba850502ae189422686170c1e1584393874d1b2d1c9e282844d0c4a055c2b080110c2e183c2f782911b261c9c1af8d848e4f1774008834b0305158612f872700220d7c008834b0ac236e470a9261034e1bcc3d5c6990d191586008834b03fe1e9c6d981a702961a5434987650d5e158422090908f4f49848a4890a82af18943d286170c1e055c3a68cd682af341c3d386170c1e097c2f98156847b14dc29c8d5f19d9055e1e28cd70c2e109c08c842916be357c667825908ae055c68d823d19951e9e2eb85e10522335a3d2c35f002118963128cc30a0a0044164834b0c1e109c30e85ab0b2e03547088de3061630fa312cc991902141422680110696498401286f30d3218940a6474d8bde0a42398c8e111b6102446e47278bc230b2389c90b08ee452493046d5810614348a0462580220d846238cbc846b3d9c8bd81bc802300442138235161e183c30b86d50bde189236ac427046a0044312856d180e109c2148011046a2ff44f280dd172e08bc31b92a4864f339c1f78cec85674ad44e042958396262211ac713046a004430e84290712102c5ea83e1180215b436a83df177908d6008842905660a5431283270e4e08d42058bff14da14341408b950c3a10a470683e1094a252c6004727884e29bc140842708522ff406e8c0514de2e5c88a812925451c7e1e185ee8567004431282b3084e279430b860f07c217bc2b689e88e27185c312860f0bde004411a86250ada0f844f446258022109c21483a1873630245fe841113c90e6e1c489eb0812278a1c4c40b082e300a193c011084e10a490d42958022109c214842d17de2fc420589de84cf10ac21483ef248d00461338429085a00441a04267852a109c216906504cd0a562138429085a149414a8341064e14cc28282671bd202c41c4846507420bdc186831b1b7e31842828d5b095e1d5c32a9357077e376a193c327085a10a414a8341084e1c7c133432786a20a541a68db3061a374418d8c750736004c29985250c4a188430b860f0c3a0c9c25187d30bde1c4c1df8df8864f14146808d5b05ee0c9c29b82cb07290c9e158813b08d612bc19387568e27109c215842907de0f2460d8413182d1136233846b1a0d10fe55b841315790a5631086170022139c1338295071237a41a68db287130d4c1a88d9e852b111c167839b2389099e65e835119490046223844f085210b490890810686099c00a82cf211a0bdc14a8cbd193e330c655846d0632004428242958786099e64c8353197908d65ea82b2844b))) (q (q (ReplayFast.packedGroup 6 0x329e8e587692691329696c82ab19434acc6184c9b99362e3c14289be949f0f845274c9fa3960a2a64dc27904ee2772423cd11108d32663c1834292474bec491480190022bac4cb827f16291ace4cf8b2d15e61acc59c43f38e5e0fca649c1ff03e63f6a400c801173a0a144e0480184ee2002644c60d038d0fce06e83f2913b186c44e4c81888a434263dc515094531d680681f71f9528961f18a2498c313741a044e1a2121e7a26ec4dd09c114be143827b15f10f7629783dc98bb10544ee41e78c02455a0cfc24f033e079a62bc6130c1216aa520ca411be1313e1cf8375199a4d246f84a41a69235da1dcc3b90b9919f653a8a6f144225d433e8a4089d310bc27446eb860a1baa216c1fd0859313613d912e83bb030c0ee4b5f8ff24872456c8ad250126464588b5e915b09d44c847e7823a152a1c4c415071115ae290856a8ba318cc45643378ba20cda07cc0e50fcd00ee01d80f89893049c6c14c4784fa44a2608c12f18212a0e5418a4e94d729bc1f08a6a988b37046e948af839a004c4574c3fa64a2e6a61cc06500d217e2616c1ff03ea3d02611cb9d082e27025a6cb4d17012d4e31a8bb6843b0874111814710d501d654d8ae115e22bcc03a8aec90a321441148b5296eb08bc1158b4488b70c047fd401988b600648f54b4d87ca2e6a501c0e314052bde57d8bc316ea2f1407e8b4c81e72bdc0794c1f8c56155c2d146c58d8a39aa457c461115d306e712834f1c591b168148f5d0d8a40725f9c413082a2732059c58125dd029e05980a69127224c1cd4bd5945e2f5450e41ed948e07b25afcb5f24ea29625f7c6410be92eee5dd8a52868701ac1a1494b94b2104c52546c18492189a132c2650d8122ce2b6894b0c2622ca5eac27f12d52eee9348a90950725e413f8a8296bf09e413b8982968f18dc1524b439cda0bfc7334b3183d222364468290847b28a411e8a249077299c524897320b2297a3edc83b0fb627742058bde964b1e0c1ff480d822e203258fc1a11d812c6e458899304fa269257fc26f132526de131827b136d29766b28d37034233424c8c26304f626423dcc7830f712866207840b177d27de5dd89f717850f761ee9335072927ee2c484a293ef0f845df49e38ada4c6a493c927034e249c0d18fb091cf239c71f49bd8076031417a48c5918a3caa4d7c489246e329a464c8c90346069c7c248e791ce39324c4cfa11e8a068c7fb4257889e0bd2074c25701d1257e0d18ec292bb257471881a51c6d25760d181a71c89249e60f8f369247351497f491f9d6e069476b48e7834239ba464cf23034a3c9a463cfa703423fda462cf8703423e52461c87d25fd23062718198917f069c76b48bd828a033c092803f00d2007a45dcee31d1a068c75b48b9977e449c5c0487d90fa22de13d828704de2dca45ac199032e113c94948b38c8217c2458c27505020a0c4e648af89ce0e52456c6350c5630ca23bc47308ee4bac7c148ab88f217ac312425d84ba173c2e948a988f215042b948a780c60dd2452c22f045226ba451c9cb132608ac4d344e989d2105c20489f69143186c30685ae912b0a741cd84d111292276309889c90ab2154327489f882e248a126c4e304992276273886a8bab175492140778c3a01da126c24d0331226e5c78ae90aae2e3244cc01105e5225e2e4895d1df1084644b92f50612084244bcef71dfa0c0c71048958b9e0e52449cc5d0b120e52448c417132d20864108bae911f223c7b282ff1ed5223e18282f91ee52206927804890f7119c2cc81da8ba7174c1ca48779dc63b6c1a88ede90e7165c770486f89320bc2435c58b0b0e0e52433c1b1002e0a840c7824b08960492431c783080520ce3c5883289c313841cd485f8c6618d45f0485d86160bfc711485984960a2242ac24b024921465a1822b17191ef677887bd1dcd213e1828fec9097212c2d0859b206120e682291fd1cee0bec73e44539c8e20e42298e4890730bec17e8e4a8eab1d5441c901090973fe42cb8ff4908f128c22a48458c7e17c2421c9d904f62e2a41fc02d204120f61af91c49073407c1848e668f7b0c2470f46eb9a4e165c3de86ea88b71afc22d483588d2366224dc35f059d02be2648645214221a424d8166814b02bc0528124905f20bc74e84651d3520be23584711e3920ae22a85ee904f2c6c4cf8b350a1a3832411d337074d20861158b46903b28ec50c8a1d103308b41ce481791d2239c11688f8901f1e0c20045cd8b9a0ff2406c6190805202e2ee8c9a900b4cec1f348038e5a0f9a3fdc2ad07391fce03580670bf1152e2a581e88e9f3a4c78381a31d790d262708348865f2a0c53383df15210ac623684d305620fbc29c874f08861c1432b832e855b0ab41f283e316491fc63c1833900dd029e05381248fcf0ce41ff47e186b217a23efca8114ca29741f08a608fb7105c20489d48fa7038c00f47cf87be28923e0c3df15dd1ef62fd84b28f77033406887a68f7301ac1a347b7a32e46723dac29f018604923d9c29104ad0cde1da83368f5f09143cf47a78c3a01ca3d2d1a30c161e223c2c47724c11d6604881c68e4f06fc674470d86d6432a353c4670e191a766ca81f71a99197e03481248cbb19745318a5b09e6299a32ed245178213f45f445b38b0216ca0a5c4710295004600887e68933004424c458580221612327c0111845) (ReplayFast.packedGroup 6 0x70443347798ef208549a4489f9bf20e72441c89f110536660d18faa963711a415f452f8a5e2c6a511cd991d3d152e6eb854a9437286c6f88a289437288c5108a07144e44d450d49c5939627241f089c49ce7020404388ee8b1715241f5451f8b16147a037d099021a01ba72fcfff03ee3f1a61ccc39073928168cc8a051819396e20b841512a1394646e88d50826238271fcff31e9a07cc7e44e239be2267a6e9c5a1232130d6250832093eb362c193c389064e2794500840d13e928168cc8a05082a30d261cc91707c2244a611c4130832267a088cfd3204e407481481111f250e8643a8dd307412dce61c801e948f3d747e981ef1fe5271e7118e3f03f607e47be48979392101c4e342eb83f20baa36ac34b112d0ac61a882b08d8318b436a43898712308a0cfc069033d15ae30486c08a3b2dcc52342e98a3a0ba20c9c631265d02360468192812b02542b54e4d828e007a43fc013039a21fa404c013039a202245ec0d5117922ae2f688aa8d8318543604e4b83fa3fb24fcca91150a10444be4921924227fc502840913f12c7e0f4803893672c7c74c4269850222b413489b28237475c08d91ac9c9328bc4b584171451333e0b4858f039d30be667839a96e709d4134828316e524864908417081630ba723ce47050209dc5294e4792fa09d44e449b7936e4b8a321c40f12f9060e23381828be7190c2f94e4582be073a57fc8ad15c22bfc50e4b1f963e3bba6e9d0571ba63a52721c15f24b138fe7ae81fd2059364e3058d929c670e9418983749bdf07ac6f74e31825e49aa2a2c5451e89388e7e78ff29c33105420389f89c2b0c841bf82f49c2340242cb90049bdf00e443e884b073926f64de80d698474a9c6114baba51a27024e6cbab1bde2732705c085165537c66f8921a9bf32c3c1f08b0a9be3101c20a899c9757103c20c8baa9bdf10344e34de980260c346cf83a49bbf40543898f5c9bb70854124839a9baf0a740f24dd383fe07cc76a4daf810221226b4d0d7078930ae6df8dae984730242078c2a812f019401bc037012d26261f08b26925335a400f40fd92c603f448b4921931230d207ec965124203f4494407580ea2baa5f9cbf318453746203841513a9371e73890310d9a406a1b8c371064136fe14e887c9b732e2c5f4827f13b136ce7af85971ec5367e3d883748aa315441e24967882e259a66ac66d0231324e91f8d9f247e324a4fdce8f247e3b9a174c2e913f531ae64a8307060a31aa34ec69d19a936be64a923f19a936362cb8d8c9b3f3d547e881f72035366e6cd92d8912703141ec860b112530b67358f5d240e4052449c6130c36224a43acc2d10e907d672081f51c650f4e28683d29b3743a42944d998b2e3a6a6cbcf5925e23cba074c3db079a184c0744c2d985a3df40f98fe69b27184c30d861f1125363e84b8e209b0b48c48239039060640fa6c1c023005648f26c0d0b7176d2e9e1f29127174d35f65059143149935166a28b0296db2e045e1822f15f526de4db8b6d138135165f1822f17112eee01584891a892a6e54d8bba9adf166c2d08f1e95372a6c5d8828713912a6e13e827b14011ede5798af913262bb43db8a9a9adb08a45ad4adb90420e74579822d15b535ae60383e317e928de5298a8f045a28da5b1c011024a019400f4821904208a41178b629ad3112c01f486b90d6446a56bc85115ad35965cd8b7515d5197e032865e95af2b5c1ce4d63992a359c05c4ad795ae08b45744701944229cc1178a4a8a07140c380814a96ff187403846d985da0bbc2278b7e8d131a2471583051c411a26183830b1df9194636c86510d11357e73183071ffd356e0408c4c92bb18dc89844539072114c0d1926290fb21f40f6495986b64d022f0c1cb19d1177e2ef900f0bc2401a3c9c6310f25239e7949285014115f62bf857c8193257447340938192024a453c05d114d0bae0ff8ffe8127024c1754485890a25626a9d2c1258e234236ccffd0db23962105c20b21f644ca6a7ced91dc60d4c76f4ce7949a282c89e8a50906b3cec77343f587ea46fc942443d858610f441a4989882230a2463c8c719ce26226a5c53302f5351685984ae9a7f15a42b883949a6f34dc7fe830b1cb134de18283071cbd34ce1a98f4c98b311c462c81509a5f3cfc0f88f6e9a5734ac0fe81f11c6534ae72a81ef1c8132de7e38f4703ee3ffa22dccb708b639623d1c06f0bd21e8a692c59b2465346e09a8435051d33b625f8cec8a8b48fc7f643dd818a224c1ee861b0a8a4c0268ad05b1a2934661858e729a2b0fac190428f90ce0a3a665c0b1199526f64de83209a1b07341bd80789a1712541ba4d07852209622bec6130afa22ba086c10d21b5340624a88988327064c0e34cf38a4217dc04a931299db49641768d8f093a088a2c7c5210b1d0bc60e68c6f00f20dec178458f812a071a1f5c39b0932163a160c2c107d5339e0d281a71e593386058883c99b70d7c05883a8923f247c77148c7918e3d422b1c5631dc522fe9248b9890071bbc2cb88028ac722fc746455d8ac610ec2ae46a3a36a1a8c69047e389ea18b43f1487390e63b9266bc275225d334e690808322c133468078f5103ee07a47e64ccf83864a6a665c37700f1331e370876b1955330e208895a997b14cc6da4cb7860e0be472d484d850621346924cab89ea14a2426c6011099)) (q (ReplayFast.packedGroup 6 0xe0c00e838f26660d0c12f81330132098422f811d18323be45354261851217546b440bf803a0df45208360807f08e40ba816903924a2c17680cf003a04cc0e682610152011401f801f017e0e7c2c98ce900d20dd43118426817f089c099809906960df43ef80bf00d2109c14e8c9518d634c4025924118a102fe3ef8045039a1fc43fd89b313da391c22589f1255e02fc56642ef95e628a413d899e85db00740e6823902ea0984176839f06d60bbc3ef89c50ff50bbe957855f13ed0bb613081c904720df417782ed002a113c0cd859392461f7a130c133019e05d40e482390152007404c8289053a109c3ef82610239157e7758ef28ab3210c53145539dfa3c741a98f168a4f22f4957865d02833d8480c8e6f02823e52134c23d13f6391c4dd88ad149d06e61b091770152049208ec117022a0a2442a80e301f2009c00f40f99962257c366845c809709a457f401d816a007201acdc92386162484e401d8162012c09980d7003a0efc1e1831905920c341cc85b10186031408e8113017a04cc0e4817b006a11440f480f9091a2c7c1ce884b153614bc1f08a8281f316c40e68289111a472c0be80f9073a225470885a11e2d03e62d880f91042207469589670fba157c596814908d616843cd40f982f6054c2d88cd10fa203e463a8f4e81f3259c125889709ee149c6038ac116b2164c0dc401d809603e4167804f2162111423d80c303920072251c95f08ba0c0c3a7446d88a21124267801c87ff34046dd817a81f3012c1e18133039a0df41c98359009e42c484c907705de030c1df81c907fe03e429585b12636129414882cb1322469c54d852f0f9d0b2e1658a9f0f82449c95883df1c150b2e4e387db059611b444183df04522d7420589aa88db11b41148ba888db2d944d6841116c10b2e72b83011fdd03e683b835921320efc1ff80c3017a0bbc13087fb0fc20b2c4e3848d01f10b2e3fd825f167e0b2c56b846d13da3b7a236cbe1159a112a165cba5089627b45d3421388ce1562088c213007d01de4d284151671012e0258045011204cc03b91e9084e11b418680d5019e4a2c0b481e50116038c7264077809611b416483bf07860e6406a80cf06320c34165936d008a04cc11c8169047a022c00f8077112a0444246852e859703540678875008a04cc0b4808b003e01dc246832680ef1e3430c880e809711b41cc82cb05920bdc1df80cf078604cc144829d239601dc1c18319061a012c44a82890522172c98d8f17073a165c78d404b851204cc14e80a9084e472c1a1804a84972a143218a6e80970a2414e8133084e092c071936d019e01dc12382910b96097c06a80991a22291498d84e70aa605a404584a3003e012c60c880707c21ffa025c95f08ba1d3c02586670caa4d5c74b8f150292487a44acdf1112a486a123c29d028e091c0448428817f2d4405f8bd0974b0bfc1858c1d1ca607dc73f4b2d9ef641440fb8fe48f831f04574455f9fba3dc40fb904288db02c405483bf01aa033c11383c302660734945823902ea07240b48b2d008a123445e846d07260e1c3c482cf0c1618243088445088e112484e81e9084e49f4176864f0222022c5a189230f062eb2236c1cd044e08e40e483c3165a123445e816902ea4a2c05880a9077e0354067855f213a4db41db861301ee07a41fe8617205240b47358f931eba40ac43a846d0616055a45ec9910a5e1e0230bcc251241157e2468617022e18646df8d8b0802157a30bc48d039a192c09984270c2e0df416784470fbe46c44914617819e1f7c491864f04a6185c45e4b2d839205d411c928b016202a41df80d5019e089c1e18133039a0a44144914f148a0a748e5909d084e215494f8b2d06fa1fec3ef895f08ba1f4418589ed17492cb63ef895f08ba0c2c3fd87d113da37d49818b5117a202fc5964a9f953e2bcc59a89fd133d209e4138af2912f225c60249c584ea0a044e24781945625ac50f8a1d140e0e7428784ab02521e02612cef11843165c77a495f92be3a6a60ec30b05fe38ea4afc95f1e39306652b898114e6214c54745598b2e15624f7c2910512172c98d419f833e0492225c9ef13e103e606282610abe03e422549f9a36627e25a1cb4306160c0480f4bad94b6297c2068a668abf1f6c4908c2507c630842af8c16974b2f644fb840f13ad2b365968baf185227fc5678c1521c203745664b2da56612ac5ec89d7156e2e245e380dd250e2b3609492b693df27bc56683e3175e27fc4fe8ace959b275c55b89fd171127be5d289ef159a27f62878e0c93e32f8460e83e3186127b64f689fd1bc6102c4f849fd97ba0f7c60c49ed87c20f944e9840b179d259e1dd83e11019225e6188bad151a309c4fe92b307952256711840f165920362178e1923750eee40683bb13c1203620a840713d90ace21782b3082a225a3d3c96712c50fe61fc87798c8219f624682890b9617ba1fcc29107f1162e25683430cfd0fe61cb8381071a033c06983f923d21e9c8f485350a62189c2a58779042a0c9c6308ef910023bba1fcc0d501a6033c1c683970a4a0bdc00983c5099608e411983210a6a14c40e5807908fe0fe41da90bb07a20c9c44a887d1bf10fe629283f921ae0c9c2a48dbf1bf10fe69a4867d21560fe44618c2b0b1519f677c880d0cfa193c4914df9a02a40b473586eb2051375e0d18ec690cf) (ReplayFast.packedGroup 6 0x25cc1ccc3e312f10e3e1f2897322f20f844bc43698106142430d86710e220da416883e1231e25e21b7d19f185d0d263068812867f04d432c433d873608542c2433b804231c2188c30706210ce64ee82e9139d0cb64e68baa86230be473d40ed824e03b2134c8bf09fa09a2179c17d12450bb6271819a85d3106420689d485c711ec16742cb9a820b3a135c9db171a2f7482c8bea84d313dc5da426192be0c2c22e425d97e227cc56042578622175212ad27714a9022e60a89f3159d012e456804b01162bfa129d1ff14b1092e2f78a45108d06ce1b081b3069217ba123c5cb0be507d624c82f283930c1c1828e3c8373306c710418989aa06220cfc47720810656385832c82cf1174658830912bd050e1168a4c80d301a41278d7903d504de0fa81f303fe3952099c9910371047605f897304ee292205fc275050226fa03bc0bf184601da05fcb1511222c3a044c3530cb501d6114822f16cd013e4c4839c807f206456e401d96062ba45808a1f047e265200cc0b10032011404480b5007e006409990990f6a043c83b801d039a07240a183c10916013c1c18399071e091c25284bd099a01d427690d50c96148c2a040758ca642e405f811d00ea2bfc8938826823b38fc523804b103902fe4b3824b15b6158a027c03f026642643da81430916072400c8045009e007c0879077003a07341ff80bf023a21f409b85670ade4cdc2c8804502ce0e7c28c8375189e0cfc19e89230f420c9c36241678b2201141b0819f19d20cec49187a1255e1f6c362413788da32040b3411d839a096412a86090c2a33a409b9171189d02fe099803f0286043c84c907707fe1ed424581c90032011400e81cd229e15c42b4856d017e0e7c28c8c4f1246207408e40bf826600fc83b8019017e164a0a1c03f03920064022813321321ed483b801d039a050c17b838307320e3c7818247098a12f4246864b032a00e41ce889f04a60c8c67487b712460974456881d0a89050e01f81c9003204cc84c87b5009e07340a18257266e00fc0a181cd0266007400c804f20ee42643da80450392095c295884510fa07942d88039021e340425288a1003e09841cf8c4f06ea248c19e8561185909860cf82ca84af0794246846d007237bc69c8199124620743c04143807e006409990990f6a00740a1852b04b208363b483c4837314bc5ea4143807e072409990990f6a00640a1804f039a06e412c85cf0419094e5be82b8841b00fc0999077003a35a20dcc46d03d1067e19c836082cf059c86a817a832b07a4941854a823b353c48f826081531d3c17c8cb0803302d400c8099886a0a4200cc289053a0a440e4811d04be00fc00e8133039a02a409287b50cfe03040dc819f070608340a285070cb2065412384a5098a12f469f8523072a419c00c809924be0ae46928e94813302641298d65113e08bc6b64253987e42941dd83e12375091e4de8c3502f508363da8289053a0494446814703d217a422b90670681067e144829d024a030433f87b505220ffc1cf819f24b6228431f81b30fce0dd4666888c833f172c8d5846d0cb2280c674819e83730a440e481cd071e065c1b0846d19d22cc20cfc37524ce146208ec0b50239065e11291c8823b00fc84c40e98ca2498c0fe8d84807f02d4099803f229e0e4c00e8227039a08e40e4816902ea0a441cc852681c722e44e78a19177902664f28c05172e27f4560408b947a09ac4b8403f82ea033c00e803f076e04cc9458239039205a40f480e301160f0484e86130c3e45ac276927d0c9e230c43e92af13f5022e067801d007e08e40e4816901c60114044813301d2022c213861f0c220a7430c91a30be221f40dc89f4811703a411380cf003a00fc11c81c902d24a2c07180450266073404c811700d2193c00f8143004e022c172848d117a185c9578dc71de2308444d878f17c503a611380cf003a00fc11c81c902d20edc94581e901c6011404481331246047407484270c22186463585f1185503a649183b7003a07340cb8321079a03a48c7878100d645ac1d041979246007423f8045039a065c17b838305ca0b8c64c878309b2286c6498e95136e415a0cbc92308fe01143c0839f01260ba41b5836f0f060e5427385c70741047611381cd071e488424688bd255e0472071c13305220a2414e80a90cfe09a407180f9a6da463c1e08a4481c70a2407180e7053a097c00e8133013203e40cb838305ca0e3c2c5819e832f07340cb811c833f1fb400f4197803a1a2208ec97314ca298452f885f04cd03e608e80f908ba00ac1068e86808f38e41858f6a807f05d41238145007e00740548321071e0e0c17b80cf0266073494582390392065c14e804716c6192c034825303364a6c22b83ea832f065c0cc801504ad011e0998269003a3db4283814505a2073404c829d0286172c5b1819f24fa01a422b84df003e0fac01386291df2011c176896714dd011e2258e1f008e3b9a225cc3f04ea227a134c289053a2152123c03f003a0bdc94582390392091c1488923047a26444fd4247807e007417b824704d2122c24642ed941e29a45258a7112ea29bc28780870252368a134c923218609a2130ca6b14e5091e01f801d071e0e0c06781cd0132097c144829d048e17542e59333068609842b485ed1a2a3be401380f9183229b44ba8a6f2566099a130c2890baa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13264a2893d07c2250225bc18f0eb112d601e8dba83b70f240ed449188ea00846ae42359e8612d434b86f1046a3f6c25b849101623b52248ced5046a3f6c7a18feb08e212d434986af0d2e1bc43478663238a3e7c0d193411fc20d3c4368dfd25e2149417b8363074508d67a18feb08e212d434986af092208d47ef80f71fc2134c265852509921402265c2351fbe03dc7f084b50d1e3b54058835f238a3e7c7f5830d0cc60e8c1b192f109930d447f342359daa08c47f484b50d1e195411a8f8b077e3f8c17f876089830c1c62044b786961e1225aced5096e3fa47a180b104623f6c25a868c896f12dc2488fdb1daa0c142648e5509823f9c1a98fea899302c46b0925100e201742fc44c19e86009423582c30de619bc11a8c411f15124676a8f43016220f424844b79e8635843468cef1fb6395476a80ad06be1eea11aced5003208d47ec816d1fd23d0c6b0925100e201e42ed806300ba0d2c7cf8fe10342013425b85f91ca912de7a181a108d633bc34786930b861abc6628fea846b3d0c11a8019096b176c248cf9f03463faa11ac16d1fd2054c11a816b1ca908d612f8f4319de1a3c2e18663016201c42ed807900c63e7c1a58fe124024bc409f8235213511de06980cf16fd11b62368e85060a39e2236c307061640fa213c36b064110362b287a087ff18dc2d143fb80560cea0b0c161039d0fe637686f6829f11d40fe91f7029d0eee7cb8f2703ee3e221d0d2bb0b42166c7c0439f84ee09d4026438f88321054548436982ea109a150c7692396079207cc7890c920e8a026c96b054226044b880f912fe0064465804d025a08bc1b442a181f225fc4b8804d0032232c1cf82a1094a41ac4b484c112da08a44b542a1873e03e44bf82a112e218ec00c88cb025a01342d8896b0ada08a4099896d262213043718677071d0e7e00c88cb009a25c407c897f073304b41b4ce0125b10a861b48019119625c409680f912fe089c96c86e30e8a18ec02682a112fa0f841f2885b12f225cc4bb80c506ee0b7c1e689751a1225ea150c6ab044e0da43058019119625c409680f912fe4b64370876b073225f421a8983054225cc25587330a5225dc27983fe8543182c1cc82a112f90e664b880f912fe18ec00c88cb009a0f841f2885b12f225cc8bc897681f300644658971025a032c4be863d01f20e6433a86e11ed2417412f839f130208bc4b5439f899222ca1ccc04d081903e64b880cb12fa18f400c88cb025a01344c18133262204e437189750cee3ca41bd8976809b01344bc80f9073225f41f08368873303e40268979073225cc11c83ba873303e411382a187160e5c150897486d308e44c042a192fe10d44c18019119625c41bf812d074225da07cc96b00820064086909906d225f409a82a10f6a0e2c4b6897500f203e499b89810456353a1b4c041213225ac02689790032232c1b483e11302133478190a10ada0f04200847686d30f7c4b942a192e60a8499b8980854301341cc40f992d601344bc83c31e0626041f0897d086a260c14891d312e10136020846d12e603e44bf804d03a74db41df84cb06410136236897301f225fc0268981003225ac0e9838d12e225d403c822f061a353a0e9c96b08da25cc16f8977009a260407c897f072e25f431a80c512e2074c150861f053e0a744b491a312da25bc45685111bf625ea0e9c0d308da25cc07c897f018a00643e38b7f071a25d406982e505be006418683f90782427477c8613101e162a07cc04d130211b44b9926d0082006446581d30c26187c2c6896d092241dc11381e906d225dc07c82d11a421c64372839e81f311b44b9804d1302074c309861f0b1a25b4248926d03d20da44bb850d003210940628b7f053215d43198525079a4db44bd83bf23b225f41d280f906c2260c8d983230b7247543a94369818a0da43e382df0f620ddc1e6837526da19fc66683fb01f21eca248c0c50032232c09a897112fa08b43c788150dc619dc248897705be0f341bb897b080e25d2248c019237e232a1cfc81512e1074e8c782d10032232c2368973018a41b44bb8d210e321b94026898112d625c41178814809b11b44b980c50032232c02681d30b024d1c1688983234625dc4bd849112fe3484388873f18b60e7a248c46d12e6160411c932088db03140208019119625ac2368981047216043c391c9234625f423bc971132246cc84a446d88da25fc065847688db12ac236847787ca25f2236c633008225ac00c88cb086a1e1c4c182270466155c4b689710af24d1440a444b864a43d2213c16d1a95074e91a858106d21f1c31f84b90c1e0e6c4b5876912da0a744b8896f115a0a240e98d4c881b073446581cb071d0ffe1bc897487770f8c4c043b799da36b21d0c50d0da50e3e82f896886d30e3c4c0836912e60f94944897c871f0e3c1cfd33712f90e3e1b489730f8e0e3c4bf85130a2a0f7c419897924da12da1c7c61b047247241c785090032232c0978983096a25d48d9836912e61f1c7bf88a109221e2c1ef833712f10e3e00c88cb0a120e3c4bf90f3094a08e47bf438f871e18f44b8438f8032232c28b8977010604bc1b489730a12186c1ef8da312f20b448c743698c1a0da4355897c86d30e7c1c789770032232c041812f06d2027a1c7c363071e0e7e9388980871f25dc30d839f071e25f21cfc37f257e) (ReplayFast.packedGroup 6 0xc141f391e516351abe211841f060a200c37342fb85f64812350c6a11c250166302842101f604142ff841f17fa2a144ad8059184d1a866828cc10d9a36dc35783070d9a36dc4d186a085fb1094211802d05fa0b5a367c34f26711a86357802108e21a82366c6af004211c466086cd0d1e1a860a680b10d411b361188e0f084a19543318cb91baa03dc6f5933906a2380a357cc7919821abc6db86c586be1592357c6af1bd602b44ac46af815a1a84212842109a60d3c19487ab0e151a860d185db1a8d1a7609a80c50f491a4e5af8a2b162213f459e468b8b4222ea33fc12d26150c4633f8305062119fe33f830105fe39d233fcd19206919ee663888a8cd319a41cd46678aaa291232fc4f521cd19762718e86867b091419e464f8026073c2de923a8c9307140e74643921e2ba45828da715f9189e0268129024e23a2018c0310fe51896018865e86df00c41b7433d80620cf20fac03103e9188e0188dda8c3f00c45b9461d8062224a1eec03107b90fae01883ea8bf300c468044dd80621372053c031014d174e01888aa8b7700c444c45ad806222a22c1c03110dd02be01880ae814b00c4052435d80620d72008c0310021126601884988af700c4313456f806218922b5c0310c39152601885488a8300c42a0455d806217e2249c0310925156e01885ac8a0b00c42824429806210a21cdc031073504960188124847f037411f44dfa3460ed439c44978062073400987090b5a34fa08fcfed1e8a047c72b4265873a289450f4237a19208dc6948264846f099486481e30ab6441c11b8019002615bc2b584970aba0e5426f8b2902e242622b5d107046e160c00c8db51c89157601884970ba614122adc2370b06472414842658b06441c11b80190af639120f6cdc100a607b2129c26504a514ee0c8927289df049c09484ad803224b2247c0310cbe007a241c1350b75110e5f98b9686fb0dac36c4345a42a1984865429f853e0c0417c8e64853f40441838e66827f11bc1a786a1027d0a760d18d3c84a30944460411d823a287c574827b13290a161be888884f33a7c79081a71de905460a8827915aa09fc56f4279850a09dc5a54151934e263c13c89b0822f14c45b7410f80a21f4a05cc5dd0ab900c608b8031021e02e414e829f078635fc1ce82892351045e018810f23d900c601883c3017100c60188117197d00c6018810f02a100c60b981171876110c0108031005612241a2830b0b2e42d2221c11718f90d16087846b2431055e2388156840f014400f40b9821e02e40a8c117196502e605c8483022e05cc61d40b98886045c1a280b902a207f465f41518062122464a91e9068a02e4012873d022e1a3c65f8c8b09f6081c0a8446988d24572241cc95021e00c469891e9068a02e408b8cb3197e322c18481f702ad110e08b8c90876300644844345822e1b3a087c17702ea043a0efc1df1f750b761d282c9074d0ae690582b885b30d841bb8d76855f33349a490aa83bf077c0d38d9883bf3cc40d28f5482bb1054026415183be00340ae402f805e3a6a088c0670f620d12017ccb3011a0d2c07b8f0507863c7c017815103ee07f40ff8ed11dc23bc40a3856b077e0abc22b8449242e0b6483382a1101e044c08a811085b312b41a3806b08510abe2b5922f080212b4214415181ee3c1415783c31e3e11c41df8f171e26177429c92ed0ee61dec38d8699076200140a842af87920efc789402f855e11c409d808d069613f427781a712be0b74778850721563abc1b18245091e00bc76881f70a76110c345876509060b642ad42dd8e4e257a16cc2d907c60b72046c08d06a20d2c3618f16811b3c2c046903b06a6412a216c531075102366f0834b07860efc827904b209217747bb80190c3201cc740805f00ba10b421490028037006c0464513822a144a23bc11708ed130601184c0877311441dc4619822e1eea176c2ed166d10ae08b842a86d305dc1b4408f811e4c722b5c6190ad5185e09880191c6110f6232843c8c233da465243b988920ee2307c11716fd181e74690e51db10d9e14c862b0af2181a076c08301ba0c94076867b0e221cbc1b386010e8d17ce11c85b08be313143d645ef8a46073a2f4c1f91acd177e2ef86350c6e2e222efcbe30c7a2e322e7c5cf0c7618c460545cf973218b45ce4593a1423dfc2734585861617022a2c1ef0469147628e84190826275a28ecc5d17c913a62749304899f105c6614263a4f2342c2674221860e11bc1ea4121913a088208bcb410a6647a4308861f024216ac30c829d022e17c428e839d04c636346ca451d853a147434e41218a8a3364090454582ea04866878623024215142c280192476162e00c8d548b0b151401881530ac301540bd4545878602e464a829f09161514635811723e61bcc3378031053a04649738c508a8b0f0c14f848b0a8a0a7c24583c30ac20d2c2b2c0ab00f1158605c8c951a1e43946b1811702e60a7c8f6885114b9045e68781171119151664a80b9004a343c1828d591a8602b406a852f1ae637840f78c7709b6381c29281a3069e3162297c01912b1149e2ef8ff91fe617747fb4271873a2b7c1168af884c709c457c8a2f04c62b9a138c5d703da09c413e8ae08a4706fc0bd45138226045c42a45019cc607dc72744e39d62069c753408d872a16f404644d9886a1f7a265c2cf0789)) (q (ReplayFast.packedGroup 6 0x91400c831d02e2186c10c8d4b039e04348d640a780aa17ac4f1848b0ae20f0c18e854702e2086410d8215245e02a40e685d3014e05ea054c31d02e234a412285ed0bd6086410d8215016e0bf4194817b00824d741ae80a909b10d7626c88bb12be168421a894513b62e342ef8eba863b15c400c8547028e0c7205bc5470bda17ac6d684990b1a05c40a3922f0ae216fc24b851906ba02dc0e743318c3614c4324911a86530da42b742d58b7e0b5218ec5bd05a90bf6694854703d20bec12281cf0bda17ac28f81471a7e16fc4ac84e685f734a42f6814705f605c426885151a7d0bee69481470a8e07a403c824506b615c444e42d78032073a16ac461039d005e0d880170b790b1e0e1928e800300041b342bf80021a92149c0010d0d041e0008106831700043ca417980021d4a0b8c5ed0bd60e6a082d2a9171103ee1af83a881bf00ac91540b5866e364a056c7e50f962e3c495919d22b21d0407f912480c7469c0e6851d00c62f944a08b89177e18c4897808306f62f1a031c51d234e07340318417128e2e3c5e2863d225e020c1bd8bcc80c7185c28e89dd009a26fc4e781930dc619dc0e688d3237e0dec4e8405b97ca25044eb8b8914c218c402ccc4d01fe0aea007c1cd00c2483c37a8cf91a95003623c854107290006000817900320cc403c80630782368414987070cae062c1fc8d508003018c1e0805900b60c1c006817901620004012817912b2317c1638c728003004c0bc842b0c3200040bc84250842108c1a5835b0f0a1ba4331871b075e003c195801f006636f2006c1790002370c0068c6280b70164211841f241a47ca02cc423083e33ac02c8c4300460c1c1f4842108461ca4396871b0dde0eb421d82c480b3000466f8179001b00cc056842b0026007a000c001001a018c02c83c11be5016602c82fb0caa1ba417c800d063a47cc6754059816a03ec05a80011b560bfc90281790df21c1402d82930de9000605a805900020a4c381859f01bd00060bc805906b60d2c00082f90caa1ba408286f90e0a1094210933f08720ca2082d2c51bcd00060bc805906b60d2c212842108460bf437b82f905ae0b540058001086e0b0c37486630656317c0b88d1c80b3016405a8db105f2108c20f86e718e605c4696864d0ded01660bb84a5016a016407dc6e718a9016620d800d08de04141a980fb057e1ba432a80590dd904160068063078237b207dc605084a03ec08285ff083e2efc5dc8385070e2f0449c913f0a59106e05a82f906023152149c17906960d6c6d893391b3902d605a806308fa126c0bc40b58636018c00683bd0dce318a006c00d0846107c05a871d0b3e1cac37b82931a2e106c1f44293816a1c742cf817900c611f4118835f0936485c17b829281bf1bdc68b841b240a037c6d5441b86020bfc62a81711b5502d6006818b083605e41808063078602d46a88c5507f2186220dc06307863544245841b1a510036212842108460be423983af075a00140064473884a108c38e86570b3e1bbc16a82d7086e3212006c00d0876352416b444180320e9a20dc063084a1084211841f0782472c3308c17181e0dfc5e743f980c634a424584250842108c20f83c12396198460b8379181d0e0e00c895a869b21f45a140b5860202d462a40df8dee037c68b817118a90cc61e180628527481406f8c6c82f3018c0bc83c3192d05e61a68c9d02f20c746548063084a10842118c7f23e61ba4331871b05260eb41d78c8d0882003c694848b0662472c3308ca306d6303a1a6c34d0caa1ba437d865705f2018c2108423078232a41d683af08760014162434d85f21bdc17e9205190630f40b88cb482f30c141838cb5187a1c2c0bc431d8782018a0c5c53f0176338a0bccc6919460b1c65d4063831632ec03186a1195e05e465180f7193a1b643738cb5063a30f20c5c0b100c60d7c2b282310d42062c1a6838319ee4cf43928699092235d41f3c073019e034c2b5438380c608c41af856503160d34350933d0e3a1cac211841f07cd0d36350853918da31cc2cb933d0e361dcc8b18c668317018c0c58655077e0d3206fc4250846037a1a6c06306be159411886a10846318c6fb8df31a46370c07b8dd902f237b20c5c06306be159411886a10846107c394818b18c60f9c6f9418b877e018e0c580630d7a1a820c5c6a11b6236940bc8d9d192e1b4c4ac40638da61a840318c971b6236940bc89591b3905e61a8818a80c70fe436980631bfe33c401282c712b23772031c6a100c631cc67f80250d5e38240bc83831af6373c0fe8c690e260d346f340638d4211cc1a9841b00c61b3439b873b004a198c37786cf057e0be467b8c4319ca31a466f43f987f21c2e0128c7e8da71c2c05886d28e171c2c39c406388e6018a385c0230e15106e1a9841a8e7302c464b470b81620fe63508473197632bc031c35307f2106a02dc06300c2016a35ec423083e349c183920c858f1b3c35e82c687cf165c18583e68def1094211925c8db3108c20f82ff0db11b9e2128423083e0c04016864d05ad0e0e35086af1c12108c20f82f90dce1ba437786550e5a0bf41f38c730b3605e46bd40598846107c37b838307020dfc02c83b517e91bde212842108464d0c5f646ed85ee481417e8df3063e318a36cc597100a481202dcd3b00b63672369c0b518791b36211841f0b2e) (ReplayFast.packedGroup 6 0x108a1d9d05d22023282195c129025a233a0f8c1f11d15001635984330f1e1cfc5788af913261cbc96840038a72001400183ef07660fc41954295852a2b4c748451f948e377a28dc67d052114660998291098d01ce00983a700e60ea228bd1f90bcd14562b385190a0911be184802308de1a7c27d86f10eae0b0c27b875c8a0329540e688e889b318dc3198a5489a30b6c86a44c782e605dc26885b108fa0c6c24d84c689a30f0c1df8177109612340228051099e007c30f842b073a2c9449189c7009a2a242088a96899f014401844c782ee3a3c1e18ef11dae168477a85b1246512a62548d2689833bc425ccf1d096f069c74d40738f6201ca259cbeb17c6276c88f8be6895f0c2c353449188ea07f42cd91e7092112a6379866f09810be617c8d1f21be47ca018c031003d1266294907d0139125e25b81ea890f09ec42944738c2e1f944e4446786b2107a230c2f723e2116a21dc5011c6910e63f18a20886f113c2238c4a884b031455044238c6e18c461b442180320ea220fc31905c50ce61cd82490af50ba617483390822103c5e242e9977a0ba45ef441b83fa15121fcc49309320c821f4c05521310f460e7816d0a350d1686583d106890ebe2ed8758862f020405090e3215d090e1218eb0816302c4928426b86021d82102c35f0e4103ce14891a700f23bc41028041039605cc76b8e8f0b420c5c1d780f30c622abc1358938875f2c245f5822910d22d5218bcef11dae16845c68ae910d216c40f7848b1d9503ce31880f311a6261c135c081222d03ce20c80f32025081603c8291234e387c778852504d63bd4233859709660c5c77481cb0be60812135c0790522469c70f8ef10a4a0ebc7748487062e09ac25743178eae19549ab83171dd90ebe03c8291234e387c29281cb075e0814135c4651de508161f48205135e3a9c0b48dbb1dae45d42d0826a87d34854753875d0eb6335474743af9c3e14942c884b30eb61bc41e187671dcd0c5e1e083bf1dea1bac77342f38b4a137400642958046009470b42038c7a335a0fac63d0c5e2d4a0ebca450b5d074e83f888a816702cc0e989e103ae0f844f241d78166074c4f081d7072e0f8c4e741d783ae270405986370032235409682ab0dc21dac36e87770dbe1dfc36586c703a627842bb89e707c6273c6ab89a9237a10d44f589971002155c60f84a903ea0dfc1f441f58056080c426833a83af270417980b283a702cc0e989cf052a27040eb80b387f227a411b89c11352107c4f4831713ce02cc4e784cd102207d218bc41b13be270418b842101670ebc4f483df0166278218bc41b13be145c4e083af13d2089c1c089cf07be0c5c4f044218702273a20dc9c113d2106c43489a9083f08a44cb441b839a23541d789c10c7a216c02089e910d226a44e083af1ed21b7c36585330c8a0fe42d989e10b5246f21fcc23913d10fa646a89e70c76216c4ef43af93d24cdc4f243878c024bda14ac3e513c902ce2c08cbd0165074e02a89c103a627a491a80b30782131a0e9c9c105e618dc2c8801911aa04b415586e30e2e074c16882df052a277c69089e683a718dc00c88d5025a0aac37187450dbe1dfc0eb89e5018a4db48c783cd03a6279c86c8327070e129419083bd14890e1e2ba86670b450a564f486370032235409682ab0dc61c5c16882df13be450c14a41d7803204d40eb8385072e03e20ebc1d705e708bc4cb41d783ae1e1c02089e70c6e006446a881505e61b7c37089df0efe1dac1c341d793ce18dc00c88d5044e205436f86e10efe1dac0eb838786fe273c96e84ab0c06168c21a89eb0aae265a0ebc01911aa279c11388150dc61c5c33b812d13be020c690914b0e660b444e7917f077e4db2059c9e7266e08e44f283870e921b9400c88d510360b4405989df0faa160431d9311136e0ebc31f85cb0cd2075a1d7c12d13d6064c0264387803223544f2858121b244148e48326816704b431d80830a1a348435190751b461c6425286e5102a4c4411385e3016627aa18bc5810faa0e1432289e507361e3c88283270ea24c7a179c12d0106216c79488490bfa19c44f4871122de206a0fac9eb0032235440a86e10ed607d42528cab009907d600c88d5102a1b743bb89eb0be61554623804c82df15b425c931a815f0bcc4f9407386b20dd200ecb01003a03744ca405d943e2c2427a8b04801f01740e68533047221a46da857f001e16c40099341015d017611c831700ba05bc039405d82e6017429981f50a620e1c414835b039a004c0574387839a176a18bc0731a9507d61af835b0a6614c423f81cb0c8a16ac991857d00c20bb41e285491ad102be2c9878a80e707340e58c6f015d017e31b867e80bb073418b81f50702483c039934d00ba017c214932083eb14cc32281cd062e07d41f38db483eb483c0fa4317871a0dec25f82391a960c5c1c343ad8a620e6a1c3cdb526aa352a0e4c1c9060e0c1474141c9a07a0c2c73b40478392011a0fac6130b0207d21b4c85d1e0a0c047154367860a3b821aece2d1c2e069c70f420b956e082c4a0432993ee35ac1ef83e517f10c766d4881685fb1cc426789610816259216ace511cb64b2c4b2421b826a1ed210ac5630bb6231a0a3c095215617da05bc39d133e0f844cd40a991922312053c019014e15c42f68547028e122c69482d50c45029e053848b1a52))) (q (q (ReplayFast.packedGroup 6 0x10c7148e1d1c4a389c7178003029d010e03980d305e60f0c2d883bf00324cdc07d8467074e0d8c17c852b021210040a38591063e0804021814f1dba3b947718edb0a72372c3329162829f16442be81331de63bb47478ef50bba053a18fcedf1e223c6c29c84911d310be62958109080200640a3933705fa354c2be8eee85e70f0c03980d31e05095618591c680e708e499b801907860efc2d888a1246a095403984950b75095611c83c31e05041e23a825481b7036c08342ef873e0bba16cc39d058f15f44a942b7831e0dba142d2d70a51096631d84d914ad053e29c814e8487107c6a7408d811a3c720f0c2431d0d02ee05d81e0848311ec6254201864e0b243ed41d98ac6168426041d78a6a192a0d7c01913b625145c68be7035e29920e7c051019a034400c816b039e055c8a783a682af0064009848f0b1d00c600c80130061051e31f81d681ab04cc006814707820f0c00c80d1019a183c06a801300a20154267814522e2157c592892310761c044278ff4828f15b409980d123820f041e182370916033406a801900260034850820700320344066860f01aa004c491814713f2133c1fe4147a0523d7480a8a47241102162e49188801b05dc006853302ae00640098085028e006441141478c2a11e428a40858a6602140b681750032176c0a34157801a11e4299816d010a00642ed817524f205dc0a3c10d261102162998479010a003424a8c4b0b4a169c00c80130d560ffc1d44085801a05d40a38533010a186c8e492ac810b00340a3816d0032004c0ba847902ae21ac245808482af10dc2e38504810b051c0bb853302ea42640068019002610342e984350109051e0bb817521320034299816d09a2441c0a3861509160f0c0ba829104b20b1c43e8923053e287c5248a3f048228ca0a3c17502ee14cc26884bb0b4e0f0c086801900260bcc1ba85d8810b42e41d483a7028e0a12006c3c30032004c23c8085097a05d40bb810d0a66055c1e0800d086a15a469f83490ca60f442ed8b7105b238ca0abc175063e4262006c17507d2006404285ed0bd6124c00684cd08f2144c446400d8026344c14481c3032200320a0c57903b10216148817508f21334681816d217a0fa42998157078215cc26e90670282248432584e90ba216b4284892102ea1294189852d05f21dc456d82710dca220c10080848283133423c817507d2340c17b816d02ee13740a0857320ce13b41e090bd0a660e2c189837f05f20d0401f8271056e13d43804157899a05d42a18a47099a150c0b6817705ee39ac7c9902b02ae3d722a1c17507d211e426ec57310fa150c12c42f99fe23f147f68fef05f23d121ffc78b09ba45c20ecc3ff03b21c8a311c12d026223d2310ce39034e39da30fc50d20e6444230ccae507c22b8a309d16b0ab5145e28b8e1c8c0b10543fa44138c5e104c3f445ffa2120a22234c48908d10c3e4dc92e707ca26ea056c47b061e3372036c56d0a66315c384406580ca01b41ba405ba34e018c02d92f9015a1e3c4df45bba40642642dd42078c4a081a055c0ab0bb517f63b4879f24b231122bac4170ae90d5e094840b153106be31d812d222a09ec62680eb8dc603fc34180ea81474454370876b0dba1ab4371870f0cee09ec6d3863b09ee0f2c051912f035e0274294850b00fa188491386a906ad050e51a814314f1179e1ce8a2907ca287a2dfcdd71d3d0b963c1842484ab11c4829402f805e3c7205ac01911ee0b9421a8a950b7e2a4c315825514aa4c44371804d016a29fc2f18a7107160f8c53145e3883241c22dfd33705cb2a345158a55073e013487c86e30d06319454380b514fe0b941f087d715250b962df8a8c816b0b9402683bf213a48d4330860b152628e43558a8d016a178c52a40b585ca202420a840b14e22a1c16680b522090b9600c88f705ca2a3402684350d3a2a5454380dd0822295412a86311891178e116878e85cb01342df82e5150e178c246825f18ca41e436e90f914a9178e2f185bf0ada2a4c5158a55045e1e3a172c019018a202421287d9220a0ed41e680e5078a01c400f916b05ca00cc2e9868914c5178e2df8809009a10542058a71150e441419b92210b1234fa2dfca950b7e105c02645bf94aa0954893421ba132043410d45bd803211da2d9c4190efa09fc58345af9b1e38a22d5c3a5074e0d7c1904159891205642344223a02e3e442e08e6480eb01d411145a98eaa498c0fc865084e309c46c08229045e2da22d1c36b06c1167e6748f0a8b2717747c9458184723c0a178c58b05e112de25b8ef0853b11c414e4253916e094a211c63b0845144e0538d0288bf042428943b988be0ee22bfcde9075115f692d89ee881f10bc4f640ed881e03b22bdc41b1cbd12ce5e989f0828b051430f43398a96086419c4355896625120f8c355083607c474f45779e3a00bc2a941e783ce4bda2bad159233a03fc34087408adf1f2487a45478c5e4b3a095c2870256105c27a865f0c02431a03dc2ff00f50e8680581a70741151629a80b3019614cc0e581cd0a8a151c1e1851b091a2004425456b8d16257a2b3c95f05fe1d3a2b2c17b00823ca22a3c94f1736301c5398ac30c7a356a28cc7790a31151620f83c30b6114fe0409133225e08ae33885fd221901d685e858703d500fe01f8b4915ea08ac5d9403f80ea00fa1f8d05d2202) (ReplayFast.packedGroup 6 0x29140e6801306be11fc415806306f612fc23b817a80c714cc0b58173028631ea02dc05b06be0d6c320837b0a8217ac0e682fb0a66010c3208c6f0b0615c41448311039a004c0b991510bb60484501405b839a004c2e240438396010c0368391039a018c02d814f04be0be437187450a6a0a44144851b014e095c04d8a61009a0d5c52f409b839a016c031814f0086097c17c86e30e8a01b41c88289052214d428d80a704ae0dec04d406d8086097c031805b029e073414882890c8201b42ef820b0f1e146c05382571ba2038a036c05b039a018c0a7825f05f21b8c38b838500da05fc4a288ff11a624e449d8637079642bc49f83230bfd026e2ef820b02fe234c1ab893e8087047415d8063029e0bcc02185bd118d010e0e6806300b6053c17c86dd0d5a1b6c35882f30a66029415d817d108206b40d48465008623fc4f9893b06f62fbc079404382fa0734031805b029e0be436d86b10dc619dc29980a50a4a04b40218081013606040db40439082018c02d814f063a010c1c2837b156e2abc3c78bef087d0c7602d8063157618dc0a7867e85f32d1c151812d12890bce031805b039a23ac532895d14190aee031814f0576047476b42bb823a3a3c08e8533014a11ac292817302d2387c753818180422eea0bfc12d008619fc04f86370cea276c3708a4280db23ac532804300bd016e03689bf039a016c5c08b8f0832292403c84fd1e31016e0368063029e07341c8805a81e724e447584fd128d01b6524843500c62e245c692a900c6072c55181cd12562e242ef806d17020dec5c1926d0a4a21fc2e281cd125619048df93610ce205f40bf871116d642bc2e585b5064643dc2c488ae80db02043fa8415137d018e11c81810a6607342b6806d00c603ca036c1cd072203ca031c2f900da14cc1bd82bb039a469c43482f300c6449a179c941178e2c0c5a8812d04520bca031c5331022018a17cc06d171226fc0e6892b171e15d452442f38a220a8c6b886e302a619dc2b242ed84ae0a2215dc1cb05da07340e588ff154604b4506888b04fa1b8c33b82bb155e04e45168ab7070a2ac215dc52503962a8c506827d05760e4455b42bba24e076c0e582bb156a1024176c06d15790aee0ed81cb05761f5c55e42bb83b607340e588ff0aea261a0edc1db17c22e2c31e82ed17b6276498180dd057602d20edc2f303b62f02179c39312864cdc4ec8b8b25560de45e48083189a02d2176c2f317820bb40edd33703b62e2a179c2ed05e60de45e4808305f22fa45c58db90fdd0be621a82ed971615645f082ed05f22fa44ec885317820ccc67e83b5063e12ca17cc2f317c204bc31e905d0dc61d148ce89d885db379417941db85f227620a2c00d02f5031e0d38efe808b3d8402281db1d1d01160a2804508fa126c7474045877e3d6c0a280451ec63d7424685dd110a031c23d84671eb20ac41f784810b9a2f7a063cf631eba17741df8145091a3d6c29c80a51b66084c5f587750b6217ec35380c683b7131c71b830b046202920a2c319061a3d5c0528465098e38dc1e183bf1b66076c7ad40c782d23c9a05cd10905da23048c340a59de202942de8ff4814b3bc411380a523f239b47af8021205e11c4493814d0d2a1d9481480c7202e0f0c818884b03fa02e2063c1451ebd02967788071803201c2034c4b700c23d7c2de8ff503de07f47ea90311c9a01a424580c7014a176a0a2c0892051050e02080cb006a14cc2068143028a07340e58627009a081c18e8a5b06df0f94539431d839a0c7447c8a57142a18f404087c4863b10540e6863508661d0c33a809d0639081e47a8a3714a6284c6d78a8e82870514299840d05a200d406581cd00820dec0a18627039a072c103836f14a618dc5474207839a081c47388f9063b0f9447542078ce219d438886e11ed235f20a1c37b238612746e484bf0a66103401a80cb039a01040a78627009a050c18e8a37010602841f28675220a295c544874306ad05160b58836806b00d40288144806b081c1ff8533085a053c01a85190751081e0c0803580a2051410383ff006a496c0a74035885a14cc2b383a908fa0ef4167837b0069081e2168923039a004c06680d1040d11d60538290885b0734038442b87ca0e72206d3551b690ffe0e6807100a2051445d40318a66032c0e6842d22ca004c6da935500a200c46cf43a999620c144af43a78a02296404e812f20c641521b7ca5311ea216c53b4349802631bc4314071885601c21a0c30b17750c7e58289d917c209dc893841726061f5c5f442f985f22f8418f885285f30be418fc27b01690be69558019128644c455c842f10fe06bc9558129063e03fc17c431f803219fc4a142f98b6610d45f442f38032250a100c019125506be56b815f044e361c85e861b0b0e125c2418d4482cb053c56b8227085e059472181af255208bc156416595462aec1178a9c829f053c0b2820103962acc55d420182ca032c0e58ab682cb059406585df040202040a782f3189a276c4e983e113ad0bce0828b8c8403032c0a787de82cb032c0a781cd0991053e0a7822715ae36b433083b706d60dec1df8ef916d9053e1138ad71a1a0eda084c4191e3103ee093812d137d01ce228816503d1010e0408083156100f601e90ca800701cc06982f3078616c400c9337077e0e9c1b1846701f60b8c0a3834b01a2)) (q (ReplayFast.packedGroup 6 0x105c0b7839d0a5a2bd416c85670fd6454425285aa88970f4c2158af515e618e4002844b0a59105e579852d1326049c2158af5000a14340418ae90c2e2be420b92c3191e0c0c3d443d38c56090e4c9852d08562bd400280830a1a460450e40ed8a5a264c093800508562bd457580ed086a0f4c57c40ed932614b4575800508562bd40418af30c721812002c00508562bd416393370a410016576800501da089c2b98aef15d20e7427c842b15ea2ba4255852d0f0e090c02084988ae70e741f18ae884870de43178aea81db0014576839d132603b457782df06fe45e49b68af30c36176c1bb852f15d610542cd83c11e3503b61ce837f07c22bca002caed048610ac57a839d0c66264c1bf8af307c22bbc16f80c526da0f341d58af1081600141bb80ec84870e7457484f904860de45754243873a2ba42158af50956090c2b9462f88562bd4279862b886a2be22b9c34b08562bd450e86c309ee3c72121c34b02ea1b0c12144f987ca2bca215c0cb08562be42968af3132615d450e442b886a2bcc2158ae909f2264c296838d07022bac57684150897020c3fa40ed8a5a2bac4c98af108960e040768aec8897264c57880dd0a5a2bac20a8af50896431412f8953073a15cc30fd16b22f1112e2968af115ea2bac576844b0e3219e4230899287a7020c1e9461795d210ae2158af28ae70f8457745678c7214b404183e515d20b243df83230c3e129402a832085b32bcc2968a1d05b2447c57c42d985a22bcc29687f715da0b7c57783e105b110ae163842a8a43264c579852d15f2447c50e44f98c6a18bc1ce82c715f112be220842106b217da239c63901f9050e02a814288c3049c51642598a4a096221dc597095d00160d7800487a3118418841ed84be07b21e5c53307a10ae61a582b8875b34ac21d438385ee148422043418a6a0eb2120c00304810a9618581b8835f15cc30b81af08e501be037801e850742644464209938e08241ce42159ade21ca104ce110b42166c82840fd8f3203fc3fa406980d2190433e82090706172407e42098c8219f417d851504ea0c7c2b982a30ada123c31b83cb087e1b6c35886e30e2e016c29981cb06f612cc1c6849308ee27cc8a1817d05a2159a07ec5f50512029c0e5825680d30a4407e81a900d2123c11c852680d303f428a81a9050614942ab90331ff213e47b1814903463ed40ba816902e601a47cb834100f103f61488215052214540d4828305f618c415286dd0eee08e417d855503520c7c10483830466329c07e4627808a3d5205ccce90171188e1e0923489c3138434d420783964852088c111085106be096831e803300641034013802606ba1a4c0190691187600c862286ab00641aa4037803200da0b7c01302dd16ae00c85aa85cb004c1724613802624a2195c0190655133e00984ce81fb006407e4473803211ca1d7c019075d0f4600c83d08c1f006468942fd80320bf210ac01904290f9e00c83e685bb006416e433180320cc22f8c0190c8517be00c86268bbf006432445db8026367a2ecc0190c9d025e00c8096821f004c0874111802604422e9c0130be1174600987d28b9b006472245958032165207cc01901f1132600c84c882c300640b0433f80260cfa2e3c0192475171600c8cce8b7f00643d345b3803230e22d6c0191ce50b5600c82d48b53004c431457f803215fa2d3c0130c3916960098d3e87bb004c1ee458980261e8a2c3c0130f7115ce00c87e48acb004c3d8455f803223ca2acc0130d7d150e0098658803f004c00f44558026115229cc019123914b600c890c8a37006448745198032244a28ac019122d144e00c88fa8a1300644724505803223d2281c01911d1140600c88f889bb0064492439580260e5226cc0191199134600c88e28977006448044b7803223f2259c0191209127600c88ee893700644ab449380322552248c019125d123e00c8962890700644a34481803224fa23dc019127111e600c893a88ef00644a044658032252221fc019129910b600c894e881b006448c44098032236a1ffc01912890fbe00c8906877b006447843a9803224421d2c019119d0e8e00c88d08727006446f431f8032237218ec01911a50bee00c893285f3006449a42f38032236215dc01911ad092e00c88e0841700641d141db80320e920e6c01911d906a600c89648303006449b417f803225420aac0191229053e00c893080270064009414b826601e2074c12907e1036e14b80da80f3387c036c6c306960d7c7328079014a38dc235802501d20b0c37986990b7a01b2090c4f501c503a61af8079255d026e00c85ee80f305d404d8319062638dc72b80e900f1026e090809b1cc904860068e711c6e14cc7378121057a00640fe80e90e260d2c1a783a306d639a2090c1751cad03ce0d882d681d3399414f885681c7010c0ed409b8462387a03cc00d1ce101b672b807900da0d7203cce370d1a399403c81fd078639c203cc14b1cdd01b68fc80c880c716fc790405b80b6073403c405b871a14cc1bd834b06be016c03184bf0b7a050c0bd40638b7a2fbc0e58533108245ac309848d0086175c0e6801300c605ac63d8d3e80c714cc29285a924c620e4229850280b714cc1af80430c820d2c2eb81cd0026149402d8709148a11fc0aa882b00c601b412592631072114c0b480e90a0501b6320853300b6) (ReplayFast.packedGroup 6 0xd2c29284d310e2039426081cb0a6a14c4074833d1da20f0c1df8f1f1e2607dc40541118a663a6a07ac5bd005e0d840e58ce9005e0d2c0728110805f00bc2c580f4822305cc0e580f18a66149478e8e2b1d3621c426a84d30b3e3b0a017c0f5070200bc1138533072e044409d817d0252072c25c81af00020a8c37186db0cee1ac407980f122b646fc55f4129822204a209dc11101ca04a60e680f5070229a4041839714de00bc11380010c7a19fa088c5330aed03d629986c30aee03d207bc04d04ee03da07cc953026503de11c85e681eb072c29280e3005e089c29980010166032c11c80f504f609dc51040f58166000409480a505460a243718677065203cc85283e524ae2032079c43f22662b02078c4bb13e61192072c53312bd00be36180e50a6600bc36180e50a66154a072c0e500620154021403181960bdc018803506de29ba074c4c1049a257a072c0e501d203b629985450d860842074c53301ca352c2a284a105e21a22072c0e51a96151429981cb0a6a14c47708e9b1dfa17a46b390e5014a07bc4af824d1da20d0410c854a81cb162c02140db86420c4407140d98b2e311a060c4bf253a071a036c2c900cf0e2c1c6834b06c20b9493681e902660a44036851f014a24844fc84e903be231c25380231ba500de0338036811f05ec393852300663b8418582d700860e04047925f0c0e0c8429885350ac60d14126839a811f05ec0198ee10616148c16b80430e4e0e3443b8544811300fc01980711db1021610580cb22c900fe01984cf006605dc1e1816b007e02147a78f531e9a3c947a4813d09120ac47a54085806600fc3628177078605ac09d8ee11d4a3b9476d8edf09120ac41df8edc807f00cc3628ee2806700cc72c85951c3900ce73082bd0a2e38d472c80891cb9009e1868f06802302140198011004e00fc1f3808f05c600bc05ec30b014338a471283511c59023e0ba80a0807f00cc8788435004e0044042803f059e0efc17180f7088e0444035834701ce327c1a6403f826a03e42d7836b060e0c0477b4027886a0a4401983e7010a04d404782cf077e0f0c21a8463088e112435580f9007e15943048079008a10a405e80f700d6161c30980271b120cec1578922817b0ff41748eee811f00cc00883e7106a019621a91a6807f4b9c12391a6802300cc0428135007e1aac34e80f90c1a00442b2808f02d2184a01fc43500ca00fc0658033044e02f4059800109de173c40082ab0dc61a0c06c80c117fe448c60540d9980203bc60640c18956173c277800105561b843b586df0efe4b743018c1f1806037495240bd81660ea45888b1508722c32032c033007e033c57d80b3026a10d435580f900ca182405e80e704662bda05ec12506da100a01fc2390067032c21a803f016604d404280d70182086c84c820b0f0e007c99b86ab0c12183400084ef100203a436f86cb017a036c06c80650066023a06dc0b309de00045fc8b5b181a478c1148b7b2316074468340d980022dd41f18bfb17ee2d5c2ab84ab028102f657d8b0b07c60e72032cbc508f62f0c1eb8bbc807f4cdc09a808501ae030410d909904161e1c01f841f059e0efc1e182cb067e10d435584490c121834200829100ca229c1048b1f12461534517403f886a04d404280d70182086c086820b0f0e1aac30680bd06ea00fc8788ad71a9d02f63558609026a021484c80d70f0e16ec8ef844508a2320420190d709950286152808c807f0f4407a803f09e609c2042c0510196082c066813502d6055c16b4011810a0dfc00886ab0c1200ce1be85a8802336ec35586470c12182c09a914f002a00cc008854301ce26dc1be83fd077e0ee414581dd15ee05d49574085826a03e43558629016613bc09a8001062a021400a80110a8603640738227136e4a8c1554085a1961aac323860d0c1218a417a844f062602cc2778135229e000400f80e50b522004640920b00ce044482e8797024a1ed437180bd01da0a44425842d16f62b2406d4001810a10d40008b9304862e6c07880a1072e0212050c0a1016503c61f18b8081db0a842ea910906fe141a050cb9d14961b0c134828705223bca000c001010a19841d580b3095a1a7421a8b95065a2e7406e92d10e6a1a140764001810a10d4042869d172a03c45cc8397170203cc55283851722144405984ef095a02045a28b9d048616e45cd80010cea1c540508301228503c60788435010903c605980f104874cdc04240f1810a2e6c1218b450af214942e78b9d01e62a942878299010a16e415f8001095619d415980f117010ace256808309de027a079c0b3010a072c5cc84ad05662e5421a80f317390ace34e808484871a745ca40f38fc6292a078c37f172103b60788a4a810b02141218b9a810b02140e580ed04662e5c31a8085095a04bc079843308860acc32085c905420bb42fa40ed81da015499280b3172e18d404285330a8a352c190820722ea2e548fd80f381da02141c08b91095a1ff45cb408581da03cc5528b97173218e4256812f048630fc06280b303b60b7c042936d0bee0f3421983ab06462e541f9873e8487292c2568b9701da16042b680b30aea2e72076c4ad01da0b1c5ce8b97016615d452540ed969a2e5a042cb9708860acc3eb8c3f018a0b7c1e6400581da090c57c899307a62bcc225840b15e20214215800506c6)))) (q (q (q (ReplayFast.packedGroup 6 0x140c292801901c60e5c529812f006229340e58a0b0a220a6c1c6800100a602f46a58233047228c452b85790c6a02840bc85b707ea19c433a87110e8642bc67384330646252c2ff8bee817b140c5058a4d02a606f435b80a18cee0fd203dc0530a4a00640718397071a00c40e5802f017a03cc1138d4b02a6013489d80a109a2127428981bd0d6a01ea050c04d014201ec33a83f481e73da4371867707ea1e3c0ae81cc817b149400c80e3072e18740188a770a0a03cc05e88650dc503ce292801901c60e5c0e58a130a0a00c453b8053044e352c0a981bd0d6e19dc230804c817b18741558723054618c4547825f12a62a42050c0a114262a4454d821e814318f489d8129142e0e3c2d687f480f71b8487c8f6904be0e7c2d089530739014e292801900aa038a00cc031039600bc029804102e6032c0b58143035e013400c8a4d141603cc529401985ee01ec47386710cea1c443a186e120260064163881b065d00660508a7714260064169925914f902861ab83e515022a241da936c80f714141ef83bd10360f9428040538062072c017805309a212740508d4b02a606f403d86b68143014c11c850107ca032c28240538142014c05e82270062072c50880830472017c50a40bd805e02f41858032817b02f40e58053014208dc5048229140d02f60e58053005e168450a4053814204b401881cb005e16b402980bd11ce19d437080f70276168453c413b80620b1c53d9013009903de40f884914f60b1c53c40bd861600ba029c02f0616144401885ad014204b40e588e7062e1164338867502a61ac43708d4b13e6089c0be881f10920a8c12f80bd0722014c53a832503da2a2a029c2c700a629cc1928a88817b028417b80f6814300c40e5802f149a282c28180a100020e44529812f061602f447340f38a0603c609780bd06163ca205ec6710e220bfc8a140a18142296417b80310696459428181cb1416293401785ef009a28b40da867114a21ac438889f3228605f418181ed052201e2050c0310a06072c5058a4d0a66016c2f78a2d0ce21c448a182d106d100c61c08385008603c4050803114b2294c16383e514ad00c60e580a10a660e141c0804301e200c401a80f304c233a405e802e81e7016c0078bb107ca2eda050c0f1070a02840798a01027603cc0508385039600bc163898d13fe02042d0805e827703cc0508385063d03ce0508381008603cc1f2813b058e0e4a09dc0f1049503ce1c08043005e03cc01a830b0275031e0638e90827718f4098809d0cea1b8482e830504be18841ae8ce1019103f6371830b26d103ce050804c81db18f412a40a18062028431e841510a61f2c1cf80fd0a1102861bd86c300620e040218533070a072c01780ed0a0a00d4185826119d20282076c37b0d8603c41c080430a660e140e580ed15362a44568803501e503b61bd8533070a1b0c1c0804303960b1c0768637151e2b3c01a827b01e714fc0be826081db0e1417783850702010c0e5802f2262284c1858eba806303c41bd8385039600bc00080b3006206bc0798a6f087e2b04604867504f60b1c3709131180e1674151403186f60e0402180f101da05fc018823907ca10b2076c37b000218f409880b301e20e0402181cb005e04a401882c7044e0aac1f286e3061609cc561403183960e04299837b008600c42988d4b0a8a03b46dd8207094212d42c6834108aa16d423f89b7014e4aba094ca751ab62b12078c37b025200043188385039604ec2a28227035e02cc155913b01e104ee094803106f600042eb8381008614cc14886c3016609fc3de40318702010c1bd8173006104a609485d7052104a60948d0d0bae0e040218385005e149402684191dde09fc54d830b074d04a61c08043005e0c2c27e8381006a0dec3618e2c824b0d6c884411185220a242e587090c82072c05382570a6215041c6838100aa15c407a9333068622bc1e183f881eb14cc01d80e9064103c6371867701e503a632081cb049a1c7a01dc3150702072c126845f012e0d041a2803b1a96034c09240e5981210fc0e9825c81770a440a5403582e600d2017c02f071a00bc1bd852501c602ec074802f0a6603946a584bf1d360d7c93140e58a4a038c05d80e9005e14cc74d814306be223a05dc53301763c7409d8533014a016c09940bb8a6600bc1a580e90a4a03c408880a5027600bc1a5852501e2134c07a8c870a6603a408880a501ca2cfc76884710522175c27f82890ebe1d8c11d86bb0d3202ec4858f13077e3bf207ac5330a4a00bc1a580e901e20444052847101ea07f409486fd0ec61a64346813b1e3e0f0c77e413b80b60a42094c5250a6600bc1a580e901e203d40fe81ef022202940d181291f3a11d47e14129a3f23c7c6098ed081eb3b8407a81a323f23e9207ac4d308e21bf443880f50ec504462698471034e1bf44388c870ec607e407ac6990d1a0222078c02f0a6603c482683590a6603c481e904d0bc200bc1a5835b01ca196a078c02f069614cc29280f50bc203c41ad80e502220a743b186990d1a3bf2088c5e1005e0d2c299865b1f7103d629980f503463c2c8fc8fbe81eb00bc1a5853301ea196c81d40f5805e14cc1af8f0a81d300bc07a835f01d103c61ac802e81d300bc1a5853302e603a478581cb01e233a407240e9822214cc0b98e2b00423c5c78e80f5005e) (ReplayFast.packedGroup 6 0x3c0e7414b801e0d5205ac00f0169050e00783b2827b003c1f8413b801e108a09cc00f05b90176007805c826f003c2f84131801e177a094c00f0d25046600785d88223003c2e640fd801e098a07cc00f02c103de00785c681eb003c2e240f3801e0b6a027c00f009d03c6007857e81db003c30840e9801e421a072c00f05ad036e00784408197003c4d040bd801e2b7205cc00f163902ce007840c815f003c59340a1801e2cd204fc00f1679025e00781da811f003c210408b801e3012043c00f176902060078c0a80f7003c619405b801e2cba029cb0905922c52021c45509ce0e5201dc1f3046900d642c842880633ab4758834f1d5100be12f80f8804f04dc03c40199eae3ccc0d28f74801f032c01a800f071a006436181111245003e01a8055006a162c0e58ce902fa00d41c682f7004e003c0968019006200bc2998525105e010c12f853f0076023c15181690dc61b7433b86ad013e02740d68083158e48e455f878f06a23ab201dc1cb008605f4013800f0032097c29f8525007614cc06d8035071a00c401782270b42352c2a2815300a6020c5638ac90272204456540438a6620bc292803b01b605f401a838d05ee003c01380190062072c017835d0086089c8fa85a11a9615143ad81530cda014c03f80070091014e0be812d013e45a433886750d621d0c0db80530c7a10cc62684070172262a029c08b10222b42021c533105e003c0138019005e14942b181690cba48e40409133045619fa01ac03b003200c42998043006a4594188835f06d100ee0298027001e04b400c8031005e00ec02184bf1a96089c02d806904be03f415140698616032202dd1f90062072c04b8053007612fc6a58043003200bc01e845f085100f6185835c8077014c01d8027003200c40e583970b160c3402d8ce9007a352c77c822702fa0e34072878f01720c9a01ec345007a09441a0405b8b16014c18682f7003200c40e5802f0a4a248c22e8cb10dd6018c02d82271a960d1401e8341049234a202dc0191246097c2998f6d004e003c096802f0a4a22ec15181690dc6078433b91332471014e00c8315006900ee02d8019006214cc01d830d008612fc6a5822704c2003c1868043058e009c0968031039614c429a802f02fa22d42da85cb0b0600540cd8447059e0e448b5825f05461b6c358805307ca2b240764053958e022c18588488077016c299803b0d12010a01dc1cb0062014c034834500b60a5417b807b007645aa03dc019005e1494658931503c101a602d85d70032072c298802f0ab616d40cc8923196205c40c1806280a7016c00c8031039614c429985250696014c071830d00d21b541a040698a6614c40e5803100320d2c029852501c604448b5405380b60bdc1308689116a16d48ee8a44801f032c007801900a6089c0344053801e00c424981cb0966009c00c8053037a054c6a580550069014e18f827b035e1ac436d901320ba0a8c0d48637044e065c247400f804e006401881cb001e1cfc3a486b10dca0aa487c825f04f6092c15d84d900b602ba007c0270c7a04c42178031039600bc219800f22ca0b54029816f00f616841f08f690dc61c5c04382bb01660bcc8a18407018a0b441e68408810f009c098863d0866003c217803122ca0b540e583570abe04445f7407b885a10541c9400f804e04c431e8433085e0e3402183e500f6016c00785bf072501ee013838d00860f94017830b003200d4098863d086610bc01881cb0a6611741ae824d0172097c1a082fd21f2089436d83ef0142126a029c4bb082a1362013c5330032009c1c68043006a014c0e580bd096e028439f808707220bec01782ff00f605f41d1919d04c2016c0c040bd80a60064013838d006a010c1c881cb0a66020c05e8aa9014206bc338809e817b0064013838d0086072c05e89850aea2ab41f282c7155502f60298027071a010c078802e81431ac438889f3228605f416884530b2a128a029c019004e0e34021839100622e7c4e184910aea2e8c1f282c71741009e29a86ab000200c4013849103962a9c0408b9f22ca014c5d189c3082a1fd431a8ba10222254a029c019000213f4018802713861b0c08440278396028401380cb1551009e0e580a1096e020c00080530cea1d0c33990790ce21c44018842f025e104c8b28aad00b602f4608836506460d440138ef8817b14cc00c81cb096e04bc0418413155a016c41782f7005e149467a875709f6364405e8ce901e619747588ead069e03a475440f380b6072c00c802f02d203cc2b189530b422aaa079c16b01e902f6491825f24ca2612050c0530ce21c443588511010e06ec0de9143215e05f419180310196459400086c305ee00bc00c85330a4a20bc67a875b0de2028474a91f31961028601782f70a4a14cc4178cf50eae19543ad866d00320c6c22e826b02320efc74b4053839600bc299852500a602840418461013a1b0c4178985017a0c0c0718397139102f60208019005e14cc292914300f61c640be86b904c21d3c0de80e317760c3414a407b8a2201ec8a140a181960bea03dd1a50375014e0008031085e45948df81af00aa014c39f8547030201ec31a816f05f101ee21984150745014e0e584b7010e144400c85310a6a1ac438892df037606f489e90af09ba05f40a9814f064610142ea8d4b0a9208cc0f4401980f6)) (q (ReplayFast.packedGroup 6 0xdac3a7405d801a098422e895f19721bfc33783c3052a34d202dc7270d86248a029d0f10e4e05ac22e816d009e089c088806312be00140f881fd03d21da422b84491d2e014c3a785a70e19014e1e4887a809f05a445d403781b60ccc047401d86e600da00ac62d08320a1c2f1876f0f2243fa002c005003a00541c5801d086a04cc14881290d863bca00ac01d002a4cdc1ce4015803a10d402d8015234e04da00ac05d00b6014c00a804f003a10d403b8733261a08b40a840778956013c0968ad9133208b40a0827f2026366c2ee90710dc5005600e805300ba013c255867b0b220054132405d80b616440278053003a10d40bf8b210e660f8c13880151655016e00e84350266007421a805b00a605fc255804f00a604b4142801d086a01741bc87f880bb007421a8a2e80b7014c02d805d095600740278053025a0a1421a807702510176029804f003a2654589837915f5016e00e84350265014e029839d01c6007402d801500b901de1bc801c802b08cc09a83b7120600542b285d10f69016e1ce80bd003a10d404f80cb009e04b413f82a70dc61a0c02d805d87c602ba02dc01d086a027c065827f0d3a03bc02d404f809e014e99b801c809f007421a8539073a013c1d28411083205541d4869d071614641f1851a809f02cc00e84350a72001428484f504fa0cac0f3401d800a007428480a1009e42543c7817104be281c017813303262072027c01d0142013c513840b0099013e029805d22d6013c00e910504790176027801d014208f402682890816495c5134053803a3922027c01d0472065c724401d800a007405980b90142032c2ba823f013e016c4a9804f0b9245ac26f401d814202e40298953073a0f8403b805d013a18e400e80a3016e0ddc58b8083189a0012051c053013a0074062805d00a602e4050916b0f8645e41ed82d10fee001458c823f1331007605c89530ff645ac3e1801c80ef027405c805312a601dc27b8afb012e187c44f405d874a01dc27b83a9013a146c05c805312a602842d990bb091a169419b805d02a9027605c805312a60e741f280a080a701dc04e853900a61fe203bc12700ee028c294876f0cee1d1405c8127091a00340528953073a45ac0c180a10c720f840b780b723f610541378f1d16462c2c092861882df18e48c791790f86062c168816f0d460e92051c0b912a60e74093916b030602842d08431000a4bcc7b4850d0dc61d1433b80a10172254c1ce83e10316146458b80b706ee028c44f418b8c7245e43e1816f1331060e05c818312a612348b5839d055a0f0484e4183824e01de04e853900a601da093c09d014202e4093818304da062c0cd81a312a6014a0d1c18b0142060c09790d922da0e741f281651049066e58a8afb12a6429a0c5c0a1030621842868127013a02e40c5839d12a62c841bb8b14831702840c190d90e921b9413685a11ed200120c1c0a1074a1f2c002412786961b0c78c40ab893e1a640c6922703550276050809d0156175c002827d00ee440a055c09d0bae014a04ec0a102560e92029c0a1025e014c4d2809d0d82266204ec0a100a602741bb899507ca0f7c1ce87d91335027602989a509ea0284097899d0266457a029c0a1223e014c599805d847e0012029c0530142447c1bb809d07ca0f7c1ce87d91655014e050911f106220b431c834b01722c84286856f0106246c8df87eb0fee45cc19187f509e213ac02e86710cf21294168840b0e22014c59984e10f7e0c84884915101562b9c1a48057052e09bc2db83ed0f9a14f40c540b984be0284002863d21f21b8c3a2867705220a2409380b902de0e948df899882df47ec0aa91bf163102e6050800521f21b8c33b80e72212472c19187d7073a0f840c1816f237e02e20c1c4250a3105be2b783b5162d049e12f80a1000a449c87c86e30e8a0a44144812701ce442c047816f0306214c21280b68307109444f41278142001431e8895024e47ec2be839d07ca0ddc5804127912a02842be839d07ca0ddc4ca40a1824e089c0508b390336060c1638ada830704440c1419b81422ce409380e512a62b6c0c9d16b1b0d02860938515000a04b4050863b145219ec13e84f50326129497b86dd0c021ddc2f285550b3217cc1ce41278a2a267c09380a1000a18ec40a86e30d0628a417790d31899066602a8032830b33240158880830742f488d80a7148900061bc8000830302540724121824205fe04e8be5266e05fa00ac01500a2150a0bfcb8f02fe2fac1178b0882ff02745f28011171e02745f289dd0906038c7d68379179905c60d880e481db1a0c0c2409d93ba03b4020848301c6027433a86e1171e445453340ed82e22d540bf818301da2c2421789dd0fb614743ec8bc503022f5a0c1c17f01da10bc84c87db0a3a2f1406d83332232100c1e0852a8303120c0718227171e3da47d686df179a1b2c885929916f105fe241812f01c6424c3a186750e8241e43ce89dc82e308dc076cbeb01da113433083b517be05c44ee40ed95ae03b45aa41798b46023a076cb8f17d6038c31c8483025e10bc07686df0d9605e4080820f14ce05fc75d89dc82ff120c03f807d110e221400382b503aa2c220bcc48301c618e433f417181c6120c2058a6720d244e2007c00f0705026e007809a82c3003c120415d801e12ba0a9c00f19b5000e0078002829f) (ReplayFast.packedGroup 6 0x38c0158591013a012440a86dd0d5a001c005805b01b5017e00380e30056164404e805e8093001c0158591013a038c100804908ee10d40bf805f84fa2d1c370876b0dba1ddc06c852880930804024827b0639012600580e3000e08040158591013a3da4370876b10f211e42c7817d0dba1ab40d640078016048421a80db0b1e05f407184f709ea00ac2c8809d035e027c05089bf13ae4b641cc805f0f1e1b6c020807f000e0f84368804913a619ac049811d0e76107489089b5031e007a050c02b0b220274090809f086a06bc08e80a11712050c075805e814302840908435023a00ac2c8809d013e06bc0719139081e00dc88483e1170a2ddc96c80ed0dc502860908435011e04740158591013a027c0d7800b01b60d8c07184f7036202841ac835b006e0dac6d680b12272102c5c38b4f25b20e6402f86df1d56040411086cb236e121477b40b1805616445c48bd90286037495140a1824210d48a680b101422e22058c121023a00ac2c8809d013e038c89c840b170e028609084350056164404e809f035e038c96c805f04f603aa04fc4350b2211dc100831d0f1e102c26484810b9200dc889409d8362059400940898016138c793406588de3322016c2b703221562015c02d047200ac0cb8290809f32dc2bd8d2e8057013c0bb8065098200b4015830502e616c41e1802880cb01c4027c04f005a254c4588004809f00b40018079005a00ac00592af053e00340ba84951142039404f91f90b1e0302016c02b01ca01940168089086a02c402780a1013a47e405b829e814310d4050404f811210d4072800b009e019405880b301ca022421a802b013a47e459f80b708b6488c20d8004816f02c403280e5011210d404e806c8167002c0a240b181ca00ac0328089086a05d4050802d00ee02be0e08034814717b42a0843502ba0fac2f6847d07b90286005804e80ef01dc03c4089805a0194015808902ea02ec148807681130394032808901ae04d4015809d005a002c06d858f23f202ec148809f860e3b9a04ec00b02f602b40ae4089805a0194015800b0226042c06180c5000a0a4404483c302f603cc58f4089853e17e4957408384ea001203bc30b014901be05292af040a00f2016c02d000901b60bc80da801f0ebc30686ab001d0196032828901ca002c036858f0132036a036c10f03821572033c36701110196038800502ee1304015802d098e0c14773402d873e0a044e5402b805a01940158379086a1b0c09091a71de500ae0428065005605dc07281b1005a10d40bf812101c60d2c033827d04022e0c07d86c080cf002c7b080a51f2a131c235815920310196016825f266e039401684350242038c00583ff171a03ec09e874b0dba2f2c356805b80ce163a015c02d013201b4006805b005a10d4090800b00ca3d847fb80791f2a00ac819406580ca00b2036c00b02f6016e016843502ea016c0b980ba80b7016c1ff802d086a05fc09080e3171a03ec13e813d0e961b745e586ad01ea019e0be81ac80b700b421a804101ca06c48d3829100b5014e005895f00ba0782016c02d00a615b40bf81210aaa469c07181af00320e1c3c940198032038a029c05302e605dc2d8802c80bb03940d8848902b5014e016805301ca00bc0d8857d00b7002c4a980a500f204847b08f950962040c6644053801600340ba8147024205fc1488527234e01e48198f611f2a00ae01591d0808700dc884402d81c6002c5f183ff029600b402189db1bea10542e48bc32312014c0bd84a5086e1fac5e5818122160672029c9db01c618e41ff8227000a2e3410180ff2549013e2c780da80870ffc5f180e3008203945c681b102ca0e62016cbe307fe04bc07190d922da2e340b2878e803326fc0958b8880170064005816b01f205a4027806e8053031c7734019837e0392005c043001a05ac0b4809b0086002c0b5816908ea0a0a005c1690b2a010c00680e502d606fc00c800b0d85006606481df0612249c0528fc10342494a005c0430b2a05ac07281bf00a60d2c06488c7001a3db40ef811101f2013c92083d50eda002c01686e90de6198c34c805b003201740148f5700ce365a02ec0c9001a3db40ef876d0de61a64374866307aa00b400592410046175c036805d005300a4485406d801a3d84974802983de122c3e64019809e010c006816b01ca06fc2ca88c701923db40ef834b24820f54005876d0dd2198c2e18029005a01fc0298023036217a400c85d700ba33ec7bc8f3909b648040c680e1035e0a4a02ec927079e10f465681af19a5006607281bf008616540b580c9001a3db40ef834b07aa00b446385e90032013c088924100161db4374866300b6170c0d880f900ba0f3c656806786c6432c311806c80bb3de479c84db031a08ec43e405b86962b5c07180fb12a604840bf86c120d240949168fb280a70d2c0b580e5037e010c2ca80c9001a3db40ef843507160de425f845307aa0484834883e808716540b4804301ca06fc0b1816b02da044407c804f0d8616c40ef88c701920c1c56b8efb091a019a021c6c306be02c40b680e5037e058c098804f08fe0a4402185511119013e0b580530e4e0d6c0b6895f009e0d64658834b02ce0a5402d870d078e1684160405b9962257c22e8dcd0de619bc14a8c530e9d014e02d80530132025a029c05302d61c9c361836300ba))) (q (q (ReplayFast.packedGroup 6 0x8478f8279004a16147594025803238ba010c049020e001400c81ff00f2029401084e3007a01da010c019000a07fc03c80210092029429b805b0d2217ec34a87650876084c2c98f948037001c0b480e5167e010c3ac4007800201242d8801902f6002c072811101f206c429181e903ca20747268537047600fc02b802100b61a3c34a85c30eca061c7d48fa31f4e3e942cb91628003006c072800100160094006800702ea12f426283c50bfa14ec3cf401b804a0034003817502da006a012c0e5000e00dc02c802500020bdc24585bd003201ba012c0590916016401b816901ca001c00c85bd03ca07a422b854f219e10a412781c70d121b5c91f813300490166119803781ca001c00c817b0016057c002848b006d010600c903f1cf216147cc40258032088a00dc005003600940cf8019029a1a5c02081f903fe00cc7c78d5f07f50106378866d00f2349c1838c411f2d00de02c923f00370bac725901a802f02442144007800e122c1064007846600dc006820d006e003400b816d0082001c02e40178f5e0f12003c4c5097a0254144829103c610d400d801726a6046c305800680bb183c01b4041806e010400c80f303d60914307810d1b0e186c8d64037808200640bd8073006e0c84866805d014e122c276815f042e086408b83c107b20ce470a81d680bb0174106403780be006401b817a80bf016400c817b0016010491f805d003205ec0058ad71ffe3ff42cb8a6480bb0064088817a80b3001400c846d03fa34da020c04100b21da400683c480b305b48834041803205ec2d880378222122a014c0191dfa38842e08ea8803301540388173000a0104014803f03f20064263402982d60334068805101ca055c04284cf06c100660a78290802b071c072400f802a017401b801500ba003c027800d05ee0124148819f0d860d2c00591f9015203246c181de802b005402e800f009e025c1a5800b01ca06c400c8175052219741ae84c119921a7c3788dcd027200a200cc2f700160514148806e802b018c02e800f009e002c07281b1002a094c1468cf31de601e4189830d00323b9a00ac01502ea018c033804f06ee0174034910923960efc2134015801603942c78191009e018c1bb806700ba003c0598f0300d2039c00a8a05042a419c2e94015801e013c02e837701663c0c02f806708e601640748bb1002a2e5a034c00f071211cc0748f1880cf013c665800f009e0ddc033857506ee0204243808680cf003c03d80e90212022a031cccb009d017602a804e801f013c02a8069001e013c17b807d00ba05d4033806280ff0d8404b4067800a2cfc0f840638092019a02ec00b105e014c0028b3f269e018c03f8a2300ba3a1a03fc00501ca06c4005814900fe0614759407f8016165c0fb805d1d45018e78f8e9b03ee3b42029c45d00c6257c2cb805280fb003c68880e500160eba037c00b04f20d7432e806f02ea20bc26080778b2e0172037c00b0cba0d740bd8049095200a2034c48d001f003402782f7001601a4037807701ca05cc0d8807d052a02bc007407d8bd617b438f4077801a013c005856080df0034037804e80d30034027806900df015401b4069801a013c0348281000901a6005865d09820bdc74780e5036201541ae80210309019e005806303c211742548cb080cb007c2d282e70c25012618c816d02ea019c03283c302ee183c233815d000610d43078005021a426409a8049051e1622033c35f05c5019624a816080c301840fc81fb1ede0c1c720406180f20c1c31381fd203500ae001802a80bf4ae409d81f5175d016e083814c80230044047404f80020392015c2f700560f0c0028049000a10d44c88076809305d4079821b163d00ae17b83c3091a023c06d835902a60b342b280fd017604cc1858ef0803302940328088801f257c22e818503c1001e0d980968003006400780070002012401581731c560c1c77e83c31e3e09840028e9b03ee017a015c001001e0064024817304c2070c01580070b220c2c2cb86891c5e08cc05d82890bd6064405140498032003c000800b02f60104033802b001e00642b580070b42012477e805b009e048c02fcb3f1da1016e00c800f0aa5013e01585a11d35012601585a10b360f0c78f4019801e00ac0ba800d0032018c2cd88ba8033001c015859101e610dc00c81c1001a05dc0ba8001000a0eb4183804f015a346c0ae40438c1a18543a6400f8002002c0074037801616f40bd4007800e05cc015803700e20762003c0370002010c95780070391010e000803700864c9c02d4043806e000402181730092016e01e84c08093010c0b9803700020124052806f00c201a2024c04302e600dc00080490392002c670835f0b1e0212024c04302e600dc00081a7008e33840348926808700dc01583a1109500de0158175001a00dc2b1859b04f100de000817723f2248c06483070462077a00cc1c30016091424b819c800f069c02340018002020c0008049000e06c48348435011e0d2c06d8363171200ac07186330b2202fc18789bf047600645c380dd23f6102c39f874104da218470287f50e5e1ab4300850b00fa0fdc0558194803310d40214001809200ac071805b000210d45c489bf2272102c5c38037229a0412000c05b02fe00640bf800700b6012407d80e3137e1b0400a80011705016e02f817f086a) (ReplayFast.packedGroup 5 0x148c21a82830012029c0f480190aa100260008e8c800f05cc0008009000e00ac02340078012001c00280111eda001c0b4811d0002189c03c8023002d004600080451676326a004c00702d216f404c8009003a0044036836101b60db419a86128013002401a401d878605a41488d110eb20392003c173000d005e00080250c4d002604880e4800f16f40048007091a10d406980cf003a0c840b480170ad215c408a81190c4a007c03282e109ca01fa004c007001100760038005167600044c88044800f001c1488435002e045442c801d0ad215c408c401d852210d4003801710b2045468880f6802f10a400b801c800f0f0c0b48291086a344418682c9027203c42b280070851009603c8f2701be0b12004c16905ee039409981b1001100761908371003a01fa004c0010c4e01e40118008804300047b08f2f027e3d6200cc35f0031006e0008e8e8033371407840098002029403c81851e4d000600480050002006c00c8039001a009200cc0050012006c00c8021004e00340a280b3022200a440e8ee08043000400c91f90505006e0108009000a000400c84a508d605ec005801b006233bc18580e50d1e06c429185c3006e07e40f7833b1fae06247cd4037803200dc0f9811e806f00c40008fc71f9a1b241a98e3e8063006403c81f90065006e0048019094a006a014c8110521009e00081f0804b02940fc81f31f9500860048005000200841e180388043002400c8049003700040728523050500262de800902d205d400280010032006c010807903e6386a010c0050002008405281f31da1008600c8ad30616008401284e28043001418580010b823a8c0f98ea6803700240b481750042006c00c80e5015e117200dc0190b5e006c8728028804305d40b480090042009c07280af12bd009e2a9801b0d9200a2010c17502d2002400d801915a600840728025015e0782010c175001200645698f6d029a1a5c378876702ea00240b4801b005100261e185bd02ea002408381690032008402782f70642014c013834b0572482c046803100ee06e2013c04f05ee00645698107000a009c7178f010586037c759402780322b4c00081f71d9a3b442cb84691d4500860ba800902d2006c91f8005000201040fb8ecc8037006434440098b7a001400d8175020e05a4000801900123bc401383bb0616170403b8278803700040ff803a801305a4072800101a60a4414488670b964ccc08a8c890e3d001e0358612800300041e180010092006400d802102f604440038005003246a458f84570a9e002484c825a804b05c40c240218b7a001e00383c30001001e00d800702d208cc000804903d2)) (q (ReplayFast.packedGroup 4 0x5b40cf810d001213142668001001e030c10e8075006e0f2a007ca3b0762003c45288a28013001c0018177001a00140248009091a013c05a801504b2000c079800702ee013484c816d0092097c0088a6104ce1f7c2128a5e802300140118a3b00222cfc85e4009809e00240264015800e000c0bb810d02da003426188a1002a006c4a9863f005a0a2200dc007000605dc027804d001a001402480098522009401340038006001c1f4800900aa00140bd809b0016044400d8a3b00622644856804a80370154003817b001605c404d800905ee204401780bb0036005c29780208007001c019804f02e200140bd809b022203e40018a3b0052023c06d801f06960cd41b184d70039000e027804d1022000c01c8026806701440b580cd01a200ec06d402b8b62204414880d4804f013c5248a61227605fa003c175000d0096030802380660c1c01a400185ee06640158035004e00046c1401980f2006400b84a9004900860118020805b00b40724001800234ca009c01301c900ee0ab80e48073000402340378322039201ac0011e8d00c60008f44805700047a8402980023cb2013c0011e4900960008f26803b00047a4401980023d8a00bc0010c4d002602a8008802304340728283038e0cc40f44009800e05ec00580e502be0a44408881d038a) (q (ReplayFast.packedGroup 1 0x264414880070006086c0bd803100164cdc51d4003800a000421a899105220294003842f00aa00c400b802b060a004a000c005000e000c024800d02ee) (ReplayFast.packedGroup 0 0x5000210d44c88291000600340bb816d0031000e0028001086a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28778 : (runProg 6 (evenMask 217) (s28778,get4 s28778 0) p28778).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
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
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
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
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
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
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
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
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h6 h44 h74 h76 h82 h84 h86 h88 h96 h104 h106 h110 h118
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u76 (R u74 Z489 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z498 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z500 74) 76) 106)
  have u90 := (R u106 (R u76 (R u74 Z501 74) 76) 106)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28778 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4292 u86 86),Z7657,(R u1 Z3 1)⟩,⟨(R Z1311 u10 10),(R Z5189 u78 78),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R Z2344 u110 110),Z5809,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3238 63),(R (R Z6696 u110 110) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4582,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1517,(R Z5406 u86 86),Z1517,Z1517⟩,⟨Z2594,(R (R Z6036 u6 6) u82 82),Z2594,Z2594⟩,⟨Z3455,Z6860,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z735 15),Z4804,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u44 Z1827 44),(R Z5546 u90 90),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2776,(R (R Z6228 u82 82) u118 118),Z2776,Z2776⟩,⟨Z3661,(R Z7000 u6 6),Z3661,Z3661⟩⟩,⟨⟨Z1026,(R (R Z5086 u78 78) u86 86),Z1026,Z1026⟩,⟨(R u104 Z2062 104),(R Z5708 u96 96),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z3050 127),Z6492,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3861,(R Z7291 u82 82),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4358,(R Z7703 u118 118),(R u1 Z38 1)⟩,⟨Z1390,(R (R Z5331 u86 86) u90 90),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5859,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3260 127),(R Z6721 u6 6),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4680,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5429 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),(R Z6070 u6 6),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3517,(R Z6917 u6 6),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z754 79),Z4834,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1868 u108 108),(R Z5565 u90 90),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u127 Z2852 127),Z6272,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3703,(R (R Z7036 u6 6) u118 118),Z3703,Z3703⟩⟩,⟨⟨Z1081,(R (R Z5112 u78 78) u90 90),Z1081,Z1081⟩,⟨(R u104 Z2078 104),(R Z5730 u96 96),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u44 Z3091 44),Z6547,(R u44 Z3091 44),(R u44 Z3091 44)⟩,⟨(R Z3903 u78 78),Z7423,(R Z3903 u78 78),(R Z3903 u78 78)⟩⟩⟩,⟨⟨⟨Z141,Z4468,(R Z7768 u118 118),Z141⟩,⟨Z1470,(R Z5354 u86 86),Z1470,Z1470⟩,⟨(R u49 Z2518 49),(R Z5962 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3292 127),(R Z6763 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4724,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1734 u42 42),Z5477,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2687,(R Z6099 u6 6),Z2687,Z2687⟩,⟨Z3560,(R (R Z6942 u6 6) u110 110),Z3560,Z3560⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4864,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1918,Z5589,Z1918,Z1918⟩,⟨(R u113 Z2940 113),(R Z6336 u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3759,(R (R Z7223 u82 82) u110 110),Z3759,Z3759⟩⟩,⟨⟨(R u88 Z1158 88),(R (R Z5139 u78 78) u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 (R u74 Z2172 74) 106),Z5758,(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨(R u63 Z3140 63),Z6578,(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨Z4042,(R Z7486 u118 118),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4532 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1501,(R Z5378 u86 86),Z1501,Z1501⟩,⟨(R u113 Z2540 113),Z6000,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3335,(R Z6827 u118 118),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z634 15),(R Z4767 u78 78),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1798,(R (R Z5521 u90 90) u96 96),Z1798,Z1798⟩,⟨(R u113 Z2743 113),(R Z6200 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3617,(R Z6979 u6 6),Z3617,Z3617⟩⟩,⟨⟨(R u84 Z949 84),Z4897,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5643,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R Z2990 u42 42),Z6446,(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3813,(R (R Z7246 u82 82) u118 118),Z3813,Z3813⟩⟩,⟨⟨Z1260,(R Z5159 u78 78),Z1260,Z1260⟩,⟨(R u44 Z2248 44),Z5783,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3196,Z6618,Z3196,Z3196⟩,⟨(R Z4176 u78 78),Z7611,(R Z4176 u78 78),(R Z4176 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4302 u86 86),(R Z7684 u110 110),(R u1 Z7 1)⟩,⟨Z1349,(R Z5314 u86 86),Z1349,Z1349⟩,⟨Z2351,Z5813,Z2351,Z2351⟩,⟨(R u127 Z3248 127),(R Z6703 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4588,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96),(R Z5410 u86 86),(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96),(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2598 49),(R Z6044 u6 6),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3462,(R (R Z6902 u6 6) u82 82),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z742 79),(R Z4813 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1834,(R Z5550 u90 90),Z1834,Z1834⟩,⟨Z2806,Z6236,Z2806,Z2806⟩,⟨Z3668,(R (R Z7012 u6 6) u110 110),Z3668,Z3668⟩⟩,⟨⟨Z1046,(R Z5093 u78 78),Z1046,Z1046⟩,⟨(R u104 Z2066 104),(R Z5713 u96 96),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3061 127),Z6500,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3870,Z7321,Z3870,Z3870⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4408 u90 90),(R Z7727 u110 110),(R u1 Z90 1)⟩,⟨Z1395,(R (R Z5336 u86 86) u90 90),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5864,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3264,(R (R Z6727 u6 6) u110 110),Z3264,Z3264⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4694,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1630 u24 24),(R Z5460 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2658,(R Z6079 u6 6),Z2658,Z2658⟩,⟨Z3524,(R Z6922 u6 6),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z761 15),Z4845,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1892,(R Z5575 u90 90),Z1892,Z1892⟩,⟨(R (R Z2882 u24 24) u40 40),Z6284,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3725,(R Z7178 u82 82),Z3725,Z3725⟩⟩,⟨⟨(R (R Z1097 u6 6) u24 24),(R Z5118 u78 78),(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,⟨(R u104 Z2082 104),(R Z5743 u96 96),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z3112,Z6558,Z3112,Z3112⟩,⟨Z3990,Z7433,Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4492,Z7805,(R (R Z165 u12 12) u20 20)⟩,⟨Z1480,(R (R Z5363 u86 86) u96 96),Z1480,Z1480⟩,⟨(R u113 Z2527 113),Z5970,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3298 127),Z6784,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4732,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u106 Z1749 106),Z5486,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u84 Z2691 84),(R Z6174 u82 82),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3572,(R Z6959 u6 6),Z3572,Z3572⟩⟩,⟨⟨Z881,Z4868,Z881,Z881⟩,⟨Z1923,(R Z5605 u96 96),Z1923,Z1923⟩,⟨(R u113 Z2952 113),Z6402,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3764,(R Z7230 u82 82),Z3764,Z3764⟩⟩,⟨⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5144 u78 78) u96 96),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u44 Z2191 44),Z5765,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3153 127),Z6590,(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨(R Z4130 u78 78),(R Z7574 u110 110),(R Z4130 u78 78),(R Z4130 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4540 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1505,(R Z5382 u86 86),Z1505,Z1505⟩,⟨(R u49 Z2544 49),(R Z6016 u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3352,Z6831,Z3352,Z3352⟩⟩,⟨⟨(R (R Z669 u73 73) u78 78),(R (R Z4788 u86 86) u96 96),(R (R Z669 u73 73) u78 78),(R (R Z669 u73 73) u78 78)⟩,⟨Z1808,(R (R Z5532 u90 90) u96 96),Z1808,Z1808⟩,⟨Z2755,(R Z6210 u82 82),Z2755,Z2755⟩,⟨Z3632,(R Z6983 u6 6),Z3632,Z3632⟩⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5073 u78 78) u86 86),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2002 u40 40),Z5652,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u106 Z2997 106),Z6456,(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3827,(R (R Z7253 u82 82) u110 110),Z3827,Z3827⟩⟩,⟨⟨(R (R Z1285 u73 73) u90 90),(R Z5163 u78 78),(R (R Z1285 u73 73) u90 90),(R (R Z1285 u73 73) u90 90)⟩,⟨(R u44 (R (R Z2264 u12 12) u42 42) 44),Z5787,(R u44 (R (R Z2264 u12 12) u42 42) 44),(R u44 (R (R Z2264 u12 12) u42 42) 44)⟩,⟨Z3201,(R Z6624 u118 118),Z3201,Z3201⟩,⟨(R Z4188 u78 78),Z7631,(R Z4188 u78 78),(R Z4188 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4314 u90 90),Z7688,(R u1 Z15 1)⟩,⟨Z1366,(R Z5319 u86 86),Z1366,Z1366⟩,⟨Z2358,Z5824,Z2358,Z2358⟩,⟨(R u127 Z3252 127),Z6708,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4630,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96),(R Z5414 u86 86),(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96),(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2621 113),(R Z6054 u6 6),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3489,(R (R Z6907 u6 6) u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z746 79),(R Z4817 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1848,(R Z5556 u90 90),Z1848,Z1848⟩,⟨(R u63 Z2826 63),Z6248,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3680,(R (R Z7023 u6 6) u110 110),Z3680,Z3680⟩⟩,⟨⟨Z1064,(R (R Z5103 u78 78) u90 90),Z1064,Z1064⟩,⟨(R u104 Z2070 104),(R Z5717 u96 96),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3071,(R Z6526 u118 118),Z3071,Z3071⟩,⟨Z3878,Z7343,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4419 u90 90),Z7731,(R u65 Z117 65)⟩,⟨(R (R Z1419 u12 12) u20 20),(R (R Z5341 u86 86) u96 96),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R u44 Z2467 44),Z5869,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u63 Z3268 63),(R Z6749 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4706,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5465,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2671 u20 20),(R (R Z6088 u6 6) u110 110),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3536,(R (R Z6930 u6 6) u118 118),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z768 15),(R Z4854 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1897,(R Z5579 u90 90),Z1897,Z1897⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6290,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3735,(R Z7192 u82 82),Z3735,Z3735⟩⟩,⟨⟨Z1129,(R Z5126 u78 78),Z1129,Z1129⟩,⟨(R Z2107 u42 42),(R Z5749 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3121 u108 108),(R Z6563 u118 118),(R Z3121 u108 108),(R Z3121 u108 108)⟩,⟨(R Z4008 u96 96),Z7441,(R Z4008 u96 96),(R Z4008 u96 96)⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z4510,(R Z7850 u110 110),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1491,(R (R Z5368 u86 86) u96 96),Z1491,Z1491⟩,⟨(R u113 Z2531 113),Z5986,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3319,Z6807,Z3319,Z3319⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),(R (R Z4757 u78 78) u96 96),(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨Z1765,Z5505,Z1765,Z1765⟩,⟨Z2700,(R Z6186 u82 82),Z2700,Z2700⟩,⟨Z3589,(R Z6968 u6 6),Z3589,Z3589⟩⟩,⟨⟨Z889,Z4875,Z889,Z889⟩,⟨Z1932,Z5613,Z1932,Z1932⟩,⟨(R u113 Z2958 113),Z6411,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3771,(R (R Z7236 u82 82) u118 118),Z3771,Z3771⟩⟩,⟨⟨Z1235,(R Z5149 u78 78),Z1235,Z1235⟩,⟨Z2229,Z5775,Z2229,Z2229⟩,⟨(R u127 Z3164 127),(R Z6596 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨(R (R Z4148 u78 78) u96 96),Z7578,(R (R Z4148 u78 78) u96 96),(R (R Z4148 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u78 78) u86 86),(R Z4548 u96 96),(R (R (R Z294 u66 66) u78 78) u86 86),(R (R (R Z294 u66 66) u78 78) u86 86)⟩,⟨Z1509,(R Z5387 u86 86),Z1509,Z1509⟩,⟨(R u49 Z2548 49),(R Z6022 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3392,Z6838,Z3392,Z3392⟩⟩,⟨⟨(R Z695 u6 6),(R Z4793 u86 86),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1814,(R (R Z5537 u90 90) u96 96),Z1814,Z1814⟩,⟨Z2766,(R (R Z6219 u82 82) u110 110),Z2766,Z2766⟩,⟨Z3639,(R Z6989 u6 6),Z3639,Z3639⟩⟩,⟨⟨(R u84 Z1006 84),(R (R (R Z5077 u78 78) u86 86) u96 96),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 Z2010 104),(R Z5661 u96 96),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u106 Z3008 106),(R Z6480 u110 110),(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨Z3832,(R (R Z7261 u82 82) u110 110),Z3832,Z3832⟩⟩,⟨⟨Z1292,(R Z5181 u78 78),Z1292,Z1292⟩,⟨Z2312,Z5792,Z2312,Z2312⟩,⟨(R Z3225 u118 118),Z6662,(R Z3225 u118 118),(R Z3225 u118 118)⟩,⟨(R Z4266 u86 86),Z7637,(R Z4266 u86 86),(R Z4266 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4338,(R Z7695 u118 118),(R u65 Z27 65)⟩,⟨Z1382,(R (R Z5327 u86 86) u90 90),Z1382,Z1382⟩,⟨Z2368,Z5855,Z2368,Z2368⟩,⟨(R u127 Z3256 127),(R Z6716 u6 6),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z353,Z4646,Z353,Z353⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5419 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),(R Z6064 u6 6),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3496,(R (R (R Z6913 u6 6) u82 82) u110 110),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z750 79),(R Z4823 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z1856 104),(R Z5561 u90 90),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u127 Z2846 127),Z6256,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3688,(R (R (R Z7032 u6 6) u110 110) u118 118),Z3688,Z3688⟩⟩,⟨⟨(R Z1071 u86 86),(R (R Z5107 u78 78) u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2074 104),(R Z5722 u96 96),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3086,Z6534,Z3086,Z3086⟩,⟨Z3882,Z7361,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4454,Z7740,(R u65 Z128 65)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5349 u86 86),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u49 Z2510 49),(R Z5887 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3272 63),(R Z6754 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4714,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5470,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2681,(R (R Z6094 u6 6) u118 118),Z2681,Z2681⟩,⟨Z3543,(R Z6935 u6 6),Z3543,Z3543⟩⟩,⟨⟨Z811,Z4859,Z811,Z811⟩,⟨Z1906,(R Z5583 u90 90),Z1906,Z1906⟩,⟨(R u49 Z2920 49),Z6310,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3745,(R (R Z7200 u82 82) u118 118),Z3745,Z3745⟩⟩,⟨⟨(R Z1151 u24 24),(R Z5134 u78 78),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2115 106),Z5753,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3127 63),Z6568,(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨Z4026,Z7450,Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4518 u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1496,(R (R Z5372 u86 86) u96 96),Z1496,Z1496⟩,⟨(R u113 Z2535 113),Z5994,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3325,Z6819,Z3325,Z3325⟩⟩,⟨⟨Z618,(R Z4762 u78 78),Z618,Z618⟩,⟨Z1788,(R Z5513 u90 90),Z1788,Z1788⟩,⟨(R u49 Z2718 49),(R Z6194 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3613,(R Z6972 u6 6),Z3613,Z3613⟩⟩,⟨⟨(R Z938 u20 20),Z4890,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z1951 104),Z5621,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2986 u42 42),Z6438,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3794,(R Z7240 u82 82),Z3794,Z3794⟩⟩,⟨⟨Z1242,(R Z5154 u78 78),Z1242,Z1242⟩,⟨(R Z2238 u108 108),Z5779,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3182,Z6607,Z3182,Z3182⟩,⟨(R Z4168 u78 78),Z7587,(R Z4168 u78 78),(R Z4168 u78 78)⟩⟩⟩,⟨⟨⟨(R (R (R Z299 u66 66) u78 78) u86 86),Z4568,(R (R (R Z299 u66 66) u78 78) u86 86),(R (R (R Z299 u66 66) u78 78) u86 86)⟩,⟨Z1513,(R Z5395 u86 86),Z1513,Z1513⟩,⟨(R u113 Z2569 113),Z6027,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3399,Z6847,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z728 15),(R Z4797 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u44 Z1820 44),(R (R Z5541 u90 90) u96 96),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2771,(R Z6224 u82 82),Z2771,Z2771⟩,⟨Z3645,(R Z6993 u6 6),Z3645,Z3645⟩⟩,⟨⟨(R u84 Z1016 84),(R (R Z5082 u78 78) u86 86),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u104 Z2058 104),Z5671,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u63 Z3025 63),(R Z6486 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3848,(R (R Z7270 u82 82) u118 118),Z3848,Z3848⟩⟩,⟨⟨Z1299,(R Z5185 u78 78),Z1299,Z1299⟩,⟨Z2338,Z5805,Z2338,Z2338⟩,⟨(R (R Z3229 u110 110) u118 118),(R Z6668 u118 118),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩,⟨(R Z4276 u86 86),Z7642,(R Z4276 u86 86),(R Z4276 u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4294 u86 86),Z7664,(R u1 Z4 1)⟩,⟨(R Z1314 u10 10),(R Z5191 u78 78),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨(R Z2345 u110 110),Z5810,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3241 63),(R Z6699 u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4584,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1518,(R Z5407 u86 86),Z1518,Z1518⟩,⟨(R u49 Z2595 49),(R Z6039 u6 6),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3456,(R Z6881 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z738 15),Z4808,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1828,(R Z5547 u90 90),Z1828,Z1828⟩,⟨Z2777,(R Z6230 u82 82),Z2777,Z2777⟩,⟨Z3663,(R (R Z7005 u6 6) u110 110),Z3663,Z3663⟩⟩,⟨⟨Z1027,(R (R Z5087 u78 78) u86 86),Z1027,Z1027⟩,⟨(R u104 Z2063 104),(R Z5709 u96 96),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z3051 127),Z6494,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3864,(R (R Z7292 u82 82) u118 118),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4378 u90 90) u96 96),(R Z7708 u110 110),(R u1 Z39 1)⟩,⟨Z1392,(R (R Z5332 u86 86) u90 90),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5860,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3261 127),(R Z6722 u6 6),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),Z4686,(R (R (R Z379 u6 6) u24 24) u40 40),(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨(R Z1627 u24 24),(R Z5454 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2645,(R Z6071 u6 6),Z2645,Z2645⟩,⟨Z3519,(R Z6919 u6 6),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z755 79),Z4836,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1871,(R Z5572 u90 90),Z1871,Z1871⟩,⟨Z2855,(R Z6278 u110 110),Z2855,Z2855⟩,⟨Z3704,(R Z7173 u82 82),Z3704,Z3704⟩⟩,⟨⟨Z1083,(R (R Z5113 u78 78) u90 90),Z1083,Z1083⟩,⟨(R u104 Z2079 104),(R Z5731 u96 96),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3093,Z6548,Z3093,Z3093⟩,⟨(R Z3911 u86 86),(R Z7430 u110 110),(R Z3911 u86 86),(R Z3911 u86 86)⟩⟩⟩,⟨⟨⟨Z154,(R Z4470 u96 96),(R Z7793 u110 110),Z154⟩,⟨Z1471,(R Z5359 u86 86),Z1471,Z1471⟩,⟨(R u49 Z2524 49),(R Z5963 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3293 127),Z6781,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4726,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1735,Z5479,Z1735,Z1735⟩,⟨(R u84 Z2688 84),(R Z6100 u6 6),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3561,(R Z6943 u6 6),Z3561,Z3561⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4865,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1919,(R Z5598 u96 96),Z1919,Z1919⟩,⟨(R u113 Z2943 113),Z6338,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3761,(R Z7226 u82 82),Z3761,Z3761⟩⟩,⟨⟨(R u88 Z1159 88),(R (R Z5140 u78 78) u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 (R u74 Z2182 74) 106),Z5759,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨Z3149,Z6579,Z3149,Z3149⟩,⟨Z4046,Z7487,Z4046,Z4046⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4534 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1502,(R Z5379 u86 86),Z1502,Z1502⟩,⟨Z2541,Z6007,Z2541,Z2541⟩,⟨Z3339,Z6828,Z3339,Z3339⟩⟩,⟨⟨(R u79 Z658 79),(R Z4784 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1799,(R Z5526 u90 90),Z1799,Z1799⟩,⟨(R u113 Z2744 113),(R Z6202 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3618,(R (R Z6980 u6 6) u118 118),Z3618,Z3618⟩⟩,⟨⟨(R u84 Z950 84),Z4899,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1977,Z5648,Z1977,Z1977⟩,⟨(R Z2991 u42 42),Z6448,(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z3817,(R Z7247 u82 82),Z3817,Z3817⟩⟩,⟨⟨Z1274,(R Z5160 u78 78),Z1274,Z1274⟩,⟨(R u44 Z2250 44),Z5784,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3197,Z6620,Z3197,Z3197⟩,⟨(R Z4178 u78 78),Z7622,(R Z4178 u78 78),(R Z4178 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4306 u86 86),(R Z7685 u118 118),(R u1 Z8 1)⟩,⟨Z1355,(R (R Z5316 u86 86) u96 96),Z1355,Z1355⟩,⟨Z2352,Z5815,Z2352,Z2352⟩,⟨(R u127 Z3249 127),(R Z6704 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4590,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z5411 u86 86),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u49 Z2607 49),(R Z6050 u6 6),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3464,(R (R Z6904 u6 6) u82 82),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z743 79),(R Z4814 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u44 Z1838 44),(R Z5553 u90 90),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u63 Z2808 63),Z6242,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3670,(R Z7013 u6 6),Z3670,Z3670⟩⟩,⟨⟨Z1048,(R Z5097 u78 78),Z1048,Z1048⟩,⟨(R u104 Z2067 104),(R Z5714 u96 96),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u127 Z3062 127),(R Z6518 u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3873,Z7331,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4410 u90 90),(R (R Z7728 u110 110) u118 118),(R u1 Z91 1)⟩,⟨Z1398,(R (R Z5337 u86 86) u90 90),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5865,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3265 63),(R Z6728 u6 6),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4696,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1631 u24 24),(R Z5462 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2664,(R Z6080 u6 6),Z2664,Z2664⟩,⟨Z3525,(R Z6923 u6 6),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z762 15),(R Z4849 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1893,(R Z5576 u90 90),Z1893,Z1893⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6286 u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3726,(R (R Z7186 u82 82) u118 118),Z3726,Z3726⟩⟩,⟨⟨(R (R Z1099 u6 6) u24 24),(R Z5121 u78 78),(R (R Z1099 u6 6) u24 24),(R (R Z1099 u6 6) u24 24)⟩,⟨Z2083,(R Z5746 u96 96),Z2083,Z2083⟩,⟨(R Z3118 u108 108),Z6559,(R Z3118 u108 108),(R Z3118 u108 108)⟩,⟨(R Z3994 u90 90),Z7434,(R Z3994 u90 90),(R Z3994 u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4498,(R Z7812 u110 110),(R (R Z166 u12 12) u20 20)⟩,⟨Z1481,(R (R Z5364 u86 86) u96 96),Z1481,Z1481⟩,⟨(R u113 Z2528 113),Z5978,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3316 u96 96),Z6790,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4752 u78 78) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u106 Z1752 106),Z5487,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u84 Z2692 84),(R Z6176 u82 82),(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3575,(R Z6960 u6 6),Z3575,Z3575⟩⟩,⟨⟨(R Z886 u20 20),Z4871,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1924,(R Z5607 u96 96),Z1924,Z1924⟩,⟨(R u113 Z2953 113),Z6404,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3765,(R Z7232 u82 82),Z3765,Z3765⟩⟩,⟨⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5146 u78 78) u96 96),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u44 Z2192 44),Z5766,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3154 127),Z6592,(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨(R (R Z4134 u78 78) u90 90),Z7575,(R (R Z4134 u78 78) u90 90),(R (R Z4134 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4542 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1506,(R Z5384 u86 86),Z1506,Z1506⟩,⟨(R u49 Z2545 49),Z6018,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3355,(R Z6835 u110 110),Z3355,Z3355⟩⟩,⟨⟨(R (R Z692 u6 6) u10 10),(R Z4789 u86 86),(R (R Z692 u6 6) u10 10),(R (R Z692 u6 6) u10 10)⟩,⟨Z1809,(R (R Z5533 u90 90) u96 96),Z1809,Z1809⟩,⟨Z2757,(R Z6211 u82 82),Z2757,Z2757⟩,⟨Z3633,(R Z6984 u6 6),Z3633,Z3633⟩⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R (R (R Z5074 u78 78) u86 86) u90 90),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z2004 104),(R Z5653 u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3002,Z6460,Z3002,Z3002⟩,⟨Z3829,(R Z7254 u82 82),Z3829,Z3829⟩⟩,⟨⟨(R (R Z1286 u73 73) u90 90),(R Z5164 u78 78),(R (R Z1286 u73 73) u90 90),(R (R Z1286 u73 73) u90 90)⟩,⟨(R u44 (R (R Z2266 u12 12) u42 42) 44),Z5788,(R u44 (R (R Z2266 u12 12) u42 42) 44),(R u44 (R (R Z2266 u12 12) u42 42) 44)⟩,⟨Z3210,Z6627,Z3210,Z3210⟩,⟨(R Z4254 u86 86),(R Z7632 u118 118),(R Z4254 u86 86),(R Z4254 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4326 u96 96),Z7689,(R u1 Z18 1)⟩,⟨Z1369,(R Z5323 u86 86),Z1369,Z1369⟩,⟨Z2362,Z5826,Z2362,Z2362⟩,⟨(R u127 Z3253 127),(R Z6711 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4634,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1553,(R Z5415 u86 86),Z1553,Z1553⟩,⟨(R u113 Z2622 113),(R Z6056 u6 6),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3491,(R (R Z6908 u6 6) u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z747 79),(R Z4820 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z1850 104),(R Z5557 u90 90),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2834 127),Z6250,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3682,(R Z7024 u6 6),Z3682,Z3682⟩⟩,⟨⟨Z1065,(R (R (R Z5104 u78 78) u90 90) u96 96),Z1065,Z1065⟩,⟨(R u104 Z2071 104),(R Z5719 u96 96),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u44 Z3079 44),(R Z6528 u118 118),(R u44 Z3079 44),(R u44 Z3079 44)⟩,⟨Z3879,(R Z7349 u110 110),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4420 u90 90),(R Z7732 u118 118),(R u65 Z118 65)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5342 u86 86),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R Z2478 u40 40),Z5870,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3269 63),(R Z6751 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u104 Z397 104),Z4708,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5467,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2672 u20 20),(R Z6090 u6 6),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3538,(R Z6931 u6 6),Z3538,Z3538⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4855 u96 96),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1899,(R Z5580 u90 90),Z1899,Z1899⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6292,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3739,(R Z7193 u82 82),Z3739,Z3739⟩⟩,⟨⟨Z1141,(R (R Z5127 u78 78) u96 96),Z1141,Z1141⟩,⟨(R Z2108 u42 42),(R Z5750 u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3122 u108 108),(R Z6564 u118 118),(R Z3122 u108 108),(R Z3122 u108 108)⟩,⟨Z4010,(R Z7442 u118 118),Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4512,(R Z7852 u118 118),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1493,(R (R Z5369 u86 86) u96 96),Z1493,Z1493⟩,⟨(R u113 Z2532 113),Z5990,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,Z6809,Z3320,Z3320⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),(R Z4758 u78 78),(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨Z1770,(R Z5509 u90 90),Z1770,Z1770⟩,⟨(R u49 Z2706 49),(R Z6188 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3591,(R (R Z6969 u6 6) u118 118),Z3591,Z3591⟩⟩,⟨⟨Z917,Z4878,Z917,Z917⟩,⟨Z1941,Z5615,Z1941,Z1941⟩,⟨Z2961,Z6412,Z2961,Z2961⟩,⟨Z3773,(R Z7237 u82 82),Z3773,Z3773⟩⟩,⟨⟨Z1236,(R Z5151 u78 78),Z1236,Z1236⟩,⟨Z2235,Z5776,Z2235,Z2235⟩,⟨(R u127 Z3165 127),Z6598,(R u127 Z3165 127),(R u127 Z3165 127)⟩,⟨(R Z4152 u78 78),(R Z7584 u110 110),(R Z4152 u78 78),(R Z4152 u78 78)⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u78 78),(R Z4550 u96 96),(R (R Z295 u66 66) u78 78),(R (R Z295 u66 66) u78 78)⟩,⟨Z1510,(R Z5388 u86 86),Z1510,Z1510⟩,⟨(R u49 Z2549 49),(R Z6023 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3393,Z6839,Z3393,Z3393⟩⟩,⟨⟨(R (R Z696 u6 6) u10 10),(R Z4794 u86 86),(R (R Z696 u6 6) u10 10),(R (R Z696 u6 6) u10 10)⟩,⟨Z1815,(R (R Z5538 u90 90) u96 96),Z1815,Z1815⟩,⟨Z2767,(R (R Z6220 u82 82) u110 110),Z2767,Z2767⟩,⟨Z3641,(R (R Z6990 u6 6) u118 118),Z3641,Z3641⟩⟩,⟨⟨(R u88 (R u84 Z1013 84) 88),(R (R Z5078 u78 78) u86 86),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2016,(R Z5662 u96 96),Z2016,Z2016⟩,⟨(R Z3013 u90 90),Z6482,(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3842,(R Z7262 u82 82),Z3842,Z3842⟩⟩,⟨⟨Z1293,(R Z5182 u78 78),Z1293,Z1293⟩,⟨Z2317,Z5802,Z2317,Z2317⟩,⟨(R Z3226 u110 110),Z6663,(R Z3226 u110 110),(R Z3226 u110 110)⟩,⟨(R (R Z4270 u86 86) u96 96),(R Z7639 u110 110),(R (R Z4270 u86 86) u96 96),(R (R Z4270 u86 86) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4350,Z7696,(R u65 Z29 65)⟩,⟨Z1383,(R (R Z5328 u86 86) u90 90),Z1383,Z1383⟩,⟨(R Z2369 u42 42),Z5856,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3257 127),(R Z6718 u6 6),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z4648,(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5420 u90 90) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),(R Z6066 u6 6),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3498,(R (R Z6914 u6 6) u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z751 79),(R Z4824 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z1857 104),(R Z5562 u90 90),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u127 Z2847 127),Z6260,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3697,(R (R Z7033 u6 6) u110 110),Z3697,Z3697⟩⟩,⟨⟨(R Z1072 u86 86),(R (R Z5109 u78 78) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2075 104),(R Z5723 u96 96),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u44 Z3087 44),Z6536,(R u44 Z3087 44),(R u44 Z3087 44)⟩,⟨Z3884,Z7412,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4456,Z7745,(R u65 Z129 65)⟩,⟨Z1447,(R Z5350 u86 86),Z1447,Z1447⟩,⟨(R u49 Z2511 49),(R Z5954 u6 6),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3273 63),(R Z6755 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4716,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5471,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u84 Z2682 84),(R (R Z6095 u6 6) u118 118),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3553,(R Z6936 u6 6),Z3553,Z3553⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4860,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1907,(R Z5584 u90 90),Z1907,Z1907⟩,⟨(R u49 Z2921 49),Z6311,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3746,(R Z7215 u82 82),Z3746,Z3746⟩⟩,⟨⟨(R Z1153 u24 24),(R Z5136 u78 78),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2135 u73 73),Z5755,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u63 Z3128 63),Z6570,(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨Z4030,(R Z7451 u118 118),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4520 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1497,(R Z5373 u86 86),Z1497,Z1497⟩,⟨(R u113 Z2536 113),Z5996,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3326,Z6820,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z621 15),(R Z4763 u78 78),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1789,(R Z5517 u90 90),Z1789,Z1789⟩,⟨(R u49 Z2719 49),(R Z6196 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3614,(R Z6974 u6 6),Z3614,Z3614⟩⟩,⟨⟨(R Z940 u20 20),Z4894,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1954 104),Z5623,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2987,Z6440,Z2987,Z2987⟩,⟨Z3799,(R Z7242 u82 82),Z3799,Z3799⟩⟩,⟨⟨Z1245,(R Z5155 u78 78),Z1245,Z1245⟩,⟨(R Z2240 u108 108),Z5780,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3188,Z6608,Z3188,Z3188⟩,⟨(R Z4170 u78 78),Z7596,(R Z4170 u78 78),(R Z4170 u78 78)⟩⟩⟩,⟨⟨⟨Z300,Z4574,Z300,Z300⟩,⟨Z1514,(R Z5396 u86 86),Z1514,Z1514⟩,⟨(R u113 Z2570 113),Z6028,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3451,Z6853,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z730 15),(R Z4798 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1821,(R Z5542 u90 90),Z1821,Z1821⟩,⟨Z2772,(R (R Z6225 u82 82) u118 118),Z2772,Z2772⟩,⟨Z3647,(R (R Z6997 u6 6) u110 110),Z3647,Z3647⟩⟩,⟨⟨(R u84 (R Z1020 u82 82) 84),(R (R Z5083 u78 78) u86 86),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u104 Z2059 104),Z5678,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u63 Z3037 63),(R Z6487 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3849,(R (R Z7287 u82 82) u110 110),Z3849,Z3849⟩⟩,⟨⟨Z1301,(R Z5186 u78 78),Z1301,Z1301⟩,⟨Z2339,Z5806,Z2339,Z2339⟩,⟨(R u63 Z3232 63),(R Z6690 u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩,⟨(R Z4278 u86 86),Z7643,(R Z4278 u86 86),(R Z4278 u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4298 u86 86),(R Z7682 u110 110),(R u1 Z5 1)⟩,⟨Z1341,(R Z5192 u78 78),Z1341,Z1341⟩,⟨Z2347,Z5811,Z2347,Z2347⟩,⟨(R u63 Z3244 63),(R Z6700 u110 110),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z314 15),Z4585,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1519,(R Z5408 u86 86),Z1519,Z1519⟩,⟨(R u49 Z2596 49),(R Z6040 u6 6),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3458,Z6882,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z739 15),Z4809,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u44 Z1832 44),(R Z5548 u90 90),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2778,(R Z6231 u82 82),Z2778,Z2778⟩,⟨Z3665,(R Z7006 u6 6),Z3665,Z3665⟩⟩,⟨⟨Z1038,(R (R Z5091 u78 78) u96 96),Z1038,Z1038⟩,⟨(R u104 Z2064 104),(R Z5711 u96 96),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z3056 127),Z6496,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3866,Z7296,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4400 u90 90),(R Z7710 u118 118),(R u1 Z45 1)⟩,⟨Z1393,(R (R Z5334 u86 86) u90 90),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5862,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3262 127),(R Z6723 u6 6),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4688,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1628 u24 24),(R Z5455 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2647,(R Z6072 u6 6),Z2647,Z2647⟩,⟨Z3521,(R Z6920 u6 6),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z757 79),(R Z4838 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1873,(R Z5573 u90 90),Z1873,Z1873⟩,⟨Z2859,(R Z6280 u110 110),Z2859,Z2859⟩,⟨Z3706,(R Z7176 u82 82),Z3706,Z3706⟩⟩,⟨⟨Z1085,(R (R Z5114 u78 78) u90 90),Z1085,Z1085⟩,⟨(R u104 Z2080 104),(R Z5739 u96 96),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3099,(R Z6555 u110 110),Z3099,Z3099⟩,⟨(R Z3978 u78 78),Z7431,(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4478,(R Z7794 u118 118),(R (R Z162 u12 12) u20 20)⟩,⟨Z1478,(R Z5361 u86 86),Z1478,Z1478⟩,⟨(R u113 Z2525 113),(R Z5964 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3295 127),Z6782,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4728,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1736 u42 42),Z5480,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u84 Z2689 84),(R Z6170 u82 82),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3563,(R (R Z6944 u6 6) u118 118),Z3563,Z3563⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4866,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1920,(R Z5599 u96 96),Z1920,Z1920⟩,⟨(R u113 Z2946 113),Z6340,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3762,(R Z7227 u82 82),Z3762,Z3762⟩⟩,⟨⟨(R u88 Z1162 88),(R (R Z5142 u78 78) u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z5760,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u127 Z3151 127),Z6580,(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨Z4048,Z7567,Z4048,Z4048⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4536 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1503,(R Z5380 u86 86),Z1503,Z1503⟩,⟨(R u49 Z2542 49),Z6008,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3341,Z6829,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4785 u86 86) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1800,(R Z5528 u90 90),Z1800,Z1800⟩,⟨(R u113 Z2745 113),(R Z6203 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3619,(R Z6981 u6 6),Z3619,Z3619⟩⟩,⟨⟨(R u84 Z952 84),Z4900,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1999 u40 40),Z5649,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2992,Z6450,Z2992,Z2992⟩,⟨Z3823,(R Z7248 u82 82),Z3823,Z3823⟩⟩,⟨⟨(R (R Z1282 u73 73) u90 90),(R Z5161 u78 78),(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨(R u44 Z2259 44),Z5785,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3199,(R Z6622 u118 118),Z3199,Z3199⟩,⟨(R Z4184 u78 78),(R Z7627 u110 110),(R Z4184 u78 78),(R Z4184 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4308 u86 86),Z7686,(R u1 Z9 1)⟩,⟨Z1356,(R Z5317 u86 86),Z1356,Z1356⟩,⟨Z2356,Z5816,Z2356,Z2356⟩,⟨(R u127 Z3250 127),Z6706,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4610,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z5412 u86 86),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R u49 Z2609 49),(R Z6051 u6 6),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3465,(R (R Z6905 u6 6) u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4815 u90 90) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z1845 104),(R Z5554 u90 90),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 Z2814 63),Z6244,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3675,(R (R Z7014 u6 6) u118 118),Z3675,Z3675⟩⟩,⟨⟨Z1049,(R Z5098 u78 78),Z1049,Z1049⟩,⟨(R u104 Z2068 104),(R Z5715 u96 96),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u127 Z3063 127),Z6522,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3874,Z7332,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4417 u90 90),(R Z7729 u110 110),(R u1 Z92 1)⟩,⟨Z1401,(R (R Z5338 u86 86) u90 90),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5867,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),(R (R Z6729 u6 6) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u104 Z392 104),Z4698,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5463 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2668,(R (R Z6086 u6 6) u110 110),Z2668,Z2668⟩,⟨Z3528,(R Z6924 u6 6),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z766 15),(R Z4850 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1894,(R Z5577 u90 90),Z1894,Z1894⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6287 u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3729,(R Z7190 u82 82),Z3729,Z3729⟩⟩,⟨⟨(R (R Z1100 u6 6) u24 24),(R Z5123 u78 78),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨(R Z2104 u42 42),(R Z5747 u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3119,Z6560,Z3119,Z3119⟩,⟨Z4002,Z7436,Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4500,(R Z7815 u118 118),(R (R Z167 u12 12) u20 20)⟩,⟨Z1482,(R (R Z5365 u86 86) u96 96),Z1482,Z1482⟩,⟨(R u113 Z2529 113),Z5980,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,(R Z6791 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R Z4753 u78 78),(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨(R u106 Z1755 106),Z5495,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u84 Z2693 84),(R Z6182 u82 82),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3577,(R Z6961 u6 6),Z3577,Z3577⟩⟩,⟨⟨(R Z887 u20 20),Z4872,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1929,Z5608,Z1929,Z1929⟩,⟨(R u113 Z2955 113),Z6406,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3767,(R (R Z7234 u82 82) u110 110),Z3767,Z3767⟩⟩,⟨⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5147 u78 78) u96 96),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u44 Z2198 44),Z5767,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3162 127),(R Z6594 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨(R Z4142 u78 78),(R Z7576 u118 118),(R Z4142 u78 78),(R Z4142 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4544 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1507,(R Z5385 u86 86),Z1507,Z1507⟩,⟨(R u49 Z2546 49),Z6019,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3357,Z6836,Z3357,Z3357⟩⟩,⟨⟨(R (R Z693 u6 6) u10 10),(R Z4790 u86 86),(R (R Z693 u6 6) u10 10),(R (R Z693 u6 6) u10 10)⟩,⟨Z1812,(R (R Z5534 u90 90) u96 96),Z1812,Z1812⟩,⟨Z2761,(R Z6212 u82 82),Z2761,Z2761⟩,⟨Z3635,(R Z6986 u6 6),Z3635,Z3635⟩⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5075 u78 78) u86 86),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z2007 104),(R Z5654 u96 96),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u106 Z3003 106),Z6464,(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3830,(R (R Z7255 u82 82) u118 118),Z3830,Z3830⟩⟩,⟨⟨Z1289,(R Z5178 u78 78),Z1289,Z1289⟩,⟨(R u44 (R (R Z2268 u12 12) u42 42) 44),Z5790,(R u44 (R (R Z2268 u12 12) u42 42) 44),(R u44 (R (R Z2268 u12 12) u42 42) 44)⟩,⟨Z3216,(R Z6659 u110 110),Z3216,Z3216⟩,⟨(R (R Z4258 u86 86) u90 90),Z7633,(R (R Z4258 u86 86) u90 90),(R (R Z4258 u86 86) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4330,(R Z7693 u110 110),(R u65 Z24 65)⟩,⟨Z1371,(R Z5325 u86 86),Z1371,Z1371⟩,⟨Z2363,Z5833,Z2363,Z2363⟩,⟨(R u127 Z3254 127),(R Z6712 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4636,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5416 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2623 113),(R Z6062 u6 6),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3493,(R (R Z6909 u6 6) u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z748 79),(R Z4821 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z1851 104),(R Z5558 u90 90),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2837 127),Z6254,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3684,(R Z7026 u6 6),Z3684,Z3684⟩⟩,⟨⟨Z1069,(R (R Z5105 u78 78) u90 90),Z1069,Z1069⟩,⟨(R u104 Z2072 104),(R Z5720 u96 96),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u44 Z3083 44),Z6530,(R u44 Z3083 44),(R u44 Z3083 44)⟩,⟨Z3880,(R Z7351 u118 118),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4426 u96 96),Z7738,(R u65 Z126 65)⟩,⟨(R u84 Z1429 84),(R Z5344 u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2503 u108 108) u110 110),Z5871,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨(R u63 Z3270 63),(R Z6752 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4710,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5468,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2673 u20 20),(R Z6091 u6 6),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3540,(R Z6933 u6 6),Z3540,Z3540⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4857 u96 96),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1901,(R Z5581 u90 90),Z1901,Z1901⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6298,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3741,(R Z7194 u82 82),Z3741,Z3741⟩⟩,⟨⟨Z1142,(R Z5128 u78 78),Z1142,Z1142⟩,⟨(R u106 Z2110 106),(R Z5751 u96 96),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3123 u108 108),Z6566,(R Z3123 u108 108),(R Z3123 u108 108)⟩,⟨Z4014,Z7443,Z4014,Z4014⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R Z4514 u96 96),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1494,(R (R Z5370 u86 86) u96 96),Z1494,Z1494⟩,⟨(R u113 Z2533 113),Z5991,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3322,Z6817,Z3322,Z3322⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),(R Z4759 u78 78),(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨Z1786,(R (R Z5510 u90 90) u96 96),Z1786,Z1786⟩,⟨(R u49 Z2707 49),(R Z6190 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3593,(R Z6970 u6 6),Z3593,Z3593⟩⟩,⟨⟨Z934,Z4879,Z934,Z934⟩,⟨(R (R Z1946 u6 6) u40 40),Z5616,(R (R Z1946 u6 6) u40 40),(R (R Z1946 u6 6) u40 40)⟩,⟨Z2965,Z6414,Z2965,Z2965⟩,⟨Z3774,(R Z7238 u82 82),Z3774,Z3774⟩⟩,⟨⟨Z1238,(R Z5152 u78 78),Z1238,Z1238⟩,⟨(R Z2236 u108 108),Z5777,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3166 127),Z6599,(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨(R Z4154 u78 78),Z7585,(R Z4154 u78 78),(R Z4154 u78 78)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),(R Z4552 u96 96),(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,⟨Z1511,(R Z5389 u86 86),Z1511,Z1511⟩,⟨(R u49 Z2550 49),(R Z6024 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3395,Z6845,Z3395,Z3395⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),(R Z4795 u86 86),(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨Z1817,(R (R Z5539 u90 90) u96 96),Z1817,Z1817⟩,⟨Z2768,(R Z6222 u82 82),Z2768,Z2768⟩,⟨Z3642,(R Z6991 u6 6),Z3642,Z3642⟩⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),(R (R Z5079 u78 78) u86 86),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2029,Z5663,Z2029,Z2029⟩,⟨Z3018,Z6483,Z3018,Z3018⟩,⟨Z3843,(R (R Z7263 u82 82) u118 118),Z3843,Z3843⟩⟩,⟨⟨Z1295,(R Z5183 u78 78),Z1295,Z1295⟩,⟨Z2318,Z5803,Z2318,Z2318⟩,⟨(R (R Z3227 u110 110) u118 118),Z6664,(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩,⟨(R (R Z4272 u86 86) u96 96),Z7640,(R (R Z4272 u86 86) u96 96),(R (R Z4272 u86 86) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4354,(R Z7701 u110 110),(R u65 Z30 65)⟩,⟨Z1388,(R (R (R Z5329 u86 86) u90 90) u96 96),Z1388,Z1388⟩,⟨(R Z2373 u42 42),Z5857,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3258 127),(R Z6719 u6 6),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),Z4676,(R (R (R Z376 u6 6) u24 24) u40 40),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5421 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),(R Z6067 u6 6),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3500,(R (R (R Z6915 u6 6) u82 82) u118 118),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z752 79),(R Z4825 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1860,(R Z5563 u90 90),Z1860,Z1860⟩,⟨(R u127 Z2849 127),Z6263,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3699,(R (R Z7034 u6 6) u118 118),Z3699,Z3699⟩⟩,⟨⟨(R Z1074 u86 86),(R (R Z5110 u78 78) u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2076 104),(R Z5724 u96 96),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3089,Z6539,Z3089,Z3089⟩,⟨Z3885,Z7420,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4462,(R Z7766 u118 118),(R u65 Z130 65)⟩,⟨Z1452,(R (R Z5352 u86 86) u96 96),Z1452,Z1452⟩,⟨(R u49 Z2514 49),(R Z5955 u6 6),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3274 63),(R Z6761 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z512,Z4718,Z512,Z512⟩,⟨Z1712,Z5472,Z1712,Z1712⟩,⟨(R u84 Z2683 84),(R (R Z6096 u6 6) u118 118),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3555,(R Z6937 u6 6),Z3555,Z3555⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4862,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1912,(R Z5585 u90 90),Z1912,Z1912⟩,⟨(R u49 Z2927 49),Z6314,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3756,(R Z7216 u82 82),Z3756,Z3756⟩⟩,⟨⟨(R Z1154 u24 24),(R Z5137 u78 78),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2170 106),Z5756,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3137 63),Z6571,(R u63 Z3137 63),(R u63 Z3137 63)⟩,⟨Z4034,Z7458,Z4034,Z4034⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4522 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1499,(R Z5376 u86 86),Z1499,Z1499⟩,⟨(R u113 Z2537 113),Z5998,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3331,(R Z6825 u110 110),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z622 15),(R Z4764 u78 78),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1791,(R Z5518 u90 90),Z1791,Z1791⟩,⟨(R u113 Z2738 113),(R Z6198 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3615,(R Z6976 u6 6),Z3615,Z3615⟩⟩,⟨⟨(R Z941 u20 20),Z4895,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1957,Z5638,Z1957,Z1957⟩,⟨(R Z2988 u42 42),(R Z6442 u118 118),(R Z2988 u42 42),(R Z2988 u42 42)⟩,⟨Z3800,(R (R Z7244 u82 82) u110 110),Z3800,Z3800⟩⟩,⟨⟨Z1247,(R Z5156 u78 78),Z1247,Z1247⟩,⟨Z2241,Z5781,Z2241,Z2241⟩,⟨Z3194,(R Z6615 u110 110),Z3194,Z3194⟩,⟨(R Z4172 u78 78),(R Z7601 u110 110),(R Z4172 u78 78),(R Z4172 u78 78)⟩⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4576,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1515,(R Z5404 u86 86),Z1515,Z1515⟩,⟨(R u113 Z2575 113),(R (R Z6034 u6 6) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3452,(R Z6854 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z731 15),(R Z4802 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1822,(R Z5543 u90 90),Z1822,Z1822⟩,⟨Z2773,(R (R Z6226 u82 82) u118 118),Z2773,Z2773⟩,⟨Z3649,(R Z6998 u6 6),Z3649,Z3649⟩⟩,⟨⟨Z1023,(R (R Z5084 u78 78) u86 86),Z1023,Z1023⟩,⟨(R u104 Z2060 104),Z5701,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u127 Z3045 127),(R Z6488 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3854,(R (R Z7289 u82 82) u110 110),Z3854,Z3854⟩⟩,⟨⟨Z1303,(R Z5187 u78 78),Z1303,Z1303⟩,⟨(R Z2342 u110 110),Z5807,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3234 63),(R Z6692 u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩,⟨(R Z4282 u86 86),Z7649,(R Z4282 u86 86),(R Z4282 u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4300 u86 86),(R (R Z7683 u110 110) u118 118),(R u1 Z6 1)⟩,⟨Z1343,(R (R Z5313 u86 86) u90 90),Z1343,Z1343⟩,⟨Z2350,Z5812,Z2350,Z2350⟩,⟨(R u63 Z3247 63),(R Z6702 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4587,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1520,(R Z5409 u86 86),Z1520,Z1520⟩,⟨(R u49 Z2597 49),(R Z6042 u6 6),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3460,(R (R Z6901 u6 6) u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z741 15),Z4811,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u44 Z1833 44),(R Z5549 u90 90),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2779,(R Z6232 u82 82),Z2779,Z2779⟩,⟨Z3666,(R (R Z7007 u6 6) u118 118),Z3666,Z3666⟩⟩,⟨⟨Z1044,(R Z5092 u78 78),Z1044,Z1044⟩,⟨(R u104 Z2065 104),(R Z5712 u96 96),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z3057 127),Z6498,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3868,(R Z7305 u118 118),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z88,(R Z4406 u90 90),(R Z7719 u110 110),Z88⟩,⟨Z1394,(R (R Z5335 u86 86) u90 90),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5863,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3263 127),(R Z6725 u6 6),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4692,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1629,(R Z5456 u96 96),Z1629,Z1629⟩,⟨Z2652,(R Z6078 u6 6),Z2652,Z2652⟩,⟨Z3522,(R Z6921 u6 6),Z3522,Z3522⟩⟩,⟨⟨(R u15 Z760 15),Z4844,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1874,(R Z5574 u90 90),Z1874,Z1874⟩,⟨Z2860,Z6282,Z2860,Z2860⟩,⟨Z3716,(R Z7177 u82 82),Z3716,Z3716⟩⟩,⟨⟨Z1094,(R (R Z5116 u78 78) u96 96),Z1094,Z1094⟩,⟨(R u104 Z2081 104),(R Z5741 u96 96),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3108,(R Z6556 u110 110),Z3108,Z3108⟩,⟨(R Z3986 u86 86),(R Z7432 u118 118),(R Z3986 u86 86),(R Z3986 u86 86)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4482,Z7795,(R Z164 u20 20)⟩,⟨Z1479,(R Z5362 u86 86),Z1479,Z1479⟩,⟨(R u113 Z2526 113),Z5968,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3296 127),Z6783,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4730,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1737 u42 42),Z5484,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2690,(R Z6172 u82 82),Z2690,Z2690⟩,⟨Z3566,(R Z6945 u6 6),Z3566,Z3566⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4867,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1922,(R Z5604 u96 96),Z1922,Z1922⟩,⟨(R u113 Z2947 113),Z6347,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3763,(R Z7228 u82 82),Z3763,Z3763⟩⟩,⟨⟨Z1181,(R (R Z5143 u78 78) u96 96),Z1181,Z1181⟩,⟨Z2189,Z5764,Z2189,Z2189⟩,⟨(R u127 Z3152 127),(R Z6588 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨(R (R Z4126 u78 78) u86 86),Z7568,(R (R Z4126 u78 78) u86 86),(R (R Z4126 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4538 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1504,(R Z5381 u86 86),Z1504,Z1504⟩,⟨(R u49 Z2543 49),(R Z6015 u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3351,Z6830,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z660 79),(R Z4786 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1801,(R Z5531 u90 90),Z1801,Z1801⟩,⟨(R Z2750 u118 118),(R Z6204 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3620,(R Z6982 u6 6),Z3620,Z3620⟩⟩,⟨⟨Z969,Z4903,Z969,Z969⟩,⟨(R Z2001 u40 40),Z5650,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u106 Z2994 106),Z6454,(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3826,(R Z7249 u82 82),Z3826,Z3826⟩⟩,⟨⟨(R Z1283 u90 90),(R Z5162 u78 78),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 (R Z2263 u42 42) 44),Z5786,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨Z3200,(R Z6623 u118 118),Z3200,Z3200⟩,⟨(R Z4186 u78 78),(R Z7629 u110 110),(R Z4186 u78 78),(R Z4186 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4310 u86 86),(R Z7687 u118 118),(R u1 Z12 1)⟩,⟨Z1364,(R Z5318 u86 86),Z1364,Z1364⟩,⟨Z2357,Z5823,Z2357,Z2357⟩,⟨(R u127 Z3251 127),Z6707,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4620,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R Z5413 u86 86),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R u49 Z2610 49),(R Z6052 u6 6),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3488,(R (R Z6906 u6 6) u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z745 79),(R Z4816 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1847,(R Z5555 u90 90),Z1847,Z1847⟩,⟨(R u63 Z2815 63),Z6246,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3677,(R Z7015 u6 6),Z3677,Z3677⟩⟩,⟨⟨Z1063,(R (R Z5102 u78 78) u90 90),Z1063,Z1063⟩,⟨(R u104 Z2069 104),(R Z5716 u96 96),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3068,Z6524,Z3068,Z3068⟩,⟨Z3875,Z7342,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4418 u90 90),(R Z7730 u118 118),(R u1 Z104 1)⟩,⟨Z1407,(R (R Z5339 u86 86) u90 90),Z1407,Z1407⟩,⟨Z2454,Z5868,Z2454,Z2454⟩,⟨(R u63 Z3267 63),(R Z6730 u6 6),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4704,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5464,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2670 u20 20),(R (R Z6087 u6 6) u110 110),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3531,(R Z6929 u6 6),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z767 15),(R Z4851 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1896,(R Z5578 u90 90),Z1896,Z1896⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6288 u118 118),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3733,(R Z7191 u82 82),Z3733,Z3733⟩⟩,⟨⟨(R (R Z1102 u6 6) u24 24),(R Z5125 u78 78),(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨(R Z2105 u42 42),(R Z5748 u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3120 u108 108),(R Z6562 u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩,⟨(R Z4006 u96 96),(R Z7440 u110 110),(R Z4006 u96 96),(R Z4006 u96 96)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4502,Z7816,(R u76 Z172 76)⟩,⟨Z1490,(R (R Z5367 u86 86) u96 96),Z1490,Z1490⟩,⟨(R u113 Z2530 113),Z5984,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,Z6806,Z3318,Z3318⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R (R Z4754 u78 78) u90 90),(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨(R Z1761 u66 66),Z5504,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2694,(R Z6184 u82 82),Z2694,Z2694⟩,⟨Z3581,(R (R Z6967 u6 6) u110 110),Z3581,Z3581⟩⟩,⟨⟨(R Z888 u20 20),Z4874,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1930,Z5612,Z1930,Z1930⟩,⟨(R u113 Z2956 113),Z6410,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3769,(R Z7235 u82 82),Z3769,Z3769⟩⟩,⟨⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5148 u78 78),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2215,Z5774,Z2215,Z2215⟩,⟨(R u127 Z3163 127),(R Z6595 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩,⟨(R (R Z4146 u78 78) u96 96),Z7577,(R (R Z4146 u78 78) u96 96),(R (R Z4146 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨Z244,(R Z4546 u96 96),Z244,Z244⟩,⟨Z1508,(R Z5386 u86 86),Z1508,Z1508⟩,⟨(R u49 Z2547 49),Z6020,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3359,(R Z6837 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R Z694 u10 10),(R Z4791 u86 86),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1813,(R (R Z5536 u90 90) u96 96),Z1813,Z1813⟩,⟨Z2763,(R (R Z6218 u82 82) u110 110),Z2763,Z2763⟩,⟨Z3637,(R (R Z6988 u6 6) u110 110),Z3637,Z3637⟩⟩,⟨⟨(R u84 Z1004 84),(R (R Z5076 u78 78) u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z2009 104),(R Z5659 u96 96),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u106 Z3005 106),Z6472,(R u106 Z3005 106),(R u106 Z3005 106)⟩,⟨Z3831,(R Z7256 u82 82),Z3831,Z3831⟩⟩,⟨⟨Z1290,(R Z5179 u78 78),Z1290,Z1290⟩,⟨Z2300,Z5791,Z2300,Z2300⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z6660 u110 110),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩,⟨(R Z4262 u86 86),Z7634,(R Z4262 u86 86),(R Z4262 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4334,Z7694,(R u65 Z26 65)⟩,⟨Z1381,(R Z5326 u86 86),Z1381,Z1381⟩,⟨Z2364,Z5853,Z2364,Z2364⟩,⟨(R u127 Z3255 127),(R (R Z6714 u6 6) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z349,Z4638,Z349,Z349⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5417 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2624 113),(R Z6063 u6 6),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3495,(R (R Z6911 u6 6) u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z749 79),(R Z4822 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1854,(R Z5560 u90 90),Z1854,Z1854⟩,⟨(R u127 Z2840 127),Z6255,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3686,(R (R Z7031 u6 6) u110 110),Z3686,Z3686⟩⟩,⟨⟨(R Z1070 u86 86),(R (R Z5106 u78 78) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2073 104),(R Z5721 u96 96),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u44 Z3085 44),Z6532,(R u44 Z3085 44),(R u44 Z3085 44)⟩,⟨Z3881,Z7352,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4448,(R Z7739 u118 118),(R u65 Z127 65)⟩,⟨(R u76 Z1430 76),(R Z5348 u86 86),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2509 49),Z5872,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3271 63),(R Z6753 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4712,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5469,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2678,(R Z6092 u6 6),Z2678,Z2678⟩,⟨Z3542,(R Z6934 u6 6),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z793 79),(R Z4858 u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1905,(R Z5582 u90 90),Z1905,Z1905⟩,⟨Z2912,Z6302,Z2912,Z2912⟩,⟨Z3742,(R Z7199 u82 82),Z3742,Z3742⟩⟩,⟨⟨(R Z1150 u24 24),(R Z5129 u78 78),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u106 Z2112 106),(R Z5752 u96 96),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3124,Z6567,Z3124,Z3124⟩,⟨Z4018,Z7444,Z4018,Z4018⟩⟩⟩,⟨⟨⟨Z194,(R Z4516 u96 96),Z194,Z194⟩,⟨Z1495,(R (R Z5371 u86 86) u96 96),Z1495,Z1495⟩,⟨(R u113 Z2534 113),Z5992,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,Z6818,Z3324,Z3324⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4760 u78 78),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1787,(R Z5511 u90 90),Z1787,Z1787⟩,⟨(R u49 Z2713 49),(R Z6192 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3595,(R Z6971 u6 6),Z3595,Z3595⟩⟩,⟨⟨Z935,Z4881,Z935,Z935⟩,⟨(R (R Z1947 u6 6) u40 40),Z5619,(R (R Z1947 u6 6) u40 40),(R (R Z1947 u6 6) u40 40)⟩,⟨Z2978,Z6416,Z2978,Z2978⟩,⟨Z3793,(R Z7239 u82 82),Z3793,Z3793⟩⟩,⟨⟨Z1239,(R Z5153 u78 78),Z1239,Z1239⟩,⟨(R Z2237 u108 108),Z5778,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3177,Z6600,Z3177,Z3177⟩,⟨(R Z4158 u78 78),(R Z7586 u118 118),(R Z4158 u78 78),(R Z4158 u78 78)⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u78 78) u86 86),Z4566,(R (R (R Z298 u66 66) u78 78) u86 86),(R (R (R Z298 u66 66) u78 78) u86 86)⟩,⟨Z1512,(R Z5393 u86 86),Z1512,Z1512⟩,⟨(R u49 Z2551 49),Z6026,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3397,(R Z6846 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z726 15),(R Z4796 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1818,(R (R Z5540 u90 90) u96 96),Z1818,Z1818⟩,⟨Z2769,(R Z6223 u82 82),Z2769,Z2769⟩,⟨Z3644,(R Z6992 u6 6),Z3644,Z3644⟩⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),(R (R Z5080 u78 78) u86 86),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z2057 104),Z5666,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u63 Z3024 63),Z6484,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3847,(R Z7269 u82 82),Z3847,Z3847⟩⟩,⟨⟨Z1297,(R Z5184 u78 78),Z1297,Z1297⟩,⟨Z2319,Z5804,Z2319,Z2319⟩,⟨(R (R Z3228 u110 110) u118 118),(R Z6667 u118 118),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩,⟨(R Z4274 u86 86),(R Z7641 u118 118),(R Z4274 u86 86),(R Z4274 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4356,Z7702,(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1389,(R (R Z5330 u86 86) u90 90),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5858,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3259 127),(R Z6720 u6 6),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),Z4678,(R (R (R Z377 u6 6) u24 24) u40 40),(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5427 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),(R Z6068 u6 6),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3505,(R (R Z6916 u6 6) u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z753 79),(R Z4827 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z1863 104),(R Z5564 u90 90),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u127 Z2850 127),Z6264,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3701,(R Z7035 u6 6),Z3701,Z3701⟩⟩,⟨⟨Z1075,(R (R Z5111 u78 78) u90 90),Z1075,Z1075⟩,⟨(R u104 Z2077 104),(R Z5728 u96 96),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u44 Z3090 44),Z6540,(R u44 Z3090 44),(R u44 Z3090 44)⟩,⟨Z3886,Z7422,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z139,Z4466,Z7767,Z139⟩,⟨Z1465,(R Z5353 u86 86),Z1465,Z1465⟩,⟨(R u49 Z2515 49),(R Z5956 u6 6),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3291 127),(R (R Z6762 u82 82) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4720,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1733 u42 42),Z5473,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2684,(R Z6098 u6 6),Z2684,Z2684⟩,⟨Z3557,(R Z6938 u6 6),Z3557,Z3557⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4863,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1913,(R Z5586 u90 90),Z1913,Z1913⟩,⟨(R u49 Z2932 49),Z6316,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3758,(R Z7217 u82 82),Z3758,Z3758⟩⟩,⟨⟨(R u88 Z1156 88),(R (R Z5138 u78 78) u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z5757,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u63 Z3139 63),Z6572,(R u63 Z3139 63),(R u63 Z3139 63)⟩,⟨Z4038,Z7465,Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4524 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1500,(R Z5377 u86 86),Z1500,Z1500⟩,⟨(R u113 Z2538 113),Z5999,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3333,Z6826,Z3333,Z3333⟩⟩,⟨⟨(R u15 Z630 15),(R Z4766 u78 78),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1796,(R Z5520 u90 90),Z1796,Z1796⟩,⟨(R u113 Z2739 113),(R Z6199 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3616,(R (R Z6978 u6 6) u110 110),Z3616,Z3616⟩⟩,⟨⟨(R u84 Z948 84),Z4896,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 Z1963 104),Z5639,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2989 u42 42),(R Z6444 u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3810,(R Z7245 u82 82),Z3810,Z3810⟩⟩,⟨⟨Z1259,(R Z5157 u78 78),Z1259,Z1259⟩,⟨(R u44 Z2247 44),Z5782,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3195,(R Z6616 u110 110),Z3195,Z3195⟩,⟨(R Z4174 u78 78),Z7604,(R Z4174 u78 78),(R Z4174 u78 78)⟩⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4578,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1516,(R Z5405 u86 86),Z1516,Z1516⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6035 u6 6) u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3454,Z6855,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z732 15),Z4803,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u44 Z1826 44),(R Z5545 u90 90),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2774,(R (R Z6227 u82 82) u118 118),Z2774,Z2774⟩,⟨Z3651,(R (R Z6999 u6 6) u118 118),Z3651,Z3651⟩⟩,⟨⟨Z1025,(R (R Z5085 u78 78) u86 86),Z1025,Z1025⟩,⟨(R u104 Z2061 104),Z5704,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z3049 127),Z6490,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3860,(R (R Z7290 u82 82) u118 118),Z3860,Z3860⟩⟩,⟨⟨Z1306,(R Z5188 u78 78),Z1306,Z1306⟩,⟨(R Z2343 u110 110),Z5808,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3235 63),(R (R Z6695 u110 110) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩,⟨(R Z4290 u86 86),Z7651,(R Z4290 u86 86),(R Z4290 u86 86)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28778 ok28778)
