import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s18058 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 113257214640206) (lf 155653) (lf 155653)) (node (lf 88859811120682653817520134) (lf 91266713255974) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 14295916693) (lf 3260743)) (node (node (lf 1155085) (lf 6936642381429482881036) (lf 1155085) (lf 1155085)) (node (lf 33538124849165) (lf 134148204101680) (lf 33538124849165) (lf 33538124849165)) (lf 1585320401457348640) (lf 3506557)) (node (node (lf 7748434236364146507923) (lf 7674584206371291693076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416524441) (lf 9002956974950468698186) (lf 12416524441) (lf 12416524441)) (lf 7584211047) (lf 10201333784)) (node (node (lf 85837127537679366701088780) (lf 747687701318516772) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 128657491845258) (lf 3187075) (lf 11543314476))) (node (node (node (lf 303109) (lf 990873288258060308) (lf 303109) (lf 303109)) (node (lf 57727649128487) (lf 7453286339975785627690) (lf 57727649128487) (lf 57727649128487)) (lf 12618104422856248573974) (lf 3359063)) (node (node (lf 6346382602072256233604) (lf 8560027917512914272268) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 96218744414351) (lf 8560280139982768406578) (lf 96218744414351) (lf 96218744414351)) (lf 7852597349) (lf 917539)) (node (node (lf 954846693886673028) (lf 936830091722620948) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 68723570745373) (lf 1098992666073202768) (lf 68723570745373) (lf 68723570745373)) (lf 7986913395) (lf 10469769244)) (node (node (lf 270351) (lf 846766893926055972) (lf 270351) (lf 270351)) (lf 100949364644900102929432590) (lf 3195157) (lf 11677728814))) (node (node (node (lf 13355835527) (lf 134148203995184) (lf 13355835527) (lf 13355835527)) (node (lf 127554691580068) (lf 936846584397054000) (lf 127554691580068) (lf 127554691580068)) (lf 990912328639266970) (lf 3162467)) (node (node (lf 11745222795) (lf 9002812825677532119052) (lf 11745222795) (lf 11745222795)) (node (lf 11216124826914795126824) (lf 7674737350748855124028) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 15638257831) (lf 774698308261478416)) (node (node (lf 14429905047) (lf 7748461254658811691028) (lf 14429905047) (lf 14429905047)) (lf 15369674885) (lf 16443539668) (lf 783718698971414568)) (node (node (lf 6509830173) (lf 7305757420083579682852) (lf 6509830173) (lf 6509830173)) (lf 7583965257) (lf 3195173) (lf 12483166266))) (node (node (node (lf 9740205152083657228292) (lf 990906273606893648) (lf 9740205152083657228292) (lf 9740205152083657228292)) (node (lf 1417261) (lf 945866977925742640) (lf 1417261) (lf 1417261)) (lf 68725987057693) (lf 3506545)) (node (node (lf 114359947894926) (lf 9002947933666353479692) (lf 114359947894926) (lf 114359947894926)) (node (lf 93696104730988573316399126) (lf 9003056046445689634876) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 15638249640) (lf 981863890047156240)) (node (node (lf 6107127819) (lf 8117477200926966628372) (lf 6107127819) (lf 6107127819)) (lf 126457663250566) (lf 8255266907) (lf 981877083783888936)) (node (node (lf 1400995) (lf 8117504231320823922724) (lf 1400995) (lf 1400995)) (lf 102157552558725185994768402) (lf 3506479) (lf 14362312790)))) (node (node (node (node (lf 77978150488493595035746308) (lf 738667311078342668) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 8560199068592405823526) (lf 100617059360903) (lf 100617059360903)) (lf 1810645) (lf 3162443)) (node (node (lf 15944059559941) (lf 8117234002149041668108) (lf 15944059559941) (lf 15944059559941)) (node (lf 103915460059301) (lf 7748524321546269409330) (lf 103915460059301) (lf 103915460059301)) (lf 942183) (lf 3441023)) (node (node (lf 46731190542357) (lf 9002749779680795328532) (lf 46731190542357) (lf 46731190542357)) (node (lf 67623924949019) (lf 1044946171472969802) (lf 67623924949019) (lf 67623924949019)) (lf 7449960495) (lf 954846689523990552)) (node (node (lf 103914386186389) (lf 8117315080136474017828) (lf 103914386186389) (lf 103914386186389)) (lf 7315628107) (lf 3285391) (lf 119858310889516))) (node (node (node (lf 10000375941) (lf 909817291058266148) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128485) (lf 7453376411968333201450) (lf 57727649128485) (lf 57727649128485)) (lf 14430150809) (lf 3539287)) (node (node (lf 774704907278172292) (lf 765688905688498188) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11745411214) (lf 9002902921859335503928) (lf 11745411214) (lf 11745411214)) (lf 7852564517) (lf 1335416)) (node (node (lf 1677910023) (lf 81371108605972) (lf 1677910023) (lf 1677910023)) (node (lf 103916399599773) (lf 1044950569519480914) (lf 103916399599773) (lf 103916399599773)) (lf 7986896979) (lf 954848889352650780)) (node (node (lf 516119) (lf 1044925280483147812) (lf 516119) (lf 516119)) (lf 113813078204559) (lf 3424537) (lf 95665028399150))) (node (node (node (lf 1677860871) (lf 945864779774967878) (lf 1677860871) (lf 1677860871)) (node (lf 32438747488267) (lf 936849882931986480) (lf 32438747488267) (lf 32438747488267)) (lf 1810525) (lf 3342691)) (node (node (lf 13892968591) (lf 846753703007846412) (lf 13892968591) (lf 13892968591)) (node (lf 63225878470707) (lf 7748569363040101335100) (lf 63225878470707) (lf 63225878470707)) (lf 62129454243913) (lf 102264245534736)) (node (node (lf 2214797333) (lf 7305757411287486660628) (lf 2214797333) (lf 2214797333)) (lf 15302557828) (lf 8121147447) (lf 11274879016)) (node (node (lf 10805813401) (lf 8560136017098110894116) (lf 10805813401) (lf 10805813401)) (lf 7583965201) (lf 3326245) (lf 14227767368))) (node (node (node (lf 5033271307) (lf 1044950569250971730) (lf 5033271307) (lf 5033271307)) (node (lf 59926672416811) (lf 945870276460675120) (lf 59926672416811) (lf 59926672416811)) (lf 8389369885) (lf 3309941)) (node (node (lf 3422724115) (lf 9002956940865608237068) (lf 3422724115) (lf 3422724115)) (node (lf 100617327796375) (lf 8560235114981610897478) (lf 100617327796375) (lf 100617327796375)) (lf 7315742763) (lf 85772107743256)) (node (node (lf 12550643867) (lf 7748569341049868779540) (lf 12550643867) (lf 12550643867)) (lf 7047094345) (lf 68727329366077) (lf 927833888658145320)) (node (node (lf 88255274378863047984037892) (lf 8117513238520078680100) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 120410953392339) (lf 3326259) (lf 14630748250)))) (node (node (node (node (lf 1335429) (lf 990868890211549196) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 990883184735125542) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1745045) (lf 3440975)) (node (node (lf 3020136461) (lf 6272631652368769122316) (lf 3020136461) (lf 3020136461)) (node (lf 103365704237220) (lf 8117477217419641045042) (lf 103365704237220) (lf 103365704237220)) (lf 1925349) (lf 11274616867)) (node (node (lf 10182981044251920580612) (lf 6789167512429386874900) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103916399648939) (lf 8560235120479169036368) (lf 103916399648939) (lf 103916399648939)) (lf 62129722695761) (lf 8043537106642709839900)) (node (node (lf 103914654638221) (lf 6936741473815424745508) (lf 103914654638221) (lf 103914654638221)) (lf 6241787917) (lf 3211529) (lf 11543740460))) (node (node (node (lf 1220741) (lf 1044925280483532836) (lf 1220741) (lf 1220741)) (node (lf 3825606697) (lf 909820590465564714) (lf 3825606697) (lf 3825606697)) (lf 1753240) (lf 3318163)) (node (node (lf 1140973575) (lf 9002776796880513089548) (lf 1140973575) (lf 1140973575)) (node (lf 26941189333009) (lf 8117513249515194957880) (lf 26941189333009) (lf 26941189333009)) (lf 2007269) (lf 85771570872336)) (node (node (lf 10268893331) (lf 7674647256766074994708) (lf 10268893331) (lf 10268893331)) (node (lf 516151) (lf 1099005860212736104) (lf 516151) (lf 516151)) (lf 16309182643) (lf 94569274638376)) (node (node (lf 1319055) (lf 7748434241857140441124) (lf 1319055) (lf 1319055)) (lf 1712209) (lf 3440925) (lf 119858981978166))) (node (node (node (lf 1677860869) (lf 1098987168514957382) (lf 1677860869) (lf 1677860869)) (node (lf 102816082665643) (lf 1098979471933243440) (lf 102816082665643) (lf 102816082665643)) (lf 8389369947) (lf 3244397)) (node (node (lf 3288473613) (lf 7674755338759085572108) (lf 3288473613) (lf 3288473613)) (node (lf 837769598262853778) (lf 9002947960054632546364) (lf 837769598262853778) (lf 837769598262853778)) (lf 66528037642313) (lf 119856431841296)) (node (node (lf 12416393367) (lf 8560136008302017871892) (lf 12416393367) (lf 12416393367)) (lf 56630687899719) (lf 1693419988264583272) (lf 119858042454056)) (node (node (lf 1319065) (lf 9002902910864219226148) (lf 1319065) (lf 1319065)) (lf 1712334) (lf 3260711) (lf 1015880))) (node (node (node (lf 5033517067) (lf 120953527591004) (lf 5033517067) (lf 5033517067)) (node (lf 59927477723179) (lf 1098992666072973360) (lf 59927477723179) (lf 59927477723179)) (lf 121510666338460) (lf 3424633)) (node (node (lf 10403094675) (lf 1044912086612508684) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 9003056051943247773766) (lf 1515577) (lf 1515577)) (lf 7584194667) (lf 94568200896536)) (node (node (lf 14698373275) (lf 9002947938064399990804) (lf 14698373275) (lf 14698373275)) (lf 7181295691) (lf 14020088513050675216444) (lf 92366493712424)) (node (node (lf 125905692598437) (lf 9003001990056021557284) (lf 125905692598437) (lf 125905692598437)) (lf 1744981) (lf 3178809) (lf 983152)))) (node (node (node (node (lf 729663413244969092) (lf 891794096455729172) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 26940786663461) (lf 846770192460939306) (lf 26940786663461) (lf 26940786663461)) (lf 1761367) (lf 3277139)) (node (node (lf 86321394720901) (lf 7453223273088327909388) (lf 86321394720901) (lf 86321394720901)) (node (lf 1433647) (lf 8117504239017405317170) (lf 1433647) (lf 1433647)) (lf 1990887) (lf 12214255651)) (node (node (lf 117108257235091) (lf 765693307761541140) (lf 117108257235091) (lf 117108257235091)) (node (lf 103366643761306) (lf 990906274479308880) (lf 103366643761306) (lf 103366643761306)) (lf 13577312605488510992464) (lf 100066027552796)) (node (node (lf 121508719730829) (lf 8117333094534983532580) (lf 121508719730829) (lf 121508719730829)) (lf 12249124504285802479628) (lf 3375377) (lf 94566053642284))) (node (node (node (lf 319495) (lf 114354578513968) (lf 319495) (lf 319495)) (node (lf 128104447402149) (lf 8117513241818613563434) (lf 128104447402149) (lf 128104447402149)) (lf 104576584825608357357961242) (lf 3473761)) (node (node (lf 9731956875) (lf 945832893065068556) (lf 9731956875) (lf 9731956875)) (node (lf 62125695672361) (lf 990893080339775544) (lf 62125695672361) (lf 62125695672361)) (lf 7047274567) (lf 7822176171160722800656)) (node (node (lf 12282159251) (lf 9002812830075578630164) (lf 12282159251) (lf 12282159251)) (lf 12617973920) (lf 13724918087124272316500) (lf 774711501327269928)) (node (node (lf 87971266216078) (lf 8117396144929766834212) (lf 87971266216078) (lf 87971266216078)) (lf 44535523123217) (lf 3473695) (lf 12214829110))) (node (node (node (lf 4899282969) (lf 1044946171204460618) (lf 4899282969) (lf 4899282969)) (node (lf 102816082649227) (lf 936857579513495600) (lf 102816082649227) (lf 102816082649227)) (lf 68725987057749) (lf 3408241)) (node (node (lf 114908697059469) (lf 7748569336651822268428) (lf 114908697059469) (lf 114908697059469)) (node (lf 1499191) (lf 8560280145480326545468) (lf 1499191) (lf 1499191)) (lf 108807456308923179341512744) (lf 9664692240)) (node (node (lf 1269787) (lf 8560181044298291658772) (lf 1269787) (lf 1269787)) (lf 98531217785703672605851654) (lf 8389615731) (lf 11275305000)) (node (node (lf 352291) (lf 8560199067492894195748) (lf 352291) (lf 352291)) (lf 1728595) (lf 3309867) (lf 14227996756))) (node (node (node (lf 13624254603) (lf 1099005860212703327) (lf 13624254603) (lf 13624254603)) (node (lf 59926672416805) (lf 1044956066809086000) (lf 59926672416805) (lf 59926672416805)) (lf 778327) (lf 3219847)) (node (node (lf 14161207443) (lf 6567779561946705330196) (lf 14161207443) (lf 14161207443)) (node (lf 1405189058262794264) (lf 9002947967751213940810) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 68727060930605) (lf 102264782405656)) (node (node (lf 33537051025421) (lf 9003001981259928535060) (lf 33537051025421) (lf 33537051025421)) (lf 50033081278475) (lf 1007727) (lf 95669054717996)) (node (node (lf 1026915284114751620) (lf 7453250308979743342630) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 64327672045589) (lf 3350935) (lf 113256140750920))))) (node (node (node (node (node (lf 90119) (lf 963886874932985940) (lf 90119) (lf 90119)) (node (lf 100617059377319) (lf 9002812839971183280166) (lf 100617059377319) (lf 100617059377319)) (lf 14832804051) (lf 3293511)) (node (node (lf 15944059559947) (lf 7305577262904345001996) (lf 15944059559947) (lf 15944059559947)) (node (lf 59927477723173) (lf 9002839868166017318962) (lf 59927477723173) (lf 59927477723173)) (lf 12986944728738600452128) (lf 3539325)) (node (node (lf 1220629) (lf 8117306064141126238228) (lf 1220629) (lf 1220629)) (node (lf 101717040758936) (lf 8560280153176907939914) (lf 101717040758936) (lf 101717040758936)) (lf 7584211023) (lf 10201464856)) (node (node (lf 85837127663781805736280084) (lf 6936723459416915230756) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1053962173398212746) (lf 3195139) (lf 113261241024556))) (node (node (node (lf 1409392645) (lf 1044916484390510612) (lf 1409392645) (lf 1409392645)) (node (lf 3825541159) (lf 9002812842170206535722) (lf 3825541159) (lf 3825541159)) (lf 14430134471) (lf 3424599)) (node (node (lf 702640716170477700) (lf 738667311950757900) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 96218677297294) (lf 9003001997752602951730) (lf 96218677297294) (lf 96218677297294)) (lf 7047258149) (lf 1335408)) (node (node (lf 954848892909928580) (lf 945837291111579668) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1423205656064000028) (lf 8560280157574954451026) (lf 1423205656064000028) (lf 1423205656064000028)) (lf 8255348851) (lf 10469900316)) (node (node (lf 516129) (lf 909817289648767012) (lf 516129) (lf 516129)) (lf 114912858300615) (lf 3277077) (lf 11677859886))) (node (node (node (lf 11208417415) (lf 990895278289051708) (lf 11208417415) (lf 11208417415)) (node (lf 127555698237606) (lf 97863783039024) (lf 127555698237606) (lf 127555698237606)) (lf 120960977617050) (lf 3195235)) (node (node (lf 13892706443) (lf 6936804511016068513804) (lf 13892706443) (lf 13892706443)) (node (lf 91882494582086001678942224) (lf 7748542341442337062972) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 15503777959) (lf 95667175669776)) (node (node (lf 7896026202252887867526) (lf 8117396136133673811988) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1867988) (lf 8121147507) (lf 783718701655769128)) (node (node (lf 2214797329) (lf 7453331372673524531236) (lf 2214797329) (lf 2214797329)) (lf 5436416017) (lf 3227941) (lf 12483231802))) (node (node (node (lf 1138699) (lf 114356457824336) (lf 1138699) (lf 1138699)) (node (lf 26941055131685) (lf 1044946171204288560) (lf 26941055131685) (lf 26941055131685)) (lf 8389369941) (lf 3539313)) (node (node (lf 114359947894924) (lf 8117513225325939146764) (lf 114359947894924) (lf 114359947894924)) (node (lf 101717107957927) (lf 1098981670956924988) (lf 101717107957927) (lf 101717107957927)) (lf 15638233256) (lf 981863891926204432)) (node (node (lf 6107389979) (lf 8560199058696801173524) (lf 6107389979) (lf 6107389979)) (lf 126458200121478) (lf 8255135803) (lf 92365419773992)) (node (node (lf 1466531) (lf 8560226089090658467876) (lf 1466531) (lf 1466531)) (lf 102158438002440724053245970) (lf 3244337) (lf 14630518874)))) (node (node (node (node (lf 1106053) (lf 891789698409218060) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 9002920926362240368678) (lf 127005875364007) (lf 127005875364007)) (lf 16443482325) (lf 3391821)) (node (node (lf 24740957921293) (lf 8559955859918876213260) (lf 24740957921293) (lf 24740957921293)) (node (lf 95119232770189) (lf 8117459203021131530290) (lf 95119232770189) (lf 95119232770189)) (lf 942187) (lf 3506559)) (node (node (lf 10182728842672787832836) (lf 8117315071340380995604) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94905178124558541550665754) (lf 9003056054142271029322) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7449731119) (lf 83570400493592)) (node (node (lf 103914386186381) (lf 8560036937906308562980) (lf 103914386186381) (lf 103914386186381)) (lf 6241738765) (lf 3293443) (lf 11543511084))) (node (node (node (lf 11074117765) (lf 936838888822538276) (lf 11074117765) (lf 11074117765)) (node (lf 3825541157) (lf 891806191956049962) (lf 3825541157) (lf 3825541157)) (lf 1753300) (lf 3359067)) (node (node (lf 774704907479523460) (lf 7305676342096147333132) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941189365801) (lf 8560199078488010473528) (lf 26941189365801) (lf 26941189365801)) (lf 16443580645) (lf 983107)) (node (node (lf 3691192343) (lf 1098959680723877908) (lf 3691192343) (lf 3691192343)) (node (lf 12684992669) (lf 1044956067077619804) (lf 12684992669) (lf 12684992669)) (lf 8255332435) (lf 954848891231698972)) (node (node (lf 86441664369572614215221262) (lf 90167201628196) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 936862535504150670) (lf 3490073) (lf 102266795671606))) (node (node (node (lf 4899086343) (lf 990900776048754758) (lf 4899086343) (lf 4899086343)) (node (lf 58827026554891) (lf 990893079265738800) (lf 58827026554891) (lf 58827026554891)) (lf 6510321755) (lf 3178857)) (node (node (lf 1187857) (lf 9002857861673805905932) (lf 1187857) (lf 1187857)) (node (lf 11289920813158002606098) (lf 8117504244514963456060) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 66527500755017) (lf 9664266256)) (node (node (lf 3825410069) (lf 7453331363877431509012) (lf 3825410069) (lf 3825410069)) (lf 15302557828) (lf 7986667575) (lf 113260972589096)) (node (node (lf 10805813393) (lf 846766897147379748) (lf 10805813393) (lf 10805813393)) (lf 62128917192777) (lf 3162407) (lf 786504))) (node (node (node (lf 5033287691) (lf 115455969452114) (lf 5033287691) (lf 5033287691)) (node (lf 33538124898341) (lf 990906273405468720) (lf 33538124898341) (lf 33538124898341)) (lf 121510733455517) (lf 3342709)) (node (node (lf 5570207763) (lf 8560280119092047478796) (lf 5570207763) (lf 5570207763)) (node (lf 101167352135846) (lf 8560280150977884684358) (lf 101167352135846) (lf 101167352135846)) (lf 8255266891) (lf 702645113075236888)) (node (node (lf 14698127515) (lf 8117504222524730900500) (lf 14698127515) (lf 14698127515)) (lf 1477237857751474246) (lf 68727329235005) (lf 927833889731887144)) (node (node (lf 10773348921001831055364) (lf 945846088949710884) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 118211795902611) (lf 3359031) (lf 917600)))) (node (node (node (node (lf 1138823) (lf 1044912086343999500) (lf 1138823) (lf 1138823)) (node (lf 8486322021408760414342) (lf 9003001991155533185062) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 16443416725) (lf 3457359)) (node (node (lf 80999653353768227677749252) (lf 738667307924226060) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119165653132) (lf 8560199075189475590194) (lf 95119165653132) (lf 95119165653132)) (lf 1990885) (lf 11274838056)) (node (node (lf 10182981046450943836164) (lf 6936741465019331723284) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916399648923) (lf 945870278205522000) (lf 103916399648923) (lf 103916399648923)) (lf 62129722695729) (lf 756690505747988508)) (node (node (lf 121506840682637) (lf 7305676355290286866468) (lf 121506840682637) (lf 121506840682637)) (lf 7315529741) (lf 3293449) (lf 819749695013699628))) (node (node (node (lf 1351813) (lf 90167202013220) (lf 1351813) (lf 1351813)) (node (lf 7046832169) (lf 9002920928561263624234) (lf 7046832169) (lf 7046832169)) (lf 1736856) (lf 3375457)) (node (node (lf 3154255887) (lf 846753699786522636) (lf 3154255887) (lf 3154255887)) (node (lf 62125695688745) (lf 945857084065988664) (lf 62125695688745) (lf 62125695688745)) (lf 1876133) (lf 6420223621556246741008)) (node (node (lf 10268893319) (lf 8117369114535909539860) (lf 10268893319) (lf 10268893319)) (lf 516143) (lf 2007157) (lf 774711499716657192)) (node (node (lf 1269911) (lf 8117369123332002562084) (lf 1269911) (lf 1269911)) (lf 5436465225) (lf 3522845) (lf 12214599734))) (node (node (node (lf 2751668241) (lf 936859779543466058) (lf 2751668241) (lf 2751668241)) (node (lf 96218878664843) (lf 936852081955274800) (lf 96218878664843) (lf 96218878664843)) (lf 6241869853) (lf 3260781)) (node (node (lf 5435957261) (lf 7748542315054057996300) (lf 5435957261) (lf 5435957261)) (node (lf 1089973376620322978) (lf 8117513251714218213436) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 66528037642281) (lf 9664462864)) (node (node (lf 12416393365) (lf 846758101054357524) (lf 12416393365) (lf 12416393365)) (lf 47834057990151) (lf 1693419988264583224) (lf 11275075624)) (node (node (lf 1319057) (lf 7674755351953225105444) (lf 1319057) (lf 1319057)) (lf 14027440272) (lf 3309863) (lf 13825409102))) (node (node (node (lf 9597722763) (lf 1098999263142838335) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964941) (lf 990907372917112880) (lf 59926403964941) (lf 59926403964941)) (lf 14832795804) (lf 3449251)) (node (node (lf 12013707411) (lf 9003056020057410568204) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136297) (lf 1098987168515063878) (lf 66524279136297) (lf 66524279136297)) (lf 8389501035) (lf 774702703623634968)) (node (node (lf 1286173) (lf 8117513229723985657876) (lf 1286173) (lf 1286173)) (lf 7181393995) (lf 14020088513050138345532) (lf 92367299018792)) (node (node (lf 774711505958748292) (lf 1044925280752042020) (lf 774711505958748292) (lf 774711505958748292)) (lf 64327672045651) (lf 3359035) (lf 1015920)))) (node (node (node (node (lf 1089541) (lf 909808494965243924) (lf 1089541) (lf 1089541)) (node (lf 2751782949) (lf 909820588183650346) (lf 2751782949) (lf 2751782949)) (lf 65426781003847) (lf 3293523)) (node (node (lf 95117487743109) (lf 7674584201973245181964) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941189349415) (lf 9002947954557074407474) (lf 26941189349415) (lf 26941189349415)) (lf 1990891) (lf 12214362166)) (node (node (lf 86321931657349) (lf 828743699055116308) (lf 86321931657349) (lf 86321931657349)) (node (lf 1548349) (lf 9003002014245277368400) (lf 1548349) (lf 1548349)) (lf 13577312605488510795824) (lf 102265050841116)) (node (node (lf 6936696433977169445004) (lf 8560054952304818077732) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1495254456089575436) (lf 3457297) (lf 100067235512366))) (node (node (node (lf 581639) (lf 127550328922160) (lf 581639) (lf 581639)) (node (lf 128105521160359) (lf 990885383758381098) (lf 128105521160359) (lf 128105521160359)) (lf 104576584825608357357895706) (lf 3490145)) (node (node (lf 9731956871) (lf 1044912086343614476) (lf 9731956871) (lf 9731956871)) (node (lf 62125695672337) (lf 9003002001051137835064) (lf 62125695672337) (lf 62125695672337)) (lf 7047274535) (lf 756683909751963664)) (node (node (lf 14429642899) (lf 7305739396888977145876) (lf 14429642899) (lf 14429642899)) (lf 581699) (lf 13724936101522781798484) (lf 774711502401011752)) (node (node (lf 1318945) (lf 8560118002699601379364) (lf 1318945) (lf 1318945)) (lf 62128917192783) (lf 3490079) (lf 12482838586))) (node (node (node (lf 9740061028098951397380) (lf 111057922941002) (lf 9740061028098951397380) (lf 9740061028098951397380)) (node (lf 8633859947400709554314) (lf 108858899480624) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 53332555767837) (lf 3441009)) (node (node (lf 114909770817677) (lf 8117504218126684389388) (lf 114909770817677) (lf 114909770817677)) (node (lf 93696104730989123407855654) (lf 990895279363031100) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 108807751456828358694338600) (lf 954842291477479440)) (node (node (lf 1946378259) (lf 891794097328144404) (lf 1946378259) (lf 1946378259)) (lf 98531217821732469624815622) (lf 8389615723) (lf 7896026211044618059816)) (node (node (lf 417827) (lf 909817291930681380) (lf 417827) (lf 417827)) (lf 63228026216531) (lf 3326251) (lf 14228095060))) (node (node (node (lf 11476787339) (lf 134148204101727) (lf 11476787339) (lf 11476787339)) (node (lf 33538393350157) (lf 1098999263142838320) (lf 33538393350157) (lf 33538393350157)) (lf 778319) (lf 3375485)) (node (node (lf 12013756563) (lf 6936714443421567451156) (lf 12013756563) (lf 12013756563)) (node (lf 12416639145) (lf 8117513259410799607882) (lf 12416639145) (lf 12416639145)) (lf 7584194605) (lf 10201137176)) (node (node (lf 51129237020685) (lf 1044916484659019796) (lf 51129237020685) (lf 51129237020685)) (lf 99740291233317385788735498) (lf 974959) (lf 783720897994670124)) (node (node (lf 1368103) (lf 936839987327270950) (lf 1368103) (lf 1368103)) (lf 1531287651155091538) (lf 3547567) (lf 116556554731592))))) (node (node (node (node (node (lf 155655) (lf 116556554829908) (lf 155655) (lf 155655)) (node (lf 96218610196615) (lf 8560136018197622521894) (lf 96218610196615) (lf 96218610196615)) (lf 16443416787) (lf 3342663)) (node (node (lf 1140957195) (lf 7453151215494289850380) (lf 1140957195) (lf 1140957195)) (node (lf 59926403915789) (lf 8117414167024857743410) (lf 59926403915789) (lf 59926403915789)) (lf 1585320401457250336) (lf 3359103)) (node (node (lf 15944596496403) (lf 8560027921910960783380) (lf 15944596496403) (lf 15944596496403)) (node (lf 1531963) (lf 990902975944425546) (lf 1531963) (lf 1531963)) (lf 7584210991) (lf 10201530392)) (node (node (lf 85837127663781805736280076) (lf 7453232293481722200100) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 7315529803) (lf 3219847) (lf 116559775957036))) (node (node (node (lf 2483134469) (lf 81371108990996) (lf 2483134469) (lf 2483134469)) (node (lf 7046766631) (lf 7453313361573549899818) (lf 7046766631) (lf 7046766631)) (lf 14430036119) (lf 3473751)) (node (node (lf 774698310208405636) (lf 9002749775282748817420) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11745444006) (lf 9003056040948131495986) (lf 11745444006) (lf 11745444006)) (lf 7852630117) (lf 917571)) (node (node (lf 1237015) (lf 990873288056373268) (lf 1237015) (lf 1237015)) (node (lf 12685107373) (lf 990907373990936658) (lf 12685107373) (lf 12685107373)) (lf 7852679251) (lf 10469965852)) (node (node (lf 221207) (lf 936838887815643172) (lf 221207) (lf 221207)) (lf 114912858300559) (lf 3293461) (lf 11677925422))) (node (node (node (lf 13355901063) (lf 1044938474623066172) (lf 13355901063) (lf 13355901063)) (node (lf 127555698237604) (lf 1098976173398310960) (lf 127555698237604) (lf 127555698237604)) (lf 120960977551514) (lf 3260771)) (node (node (lf 11745222791) (lf 9002839847275296391180) (lf 11745222791) (lf 11745222791)) (node (lf 11216124826914660876304) (lf 8117477222917199183932) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1908841) (lf 783705507516235792)) (node (node (lf 1253401) (lf 8560117993903508357140) (lf 1253401) (lf 1253401)) (lf 1736836) (lf 8121147495) (lf 100066832859176)) (node (node (lf 6509830169) (lf 7674692301558441803812) (lf 6509830169) (lf 6509830169)) (lf 7584096337) (lf 3260709) (lf 12483264570))) (node (node (node (lf 1812045835) (lf 1098992666073096272) (lf 1812045835) (lf 1812045835)) (node (lf 33538393350187) (lf 111057922768944) (lf 33538393350187) (lf 33538393350187)) (lf 6241820701) (lf 3178869)) (node (node (lf 1204243) (lf 8560235083095773691916) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 8560199086184591867974) (lf 101717107957911) (lf 101717107957911)) (lf 1925227) (lf 79172354179088)) (node (node (lf 10537361555) (lf 909808495837659156) (lf 10537361555) (lf 10537361555)) (lf 5436416071) (lf 68727732084845) (lf 92366493515816)) (node (node (lf 1351717) (lf 936838889694953508) (lf 1351717) (lf 1351717)) (lf 102158438020455122562727954) (lf 3162419) (lf 14630649946)))) (node (node (node (node (lf 1138821) (lf 936825694683004940) (lf 1138821) (lf 1138821)) (node (lf 6715398561535624495238) (lf 8117513239619590307878) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 14832803989) (lf 3490125)) (node (node (lf 1946296333) (lf 666609717912698892) (lf 1946296333) (lf 1946296333)) (node (lf 103915460059277) (lf 9002902918560800620594) (lf 103915460059277) (lf 103915460059277)) (lf 106994141370981130044981282) (lf 9664225296)) (node (node (lf 83418980732527781374738436) (lf 747678909252026388) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94905178124558541550600218) (lf 1098989367538319434) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 62129856946281) (lf 92369446043676)) (node (node (lf 121506572230797) (lf 747687705345048612) (lf 121506572230797) (lf 121506572230797)) (lf 7315480589) (lf 3326211) (lf 11543642156))) (node (node (node (lf 1155205) (lf 945846088077295652) (lf 1155205) (lf 1155205)) (node (lf 57728185999397) (lf 7748542331546732412970) (lf 57728185999397) (lf 57728185999397)) (lf 14363033752) (lf 3391835)) (node (node (lf 1171471) (lf 8560054939110678544396) (lf 1171471) (lf 1171471)) (node (lf 26941189365777) (lf 9002920936257845018680) (lf 26941189365777) (lf 26941189365777)) (lf 1908965) (lf 116553870278691)) (node (node (lf 5838675991) (lf 7305712375291212873748) (lf 5838675991) (lf 5838675991)) (node (lf 103916332482716) (lf 9003056064037875679324) (lf 103916332482716) (lf 103916332482716)) (lf 7718199347) (lf 981870488995971100)) (node (node (lf 1319067) (lf 1098968476816900132) (lf 1319067) (lf 1319067)) (lf 114363102445710) (lf 3375389) (lf 12214403126))) (node (node (node (lf 2751668231) (lf 1044943972181205062) (lf 2751668231) (lf 2751668231)) (node (lf 90068884478223274941366282) (lf 1044936275599491120) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 68725987057755) (lf 3211625)) (node (node (lf 26939175854093) (lf 7674737324360576057356) (lf 26939175854093) (lf 26939175854093)) (node (lf 11289920815357025861650) (lf 8560226102284798001212) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 66528037642341) (lf 113259361976336)) (node (node (lf 10330428900450345598996) (lf 7674692292762348781588) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1630279) (lf 66528440393833) (lf 116559507521576)) (node (node (lf 1319069) (lf 8560181053094384680996) (lf 1319069) (lf 1319069)) (lf 62128917192721) (lf 3211559) (lf 917576))) (node (node (node (lf 2885902347) (lf 1098993765584724050) (lf 2885902347) (lf 2885902347)) (node (lf 24741897609229) (lf 1044949469739221040) (lf 24741897609229) (lf 24741897609229)) (lf 14832845012) (lf 3252619)) (node (node (lf 5570453523) (lf 990868891083964428) (lf 5570453523) (lf 5570453523)) (node (lf 101167352135830) (lf 9003002008747719229510) (lf 101167352135830) (lf 101167352135830)) (lf 7181262891) (lf 6346436649659320827928)) (node (node (lf 14698111123) (lf 8560226080294565445652) (lf 14698111123) (lf 14698111123)) (lf 1663051) (lf 68726792364093) (lf 981877084186689576)) (node (node (lf 10773348923200854310916) (lf 8560280132286187012132) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1089988771796639890) (lf 3424567) (lf 983136)))) (node (node (node (node (lf 1204359) (lf 76973062479884) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 1044926380263669798) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 16443482325) (lf 3342673)) (node (node (lf 86321394720907) (lf 6936714439023520940044) (lf 86321394720907) (lf 86321394720907)) (node (lf 103365704237196) (lf 9002920932959310135346) (lf 103365704237196) (lf 103365704237196)) (lf 1876131) (lf 11544059948)) (node (node (lf 10182981046451145187332) (lf 7453250299084138692628) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 103916399583387) (lf 9002956978249003581520) (lf 103916399583387) (lf 103916399583387)) (lf 62129722499121) (lf 94568469331996)) (node (node (lf 121508719763613) (lf 7453250307880231714852) (lf 121508719763613) (lf 121508719763613)) (lf 7315628045) (lf 3326217) (lf 819749696624312364))) (node (node (node (lf 1105927) (lf 1098968476817285156) (lf 1105927) (lf 1105927)) (node (lf 7046897705) (lf 8117504234619358806058) (lf 7046897705) (lf 7046897705)) (lf 1794139) (lf 3408225)) (node (node (lf 5301739535) (lf 909804095509233676) (lf 5301739535) (lf 5301739535)) (node (lf 62125695688721) (lf 9002956965054864048184) (lf 62125695688721) (lf 62125695688721)) (lf 7449944167) (lf 92368640737296)) (node (node (lf 12282175639) (lf 8560090972305744085012) (lf 12282175639) (lf 12282175639)) (lf 12685090977) (lf 68727597867109) (lf 7600833269868454576168)) (node (node (lf 1269903) (lf 9002812838871671652388) (lf 1269903) (lf 1269903)) (lf 7583965263) (lf 3359007) (lf 12214730806))) (node (node (node (lf 4899151889) (lf 945866978798223434) (lf 4899151889) (lf 4899151889)) (node (lf 102815948431499) (lf 1044938474622779440) (lf 102815948431499) (lf 102815948431499)) (lf 68725718605853) (lf 3285391)) (node (node (lf 5436219409) (lf 8560199054298754662412) (lf 5436219409) (lf 5436219409)) (node (lf 1089971177395601554) (lf 8560235109484052758588) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 62129453998121) (lf 9664593936)) (node (node (lf 12416458905) (lf 7453376399873705295892) (lf 12416458905) (lf 12416458905)) (lf 56630687883271) (lf 1693419988264484920) (lf 11275206696)) (node (node (lf 303139) (lf 7748542328248197529636) (lf 303139) (lf 303139)) (lf 14027440272) (lf 3162411) (lf 13825441870))) (node (node (node (lf 10403029131) (lf 1098999263142862940) (lf 10403029131) (lf 10403029131)) (node (lf 33538393350181) (lf 115455969345584) (lf 33538393350181) (lf 33538393350181)) (lf 794719) (lf 3506553)) (node (node (lf 14161191059) (lf 1098955282677858316) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136281) (lf 7748569370736682729546) (lf 66524279136281) (lf 66524279136281)) (lf 68727060930661) (lf 95667712540696)) (node (node (lf 15944730714125) (lf 8560280123490093989908) (lf 15944730714125) (lf 15944730714125)) (lf 6107521035) (lf 14020088509751603462204) (lf 92367299149864)) (node (node (lf 8412490009117514285188) (lf 9003056033251550101540) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 51132995624981) (lf 3522875) (lf 1015928)))) (node (node (node (node (lf 106501) (lf 936830092729516052) (lf 106501) (lf 106501)) (node (lf 57727112241189) (lf 936842186350526506) (lf 57727112241189) (lf 57727112241189)) (lf 47834326425623) (lf 3342675)) (node (node (lf 95118293082253) (lf 7748371178268217606156) (lf 95118293082253) (lf 95118293082253)) (node (lf 91277957943850287122169870) (lf 8117513246216660074546) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1876069) (lf 14227767331)) (node (node (lf 117108525703317) (lf 846758097833033748) (lf 117108525703317) (lf 117108525703317)) (node (lf 68723570860077) (lf 1044949470007853136) (lf 68723570860077) (lf 68723570860077)) (lf 13577312605488242360368) (lf 10469572636)) (node (node (lf 8117288054694580748428) (lf 765702103854563364) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1695823) (lf 3522833) (lf 102266258800686))) (node (node (node (lf 4765048839) (lf 7248273456) (lf 4765048839) (lf 4765048839)) (node (lf 128105521160357) (lf 1044928579286925354) (lf 128105521160357) (lf 128105521160357)) (lf 121510733439179) (lf 3514795)) (node (node (lf 11745239183) (lf 76973062094860) (lf 11745239183) (lf 11745239183)) (node (lf 62125695639569) (lf 9003056044246666379320) (lf 62125695639569) (lf 62125695639569)) (lf 6912794663) (lf 94567664025616)) (node (node (lf 12282159239) (lf 7453313349478921994260) (lf 12282159239) (lf 12282159239)) (lf 614467) (lf 16443654356) (lf 774711502937882664)) (node (node (lf 2214830105) (lf 828752498637864996) (lf 2214830105) (lf 2214830105)) (lf 62127843434513) (lf 3522847) (lf 116560715481146))) (node (node (node (lf 9740205152083120275460) (lf 1098989367538212938) (lf 9740205152083120275460) (lf 9740205152083120275460)) (node (lf 8633913990596238000266) (lf 1098987168514752560) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 8389402717) (lf 3457393)) (node (node (lf 87970662170764) (lf 8560226075896518934540) (lf 87970662170764) (lf 87970662170764)) (node (lf 93696104730989123407855638) (lf 9003002003250161090620) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15638249700) (lf 79172353982480)) (node (node (lf 3959660571) (lf 9002902902068126203924) (lf 3959660571) (lf 3959660571)) (lf 98531217821735768159698950) (lf 8389615707) (lf 927833887450136616)) (node (node (lf 1351843) (lf 9002920925262728740900) (lf 1351843) (lf 1351843)) (lf 50033618214931) (lf 3359023) (lf 14362083414))) (node (node (node (lf 11476885643) (lf 6051198665889813790732) (lf 11476885643) (lf 11476885643)) (node (lf 59927477755949) (lf 127550597431344) (lf 59927477755949) (lf 59927477755949)) (lf 1585320401457348688) (lf 3391869)) (node (node (lf 14161240211) (lf 7305649324896429572116) (lf 14161240211) (lf 14161240211)) (node (lf 12416639129) (lf 8560235117180634153034) (lf 12416639129) (lf 12416639129)) (lf 8389500973) (lf 113259898847256)) (node (node (lf 51131384569877) (lf 9003056024455457079316) (lf 51131384569877) (lf 51131384569877)) (lf 119860593516682) (lf 14093861976347205419070) (lf 100067101294636)) (node (node (lf 30239724216359) (lf 990883183661023270) (lf 30239724216359) (lf 30239724216359)) (lf 14832804051) (lf 3162439) (lf 7516979272))))) (node (node (node (node (node (lf 155659) (lf 666609717040283660) (lf 155659) (lf 155659)) (node (lf 100616656707719) (lf 7748542329347709157414) (lf 100616656707719) (lf 100616656707719)) (lf 14295916693) (lf 3424585)) (node (node (lf 1946263563) (lf 7674512144379207122956) (lf 1946263563) (lf 1946263563)) (node (lf 59927477723149) (lf 7453376416366379712562) (lf 59927477723149) (lf 59927477723149)) (lf 876647) (lf 3383707)) (node (node (lf 46730922074131) (lf 738671709997269012) (lf 46730922074131) (lf 46730922074131)) (node (lf 33539064487979) (lf 9003002010946742485066) (lf 33539064487979) (lf 33539064487979)) (lf 7449960527) (lf 10201563160)) (node (node (lf 85837127663781805736230924) (lf 7674593222366639472676) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 5436432397) (lf 3260675) (lf 117659287601196))) (node (node (node (lf 2483200005) (lf 891802892548751396) (lf 2483200005) (lf 2483200005)) (node (lf 3288670245) (lf 846770195682263082) (lf 3288670245) (lf 3288670245)) (lf 118211594469526) (lf 3490135)) (node (node (lf 774704907479523466) (lf 7674593209172499939340) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11745443982) (lf 1098976173398786098) (lf 11745443982) (lf 11745443982)) (lf 7315693605) (lf 983075)) (node (node (lf 1677910035) (lf 1044916484390125588) (lf 1677910035) (lf 1677910035)) (node (lf 12685107357) (lf 9003002015344788996178) (lf 12685107357) (lf 12685107357)) (lf 7852679219) (lf 10469998620)) (node (node (lf 221199) (lf 990882084149395492) (lf 221199) (lf 221199)) (lf 114912858267791) (lf 3326229) (lf 11677958190))) (node (node (node (lf 13356032135) (lf 909835982755938374) (lf 13356032135) (lf 13356032135)) (node (lf 1400875) (lf 846777889042399280) (lf 1400875) (lf 1400875)) (lf 120410617757850) (lf 3309923)) (node (node (lf 13892706439) (lf 7748479264659274694668) (lf 13892706439) (lf 13892706439)) (node (lf 1466419) (lf 9002920938456868274236) (lf 1466419) (lf 1466419)) (lf 66528037642343) (lf 100065222246416)) (node (node (lf 1677910037) (lf 828743702544842772) (lf 1677910037) (lf 1677910037)) (lf 1867908) (lf 8121147479) (lf 102265856147496)) (node (node (lf 6509830161) (lf 8117414159328276348964) (lf 6509830161) (lf 6509830161)) (lf 6510223377) (lf 3309861) (lf 13825065032))) (node (node (node (lf 2885787659) (lf 990907373118521426) (lf 2885787659) (lf 2885787659)) (node (lf 26941055131661) (lf 1098989367538040880) (lf 26941055131661) (lf 26941055131661)) (lf 68725718556701) (lf 3277173)) (node (node (lf 1812111379) (lf 945832894810177548) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 8117504250012521594950) (lf 101717107859607) (lf 101717107859607)) (lf 7315742795) (lf 79173159485456)) (node (node (lf 10537361547) (lf 9002920916466635718676) (lf 10537361547) (lf 10537361547)) (lf 7047028807) (lf 68727329366109) (lf 92367298822184)) (node (node (lf 10773096719422698307588) (lf 9002947946860493013028) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 102158438020456222074355730) (lf 3277107) (lf 14630715482)))) (node (node (node (node (lf 1204357) (lf 945832893937762316) (lf 1204357) (lf 1204357)) (node (lf 8486322024707362447522) (lf 8560280133385698639910) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 2007253) (lf 3359055)) (node (node (lf 3020038157) (lf 9002677717688710758412) (lf 3020038157) (lf 3020038157)) (node (lf 103915460010125) (lf 7748542335944778924082) (lf 103915460010125) (lf 103915460010125)) (lf 1892581) (lf 10201096216)) (node (node (lf 10182981046451145187346) (lf 9002758786880050085908) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 94905178124557991190806554) (lf 8117513262709334491216) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 62129856913457) (lf 756690504137375772)) (node (node (lf 121508719730843) (lf 765702099828031524) (lf 121508719730843) (lf 121508719730843)) (lf 7315628113) (lf 3178761) (lf 11543707692))) (node (node (node (lf 11074183301) (lf 990882084351082532) (lf 11074183301) (lf 11074183301)) (node (lf 7046766629) (lf 8560199070791429079082) (lf 7046766629) (lf 7046766629)) (lf 14363033752) (lf 3490139)) (node (node (lf 1140973579) (lf 765688909715030028) (lf 1140973579) (lf 1140973579)) (node (lf 62125695688749) (lf 8117504242315940200504) (lf 62125695688749) (lf 62125695688749)) (lf 15638241445) (lf 83572547584016)) (node (node (lf 5838921751) (lf 7453286327881157722132) (lf 5838921751) (lf 5838921751)) (node (lf 516155) (lf 1098999263142969436) (lf 516155) (lf 516155)) (lf 16443662547) (lf 85770229252124)) (node (node (lf 1319063) (lf 7453286336677250744356) (lf 1319063) (lf 1319063)) (lf 113813011087502) (lf 3391773) (lf 116560447045686))) (node (node (node (lf 4899151879) (lf 108858899685446) (lf 4899151879) (lf 4899151879)) (node (lf 90068884532266470469812234) (lf 101162317971504) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 53332555816989) (lf 3309929)) (node (node (lf 3288473615) (lf 8560181039900245147660) (lf 3288473615) (lf 3288473615)) (node (lf 102816619585683) (lf 936852083834486844) (lf 102816619585683) (lf 102816619585683)) (lf 66527500738633) (lf 116557896908816)) (node (node (lf 10268893333) (lf 8117414150532183326740) (lf 10268893333) (lf 10268893333)) (lf 47834058006599) (lf 66528306077753) (lf 117659019165736)) (node (node (lf 10805780625) (lf 891802893421166628) (lf 10805780625) (lf 10805780625)) (lf 101553901350691461298454544) (lf 3227943) (lf 983112))) (node (node (node (lf 5033385995) (lf 1044956066809110620) (lf 5033385995) (lf 5033385995)) (node (lf 59926403964965) (lf 114356457701424) (lf 59926403964965) (lf 59926403964965)) (lf 14832844956) (lf 3375481)) (node (node (lf 10134659219) (lf 9003001976861882023948) (lf 10134659219) (lf 10134659219)) (node (lf 101167352037526) (lf 1044943972449714246) (lf 101167352037526) (lf 101167352037526)) (lf 15772246187) (lf 92369177608216)) (node (node (lf 14698111115) (lf 936830093601931284) (lf 14698111115) (lf 14698111115)) (lf 6107553867) (lf 14020088513050675347548) (lf 981877086065737768)) (node (node (lf 95119098552453) (lf 990882085223497764) (lf 95119098552453) (lf 95119098552453)) (lf 1089990970819895442) (lf 3522871) (lf 1015904)))) (node (node (node (node (lf 1204363) (lf 1098955282677751820) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 1098969576329019430) (lf 1384489) (lf 1384489)) (lf 14832803989) (lf 3162451)) (node (node (lf 95117487743115) (lf 7305649320498383061004) (lf 95117487743115) (lf 95117487743115)) (node (lf 103365704188044) (lf 7748569357542543196210) (lf 103365704188044) (lf 103365704188044)) (lf 1925351) (lf 11678277678)) (node (node (lf 86321931657363) (lf 8117333085738890510356) (lf 86321931657363) (lf 86321931657363)) (node (lf 103366643826842) (lf 8560280156475442823248) (lf 103366643826842) (lf 103366643826842)) (lf 62129454063665) (lf 95667980976156)) (node (node (lf 121506572181645) (lf 7674611236765148987428) (lf 121506572181645) (lf 121506572181645)) (lf 1495254456089575498) (lf 3293453) (lf 94565516771372))) (node (node (node (lf 122887) (lf 945847187588923430) (lf 122887) (lf 122887)) (node (lf 101716168335525) (lf 936842188229836842) (lf 101716168335525) (lf 101716168335525)) (lf 51133398278219) (lf 3440993)) (node (node (lf 5301985295) (lf 936825693676109836) (lf 5301985295) (lf 5301985295)) (node (lf 26941055115281) (lf 8560280143281303289912) (lf 26941055115281) (lf 26941055115281)) (lf 7986815079) (lf 756683907067609104)) (node (node (lf 14429659287) (lf 801722104780570644) (lf 14429659287) (lf 14429659287)) (lf 1548473) (lf 68727597867093) (lf 7895981175048344272936)) (node (node (lf 1237135) (lf 7674674287159932289060) (lf 1237135) (lf 1237135)) (lf 53331750412361) (lf 3440927) (lf 12214796342))) (node (node (node (lf 4899282961) (lf 990902975072010314) (lf 4899282961) (lf 4899282961)) (node (lf 129205167038635) (lf 103361341259824) (lf 129205167038635) (lf 129205167038635)) (lf 6510321749) (lf 3375473)) (node (node (lf 82209907429036952849072140) (lf 9002920912068589207564) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1089973376418857106) (lf 945859283089244220) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 66527500509225) (lf 9664659472)) (node (node (lf 828750302635278484) (lf 8117459186528457113620) (lf 828750302635278484) (lf 828750302635278484)) (lf 98530627489893313900199942) (lf 1693419988130267192) (lf 11275272232)) (node (node (lf 319523) (lf 8117477209723059650596) (lf 319523) (lf 319523)) (lf 1712272) (lf 3260715) (lf 14227865684))) (node (node (node (lf 11476770955) (lf 127550597431391) (lf 11476770955) (lf 11476770955)) (node (lf 26941055082509) (lf 1098993765584617520) (lf 26941055082509) (lf 26941055082509)) (lf 778331) (lf 3187075)) (node (node (lf 12013723795) (lf 738671705970737172) (lf 12013723795) (lf 12013723795)) (node (lf 66524279021593) (lf 8560226109981379395658) (lf 66524279021593) (lf 66524279021593)) (lf 8389533805) (lf 100065759117336)) (node (node (lf 33537051025429) (lf 990873289130475540) (lf 33537051025429) (lf 33537051025429)) (lf 58829979639883) (lf 1007735) (lf 92367299215400)) (node (node (lf 1026913085091496068) (lf 1098968476817391652) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 64327135158293) (lf 3277117) (lf 100063074910262)))) (node (node (node (node (lf 172037) (lf 945837291984273428) (lf 172037) (lf 172037)) (node (lf 3288670247) (lf 93465736511530) (lf 3288670247) (lf 3288670247)) (lf 12618104422856248672278) (lf 3424597)) (node (node (lf 95118293049477) (lf 8117306059743079727116) (lf 95118293049477) (lf 95118293049477)) (node (lf 91277957943850287122137102) (lf 8560235103986494619698) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 7315726437) (lf 14227767363)) (node (node (lf 117108257235077) (lf 891794094777827348) (lf 117108257235077) (lf 117108257235077)) (node (lf 68723570860061) (lf 9003056057440805912656) (lf 68723570860061) (lf 68723570860061)) (lf 13577312604388730732592) (lf 116558702215196)) (node (node (lf 8117414157133615939732) (lf 828752495148138532) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 100949364644900102929465358) (lf 3178773) (lf 11677532206))) (node (node (node (lf 11208351879) (lf 7248535600) (lf 11208351879) (lf 11208351879)) (node (lf 101166412513444) (lf 1098971775352274986) (lf 101166412513444) (lf 101166412513444)) (lf 120960977617098) (lf 3539297)) (node (node (lf 13892722831) (lf 7674647252368028483596) (lf 13892722831) (lf 13892722831)) (node (lf 11215841098488869093392) (lf 1098979471933669432) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 15638257863) (lf 774698305577123856)) (node (node (lf 14429642887) (lf 7674674278363839266836) (lf 14429642887) (lf 14429642887)) (lf 680003) (lf 134706416615636) (lf 95668786282536)) (node (node (lf 2214830097) (lf 9002839860469435924516) (lf 2214830097) (lf 2214830097)) (lf 6510223433) (lf 3178789) (lf 12483035194))) (node (node (node (lf 9740205152083657146372) (lf 945870277333106768) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 8633913991695749628042) (lf 936859778536783920) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 6510321693) (lf 3482023)) (node (node (lf 936836693155233932) (lf 936825695555420172) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 93696104730989123407757334) (lf 1044938474891575356) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 128108541542568) (lf 927820694518611984)) (node (node (lf 6107144219) (lf 7748542319452104507412) (lf 6107144219) (lf 6107144219)) (lf 117661570228358) (lf 8389615675) (lf 954855485617012776)) (node (node (lf 1368227) (lf 7748569349845961801764) (lf 1368227) (lf 1368227)) (lf 102158438020456222141603906) (lf 3457327) (lf 14362280022))) (node (node (node (lf 13624500363) (lf 6789068428839538032652) (lf 13624500363) (lf 13624500363)) (node (lf 59926672416781) (lf 1099005860212703280) (lf 59926672416781) (lf 59926672416781)) (lf 12986944728738600452128) (lf 3416479)) (node (node (lf 14161436819) (lf 7453223277486374420500) (lf 14161436819) (lf 14161436819)) (node (lf 101717107875993) (lf 945866979670638666) (lf 101717107875993) (lf 101717107875993)) (lf 110016824881924623630630956) (lf 117657945423896)) (node (node (lf 51131384569869) (lf 1098959680724369428) (lf 51131384569869) (lf 51131384569869)) (lf 128656686538890) (lf 3162371) (lf 102266124582956)) (node (node (lf 88859811084653856798556166) (lf 1044926379994775590) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1745107) (lf 3211591) (lf 8053981256))))))
set_option maxRecDepth 524288 in
private def p18058 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17e43404ba187821f3a33dc1c1174119660b884448c1b1d5c3f887cf09aa0f0418d87f509ee19ec28f86610cb2183432a8bbf0e4a1fb422e85730abe0c9c3e14bbf8fe21fd427b83c1063611a42b9855f0f860c943c78091073519ee27b831b057a0ae415986d70f1e1e9405e832b064a1c943e1846902ba157c2b9867b0be60c3412382a6976f02f41534ba189062e665c58184972f18ec2f04b7980f202a25b5c63b0cc11666307859896cf1024239428f851e07ca5b0c4ad06852d662af8bbe8d17157421c46898ae61a1e32a86348d0b08944d446638b1616ea2cec0d70a361674331467f88c22f122fac5f50c7d19f62b884a50ae5176e0ec85da8cef077c5db467386ce2e82336c4a516d5199e2548b6683fb0acc0fe465f85ea2d62143c283050d0a7e199829e8c9b04d45cb463d83aa2e62318c33b0c9918be0138b608bf707545bc41e783aa079a14ec3330539093e0ec824e849b0764126437b867a0dea1adc33b06b50b7e19882de8403075c10041ff83ae07fa170c33105c10b6e19882da83d707540f541ed83aa07b2166c1db05990f8e19f83e286af0cec1ab435986760d621aec33b06b90f7e19f83de87cf0cfc1f343e1867e0f8221dc47708750e7e23d839e8b6f17ec2db45f58bf617d22f7c5fb0bdd16762fd859c835718f40d5460d8c7a18322fcc63d0c5d00262fc80088b9317e42e445958bf216522f4c5f90bd1162e318858a8b2f18c42cb461b8c62186a32ec65f0cb9184e32f86128bbf197c2ef461f8ce6187a311c6730c45181e33986068cab19fc33e462d8cfe18b2305c67f0c15191634386448b1b1a1c2c6462b8d0e18aa310c6870c41183e343860e8be71a1c2f945eb8d0e17aa324c6550ccd17de32a85f68bc719b42f146418cee19022bfc6770afd185e33b86168afb1a2c2be46478d1215f2322c6850af91236322848c8c87190c24646418c8212322dec649091916ee323848c835716ec0d545b98b7206aa2dbc5bd035516d62db81aa8b1b16d40d540098b1a00222c5c58b0011161e2c380088b07160c004457f8afe0022187c32f061d0c2e197830a861b0cbc186443988ee10e220fc479083d108623c8420874311ec1d043e5867e0f925e2c475090111f623a847c88ff11d423f4b9389862e4a0f9c1dd03e5120e0e3848296d3129c5b44b7786762dda5e1c02d068d2d2e2568b4a96a300c45a841f783ba07da12dc1e104b52cfe0f18b3e8427077c109420f83be083a10ac1df042909760f0825c85a3078c16842d583c60b52106c1df04192f06060854085a7078c16942d783c60b5a12fc1e104bd2e7e0f08b9e973707745cd4b7d83c62df25a6c02d16992efe19287c2977b038401f8210977705345dcc6370b5319cc2d44bb7854e08325dac1890371104e209853c8c4f18f431345ed8ce617b25d9c1cf01c12ec62d28668975f03140608018975b05740c14bab838218fc0c185b38bf616ca242c4750909137e26084de975318dc338c6730ce102ae25980aa81ff14c407f83ec974f06b40d981568bb713a4033848d049a19242fc85da8597076c1654ba58392055a143c27d050e224a5d1c0f507d92e8625c803b09b6193e02f86098c9e164e31885928bbb18242ee429f81660a7a5cfc4ef00fe09725cec1cd067107e60ee828f03f12e6e259803303ed2e66075802707ee2d8433a81108b4b18c42d241f3805607ca5cbc1e3026603dc109849905a907e601581f88817102c29e45a78bf2169a055c03301552d062618b40972b141419982b501660a72241c475079a120a5b9c4a500422dca2f2c6770bc90b7619882dc97270b8c5a0437d80f20df25c8c16b02ce0df25c7c13b003205940dc4b8d8d0e17725c5c6350b5f19fc2d74b8983a627ee05e80e083eb269410d89fa815707740fa40a7814e0034055421183be08425c3c07906fd2d060ef8b4081c7074c0714b858a0a0acc28e41fd8a0a07f414f4b8380f20e0231dc63d0c752e060e980e0805300a4077801896ff00c41a34b7d8a6203fc16a4b7b817a074c06e4b79894607aa5bbc4bd007a0d6a5bac05d0cf317042c8c6790b212dce0ea828303d92dc60b9847096df08bc0f44b6d891e0d825b5c56707f214ea5b4c1d5004a0a140f646518cda19425b3c5690a752d960a082ec96c70fdc075811296c312a40f64b5f867e149407583e496bb044c33ac5c50b4719542d145ab8b5618f433a4b5b83620aa25acc3310256152416f85550bd61a1c3374b5780ee0282078c4ef00fe0dfa077c0f101de06e25aac27113312d4e2e986038c62180a304c6870cad17f633b86088b0316042fe45d58cee175230cc137037116262c486188c9b12e41ac45858b0a19322f3c5890bcd17fe2c285fe96a310441a24b4f89660d1a2e6c6790b992d362568346969710441a44b49896612b445045cb8cee172a5a3c1dd03f1166e31c813f8cbe166a09dc13b027e00625a2c13d027200625a1c133026200625a0c04704252cfe07982d48a83094c153453d8a82124c29e48a9915e22a41428a1e915f09e413b8263115d263e44989ab04e6263a59ec16702d60e020f4c1d503d12cee0b483168dbf2cec36f87fd078e1b7236fc3bf07860ecc36f4b3b87821fe61e283b50ff12ce601f804303712cde11b8296869700b41a54b35803e0074010887c966709c413e8283131d) (q (ReplayFast.packedGroup 6 0x19d42fd4bcb86ce12e45d1c03b06b52e8601381110cea07aa5ccc42317452cee21184bf06c503d607a8120959f07b429c8a538c921712526c5270a7117c628285f093770cbc2af8644933f07840ef82a48ae7157c2b9454180322ebc2a047f589622f0a3f8c547025a10823f6c1d106711f9e010822b0952017c33c81ea8fbf02e405d8018861705742af830a85bf152c09782de8fa711840c247cf825a151c20f44f988d213e23e1ca7d044e27ca3dbc22b135113e618f84f88f4b1e944dd822714991e96119822f133d1e3e31b86390ce219742aa857b0a311dde24287570bdf17bc31f402980ee0784014444f8382057c2278b9917891d5e17a812b0a920b7a396c72d050a09fc4d4472d917609e4450472b93e629f413b88f08e4b13443bb4705865e157c28186448283050421340fd8a8e154a07cc0fd01f206e2375c45d08be112c39646d788ba117c37546a9875e0f42343c45d08be115c39546838016004c054467b82d206e2331c0c9075919362b18bc6861b06fc046830c89c719145ee44e189c2123c271459b8b36035a316c363075d082606282090551188608c811f003116e62dc80d68c2300e410045f1856a146a2d4c4590b51177622c81c50b3916ce22c855f0b5315c434384828b3b2f1434385708b330aa41028209060515e65d782a88a3f0324154418383061842190c2fb064113e60ae855f0b6606121cdc0390976198a1ccc32f0be616341858125058e0bb2190c203055206dc1774251864a094212bc0c9054d05fe2c585d882f307ec26282428117022c3f8412984ae0c62056c1b501c1022e5d0817f011604a405687f10f1e0abc5c487a482b705ac0dc40ad815a022c04e812901c502b6392812902b61fd4056878f064213f456740ad8e4a1fd41cd839908d2022c094815b09f20c7c3e181d3067209443f687f105e21e9423a847f09ee0ccc15986330eae0bec18087b70e0a04ac0bc8b81015a163227cc4f90fe9059e12a816689f304a40ad87f109ee2b3a1cdc39901161fb42bc87f0873307043f6436d8b320e7a0c0c10903010c763168634861b13dc2ce408b8dae022c0ad87f1173a05fc15e8757060217c20bfc7f10fea04a427b8a6e81171fc439286d7025205fc3c7808b0576029c45b417f8e4a05fc3d2815b0fda09443e1815d011a117c33d831f0fe905fe0ad87ed179e04a405982b502fe020406b813f0c721a043fa417f856a294c45b8bcd02fe120a0fec6210c6612120b3c2cf003104a60b387ed0fe20f5c0ad81d3067204a40e081c50e4a1c14180875705660ae43d284d50f1d04a63f6815b07ae059c3fa845d03a60ce43f886a908fe18dc31a85ed0caa04a43c782b9055e13e43ab87a50e4a0bec05e82a90f6e2f54102854b01ba1f7c0d0c095033702645c741298fe21fb41eb816703421c9404e819b16f61e92093c129024e0b2c2f385868337056c3fa845d08fe18dc2d481d306720bc4159875706020bec38287b7025603740da819b020605320d0c3d70fea117423f86330be606843d280bd17960a9c3e181bb848e068e0ae830c8343056c1eb87f508ba11fc31a860b0c6613dc0e9833905e211d419982b30eae0c0417d87050f6e04ac0bc858d015a0374040839a82f31edc31a86550c1618dc2f6815b02b2057c0ae87e70f860c5c1638b7d05ba111c2bb836d0ae605e41cc41678fda059c0e2870503821c940dd81a303421fc41eb815b173a0bf418087f50f6e1d5c27b81fd0f4a02f415484d50f1e295c18e87c302d22cec32681b889ab02745bd41fd8a0a07f42ee851a82cf1fc426a87ec82cb05940b3801889ab0f5c2bc872502b62e743fa845d09ee11fc31b86390bda197428d851f0af6140c28287d30f4a02fc15484d50f9d15e622f847f0c6a18e432a865d0fea13dc28d85790a0614142b987d30f4a0c7c19080bf0d0513e60ad81d30fea0ce415c82af064213e43ab87a50ae602f42bb8bd505510c3618f830c8b7304fc2dc4bdd8cae146a017c02f168d135626a8bd50ead2f6e26d8bd98b0a17025ebc5270c812f5617881fb04060c043db870502560b7a5e7c1c70fd92f363198b8d172a091c14a459d816614142ce45998b32035a5acc1bf0d021aae18f8bce8d071e3c34187c28d03118423f425184a20c640da8682861b157c18641838c4610820adc7f10fda060c3fa87ed0fe213dc22e815b06360c9c3e1855f0ae61a0431d847c8d4f00b41a2460d83f609022f8cbcd0e0915660ae84c9830a16bc31a847e85f306dc0ab42e18136038a0d3cb4505dd056e3fa87250fda2d643c7832d0fe2056c0c1c3cb0f9d056e18d8461034e1b5c0e984f9060a070423f86370c6a18e42f685af0caa19742b985750aee15e42ad855d0ab2146c28c87e7055e05c43d280bd037204943e784a103821aac35384c90c8212342f885e70552183410b831b03f6080c3db82e105be0b3417c810502b6060a0d3c1c1079a0aec04584830cf618e40d3813f01ad2d665ac87f097a7026c04b8018888b111c22283e908e52f462a5812f08412f3e0ae8461038218d42d7808d03092d6639287f50fda11840e0831b078a13dc23f86350caa2d642b94bcd80aa1f3a5e5c0bd0d07094415345f989ee11a40af855d06de15cc2fc843a8b6715cc2d98682979302fc0704bc782c610ea344c68908fd2efe26183628bf3) (ReplayFast.packedGroup 6 0x18142ca808e810b02141f9896107b211b4239816b088d0216117828503d216fc30b852507020dfc21a8085000a30bc1f34085845e0a140f485bf086a185c0ea8525067e10dc2bf83e7083208bc14281e90b8e164c2168145010a016a21bc22f050a07a42df8581073a021c2e3859707e6001c21b89570d3a0dc221bc22f050a07a42e3859707260e8c4b5837101a224821b8c09306db05cc23942d592fe241c4b28525045e04341c0837f0b7e171c21a839d0b02185c2c9808712b60d8c1d1841912de0f9c1b480d3000a01720adc33f00d20e344bf89070a4a075408685bf0c2e0db4243815b126e03b42bf803b12b60d8c20c837307cd056e4bf8907021a17042c285bf0b960fcc4bb822f02b6184416c82d482b725fc11783711862136c4ad836906c20d8c4b78425074e11b41eb84730396056a1b8c90d0a9e1ab21b6c10d0b7e17f41f9897703aa1494034833f0c8212e44ad8361073a0dec21a846c809f124424e848f067e223443e888f03aa08bc292810d07e616fc2e385c1111216042c98585009e220c25c8c150c82139c1b6404f8c2e1494117836106c61064027888507020e8c21a888707ce0da4002808f97e2017a027c39d0c2e17f429284e708da10d41bd800707cd0136248849d091e006c007800d00160cfc026804f011e223443e888f03aa149408685bf0b02185c1b8888509ce190425c888306c610641ef8435086e11b4444437187020dfc21a839d07be021c20c8363110504361178bfe811f124c248849d091e0cfc278897f120e14940ea822f021a256c1b3803b06e2163c2df805d011e07a21b8c4b90b0219040438371073a0dfc4b2410d845e14941b184190f9224dc2ff86430b7e259430b810d07011f26117852501da30045ff4643845e14942ff85bf0c2e0f7c1c584350c851ab616a82e3128d190e23689768bff07a4140826d12a6246418882d689e3124424e848f072613c448489010bfe23f4615838d11fd17fe292833f09720d9c356838d11fe0dfc1ce80870bfe190c27987fa89e30e4c117828503d216fc2c084f112e20e344b3837f07460e74043895c89e308bc14281e90b8216142df81d5067e14943e4838d09e21494117828503d216fc30b895506c610641ef8435072a11b44b047c98a4a08bc14281e90b7e185c1c08435185e0f7a34ec0d1123d13c625c83670c8213c426c410d886a0f7a027c01b00160434247804f112d021e25c836700760d62027c0eb067e30cc30e85a716c604443e4804f0d3a021c0044c338a4a03ac61783e2985b0b8c10946118976184244bc897046608bc44948978a4a03ac5f881110b3e16842d186170b2217141f185fb08320d8c6098896821b127400d810d185930c625c836709b530b607588a5045e07ac2e385a502222fc60a28432821b03ac24e801b067e04344fb822f17e117362e6858297e327dc0ea8bf103d504361c980eb0922127400d800d067e30b44f3838d13ba0e041bf8c2b086a0e744e884b906ce00ec1ac86ad0c0a18042d380090b12021c1f08c31021930b6075801b067e0754142822f03d22fc62e385a502221f240278bf0809b124424e8c2d009a2cc44fa88f316d2186c075801b001a2da42e385a502220514216841907c210d41c08aef871a2c2a048c393163d0136248848f00360034005804d13e623c40ea8aef0c3a169c2e48b63012218ba577c52501d6006c006800b07c60f9420c843506c60e045778b09007601a461c404d8a4a03ac248849d091e30cc5a4804d187230ec1f2843507020dd446a4c3b83aa187430b85c90cca18bc27e853a809b03ac01d88cf06c610641f1861d0b4e1724088804d03d530e60ea852501d60cfc2bf80090b3e187461ac11107c630c60a28c30986730cc29280eb186a0f8c30e86170b4e19945b1866d02e611cc4f64c359866149420c8c34986f05142174c3581d60e344ec8381086a10b41f281450c3a169c0884c338a4a03ac0ea82850c7a18bc0a285bf0c2e0f8c618c419085d30b64bd897d120a222c6168c2f883210aa616c52516d216fc2e286170c920f7c29d84350ace11b44ba4c2b8922123c1d1836100260dfa2e7c1ff0586178c2e74c27984e07aa614c4a90a4e07ac1658c278bca16fa612c0070599194e32486528bd30b342f485bc984710dc1f24c218afe167a60fc5cb03fd307600780170145306e01c814b00b530662a78538982f0a140f44c1586d212e401d84d900ba0ef41ac4c1386ce301a304c05d0c121362608c51709b1303e25c84d8981b03ac5b1853b08aa0f922ddc6030b75302e043857e9813164c60346138c2618922d5c12d01fa16ac0a64c078076017a168c54f0115005616982d10932005410a436d89720d9c01d85bf0b8e17042c085930b0a18c402f805d09b2070c05a85130a1a0db2602c4ef00fe097a601c51309b1300630d83e297ff00842fd4bfd89d219025fdc49706fd2fe6075852507c52fde1f18bf58b1218025edc4a317b617ea5f9c67903d119d6074867497e316fc2e3857f0b4a021c0894bef87ca186e30d85c68b17162c2e34bed8986011c10a4beb804e052c33a4be98026028a5f3c031082e0d125f2c42306c52f8e1d180f097c310f45c14415896210541a54bdf895a0d2a5a5c03116952f7632884fe97ab00cc2598348979f04445d88538979b144c36a46758222))) (q (q (ReplayFast.packedGroup 6 0x17725d5c6f100aa1e0239bcbbb08fd0ff622383fd08e51ade5d5847e85770abc15d86c28a33134428c46038e6e0ae435b43a18c06309a0c1c1830741314e0e588f6989f08cc6274c51825624da2c1c5910b05313e11389e28eef07143bb4c4d89a2197a625c4b917b516560108367007601742c885c10b2931262a482f50aa9311e2b28644916312544584c45897a0d72621c40916a20ffc4ba80eb164531062048aea987f00842cb836700762dd2160c2c103d122ae455836711590b062e185e30581307e60f85be97bb2f742e1431381f60c4a515ca2b06ce28f261ec02703d10ade15b8c2e987309d413c8277119130ce61782b7185e0ae415e86bc985f30bc3aa418788c21a045c58186856f1e3415b86d4985f1cc415d86b48d6f1ccc15d86b6984f00ec25e81fe97fb106421847438086084a133c74304cd1ea62048344814301d4050474180f20292359c25d064e2d5a156c2ad05760abc15c86b284ff279413f889a85571d043b282ab0f511d0615782b90e81265e02382108ed71dac3b24993805a02a2448cbfd04d2266c1b3899284cf267413388a28e8709fc13488908d8b279413489968d77152418242ad855a1aec15586c4855b0ab415b874298470114212836286270c4c16b4c218eca0adc36e4c1b8daa0ab43d14c19838a1212050c18b0141305e3988b7785661de2301c5d30c062dda608c4d101152ffe608851517fd30464f9851713c9300e20486a6980301d40c580a897fb2ff44f94bff8a26278a39bc733057a1afa39ac7350e660d3c39b4bfd86ce273a5fac4f70f212fc60e08bb097d72eec2424bcd836e03725dfc779056a1af25d8c48109092e662a4855496f32ea424245198a9214642aa865b8ce2196a5b7c0bd05452dae39d873d09a21cca5aec0bd039603825a7c07701492cfe610811295e706b40da80dc912b149c07482cc84f7225413e827b1145225644a827f13952bbe0e580dc8d83034428986c0821700940854541933e15022ccc0c50b31176e13985da95db128460c47fb87ea1fea53fc22318350b5624f82d48ceb009c33a4a5d846a2faa395c72d0e551f4e0e087d2861b0f24186459b838e166a529c025182d256e01381ea914b0fd4452415b83aa056a177c27312b504f609e82ee8b2f00842cb4611844a1842185c31f061527d62008b988d030704340462f83aa18ba4e8c02d16f107e625981f8935b144c39d43a587ee0e924adc06709d209324aac43d070124de2a482dc924f01dc03982a6923f05ac22141b3836606bc0ce4905808206e2372c3bf07860f0437242ef840e0bba3dbc231046a1eda47ec4bb03fd23de05f81b88b370ad405983cd0b36120a465c0b5077a140c1d0425d80ee0972458cb4302ad0e9601383a483fb07140fe87ce914b03ac6114769804e2d740f543b5876a1da244bc6030b8d220e1718b3e90fb0fdc29c476b8ee20edc3b547fb82fa15ac1d24237846e2e6a3e4ca5303d516862c885a08d5b01dc12d469d894608a4608464383b2127c5fe45cf8536173a2ffc4bb007208940ff459789462dba1eec4a303d10d4e1ee83530afd165611785fa8b0f2dac28d44f1807a12f41ac43a58a4a0e945b144db8b12161a240cba90aa911b62048342886f00cc5a743e78062104409043a5976214ea1b8cb6b0a390db6005848f068d0d060238bbe860b11d422c853709022ea42a942d58466300a0adc2850c5d042e5ae8b688127185c2cf409197ea0f7a047c04f06850216277838080c32f640f4404f805a00cc01884b1068212b4026801b80160034007801b009e0fdc0428491093a018447a88a5045e023c1fb849d07ea23bc11781e90b8e16940758bf106da042a047c0eb04c209bc14188b111960974182831102b62302030c00b001a003c00d804f07ee021403089f709220e344ee837f073a023c11989ac811f023c61589d106ce00ec04386050b2a017406583d6811f0e4c4f3406180160034007801b009e0fdc0428491093a08bc0478093161a0dfc1ce82d503d216fc2e385810b26165c0438af307462c841b480d300c20174001809085ab03ac00d800d04c20a041368ae3147e09741828311154e056e2968c270599024e1fb809304ee2a02049c06907ee0fd4597822f03aa03ac00d833f03d216fc2e3857f0b26165c048809300c20344540409380d2012c1b8409182120124049408f80160034007801b009e0fdc042822f093a0a140f485bf0b8e170c2c085970bc60fdc1fa8491011e0dfc1ce808707260244248837f02b6038c5e68a7082b730ac1d28aed07ae03740e58472812303440488c2b14b9023e047838d160d024606880d314e1023e04780d1071a299a047c38d14ce144c1c68a6705860a6423981730126019c519825f04b60ca414b4085966227d44798b690b8e164c0428a7f01a2023c577801b18562bc401d8bf100b5023e4798091166102161138a7e809f1244027897b12fa2414445828516d216fc2e385930b2e0e344b18381086a02141138926810b222c1f98975071a258c30b8525072625b41eb8c2b0196256401d805b028a10b420c83e7000e0dc2027c49309221274247804f02b60b54042890912ce08bc142837f03d20e742df8581010e25741d1839312e10216248849d010a23fc1bf8437073a023a21bc23311ed023e1c98901185623f41b3803b010e) (ReplayFast.packedGroup 6 0xe341ca808117aa2a1c4d784c5068614f41a2804d1539006e1b28bd502060e341ca8081135e26c454e8a87098a006a4d8c10307260e340408c9315260d0c258804f15360fdc54b404f89222f546158345001a013c1bf8a9f15120e741b389b095272f54547801b868614f400d8344935f2f541f68423135e2a1c61f8a93192712b42364a8796c22a824d7c9af06ce2a2c61f8a86935f127c1f68419135e30fc64a89b2935f127c4d78c93150d32565458c93845e320c5e54c099812171a4d8c49f13622a241178c83010d32462c0808698e30e740434c3f887a0fba5e7c2030551283e2a38a0e8b5b0c043f641bb88d22ed42d681bb05212ed60ae831f030915be1178c3e824314940758bce81df03bc0908123029e2ed227ac1cb033d10ee29a84f50add0c7623f831d087501f60f98b7a80f701ec03e4371856a141463883cd06e130a60768c28991f123c1b145cd892e124426e41ff8b9a07fa646c1d900ce15fa2d0c1110b42017a645c0d10c111f2625487c91305321e07583f70a4a0f9260fc02d01452f66251822f0b2e2f646184be1983e07a20b7c737019231e20b6c16f02d921160e98338895712ac26e4197832e14f420781969023004424a8346879f05c418b436589260d0a0b6c16d0031065e40883cf032e21141b283cf10220e44437481190220e3c1c88b4d1029213625483f30ad6260a408c365169a20441c98870908b2f0c40943ad817e0eb241fc03106910f3e1b283cf032e0e3c1c98347005a204241dc02d00f2028a30ac10d105d0f3e0cb8c8706ca21c430a83cf0c3a17241a38033021a20ca30ac3f107f20d240188824879f065c64383df10d60ffc1a4802d072220521b2c46d032f12b40cb836506d221da1b2c369095a124c1b28869009e0e3c3d4886e86cb0ffc1a2800f07da0d94211884c832f065c30a8511079d185641f8517079f11d43fe4199875201020cbc4ad032e204c256839310ed065e25984ad106221dc2488c87079e05cc1c7838510de21645f08197033221a441188450ad20e921e7c02d096612b44188877190e11ec23a883b0a2a09e464580a301960f3c30a85c90c5e208c1c7886f082e1a9a645c079070a2162644c5c902190f7e23b84790a4a0f7a049c09316c5321e43d8393071e205c6018874845b08b44ad4c8588ee11e407583e0990718142c085c90c96165c27d8c0e990300cc2598b4698ff15a425284fe810b01fc0424c79808e31e263ecb39042931ee35a80550ddd31e6261836098ef016402b86ae959f12a45674c758a6e022a637c23b09bd146e28183bd0a35196e32d8c6e98e70f3463886370c7219c432e85510af61472638c1c7079a1212628c4ad0691287650e84e0979b292c527856714a129fe1a082a894a713443aa4a3d826a055a50ec23f09821372507c4d10aa9265e17181008773140c1dc467980620d1208ac3cb18e1043e06882770cf2016a000c1150002043a2c5c58b03cd263e11d84e09153089c3b846098076144c24f823309720d9c30443a589520e92186c01f14fd09b615a830c84cf099c136480185ea31423b8c4a714a51cde261899680370fc400d435386760d4a2f4c1db0bd1049e095812684db263c39b88a904da22f23b5c9f3147a23c23b1c765078a1d8a1e0c3c10ee10ece1e083bf076620021dac76b078a0ed24ffc0bd01b922be4ff822f0436283a342c8af0d0928560718af3035e2f3239bc98f04de22a2084c1c102121cda502c22f135526064c08a15043627ca4c0c22f130127fe4f68225131119e633c81e69303263411289f28d0b27fc342898093ff08bc10d89fe9307149429d44c98992272411289828993086c1178a04886729bc1378a1c885707042644427975202b407088f7008104de219842b026e109a51ec26d14792cce25381ea84ff09fc13c88df04ee09fa50cca191666287c13589aa9433286452b826f134115660e08558977710cc5dd843098e31214268837098df134428e4c6d884e10c216dc54905b5161e2c3847e8b63188c2d84181837a06021f5c43307d610c22fac6810bea068a635c40917a931a629b84590b39319e02a871c837717cc0dd4c65838e1212622c6550add30863d082b50fd500f601e8c4497e72fcc02f465f8a2e197a5f4c00b17d11a2627b868885ab12e416a4bcd91ee0f420d7c1af17992ea60d78ba894570a4c14b832904bd061e0e0818680eb1aec38c407380ea01cc0dc46038c063082020c04106c12246448826304f228aa03ec07d037102b60d680ac8177038412080bb0429318e29b871e8e6f116c39b4c2f80aa1e7a28cc2f50a31261e13489908ac70bd42b14481890a151c24042b7985e0ae415b43b7844e261a0c1c0b7076e060a5d4c1b701c1158e0e284851752158a630c1c506090bae0ef81e305d5317e5d4855696eb00845ba85968ac71ddc0bc8b9883fb04b40fe80fd07ee2faa29fc56302c610e21dcc3b9016a060a297c52f0a7d1b1611887a48a97152c3624c5d82d6067262dc45d08f93166214874e98af01ec12d454b84f2152a51bc1c502561cda0c1c12f0305152e51b826313c90d3e0e580a883070d3c2a58182828310c40a0843298ab03ac3b44bbb87fe109a1f4c3e90f15262e3c080590de10fa63c183b70f0105061f48140915f08cc10f82271315099e45782668bbb071418285370aee)) (q (ReplayFast.packedGroup 6 0x99632f877684c70984640419b96ca10c2014c261190200a20c9cb4316a505961f58c6c81ef2d6c19c402980520f5c0c9402984ca02f401482a881cb084c0b28b45037100a613a819304ca02f413c807701ca0984014826301ee036c0ee89c906ce2704016819a84c700a413a819304ca02f413c807701ca0774130827d01ee036c4f98367005a273c0cdc0a90682011c0cd4029805203de4c78844805309d40c980db04ca02f4065827900ee03940ee826101ee272c4e482330a261d94102802904ee007c30489c10682066c4c940f784f2099413a819301b60394130827d13e608cc1e88749005a02f4102820300ee07740548a9f02ca066c0dc834101ee0ebc18b8b9e83271c2c36e819304c60992385c0e5138a09f44f246dd84ea2d340c980e517fe23240fd82650c061b7410185ad0fee1ff43ff870b01aa1dda464c34f04fa2eb44e4434f93ca0da44f9427b836a06c40cf4193971209920c6c193031a06e213cc0e51772261a13bc0e5120e09f447d427581ca09ea131c51f0dbd03965c8826501ca0e7c5ba40e596ea09e413a8263144e09941508adf094608a413b88c900ee0774130802d069e036c054817317861a9c24883f104ba05a459c8aa10032254c0728768869f00b41a780e096eb09e413a8263144e09dc464899184c209a60168b4e84cb2dfc130827b04d2099413e8b75133909a65bf827b04c2272c1348b7513212f1e10a8c7d02d21a0a5dcc26504fa26725d7c01f0ff52eb61b489c4972309d413c8277169a23225bfc27904c609d41308c39144e2dd6356849117852db65f6824096ab0b8c5f6414382da110a07bc0f7028515b62b6856b1641256e254895a8ff3040418c82d28917122c27283e5086a0e0a2a5c0f7037110ce2a5843287670ecc3fc87cc827304e40804a9f839602f454f80dc85f306c417c4b53839e02f40dc4acf804605ec5b1416f82de1cda2abc4d305ee155a550c0db00512a7e04c80951686072405e81b902ca08141544175808a0d82073c0e702ea044a54ec4bd0c81190e2e08585181d16860108bda89e303ac2d043798a4a190a1a9c58103ae13c41bc8352952f10240474a9385ea0bcc6034789804a2b3a226c7890f1611343c84a9180421f222cdc639027e166a547c5bb0fdd2a2e1a2834300162db2274c28d03222d5a127c527094a15a4274853b0cca17542f2824e8243052c090490587fe2d823f1c45d08a21f8a2ddc4690e410a1e27b82868b37071c06b44ef88be166a022c045120901fe03f84ef04b5031e063801886fb071c6344291812a02645a140a588d605ac1484079970e12441a5837d00f200b44e880a5172211ac27a8407123d0d662dd8358951303ac1f248658aba113432286331789162e0ea858a8b0f11742c345e981d2149c2f443a385fa0e8a116c4a304592076207853c832f065c40e4861832e2182415c197105520360cb880c90c7065c4314853832e214a42fc19710bd1ade0cb88648d670a6434b8bae83fb07140fe41db83821ada093c1db024d180e1308602856f098415b46a3845e2dd234ac28d0d6516561178594886710cc4d24291839204740cf41dd85221a54351869703ba07841578a188d2f267c34b436f8abe11441b78bc6930f261c4e5429183ba07841484a8788460d022e7c2690b9d142e5348a71124218f44d241838a16060a345c41f034a1a2a4d9c54905ea31822c1c58300bd26c60e28bea81fb0bc407e49af97722f1249ac0bd179d24ce18f8bac9263311431a492f817e0eba2cdc08d0b3524b604e844491fb0b5c09ac2fd026a0bb22b9c31f0ae509ae1358b5513dd09ae1358283147523e606483ae8b0f0f1427b85868bdf071433f85ef100119ee0e4867a82df05bc153461383923172222c32b052d0ca61948315088a11ba20bc74d057a1b3a1e9c51f01e20a921e3c32b173909363f583c70da9000e134829b09d223f4001824c817302fc05c837e877b0a5c03b8290849f0c1c612824e873f02f4154408f811e0d12096c547025a0ef428180b5073e184c20f4287879217c2140c31b050209d413d4281850e26ac14088bc8747074451e409181222f2a1b2c08716a617fa00ec01d191504de1d18c78809f0f6409b401b872a013c00d83650cf1006e1ca801b009e24d4649893286cb2dfc20b84ad1541013e24f801b086e013c1c9836716a224c447c8285045e15bc64180cb0217021c1ce83d2809f006c1c9838d072a013c085804d15322f9c498410b925a2f9c545404f95222f9c497404d98560e8c1a3800b001a2fec1b0401b872a0e341c9801b009a003402783470812042c54c404f8036102400d8395009e103c551404f872a006c1f8803b086e26cc02789ae809b006c1ff89b1009a006c1ca8364809b013401d843700360fc41ca840f08122a8c02789b2809b006c1ca804d08122a2a026c04d09220d1c0058395071a006c24b83610746102454849b180360e4c1ca84091531013600d8409072a013400d89af87fe2a72026c01b07e20f6407589af081e10dc02649af8812006a1b2c4091539042e5488c2b1515013e075833f004607540ad810b181616fa026c38d072a2a444d98aa3153a0e04292815b086a2fba00dc01b001e0d1200dc36517aa040c1c9838d072a020400d89b1192626bc1a1853d068a013454b804f151d26c600d83650206) (ReplayFast.packedGroup 6 0x103c0e781450762118c10b84e117360bf4342863d047609841e881f904a2095c146808b08d21f0c02f844709ee1fbc39387e10a8e2fc231ecaf316f60962231c42905e20bf418083b101161c3423487530382118a316cb6b0e6a18f211dc9d11786036424783d10d0618b202fc05f15c108363b5820d04761daa0cac1eb1666065231ecaf115d2256431e89cc89f71d743b284fb0e1d143615589c7150a253c33a8ad8890314346234463890a120431b875b0ce22e620dacacb16362c6454c81b51469080e101851e865b23ac117889e85af118c33f423185ae08c419646d78dae1c022ddc40f17a9118e3f1844b0fd10c4618886e108a21b9a22bc45d0b75068e04581a305b50c4622e844b0dc509c613887d708c61fba138c45708ba1f6a127c951045e23ea02fc951139218f456a40058b26001402f4221843e0c42001c221000506d6138824e815706d405540e5839603923bac47710c90d6619d83588623144c18846f788021bda3b0c7910e2a11843c5475f80522efc3c6474b85fe28f23a2c36715cd1d0e3a18023004e226a3a1c901004a221a397ca73124a0fdc53d4729840a1502392c6cb0f9a0ad43cf42a384a60a8a02dc02100b51c1638186af056a1bd21afc47b0e09031653f80c501920d7a389c30109c11aa606c86a88e230bec63e82408e171c6437487770e410a8e35982a2860f1f2c37d808b0eee1eb216dc7ab0df21ddc3df41a383461c8418f87ee8347022c23e81a30c6e18cc18385ed0be60b6c13f830b0e31166e17d8b6c8937166c23e41a388fa126c31987770be61ee438c81a30f551c2612b808511f11bde21180fe8dd7095c63c82a48dbb313c4d2822f14d91b6e35982a68553269c1178a78818f14142be40c38186031a13ec2a904f91b1637d86cb00a61d222d5c1c30b551ab625d8be08d571c943ba46978e121d7c02986da8d2b134c5c2467f8fc61fba220c16b0881197e269878e888f1c8c3f9831f0f810936223824c8ca704745d2418f831e11ca327c22b046a27b22b1c08b0f161df42b186f08b4300e425d85a08c07291c06888c28aa32de42a84175874e05d22fcc54f094204822e7c9311789173602a86f08b43193c26c407380e6028a2bcc7530eb21c342fa87468a97002c1b144ff97ba07a227dc7670bf21d82274c6ab07010b5e4d2822b149103ee07d82d6888f0f241e286d2832b12a4598418f832a063c0dc43c1877e0f020b6c16d088d135e0c8818b03710bde04582f701161d1417a86ee89371c1c37485f50df110f63e887bb0bea1c7217bc2f70879125e4aa849b187d03ee07d854a88d3022c232874909a61f32232c4d714a50a26212875481ef0a2407b4417882e1f62030c4a300c10ac615887550d6a0ad439f42b188ca0ac415e87a288cb1b5415986c2887b0bcc37b4387887a11941c388bc88cb0e4c1c288b4887b22dc52f838d14dd0e1e1c38a6487a70f4c04283cf18090b0625182290581109e11785a082430fdc090410f844e043a212c4fb17e902ae15080aa81cf008c07343fd933e15e21f5c02914310afe01482be858b00a416242c380520b0a015c28b00550e060e0867e85db10f420184910702005c24983ee83ff075c0ff42c180520b02087c021021d059e0f1816685d70bb41758b4486db194c27f432d844e26da0d3c2eb034d0c565a6843704890aee15d872f08c61ca2188c0390976173a15dc46508d2201213ac27513fa086c4d342b987fa11ba15bc5630f250abe0be8768855b05b422042ab938e08bc56c42a98896117c388427388ba09ca0c1c1830e910a0655b822f137109f63b684530e2509e63db87a484e711a43894263870a235211dc26f050a22b2090c01f0241083e258834683071d3c3a2873f0ea6060c3a5420d914209cc4cd41f9841e0db4106415580520a044d088b3050a295a022c6eb151d00a601484e1008900a60fc8155008a098c11e823b0a3e09f4014815503f20114131823b054a1734016869484c7098c11f804504ef130425684dc83f305540fc4275844e087c4c4419d8fbe2eca0aac209169a011203ec15502a60672022c07d03f20114104caf303a606bc47b83d101c507e615d8c1a808b00a40fc8045014201f413a86c50411028617d8244808b01f40148261005a011415680a103f20904122833507d631f2022c1d3005a01f4014826103f22f0c600848f092231f43568241055622442138045084a036a022c04506c5096659c820c84131cfc157875483270ffc5ea40ab836202aa06dc0db01b206e2055cc57092e31f203ec19304ee01f430182a5032609dc13080aa80fb064c13b826116de01f413c874905721f32055c0ab04f1066e01f82128327082413b82b704c2066c05e802900ee064c0e8832d005a09620cdc19b04132dec13b82b683372644188807704ee0a6434b802904c202f40e982a904120cdc10580e503360cb2072c09901c90c4613b82b7073e00a413b826105420c540168b5709d20c4218ac261005209dc15081d306220cb418a81b90e860fae2478bc286230c9c0c5825d0372125c3a1419385321a5c0c580990325066e188819a875f1ee417a870686fb071c1be8577060909fe04587070eae1ee213bc261190209da015c02b169d096614c869704b20c545a181b884fb0f5436f827e84f3095c63c889084ef091413ac3370051)))) (q (q (q (ReplayFast.packedGroup 6 0x255c2df83410b960804485407d82e6013c1f881450002167c07580410d6a079c0e3875900fa14ac2ce831b014a1d44109c3db18b101f630b83e50aba173c27b8754809f022c3a680410d6a0f0c0e381e708fe18dc30f860708ca0dac1a6807d009e0fea0f3c45d0eb10776292887c836b12bc26f41218472137a03fc21d036a27e403f802103ce04844c78a2f06ce28a440e84c3008e2a1c5198015185a084c5168a2105b230a2090c07f036a27e44c781b513f204845148047098601fc0f2836103ba095c2cd41dd836a27e410c812180fe06d44fc80cb0076263c0ee8a2e80ff01fc51781b504ee27e203fc21f122a289411685c50c9201fc1f8840f14662bb429283ff145901fe03f853d146501fe10f8915144a06d44fc80cb0a9e128c2ca812100fe28a210fc1b513f2032c50d802903ca2d2c51782450ade08660b78a2883cf089c50d41b5903a28cc0fd81b483bb079c35141b593f2286c10c8029095200840ee81e9002a16fc2e5823d043e079450d8a31052606d211ec041169a28bc30882d90605087e2708a2e843b10dc4ca41e78052286a0eec0cb144a073c2e3859313f20c345a88914839f12a4010822b03d504b600f80e1845e1f2206acc31181e021c5e5812d180d01fe5438a2c80b7166c14c82c0803710dc4da805b1406006c54d807f154a087425d802106d22914030c02900c21a7203fca4500b6280c00d8a9b01aa12b421b89b504322f0c12c88c08037291402d8a03086e26d40148219154e129c00d85bf187a2d4449c401b80fe2a5400d8437136a016c50182190b96309c0268a8c80ff006c02d8a03043e23045a68aa500fe16fc2e585fe80ff2a9c1c48aa3086e26d4253805b140608640148c3d17ce24e200dcaa70036016c501829b14460a640708a9507a60a3403f40e1954e00b41c480e080b7016c5528a45039e2a9c21b89b500b62a94522802903ba07d454641dd83ba079c54a41dd83ba291402680d51535079e1c683891182300c55141dd83ba016c21b89b5154a2914014856f151a165c2e185e30452091415f82990b35077621b89b500b62a9452280290ade2a342cb85c30bc608a439b8299057d016e5a688c1148a00a421b89b5004a089c02d85c703cd016e2568a45169a23040688437136a089c2c9823d151a00ec02d8b4b1272052c0ee423d948a2d3446080d1086e26d4113823d1536096655388a90a2a170c2f182c4847b2d34460804d152a087e1c68aa683eb128c117859706ce190a05dc4a3045e0d9c01d80ba83c70d9c60741dd98de2a0a0e7c513154d064611e8b9a8037006c4604175832205d426b41b5805226b20d7cb971729068e62f8c188307129c27f416d895a137a0b2c343068a123c2a5414d848a1d220a1c33f06f103ee0c181f481f307144d7814c81eb100407a40e18f522a8a05dc02117e502ae449822f117500565a88014813715a43e4401584122d3400a40438af62ec200ac043002a038a04ccc8f068d005600a809d0132072c0218437015a2d7419b84f505f609040ef80e10fbe2ea405680bb0156123c24c809b0ff10056021843701f20cdc07d82fb17122e0412080ad002a02ac18c40fb866e010c21b82e101f503e617d8437066e010c07c40fb975207740208b891702166c0b287de81f309040fd8ba9015a0bc402080cb03a62e2447b80950b360c5c1d981a301f503761b388cc815329b44d2859514b1026e2018348808710dc178824103a60bec021859b13fe2edc04d81df03a6011c49380bd005a02a40d080c48137074c4ff8081008e02f40fd81df0762010412884d517a6026c07c8be302da011404582db0e1605740d181b480870bec0e98437048207ec021814301ba02ac13381af0115050e0a18043086e074c5e1848f09221aa43888b3d13a1050e21b8241040a077c01686a707fe10240a1870907a106be020877d0f1a1bc46268780808710dc0218337052d010e21b824100822eec02181ae836b01040458307012a1c2c21587010fd631343d941b387122bf20d7c1df0136025c0208431027605945e9419d8fb213dc3ed41958fa213dc3e64183843e0eda0b4c3b3026501f629b8758808301f402086a682af31d43c84133962e2b9c2ca89e082630084080c10d032903ee4e28acd0b2a2b0206cc64f0501025622b818280fb073c50a404181b201f404a8099023a01040e788b11785017e08e805f081206ca06cc0d900fa073c020805f026604c45e984951785036603e81cf0082017c5d489d11786123c61186a880fb073c02081af00bf10440ab404180be047420781cf028a01f404e810103c60a4421483ff169a2f0c21b848f0922124c07d80bd017e03640208c57076610cc2858c4f0c5a0bfc1208bc705a503ee33d80fa8203017c03e809d023a103c1f881cf028a10240a883ff169a2f0c21b8491092a0964080819f014a05a416b825d0a1a06d41358781077e1e2a080c099031604040ce425980be01f45e18491086e054404e82f10762036433d825d09ae02941f5844d01161e343c5878108fa1344212878e80fb017c2048af300f9017e0a9805e8477128c250849f13ed060e393845f0fdd017e21b805f01c600b405681cf13f603841ff81510306085c270868503be09644cb87de8307017c0e7842901c202fc4fd82fd0602060a0fcc3c10ec5017e1ff842905e2) (ReplayFast.packedGroup 6 0x99c4a681f5129e10dc47d8021098a093c4a9826907ba16fc2c08bc309220e244a5804d170e31c44a44269886e23ec03c826912a5099e4a981f5071e253a0fac95303ea25346018393110107d64a9826712a607d44a58c03071a2202134c26104de09a448941f5886e23ec03c8953009a25240fa8261050a017c44042678a26247203cc07904ce2544256843717860a5a133c953051e01e413080cb12a6099c440839304d62532133c07904c2032c133826b809a09ac4a4426792a625341c7828080f3247413380cb0522254c4a680e3175202b41c2894b13a2314c03c42918042254c14889490c1225445a68c9311020e544a7429192a60134147c94b071a0e2444082819806253a135c56f04cf10dc47d42638a4a0fdc0758c34834f09540d340c78666031a039c02d00e5097e53684b914b1097653e8a8114ea17e44944259894e128c53e423d8a9e007211cc0550d7108b641f849313e901c62768070844f12a4002422597ee2e8a10fc531110508762a782351861086e06183aa843310142974071867a01c41cd42138a2629ea108c6ab0ecd08362b58976840312941b6853a834b0cec54e4181834a18d42d7818082630eec60c40998042007c480406180c20e4c1ca8099040204c4106804d162e2c441768342841b2bac0ef8ae884030e4c1ca8099011e04c6098804d188104c62048b1680c3018421b88a080c3026403088dd071e23ac09888e503bf0bb42018349001a003c24b413182622074479413183be222c013806111ba0e3c47581e50132068421a8085041a18bc2e381310b4a2dc45b141df80c223741c78be711d5043e253861d0c2e1724332820103d901861098099009a233c0f2810f007620740478345068623cc472800d001e124424982ed06fe0fb4475839d0832077c030895a83bf16fc2e285810c920d74244866c821f043c20788f30c5e04c41ff88e48263171432485250cda1024475410f83ca1cb204cc1df03ca079c395810f071a079c098809903be139c108821396a2222a108c1e5081211b420587a9011e0f44248849311e6003400788e5073a0fbc1f6862f086a106421185bf119e23e42c085fd00760dec1ab80711156097c12d8329052d0016013895b174200142e340a781460ef4053420189fa260a0f3cc030133077c25381d5021e0e341c484e7067a23ac01681e70d4e2d441f883ff081e310c4ba8b23165a009c31781a10a4a16fc1ba86410c2e15fc1f1803508320d5404c8aea83cf00a453c41df821e0e240ef843713d9077e087838d18062d24236410f8402077c55581e711aa0e54581840916a211b44b187a9011e124c0a5810e83bf2d4421b89630426079c46a83951606077c57b89d9050a2a5c57e840308da102c1e887a9085a123c585839d00161064211862f15ca23e42df803b0b020f5c1ae8015097a08445044213828a079c46a8395160610dc4ec840908da0d140478493021f003c57e83ed08462b9401d810f14c5079e0f38b5112c5079e0f38201886e27620f3c6a7005a1fd458587a907fe2c0c57e85670342114c1d241df876204c4353838f08122c0a0d0c4a50a4a0fdc61d8c86826304c41c98262826304c446e413793f62ef2072c1df01c904860e581a081a70f143e640ab887a1f2a030c0ab044e228202dc4af0241007602d801d169a01844b880e30dc9018610483d680b7007421b890900c212b402d803b12ba01f625f84dc80c3007425682170436137c487405b803a2d34447805b086e242459a805d0b2217043b8897e80b7032c06983d712e10076495801d111e25f44bf8513046600a421b8909004207d44ae80610eca016c18a406192fe0da40308971026e259c6018212803b25f44bf801d12ba0e4c1c68971009a259a030c061086e2422030c90f00c2079c03e8201111e00b4026896712fe1ea4109c38912f1080648781e700fa01844bf804d071a259a03ec225097600e401083dd0b7e172c10085c70b2616044ae807d06ce2f641ad856f152616aa030c02112e20da448782250976018449541e7805224aa0d4c0dd11b904c61c68af6824b0bec17540fd98421b4a05dc303173902963c087830d7a1df43c683b90f0d01f605d895c80bf00b43a0404f889611443b9400180021d22025c015048900063a9875900be05cc02783f1028a012c00085a30b8a010435a83c3038e079c23f86330c5618dc311811d011610a43a785470d161d44052846b0c260a3c3fa83ff169a04c44f4405f8116079c027804b01fa03ac0b983f1028a00042cf861700be084c1f1405f80821ad40f3804f009603f4349869100be01f207ec17307e20514000859f0c2e010435a81c70ea22d7c54480a50a560c6c2ce875880bf05cc1f8814500021694334859f0786071c20e81250a8e11fc31b86710c0e0fc41b584cf00be260c07e865280fb05cc02783f1028a012c000859f0c2e06a45af807c83531d6402086b50786071c0f3847f0c6e188c2a3842106a2013c025817307e20514000859f0c6a182c349869107b601f429a864106e613cc1cb405f88fe18dc31186330c561a2c1ed855d0c0e06940d4841d063a1dd41b58373096a1902025c40f00821ad41e187530116319431b86710c46079c214874f023a07245cd8409120625e402589430a9e25d45a6805e8097151c178855509960d9c086804b17a2)) (q (ReplayFast.packedGroup 6 0x82c01488b8841731fc14788c70752063a0f9c39311c9068e117834d00c105665b086a7069a0da40304143903a2c8458c814307e20ffc2088b13025225ba0a1c343068a023c247800b17ca2c4a053c02d014d042e4e5812915ad03c603c8569041901ee03d86da81cb1c0c27b8706817b2ae409489bc801f003c21b89be801f003c05e8abd15762d344628395157d02f60078abb01ca2aa405e85970ade16fc0658581021503960268aad07122afa05ec02914a1003e55f8c93157a10dc4df8c0308121ea423688c5011e003c24982b1156a0fb42df8419084616045e58aa8812703c4049840b0039024e0788c93128e03c405e893f128a050c43f809301c9050e078838d127a077c54b894081e3251c078887f072a250a078c0bd127e2d344a286a70fea00741ff80e4817b0ec405e40e58a66251c4a0801d01ca24ec026815881cb0d9c25c803b01ca16040a1863112220e740788159980624f41c4894281cb0d9c32582d5123502f64a3893f071e0e4c4a18c0310fd01de61982ed0052305c03b802916f613840f982790e6101de02081d305da00a417882ff176e02f44fd839f16f60c0c2cc807707620204173820b01ca06e438a81590e621e2c01486f10116134c60c81a30c6a197c2d787910ad21f4a17fc0290e620bb40148b7685db00a43c642eb8f9a0af43654005894208bc00242e588ba1db2170cb07009a2c6a169cbfd07c50b3e5658ad115922714094c02702510ae6451888d11ea2cd409488e682e3276c4b2812992b6171c2d285bf0c2e1f24643845516c502e60b883cf02520b940dc80b9057219620bdc17b12410b1653a8a7307122982003c00709010b0600384e2857f001c4dd42a3800e16e213bc007073107a600386468357001c2da41a1800e06aa0cbc0070b19062e00385b682eb001c2be415b800e191206fc153048902fe06f80bf076502465838afb17f2258201ec18b02e9008e30d810c800f207423d8477000e008c01e8b51100e02445ea8b611012204c08685bf0b02185c043880b068a0d0c005848f06c6321c211880e8123008c01e82a3004600f45a88807000e205423b84370342202201ec15b007a2d3423c8c030d4e10dc1ff81e9012221a44358867105a0e24170810c8123001c1ef861d0b92065c048861510dd065e419810d10ed02460038525007a11dc23c8197071220c44148091009a209a0f4c03d0d4e0ffc6018b51169a001c23b8479104a208c40f88210a4a0e24048881b009a20620cbc4770341056e1f886a6812700b42018344807b218c0038023101a00b401e8197068a11dc5e184b3105606840f4403d8822023c0ad885e8047008c431803d072a218201ec02310c600f442f838d03be214a01ec395152e2182011c00700460bac21b803d01260b141ff82ce82b7101c33c4093886e0f6423d844917ce077c20182bf10362d841a1834502b62164249800f0b7e0fb42c0808708460b0201ec2eb0126008c003803d10aa0f7c30e85c9072a215c5f384371036056c414403d85d6024c0118007009a0bb41698437007a0f7c30e85c9072a1024208882f02b6208201ec849007a20dc17f827710d10bfe23c8bca85a711e45b0808f05a621a2176c4370c0a18042e4858907be0e5415f886702b62f9c40f42eb871a008a01ec47b08f200f2167c47b105e0bac5b4409387e22f541628007004611ec5a882cf012620bc410815b05d70e342df88570b0201345b0884b010e21ba049c3d917aa2d442368b6103be1ea4249800f07da108c17682eb01250bb61c682be85d711ec0ad838d0b7e21646488846859f008c00383f117aa2d4423c82cf07ee20b45b0815b10d20e34170c5bf10aa160402682d397962122167c08f103d0b161ca802281270e3440d4023800e008c1f8809310e20fe45a8882481272f54419847b08da2d843d4808f092621dc007886b07da043421185bf1922213a011c47908ea008c427804d10b60e2c43884091006023c211886a8047008c43b847b086e20cc04388970219008e5a584ad104a11b4011887102f62d2c4128007120a21ac04983de8583211c0ef884a857f20a441781df10590ac6142859685470ffc40741e987fe217a003c87b000e10dc41a40078042129c1588817169a21e411780070b7e0a8c0f440078d6e2d3443c847b08ee11e42c085fd0c2e021c428804d10ba1a9c273837b07e20e24003887507c2100c43642b1856221e45b08b4b07e2007415f85bf0c2e32141ff886c857f22a442042b1850a1adc23d85970b7e1604043838d10a2013442e42a380522102148c4250f1a13f43f9428f87260e14469428185e20f1a090c12115dd09be00a84e084d31cbc134892307e60072135c10d00423022134c72f07ea0fe453b426788c207043408b8b17690996014877b0d7e0ad43cb4115805226a41418a7c8087045426883cb0085081e0068206849f128c3564207802e0a8a07cc72907f9031e1c086370ce2141431d863308c211d417a85ef0a9204ac1328c491376154c06380f9097613342ad85e883eb003c16782ea83c3010415841a78d0a085c5cd40f582a603d200cc1e1003209545a3416782ce081c0d3407980f225445a6888100f2254425681f508da253a0fac39512a501e621b88fb00f2254c262824f04ce25340fa88810ee20e342df894b0b020134085894883eb) (ReplayFast.packedGroup 6 0xdc1c5806196122c341178170806f20740018023011e0fc42088419086e01f4012804d07222c741178142804b228c48389f701d614941f1861d0b4e2b3a011c00f000610dc40e88ed13de2cbc592808f0a4a0fc4208807d12ee2cac07580250832008c1f1402581d60cfc21b89ef004a07541a08a11115e00e44ad85bf0c2e32342bf8c87147601a421a80851609003e21183ff02c9000e06c8437103a000c3538343068a023c33c8b61166a123c0058363084600dc030800f02aa024446388d911ca22e42b4804d045e144c0c184e711a5024621b86a702aa023c14b838d0122013458880e30d8229a2048c29702aa2984068807f80ee012c35e406181b2000c353808f0686123c1a2800b06c6108c611807f11b20e3457a819900c101fe06c80030d4e023c5458343091e0d1400583630846308c1d38061831e024201bcb1511d201341c68b00801f22744ef804d071a2752001c0d9086e20742048003001e279c4f8804d07122772007c43701b21024001803702b2139c03e89ed07fe003c29283f1134e00a42898061138e15a41004061881210dc00189a701b2278403e89ed00c22f0c2478c23005a00f403581ad180201cc14680cb009626640b78221131100de1ff840900c2000c0078bc3091e308c24e841101b210dc03f804d0332077401b407f8006036421b807f0712274a03fc061005a2f0c2478c2301b6000c03e8437007a01ac1c481ad180227644d18073051a032c025807f02de08844c240db87fe10240308003001e2f0c24e8411086e0e2447f8baf138500de04c89010ff62712007c0d9086e27a44ef804d07122752001c0611786123c611802d00fa102420883ff07e2036421b881d02be013401b803d00d606b46008073051a032c025816f0006003c5918a7314720884506400f8712079c5168a610442281a001c03700c200b403e8bc3091e207406c83f107fe10442048c2302be01ac600828d007a06b40398437009605bc0d38261009a127400780db003a30f42df85d50b960e245858a671466000c50540db801e00dc030802d00fa2f0c247881d01b20fc41ff84110812308c0af806b18020a3401e81ad00e610dc025816f034e159c548400f903a03641f883ff0822102403e80611786123c611815f006e00b41e883a700d63004146803d035a01cc21b804b02de032c249849d001e006c4ba8925122e0884485406b9846036c1eb401b81d6149401681ad180201cc13080410c5e16fc30b82d2801f013400e8b07165a03ac2738a5d001e03ac0ea810d0b7e068c296801b06260cd40dc4037903a03641f883ff0822102403e80611786123c611815f009a075424e8437069a05dc0d9803700d604b400e8b07165a006c075810d09ce14b40d185be82ef102440e80d907e20ffc208807d00c22f0c2478c2302be01340bb818516462c9c1688ab082ef01345e1849d086e0d34035812d003a2cb455d80eb14b901ae0268bc3093a01ac29285670a7619ac64481e6806f207406c83f107fe1044204807d00c22f0c2478c2302be013424e802d086e06cc01b806b02ee01e40f5884c82ef009c3fd8129042e2e4c264406b809a2f0c24e801d01d60e245858ac7045e0aba01bc33f05e20b1c0ea83f1069a04b400e8b0710e62cb456e80eb004e139c117828317421da40f68149028e05cc0bb85bf0b96068c2948037032e06ac31985ed08fe0b743088a13008e2e4c1718b55002a1e5460e8540806f00dc035858a8347185c19f864107c612ec20c8341142504b619f81d50a4a07cc03c8ac505562b6442180eb021a139c0d1812c83e7199c0f5c66b0b922dca0d9c185164625cc5938afb15a608bc01384e7050615a40c18513058906160c28389160106160d9810d0b8a17dc0c28389158506162b38283071207ac4af415f886e057c4b48b15161e2c442b3810d045e17142fb8185059e0a0c0f5c17d0645061658781eb07122bd20afcbc3093a02041a6815f030a007458f80eb045e1da40be8ad103d60e2457c41eb9786123c0f54185869a10dc0408bc3093a057c0108567030a03844b641eb8332077626b8b811075061636e812882bf008458b8b1b12d608bc0f5812d0a4a03ac3b485bf0b8a15a45d081bd0c2e192464383e303ba057c3f885b10309068e2df85c90aca2e842de8617028e12d425b83e3084205d63138174821f075c1cd406188120ffc06c8061012302441c4839511a6013446c409191c62c3c1c6804d15f5018640e843700fa10441f880d901220d340308389072a043c0d181f31132013444d41f3845e04a20d1c8e1009a235a087c887009a2212048c81d086e0d3403e80610476104459a840907e20364087838d05c2056429283f1050a1e240ea838d067e102420883ff045e0ac42df8617012210641a087c909e6190421884bb09960514113890a82b3278402689d6812302441f1804d01d625aa087c23b166a2224477832d113e03ac2928ba1021e04e60a282d281b3093406c83b1017f074c05f40d982b201f41c7802d081210441ff8437049a012c12683b1086e07e40568275055203640238737168201dc5c981390a8101f6256807c82b310dc40e86a706860d140478a8b16c2123c24e800b18460d8c21181590416068c0f98393071e238a105c393113907ce0f98511072623a408685c30b8219442c284d9090e))) (q (q (ReplayFast.packedGroup 6 0x13e4828026809b2d2c013840117aa011c01382450482104c10f8a8714e22904293804a808f009c4828021800600840238045124229b44d284a303aa1b7452c836700760cec00f802707b220e408680a904d616fc2e385c10386041c0a385810b2616142bf80d5015e01bc03482a2804329b402383f1004e01144d286dd004201345248031045a29641b380610a9e312a025ca6d134a04342e085850b8e164c2df8581094600840ea86dd004e0f6441c8a5904be02a419d83671862021c607864101aa153428384e709d60b02023c0270326011c490804b006229b44d2804f1492017c030c20f14e1017e2518027039e153c2e285c10c921614526821d14821bdc52c404f808e2484026c03101ea009a025c04716962482023cb9b0096011c013814507fe2f7c0b680e301f608e434b4047809605240a3802707b220e45368b9b134a011c02685a314b2097c1b3810d0152109c2df85811796021c3e780b50c4a18a409f818b01ce035a026c0270846012c0a283ff085d012e013801f0096168c022811101d2290402683ff004d00161b38004809b1d345be80fb05c608c2025c045008f17144d2810d09c229b2022c193004f009c022840f14e101160138047086e269420880451241011e21b89a5095200842e286490b8e16942df861714d2149401383f1082210244908c0d14d5009e534802714e214945ea89a5004212a45a8892101d60fdc02385bf0b8e171430b85a50c922a240898983086a05cc22a847114d5011e5a8892117aa26940138a71008b256c01bc2170dba05b407d4027804e29a4209892107ea0112013c0270b7603ec01b86dc804f009c2098920804f29a40138b6114d9009e5ea89a50962128c62a834b0206009c022c40b14d500f62ef829c806f1304255402d8bce131c246402782f622da012c7550f9a016438140238052173200dc01b04de0f5a00ecc7718f5006e21b8011895a2872007c24d001b02fc005cc0300161a9c1ff800d087e247c41d400d969a00b4107800d001610dc5a8831504f21a9c1ff8023049a0f5c008400b80062d340068315086e09e4007802d041e2d4460186a707e20ffc0058289012e2f0c24a8041005a10c409d8bba801f003418a8b4d086e09e435383ff16a200b4107800f00ee0a2412e400f801a0c545a6843704f207e435383ff18060104001809d001e0f4400d814105ed006e5e18491170624ba007c279019602b4099844304f9002e0058ab2801b003c00680150082000c0a08302801f0034001800f178612445c186a8801f000c00683ad002a00741da800f013a01dc1448a6e801f000c006801517862d34247801b173611bc007401d801a00545cd8b4d07661b7200dc023008a069c0e58136801b10dc353841107fe0fc4016801d014600346018bc3093a085c0b983d7049a247c16b801a803b2d340068241004a004c00e4025969a0284006401d9786123c4938214801b1a9c1ff8c0316a22e6c408802d169a000c006801d107630745f482ad063620441eb824d04361b7401184fb0e8a2c5a00ecbc3093a1a9c1f88b9b02e60f5c12686dd003a006c011c04f05ca1dba00ec4410656017a006cbc3093a1a9c1ff83f118062d445cd802d041e2d34053817307ae093448f80990dba0034167801b009e15b43b7401b93c225ac62a8b0e802325ac5578b0f162e17e458d400f81960eb40b4400d92de00744808079013625a2005c947017a2afa001c00d00fa000c21b800f00161f0c1148a04801710dc001807d001600340078c030286093402581f8801f27cc1a789e5135609345ff823300961d92006c00d00162f0c2478c23092a127435383f1180600b403e8b51001e000c21b881d009a00dc008806b035a30040398261051a012c0b780230a4a006c4f9890713b626744c680eb003e0764038401b903a10dc001807d00162d44007802d1786123c6118c030d4e0fc424e8495001a013401b801100d63004130828d035a01cc025816f0046260400d802112f624a448c80251219008e4c089f716622a0451f8a1700420092008c011165e0074571817d004500460088027007a241c0be89ee807b1494010803d02021f242df80f10c2e03ac09c8ba0807b2604117804716560ab4022403782e600f401180270023272c56f822f0021009e013897b120e03c401080e0804f009c5d789ee804f03ac01387690ff608bc595402393ee2cc400e822f18a9004656d810b00f100360078003001610dc4f5807d1652300c592800d14ea012c1178077013a09cc108400d849a0f5c589400b886e000c007807d004610243d4800b001a00440478a8b068612442478363165227ac08685c30bc608bc4738a7501a200dc030829901920b0c28b8b1307ae0484239406184b628ac239403791ce29d40688029052601fa012c0390536093a011c00f0006008c01288e707222c4c026838b15fd0096011800f000610dc40e808f07e2104403e80250682260459a82b9006e241c4fb898d0a4a075c01c806113b601341c889e480c303ac19f806909b6229201bc08f082210dc1f88003103a008c012800f00fa0d044c082b9166a023c03e841107e2000c21b881d07220e2c0a1804d00c10096047807d08220fc4011800f000610dc40e8419004a00dc478822f057100de40e84370006008c04783f1082201f420c8025166a) (ReplayFast.packedGroup 6 0x3ac0748034800b26ac002802104b229f4494801f0bf601cc2df85c70b82009c2c085930b0a30540018a5a802310dc019801114fa0da401dc073004d00d65218b7d14e900ce52780350066085c11a822314fa06d45004033806a293c494814b003e00cc53e881d00b6064c6358a0114ea09a401c84f0806713140198193041e097201aca4f135608ac0a6822b1252052c40e8a810fce089c1fb8035007629d459d8a5a804b06c40db803f004a0be201bc0d509c201cc40e8083006e1d5421b8b510116024c0478b67006e2c5c03583ff0095020e1e380770089019e23084830c6a19542d786330be618fc1e6832f0ae60c2c0ae8bb50abe17d404185710a4e049c07181970162019a026c3c50099006e0e0801a803b0f1400e40618002018200ac077060200a43c680a90f221fb43c5831b038e0f340528327002a1dfa052c08b005201dc06c83210efa15243c680a90f160f340e387ed06361e4438a87610d0218d432a80a5008e15442898574814b00a403b80d9064210a40528031818a039a011c7f30e4613a43e0401383f2004c03b8023001d004e0098b9b00ee037c1494013801e030403b82530026081c33b82e90dd600c41d18bba801f078400740ef8e8e1d6438682670ea5039e0398662812725b411e809281c70ccc059818a810b134c2aa4045810a0112070c0850621037e0428c1e81bb021407e40db810a1b92052c08501490366042875e81af021438240d5810a0932069c085082d032e4088b8e8193021434640c3810a1b3a05fc0850d9102f604286d88177021436540b9810a1b1a05ac0850da502b604286ae8157021435a40a9810a1af2053c0850d85028e04286cc8143021436a409d810a1ac204dc0850da10266235802a801f02140074073810a0f5a037c929112a290a006c81d001a10dc44d400d91c200dc0f2800d11b202645a588870e86256c03985bf0b8e185c2d28262806300c4037400d91c22414006409991c2003646e800d006e2d44443895b0b7e185c00f80730b8e169413188d90132026c21180dc813703fc45f8c370ce90266262803716a2221c4ad85bf0c2e007c03985c70b4a12a413188d903aa0fe446d81df11a2237c19e84e703522a1c21188a701fe12ec5eb88be80e700dc20483ff00e6236a04bc5010bb500360138085001902462398aba802b157c00e400d801a0bac3a4400d8f96003404880150e4a1bec12881c5012e0cc409587c70d961f343dd808b016a04c428185490c6e18cc2f6815b032e0c24400409786421eb2006c0910dbe005401482650de61e640068321056d0246392851f03f6080c00a824d060d00560148781002a16b418083c7064a1c9412b8247049a02aa00ac5ad002a1c9436f8301078e0c9404583210e3a1f2c3e881c10f5a121431985490f8e1f341af87ba811f30443a44087956e292c2898ab8804300843e140858016082201bc437006d019e033817f05dd01fe282851c80fb117c24d407b8a920bd42a9407982061d2a035c9e3163e2c440358b1680e701ac46c406f81e610441f3802f0245016622d84670fdd012e34382ba808306fc0468058805707340b58b51033d00861198a0480030f1c180800117361112000c32b0e2600bc02083d7049a012c13d830100420004020802b054e0782025c041049a0f5c04f81510e260bf4180818d004200040fb802b091e066c15281e080031b74000402f82a60f1c037802f022e046c0a781c9031206e40208811018601dc025406f82a6072419c402f82a6045c08e811b039200bc35980ef0b5900be2d68073022e0f1c193806f01be00bc24988fc80e707241e3818900de01e4017848f00e501e603780de80e731f4121407198ea116418285770b9d01be08e811b18a101ae1f9812880d3075c0d24017802e07d2030c32b0175007622e86888037116c084818108fd003e00e86c4800b006c649800f0009017e02a87ca80b313dc27c404b87aa012a027c3d10766009a025c6df004d011612683d7004d008e12882470af10036006807700520c043c0802900461af2021c9b30de10096408811f0c42046403d400d80ee24d4020802903a6003402280290ac601da006c437001900560148780801b00541d8800c802b00543e58043066e0a5c04081d30096013c012892d002a09bc0458721012a06f427b81bb0f7e09443d085050a321ecc17d80b90ea611bc15982a8809f00543f7404b802a1faa012c01500821c0200ac04105e2005404586fb0e061c1c1e584d10099005600a804105e209bc04581950fa21f340698c5b0cbe1d2417d860d060d0056045801505e20efc62d86370bda0094268804a804b09bc01282fb0f6a18343ab40258082009200ac059002a1d62026cc5b009713dc3c7404587622f241f44043808a012c178801500ee010a025c0411315011e0ab87848087010439c87330dda1cf439d81c5008501160208015066e0c0c17d84e108d200a408a8a54804f01344908027000a077c0228a71082a0e1a022c045134a007c0238217004e0f6441c84a912b616fc2e085810b0a013c5368241150e2964025836700be09aa002c02703260014538802709620862002c047042e013449089a512b617042c285bf0b0212a453583f9003e009c1ec8839000629640278a6d009600141b3805f98962f2c0438c0f0a4614843e7850302e9)) (q (ReplayFast.packedGroup 6 0x3a417782c90bb2175c2d28649022214e4003c0070eed00360178011090618d432a85af0c6e17b431981c700420054006808b040a00240088035005e15243bb868f004a073419583c7004e0bc459b8bc105420b7c04f80cb0dfd009600880350012094416d8299005e1c2c13f801f8be62ed42af830b0ae60afc18f801e801b00540048251005e004424186350caa16bc3198299038e00d400085ad01160c6c2a48039085200941468031009e0f44068800c804b0c0401282a6807317cc00d802f002200d43ed869f0e3e1ef45da855f061615cc15f801f8bea10ec2b88527012d00560108009005e00442418633003e022c0088035005e15243bb8014804300240fd802f0022120c3198299003600d40458549000e005400fc301004208fa00ac0090a3e094400886f90dfa140c15f8706800f152419884830c6a195431b86710bda18cc17a8801146e01ec624852701d2014426685ff0ba617442d286490bce044c29d82cd000e15ca004c01f01522eac00a8008806f000c27b80108037007c01c801b0e6201dc01780a907e2004404584d3008e31ca00dc01f007202a400d871507e20044017803706360c9c3c880470b661dfa01bc01f006e00e43bc802f0642022c3c885ad00861df200cc02700320a5a01cc03700360fc4008802f0072027438b81c704a21c6c01f808b0e4e318c2af85a906361fb417882fd00e900fe01c801b0dd2319c04e4039800200fc01b8011006a00bc02083c701160bc423e86370c6617b4338860f0072071c024870700a607f43ac832104fe01540fd83a10a3e232c3ea404989ee01c201cc02f002200fc01a800108fa18dc338808b017a02b401c8c750aad01060008037005e029c3d386f5038e014c39f83c701160bc417d86bb0f3500de01b803f87e209c201bc02f002200d400f847d0c72197401b80a9052217c201bc011006a022c017847d0c72197434a8633171a006c01b809d0e1a0ad45ca82470046009c178831b06fa1c9a01bc011006a022c017847d0c72197434a8633171a0cac01c8037172900e600080ab015a0f1c0e282f105f602f435d80b88037006c0454037848e009a011c50506e205e414f4013802604d200dc02f08b605cc1f8801108e6008c017803f0072004401a80bd0f7213bc04687a700360c8438382fd006d00fe17883f102e611cc017845b002200dc0118217002200bc05e803f09de0c843d3402389ee008a01cc02f0022116c0b983f1008214f423980390a9e084c597403987e205cc2398041098a004401781c1006a116c23f86370ce200e435d8759017a023400d87070602021a020c011005e070401a845b08fe18dc33880390a920b645cc85510a6e00fe0088035003e00bc3c88759075e02f404685ad06360c942ac87c48073152417980848023035400f878d005e004402087f28023028400885ad007e1c0a008c02f0022007c3c680a100721c0c000872300921e8c059808d00f901260008723014209443e08b590fe5004600f878d005e1fcc020801101150106050832506561f045ac8722802300bc00f878d0fe6010402585ad0e06028402480110e46034422781870fca052c1e782c70bde1ed417d800b0c050126017801f0f1a1fcc020804b0b5a1c0c60c86370bda18fc05081c70d421a940b983c705e20bec2ee87b50fb20cc40958937019e014402480991362062c07487e502c22cfa025c0a10eaa003c12887c116b21c8c00080530e05010600f878d0636010438180010b5a111c128800e8083028401fc0550f9900660f881ef003100e60298754805f00e43f7802f0e421fac05a826d00821e8412887be805f0a04017403d8662022c2a4851f03f61d5c2f585ed0cde07a42878554805f1f2c01780b500aa015c38083010ea500be05a802f00be1c02017c02f03a200f406e87eb0f42141417c8ba70c321f7401a808b0f96196c507403d816a1fac00f878b078e094439087bf00821fba017c0b50f96015402b87010ea6007c017878b0fde104c08f8119081a03e406e8bcc805f02d43e580550e0200bc3eb87210fde14f402c8c75012100e600f878a806b0f2406d80ba80670394001402989ee000a013c00b0529008e29e8c75165d008607b82a4803f00a4022401180461faa004c291000500160fc80ee80072d440028003032629d2001c011000a064453e800314b60d9c19d8237140212ec01c81d7103a2a042508b9b042e24a400f883d01d614941fb822508360084087857f001207fc284858f0c96181430e81e3182a321c2b082c080430044002881d1502149449480210292051c0c88a7d0006296c1b38237140200e42508b9b042e320400f883d00c6009c2c7864b00ba078c019806500da22f41458a1e806702bc1b384bb0072075c0cb81a10cae178428d836506b2092c5ca40278a4a12842c0861700d218c464384e506ee0e7421a838314c900860088005032229f40018a5b06ce0cec11b8a010072075c40e8a8109422e6c10b8929003e304c2c785810b96185c3188bcb0c220e7416c80210b06018c0138a750a4a0fdc643806906a6122c53240278006296c19d8011000a064453e83671736085c11b8a0103ae00e4494801f1826163c2e5861105b200842c18581179604bc2ff8631016e207454084a10b42140c2f286730a9a0f645be841f00de1894124803c8043) (ReplayFast.packedGroup 5 0x1140028001013a000c04080c90012004401780bd000e094419280a7001e16b4013829703de022c0568255018e02e417d81670249001e00280bd002200bc04e81c1017e157c18f801c8007001405e808b005e0014000809d0192002400880350d02099c31c80bf0cba094419280a70d2a02ac2d680ad0006031c05c82fb002e04f400580188007004428280050002027401781c10b0d00060048001002200d4017808b000a02b460c86350caa18cc31585f3038a001c00d80c30012094419583c7017e0bc404c80bd01c2026c2af843b09ee0dbc32f8003014602ac101803d0049001e045801b000a030c0048011006a00bc05383330a0a001c05681c5183218e432e869501560f1c19582fb013202f405c809b0a921dd2003c001001100160088005005e00340048001000e004a006c0050022001c004802f001a0cac009c4ef0e4d003600280070012004401a802f0e0e009c12381af1831001600380050f4d001e0028007001e00da003c08b0012004401a8007000207442d6830106360c9400680130a0a00542f08661053e05e403f4015802200bc31d80950905004e002802f0036004401a87170f3a118400a815d0f3601e40ed400d800a00bc0e3801b002200d415a87170f3a1184340855f002a057413386330f36033413b40078022001c01b82b5000a30ba003c009000e0f1c0028011005e1bd406b86d7090618cc5c68022800f001417d800701ae00ca003c011006a00bc60c86390cba003422e8006801b0a1c0084007800a006c0088035005e001c3cd4005800a00242248095065600ac16b4005805a0024128801f001a0b640178011090618d432a86330c5617cc04580310d261a443a387590abe10ec01480130dde00141e3832b05e202640138751048e058c29f80210c9900163ac87470d221a4c0178011090618d42d781c7000a1c340448933063e00e2009c001002500a6018801f002200a43ac4039820a019a018c011057a0112016c01f0036034c0ce8002803f0c84006c00d0f7200bc0088483001a1a6c31a86550b5e18cc31585f30532071c0048035011609443d5855f0876009438c801f176a15cc2fa85450a86176a012c00904a21eac2af802f01161a6c34c801b0f5e004401a83c706560bc404c80270f62091c0b1831d08720086187852d01da0dcc026802d059500360068021002200d43ac82bd00750086004800d00c2004401280210e190096006800904a200bc0088299003600d400a874700430af40144015890618d432a85af0c6617cc0e3855f176a15cc49985f506160c7c33e85710112)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18058 : (runProg 6 (evenMask 217) (s18058,get4 s18058 0) p18058).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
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
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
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
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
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
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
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
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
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
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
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
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h26 h38 h68 h88 h90 h96 h98 h100 h102 h108 h118 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u34 := (R u98 Z1712 98)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s18058 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5832 u112 112) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z941,(R (R Z7318 u88 88) u118 118),Z941,Z941⟩,(R u108 Z2166 108),Z3647⟩,⟨⟨Z247,Z6890,Z247,Z247⟩,⟨Z1093,(R (R Z7566 u88 88) u118 118),Z1093,Z1093⟩,(R (R Z2477 u44 44) u64 64),Z3878⟩,⟨⟨Z455,Z7046,Z455,Z455⟩,⟨(R u96 Z1437 96),Z7807,(R u96 Z1437 96),(R u96 Z1437 96)⟩,(R u63 Z2811 63),(R (R (R Z4975 u26 26) u90 90) u112 112)⟩,⟨⟨Z693,(R Z7174 u88 88),Z693,Z693⟩,(R (R Z1922 u97 97) u102 102),Z3318,(R (R (R Z5330 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z6155,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z977,Z7415,Z977,Z977⟩,(R Z2214 u44 44),Z3716⟩,⟨⟨Z294,Z6914,Z294,Z294⟩,⟨Z1167,Z7627,Z1167,Z1167⟩,(R u49 Z2543 49),(R (R (R Z4409 u26 26) u90 90) u120 120)⟩,⟨⟨(R Z509 u90 90),(R Z7088 u88 88),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1520,(R Z7832 u118 118),Z1520,Z1520⟩,(R u49 Z2914 49),(R (R (R Z5111 u26 26) u90 90) u112 112)⟩,⟨⟨(R u15 Z728 15),(R Z7204 u88 88),(R u15 Z728 15),(R u15 Z728 15)⟩,Z2002,Z3413,(R (R (R Z5427 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6399 u88 88),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1019 u68 68) u88 88),(R Z7494 u88 88),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,(R Z2343 u111 111),Z3765⟩,⟨⟨(R u79 Z340 79),Z6970,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1204 u32 32),Z7698,(R Z1204 u32 32),(R Z1204 u32 32)⟩,(R u113 Z2624 113),(R Z4796 u120 120)⟩,⟨⟨(R u79 Z557 79),Z7112,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u98 Z1758 98),(R (R (R Z3017 u90 90) u124 124) u126 126),(R Z5212 u100 100)⟩,⟨⟨(R u15 Z762 15),Z7239,(R u15 Z762 15),(R u15 Z762 15)⟩,(R u38 Z2042 38),Z3489,(R (R (R Z5529 u26 26) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u4 Z167 4),Z6639,(R u4 Z167 4),(R u4 Z167 4)⟩,⟨Z1076,(R Z7540 u88 88),Z1076,Z1076⟩,Z2364,Z3831⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z7021,(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1367,Z7731,Z1367,Z1367⟩,(R (R (R Z2698 u100 100) u120 120) u124 124),(R Z4894 u112 112)⟩,⟨⟨(R u15 Z633 15),Z7148,(R u15 Z633 15),(R u15 Z633 15)⟩,(R (R Z1814 u97 97) u100 100),(R u63 Z3138 63),(R Z5272 u100 100)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z7274,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2105,Z3542,(R (R (R Z5576 u26 26) u90 90) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6035,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z960,Z7374,Z960,Z960⟩,(R u108 (R u98 Z2173 98) 108),Z3661⟩,⟨⟨Z258,Z6897,Z258,Z258⟩,⟨Z1107,Z7599,Z1107,Z1107⟩,(R u49 Z2515 49),Z3883⟩,⟨⟨Z472,Z7052,Z472,Z472⟩,⟨Z1466,(R Z7815 u118 118),Z1466,Z1466⟩,(R u63 Z2821 63),(R Z5014 u100 100)⟩,⟨⟨Z703,Z7184,Z703,Z703⟩,(R u38 Z1932 38),Z3324,(R (R Z5335 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6203,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z983,Z7453,Z983,Z983⟩,(R u108 Z2272 108),Z3724⟩,⟨⟨(R Z298 u102 102),(R Z6932 u88 88),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z7659,(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,(R u49 Z2550 49),(R (R (R Z4414 u26 26) u90 90) u124 124)⟩,⟨⟨(R u15 Z517 15),(R (R Z7093 u88 88) u118 118),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1534,(R Z7840 u118 118),Z1534,Z1534⟩,(R u49 Z2926 49),(R Z5174 u112 112)⟩,⟨⟨(R u15 Z736 15),(R Z7212 u88 88),(R u15 Z736 15),(R u15 Z736 15)⟩,Z2016,Z3434,(R (R Z5470 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u4 Z146 4),Z6579,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1037,(R Z7505 u88 88),Z1037,Z1037⟩,Z2348,Z3774⟩,⟨⟨(R u79 Z346 79),(R Z6990 u118 118),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1248,Z7712,Z1248,Z1248⟩,Z2653,(R (R Z4814 u26 26) u90 90)⟩,⟨⟨(R u4 Z576 4),Z7119,(R u4 Z576 4),(R u4 Z576 4)⟩,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R u63 Z3025 63),(R (R (R Z5225 u26 26) u90 90) u100 100)⟩,⟨⟨(R u79 Z785 79),Z7245,(R u79 Z785 79),(R u79 Z785 79)⟩,(R u38 Z2046 38),Z3496,(R (R (R Z5544 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6663,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1080,(R Z7546 u88 88),Z1080,Z1080⟩,(R u38 Z2368 38),Z3848⟩,⟨⟨(R u1 Z414 1),Z7026,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1381,Z7784,Z1381,Z1381⟩,(R u49 Z2707 49),(R (R Z4907 u26 26) u90 90)⟩,⟨⟨(R u79 Z647 79),Z7152,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u4 Z1837 4),Z3195,(R Z5288 u112 112)⟩,⟨⟨Z887,Z7279,Z887,Z887⟩,Z2110,Z3561,(R (R (R Z5580 u26 26) u90 90) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6087,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z966,(R Z7393 u118 118),Z966,Z966⟩,(R u108 (R u98 Z2177 98) 108),Z3683⟩,⟨⟨(R u38 Z267 38),Z6902,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R (R Z1124 u88 88) u118 118),Z7608,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,(R u113 Z2526 113),(R (R Z4197 u26 26) u90 90)⟩,⟨⟨(R Z483 u26 26),Z7070,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1478,Z7820,Z1478,Z1478⟩,Z2871,Z5068⟩,⟨⟨Z711,Z7191,Z711,Z711⟩,(R u38 Z1939 38),Z3352,(R (R (R Z5339 u26 26) u90 90) u126 126)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z6223,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u4 Z987 4),(R Z7466 u118 118),(R u4 Z987 4),(R u4 Z987 4)⟩,(R (R (R u108 (R Z2293 u100 100) 108) u112 112) u124 124),Z3756⟩,⟨⟨(R u15 Z305 15),Z6945,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1188,Z7674,Z1188,Z1188⟩,(R u113 (R u98 Z2575 98) 113),(R (R Z4754 u26 26) u90 90)⟩,⟨⟨(R u79 Z539 79),Z7100,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7852 u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2958 113),(R (R Z5194 u26 26) u90 90)⟩,⟨⟨(R u79 Z744 79),Z7221,(R u79 Z744 79),(R u79 Z744 79)⟩,Z2030,Z3454,(R (R Z5516 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z6599,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1051,(R Z7511 u88 88),Z1051,Z1051⟩,(R u38 Z2356 38),Z3813⟩,⟨⟨(R u4 Z365 4),Z7009,(R u4 Z365 4),(R u4 Z365 4)⟩,⟨(R Z1282 u90 90),Z7717,(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2664,(R (R Z4821 u26 26) u90 90)⟩,⟨⟨(R u108 Z601 108),Z7125,(R u108 Z601 108),(R u108 Z601 108)⟩,Z1773,(R (R Z3092 u44 44) u64 64),(R (R Z5230 u26 26) u90 90)⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z7264,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120),Z3503,(R (R (R (R Z5550 u26 26) u90 90) u100 100) u126 126)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6695 u118 118),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1085,(R Z7551 u88 88),Z1085,Z1085⟩,(R (R Z2399 u102 102) u126 126),Z3860⟩,⟨⟨(R u65 Z437 65),(R Z7034 u118 118),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1394,Z7795,Z1394,Z1394⟩,(R u38 Z2756 38),(R (R Z4938 u26 26) u90 90)⟩,⟨⟨(R u79 Z660 79),Z7157,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u38 Z1874 38),(R Z3200 u64 64),(R (R Z5307 u112 112) u120 120)⟩,⟨⟨Z903,Z7289,Z903,Z903⟩,Z2136,Z3581,(R (R (R (R Z5584 u26 26) u90 90) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z6135,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z971,(R Z7400 u88 88),Z971,Z971⟩,Z2189,Z3703⟩,⟨⟨Z284,Z6909,Z284,Z284⟩,⟨Z1129,Z7614,Z1129,Z1129⟩,(R u113 Z2531 113),(R (R Z4369 u26 26) u90 90)⟩,⟨⟨Z489,(R Z7080 u118 118),Z489,Z489⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z7828 u118 118),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R Z2880 u64 64),(R (R Z5102 u26 26) u90 90)⟩,⟨⟨Z717,Z7198,Z717,Z717⟩,(R u38 Z1948 38),Z3392,(R (R Z5380 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z6373 u88 88),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1000,Z7475,Z1000,Z1000⟩,Z2318,Z3761⟩,⟨⟨(R u79 Z328 79),(R Z6953 u88 88),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1195,(R Z7683 u118 118),Z1195,Z1195⟩,(R u49 Z2597 49),Z4777⟩,⟨⟨(R u79 Z550 79),Z7106,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u96 (R (R Z1653 u88 88) u95 95) 96),(R Z2989 u26 26),(R Z5204 u112 112)⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z7234,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,Z2037,Z3464,(R (R (R Z5520 u26 26) u90 90) u126 126)⟩⟩,⟨⟨⟨(R u4 Z161 4),Z6619,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1063,(R Z7532 u88 88),Z1063,Z1063⟩,Z2360,Z3827⟩,⟨⟨Z383,Z7016,Z383,Z383⟩,⟨Z1341,Z7727,Z1341,Z1341⟩,Z2670,(R (R (R Z4825 u26 26) u90 90) u126 126)⟩,⟨⟨Z618,Z7142,Z618,Z618⟩,Z1788,(R u63 Z3125 63),(R (R (R Z5234 u26 26) u90 90) u126 126)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z7269,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2083,Z3524,(R (R (R Z5569 u26 26) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6707,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1089,(R Z7561 u88 88),Z1089,Z1089⟩,(R u63 (R u15 Z2420 15) 63),Z3868⟩,⟨⟨(R u65 Z447 65),Z7040,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1420 u26 26) u32 32),Z7802,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,Z2768,(R (R Z4967 u26 26) u90 90)⟩,⟨⟨Z679,Z7169,Z679,Z679⟩,Z1886,(R u63 Z3238 63),(R (R Z5313 u26 26) u90 90)⟩,⟨⟨(R Z915 u90 90),Z7299,(R Z915 u90 90),(R Z915 u90 90)⟩,Z2155,Z3613,(R (R Z5764 u100 100) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5839 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z948,Z7331,Z948,Z948⟩,(R u98 Z2167 98),Z3649⟩,⟨⟨Z249,Z6892,Z249,Z249⟩,⟨Z1094,Z7577,Z1094,Z1094⟩,(R Z2478 u64 64),Z3879⟩,⟨⟨Z459,Z7049,Z459,Z459⟩,⟨(R (R Z1444 u90 90) u124 124),Z7812,(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,(R u63 Z2814 63),(R (R (R Z4976 u26 26) u90 90) u120 120)⟩,⟨⟨Z694,Z7177,Z694,Z694⟩,(R Z1923 u97 97),Z3319,(R (R Z5332 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6159,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u4 Z978 4),Z7422,(R u4 Z978 4),(R u4 Z978 4)⟩,(R u108 Z2217 108),Z3719⟩,⟨⟨(R Z295 u102 102),(R Z6915 u118 118),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1176 u88 88) u95 95),Z7629,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,(R u49 Z2545 49),(R (R (R Z4410 u26 26) u90 90) u120 120)⟩,⟨⟨(R Z510 u90 90),(R Z7089 u88 88),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R Z1526 u26 26) u32 32),Z7837,(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,(R u49 Z2917 49),(R (R (R Z5112 u26 26) u90 90) u120 120)⟩,⟨⟨(R u15 Z729 15),(R Z7207 u88 88),(R u15 Z729 15),(R u15 Z729 15)⟩,Z2004,Z3417,(R (R (R Z5428 u26 26) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6517,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1021 u68 68) u88 88),(R (R Z7499 u88 88) u118 118),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,(R (R Z2344 u111 111) u125 125),Z3767⟩,⟨⟨(R u79 Z341 79),Z6971,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1205,Z7706,Z1205,Z1205⟩,(R u113 Z2636 113),(R (R Z4799 u26 26) u90 90)⟩,⟨⟨Z562,Z7114,Z562,Z562⟩,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R u63 Z3019 63),(R Z5219 u120 120)⟩,⟨⟨(R u15 Z763 15),Z7240,(R u15 Z763 15),(R u15 Z763 15)⟩,(R u38 Z2043 38),Z3491,(R (R (R Z5530 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨Z194,(R Z6647 u118 118),Z194,Z194⟩,⟨Z1077,(R Z7543 u88 88),Z1077,Z1077⟩,(R u38 Z2365 38),Z3832⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z7023,(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨Z1369,(R Z7732 u118 118),Z1369,Z1369⟩,(R (R (R Z2699 u100 100) u120 120) u124 124),(R Z4897 u126 126)⟩,⟨⟨(R u15 Z634 15),Z7149,(R u15 Z634 15),(R u15 Z634 15)⟩,(R (R Z1815 u97 97) u100 100),(R u63 Z3140 63),(R (R Z5273 u100 100) u112 112)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z7275,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2107,Z3547,(R (R (R Z5577 u26 26) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6067,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z961,Z7376,Z961,Z961⟩,(R u108 Z2174 108),Z3672⟩,⟨⟨Z261,Z6898,Z261,Z261⟩,⟨Z1108,Z7601,Z1108,Z1108⟩,(R u49 Z2518 49),Z3885⟩,⟨⟨(R Z480 u26 26),Z7064,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1470,Z7816,Z1470,Z1470⟩,(R u63 Z2826 63),(R (R Z5018 u100 100) u120 120)⟩,⟨⟨Z705,Z7185,Z705,Z705⟩,(R u38 Z1933 38),Z3325,(R (R (R Z5336 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6207,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u4 Z984 4),(R Z7459 u118 118),(R u4 Z984 4),(R u4 Z984 4)⟩,(R (R (R u108 (R Z2289 u100 100) 108) u112 112) u124 124),Z3733⟩,⟨⟨(R Z299 u102 102),Z6937,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1183,Z7664,Z1183,Z1183⟩,(R u113 Z2569 113),(R (R (R Z4415 u26 26) u90 90) u124 124)⟩,⟨⟨(R u15 Z518 15),(R Z7094 u88 88),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u96 Z1540 96),(R Z7849 u118 118),(R u96 Z1540 96),(R u96 Z1540 96)⟩,(R u49 Z2929 49),(R Z5177 u126 126)⟩,⟨⟨(R u15 Z741 15),(R (R Z7213 u88 88) u118 118),(R u15 Z741 15),(R u15 Z741 15)⟩,(R Z2025 u111 111),Z3437,(R (R Z5509 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u4 Z148 4),Z6587,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1039,(R Z7508 u88 88),Z1039,Z1039⟩,(R u38 Z2350 38),Z3793⟩,⟨⟨Z353,Z6991,Z353,Z353⟩,⟨(R Z1259 u26 26),Z7714,(R Z1259 u26 26),(R Z1259 u26 26)⟩,Z2655,(R (R (R Z4816 u26 26) u90 90) u100 100)⟩,⟨⟨(R u4 Z579 4),Z7120,(R u4 Z579 4),(R u4 Z579 4)⟩,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R u63 Z3037 63),(R (R Z5227 u26 26) u90 90)⟩,⟨⟨(R u79 Z786 79),(R Z7246 u118 118),(R u79 Z786 79),(R u79 Z786 79)⟩,Z2047,Z3498,(R (R (R (R Z5547 u26 26) u90 90) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z6667 u118 118),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1081,(R Z7548 u88 88),Z1081,Z1081⟩,Z2381,Z3849⟩,⟨⟨(R u1 Z415 1),Z7031,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1389 u95 95) u123 123),Z7791,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,(R u49 Z2717 49),(R Z4920 u126 126)⟩,⟨⟨(R u79 Z648 79),Z7154,(R u79 Z648 79),(R u79 Z648 79)⟩,(R (R Z1839 u34 34) u44 44),Z3196,(R Z5289 u120 120)⟩,⟨⟨(R Z888 u26 26),(R Z7281 u118 118),(R Z888 u26 26),(R Z888 u26 26)⟩,Z2113,Z3572,(R (R (R (R Z5581 u26 26) u90 90) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6091,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z967,Z7394,Z967,Z967⟩,(R u108 Z2178 108),Z3684⟩,⟨⟨Z268,(R Z6903 u88 88),Z268,Z268⟩,⟨(R (R Z1125 u88 88) u118 118),Z7609,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,(R u113 Z2527 113),(R (R Z4199 u26 26) u90 90)⟩,⟨⟨(R Z484 u26 26),Z7071,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1479,(R Z7821 u118 118),Z1479,Z1479⟩,Z2872,(R Z5069 u112 112)⟩,⟨⟨Z712,Z7193,Z712,Z712⟩,(R u38 Z1940 38),Z3357,(R Z5342 u100 100)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z6227 u118 118),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u4 Z989 4),Z7467,(R u4 Z989 4),(R u4 Z989 4)⟩,(R (R (R u108 (R Z2294 u100 100) 108) u112 112) u124 124),Z3758⟩,⟨⟨(R u15 Z308 15),(R Z6948 u88 88),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1189,(R Z7676 u118 118),Z1189,Z1189⟩,(R u113 (R u98 Z2577 98) 113),Z4769⟩,⟨⟨(R u79 Z543 79),Z7103,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u63 (R u15 Z1573 15) 63),Z2965,(R Z5198 u100 100)⟩,⟨⟨(R u79 Z747 79),Z7223,(R u79 Z747 79),(R u79 Z747 79)⟩,(R u38 Z2031 38),Z3458,(R (R (R Z5517 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z6603,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1052,(R Z7515 u88 88),Z1052,Z1052⟩,(R u38 Z2357 38),Z3814⟩,⟨⟨(R u4 Z366 4),Z7010,(R u4 Z366 4),(R u4 Z366 4)⟩,⟨(R Z1283 u90 90),Z7719,(R Z1283 u90 90),(R Z1283 u90 90)⟩,Z2665,(R (R (R Z4822 u26 26) u90 90) u112 112)⟩,⟨⟨(R u108 Z607 108),(R Z7126 u118 118),(R u108 Z607 108),(R u108 Z607 108)⟩,Z1783,(R (R Z3094 u44 44) u64 64),(R (R (R Z5231 u26 26) u90 90) u112 112)⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z7265,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,(R (R (R Z2078 u100 100) u102 102) u112 112),Z3505,(R (R (R Z5564 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6697,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1086,(R Z7553 u88 88),Z1086,Z1086⟩,(R (R (R Z2400 u102 102) u112 112) u126 126),Z3861⟩,⟨⟨(R u65 Z440 65),Z7035,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1403,(R Z7796 u118 118),Z1403,Z1403⟩,(R u38 Z2761 38),(R Z4942 u100 100)⟩,⟨⟨Z671,Z7159,Z671,Z671⟩,(R u38 Z1879 38),(R Z3201 u64 64),(R (R Z5309 u112 112) u126 126)⟩,⟨⟨(R Z911 u90 90),(R Z7290 u118 118),(R Z911 u90 90),(R Z911 u90 90)⟩,Z2142,Z3589,(R (R (R (R Z5585 u26 26) u90 90) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6139,Z35,Z35⟩,⟨(R u4 Z973 4),(R Z7403 u88 88),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2203,Z3704⟩,⟨⟨Z285,Z6910,Z285,Z285⟩,⟨Z1130,Z7617,Z1130,Z1130⟩,(R u113 Z2534 113),(R (R Z4371 u26 26) u90 90)⟩,⟨⟨Z496,(R Z7083 u88 88),Z496,Z496⟩,⟨Z1500,Z7829,Z1500,Z1500⟩,(R Z2883 u64 64),(R (R Z5103 u26 26) u90 90)⟩,⟨⟨Z718,Z7199,Z718,Z718⟩,(R u38 (R Z1950 u34 34) 38),Z3395,(R (R Z5418 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z6391 u88 88),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1005,(R Z7484 u118 118),Z1005,Z1005⟩,Z2319,Z3762⟩,⟨⟨(R u79 Z331 79),(R Z6956 u88 88),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1198,Z7684,Z1198,Z1198⟩,(R u49 Z2598 49),(R Z4781 u120 120)⟩,⟨⟨(R u79 Z551 79),Z7109,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u49 (R u1 Z1675 1) 49),(R Z2990 u26 26),(R Z5205 u120 120)⟩,⟨⟨Z758,Z7235,Z758,Z758⟩,Z2038,Z3465,(R (R (R Z5522 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u4 Z162 4),(R Z6623 u118 118),(R u4 Z162 4),(R u4 Z162 4)⟩,⟨Z1072,(R (R Z7537 u88 88) u118 118),Z1072,Z1072⟩,Z2361,Z3828⟩,⟨⟨Z394,Z7018,Z394,Z394⟩,⟨Z1363,(R Z7728 u118 118),Z1363,Z1363⟩,Z2671,(R Z4861 u100 100)⟩,⟨⟨(R u15 Z619 15),(R Z7143 u118 118),(R u15 Z619 15),(R u15 Z619 15)⟩,Z1789,(R u63 Z3126 63),Z5241⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z7270 u118 118),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2095,Z3525,(R (R (R Z5571 u26 26) u90 90) u126 126)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6711 u118 118),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1090,(R Z7563 u88 88),Z1090,Z1090⟩,(R u63 (R u15 Z2421 15) 63),Z3873⟩,⟨⟨(R u65 Z449 65),Z7042,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 Z1425 96),Z7804,(R u96 Z1425 96),(R u96 Z1425 96)⟩,(R u38 Z2769 38),(R (R (R Z4969 u26 26) u90 90) u100 100)⟩,⟨⟨Z689,(R Z7170 u118 118),Z689,Z689⟩,Z1897,(R u63 Z3241 63),(R Z5317 u100 100)⟩,⟨⟨Z917,(R Z7313 u88 88),Z917,Z917⟩,(R (R Z2157 u34 34) u44 44),Z3620,(R (R Z5773 u100 100) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5849 u112 112) u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z949,Z7350,Z949,Z949⟩,(R u98 Z2170 98),Z3651⟩,⟨⟨(R u38 Z251 38),Z6893,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1095,Z7584,Z1095,Z1095⟩,(R (R Z2479 u44 44) u64 64),Z3880⟩,⟨⟨Z460,Z7050,Z460,Z460⟩,⟨Z1447,(R Z7813 u118 118),Z1447,Z1447⟩,(R u63 Z2815 63),(R (R (R Z4977 u26 26) u90 90) u124 124)⟩,⟨⟨Z695,Z7180,Z695,Z695⟩,(R u38 Z1927 38),Z3320,(R (R Z5333 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6163 u118 118),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u4 Z980 4),Z7426,(R u4 Z980 4),(R u4 Z980 4)⟩,(R u108 Z2224 108),Z3721⟩,⟨⟨(R Z296 u102 102),Z6916,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z7631,(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,(R u49 Z2546 49),(R (R (R Z4411 u26 26) u90 90) u120 120)⟩,⟨⟨Z512,(R Z7091 u88 88),Z512,Z512⟩,⟨(R u96 Z1528 96),(R Z7838 u118 118),(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R u49 Z2920 49),(R (R (R Z5113 u26 26) u90 90) u124 124)⟩,⟨⟨(R u15 Z731 15),(R Z7208 u88 88),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2007,Z3418,(R (R (R Z5429 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6523,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1022 u68 68) u88 88),(R Z7500 u88 88),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,(R (R Z2345 u111 111) u125 125),Z3771⟩,⟨⟨(R u79 Z343 79),Z6981,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1208 u32 32),Z7708,(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2647,(R Z4810 u120 120)⟩,⟨⟨Z565,Z7115,Z565,Z565⟩,(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R u63 Z3023 63),(R (R Z5222 u26 26) u90 90)⟩,⟨⟨(R u15 Z765 15),Z7241,(R u15 Z765 15),(R u15 Z765 15)⟩,(R u38 Z2044 38),Z3493,(R (R (R Z5531 u26 26) u90 90) u126 126)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z6651,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1078,(R (R Z7544 u88 88) u118 118),Z1078,Z1078⟩,(R u38 Z2366 38),Z3842⟩,⟨⟨Z406,Z7024,Z406,Z406⟩,⟨Z1370,Z7773,Z1370,Z1370⟩,Z2700,(R (R Z4898 u112 112) u120 120)⟩,⟨⟨(R u79 Z645 79),(R Z7150 u118 118),(R u79 Z645 79),(R u79 Z645 79)⟩,(R u4 Z1825 4),Z3182,(R (R Z5274 u100 100) u120 120)⟩,⟨⟨Z864,(R Z7276 u118 118),Z864,Z864⟩,Z2108,Z3553,(R (R (R Z5578 u26 26) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6075,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z964,Z7384,Z964,Z964⟩,(R u108 Z2175 108),Z3677⟩,⟨⟨(R u38 Z262 38),(R Z6899 u118 118),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1110,Z7604,Z1110,Z1110⟩,(R u49 Z2524 49),(R (R Z3995 u26 26) u90 90)⟩,⟨⟨Z481,(R Z7066 u118 118),Z481,Z481⟩,⟨Z1471,(R Z7817 u118 118),Z1471,Z1471⟩,Z2860,(R (R Z5059 u26 26) u90 90)⟩,⟨⟨Z706,(R Z7186 u118 118),Z706,Z706⟩,(R u38 Z1934 38),Z3327,(R (R (R Z5337 u26 26) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z6211,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z985,Z7462,Z985,Z985⟩,(R (R u108 (R Z2290 u100 100) 108) u112 112),Z3735⟩,⟨⟨Z300,Z6943,Z300,Z300⟩,⟨Z1185,Z7666,Z1185,Z1185⟩,(R u113 (R u98 Z2570 98) 113),(R Z4561 u100 100)⟩,⟨⟨(R u15 Z519 15),Z7098,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1551 u90 90) u126 126),Z7850,(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,(R u49 Z2932 49),(R Z5186 u126 126)⟩,⟨⟨(R u79 Z742 79),(R Z7214 u88 88),(R u79 Z742 79),(R u79 Z742 79)⟩,(R (R Z2028 u111 111) u119 119),Z3451,(R (R (R Z5511 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u4 Z149 4),Z6591,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1046,(R Z7509 u88 88),Z1046,Z1046⟩,Z2351,Z3794⟩,⟨⟨Z356,Z7002,Z356,Z356⟩,⟨(R Z1260 u26 26),Z7715,(R Z1260 u26 26),(R Z1260 u26 26)⟩,Z2658,(R (R Z4818 u26 26) u90 90)⟩,⟨⟨(R Z588 u44 44),Z7121,(R Z588 u44 44),(R Z588 u44 44)⟩,Z1765,Z3073,(R (R Z5228 u26 26) u90 90)⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z7262,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,Z2050,Z3500,(R (R (R (R Z5548 u26 26) u90 90) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z6671,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1082,(R Z7549 u88 88),Z1082,Z1082⟩,(R (R (R Z2395 u102 102) u112 112) u126 126),Z3854⟩,⟨⟨(R u1 Z426 1),(R Z7032 u118 118),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1390 u95 95) u123 123),Z7793,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R u49 Z2719 49),Z4921⟩,⟨⟨(R u79 Z657 79),Z7155,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1871,Z3197,(R Z5303 u112 112)⟩,⟨⟨(R Z889 u26 26),Z7287,(R Z889 u26 26),(R Z889 u26 26)⟩,(R Z2133 u97 97),Z3575,(R (R (R (R Z5582 u26 26) u90 90) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6095 u118 118),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,(R Z7395 u118 118),Z969,Z969⟩,(R u98 Z2179 98),Z3696⟩,⟨⟨Z275,Z6906,Z275,Z275⟩,⟨(R (R Z1126 u88 88) u118 118),Z7611,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,(R u113 Z2529 113),(R (R Z4258 u26 26) u90 90)⟩,⟨⟨(R Z485 u26 26),Z7074,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1481,Z7822,Z1481,Z1481⟩,Z2875,(R (R Z5074 u26 26) u90 90)⟩,⟨⟨Z713,Z7194,Z713,Z713⟩,(R u38 Z1944 38),Z3359,(R Z5348 u112 112)⟩⟩,⟨⟨⟨Z88,Z6231,Z88,Z88⟩,⟨(R u4 Z990 4),Z7470,(R u4 Z990 4),(R u4 Z990 4)⟩,Z2295,Z3759⟩,⟨⟨(R u15 Z309 15),(R Z6951 u88 88),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1192,Z7677,Z1192,Z1192⟩,(R u49 Z2595 49),(R (R Z4770 u26 26) u90 90)⟩,⟨⟨(R u79 Z544 79),Z7104,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u96 Z1644 96),Z2976,Z5200⟩,⟨⟨(R u79 Z748 79),Z7226,(R u79 Z748 79),(R u79 Z748 79)⟩,(R u38 Z2033 38),Z3460,(R (R (R Z5518 u26 26) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u4 Z159 4),Z6607,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨Z1057,(R Z7519 u88 88),Z1057,Z1057⟩,Z2358,Z3823⟩,⟨⟨(R u4 Z372 4),Z7013,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨(R Z1285 u90 90),Z7720,(R Z1285 u90 90),(R Z1285 u90 90)⟩,Z2666,(R (R (R Z4823 u26 26) u90 90) u120 120)⟩,⟨⟨(R u108 Z610 108),Z7137,(R u108 Z610 108),(R u108 Z610 108)⟩,Z1785,(R (R Z3096 u44 44) u64 64),(R (R (R Z5232 u26 26) u90 90) u120 120)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z7266,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3517,(R (R (R Z5565 u26 26) u90 90) u126 126)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6699,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1087,(R (R Z7555 u88 88) u118 118),Z1087,Z1087⟩,(R u63 (R u15 Z2411 15) 63),Z3863⟩,⟨⟨(R u65 Z441 65),(R Z7036 u118 118),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1404,Z7797,Z1404,Z1404⟩,Z2764,(R (R Z4952 u26 26) u90 90)⟩,⟨⟨Z676,Z7167,Z676,Z676⟩,(R u38 Z1880 38),(R Z3203 u64 64),(R (R Z5311 u120 120) u126 126)⟩,⟨⟨Z913,Z7291,Z913,Z913⟩,Z2143,Z3596,(R (R (R (R Z5586 u26 26) u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z6143,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z974,(R Z7404 u88 88),Z974,Z974⟩,Z2204,Z3706⟩,⟨⟨Z287,Z6911,Z287,Z287⟩,⟨Z1153,Z7619,Z1153,Z1153⟩,Z2541,(R (R Z4393 u26 26) u90 90)⟩,⟨⟨Z498,(R Z7084 u88 88),Z498,Z498⟩,⟨Z1509,(R Z7830 u118 118),Z1509,Z1509⟩,(R Z2884 u64 64),(R (R (R Z5105 u26 26) u90 90) u100 100)⟩,⟨⟨Z719,(R Z7200 u118 118),Z719,Z719⟩,Z1977,Z3399,(R (R Z5419 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6393 u88 88) u118 118),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1011,(R Z7486 u118 118),Z1011,Z1011⟩,Z2326,Z3763⟩,⟨⟨(R u79 Z334 79),(R (R Z6957 u88 88) u118 118),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1201,Z7686,Z1201,Z1201⟩,(R u49 Z2610 49),(R (R Z4785 u26 26) u90 90)⟩,⟨⟨(R u79 Z555 79),Z7110,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u49 (R u1 Z1678 1) 49),(R (R (R Z3014 u90 90) u124 124) u126 126),(R Z5206 u124 124)⟩,⟨⟨(R u15 Z759 15),(R Z7236 u118 118),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2040,Z3467,(R (R Z5525 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u4 Z164 4),Z6627,(R u4 Z164 4),(R u4 Z164 4)⟩,⟨Z1074,(R Z7538 u88 88),Z1074,Z1074⟩,(R u38 Z2362 38),Z3829⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z7019,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1364,Z7729,Z1364,Z1364⟩,(R (R (R Z2694 u100 100) u120 120) u124 124),(R (R Z4865 u100 100) u120 120)⟩,⟨⟨(R u15 Z621 15),Z7144,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1791,(R u63 Z3127 63),(R Z5269 u100 100)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z7271,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z2096,Z3536,(R (R (R Z5573 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6884,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1091,(R (R Z7564 u88 88) u118 118),Z1091,Z1091⟩,(R (R Z2475 u44 44) u64 64),Z3874⟩,⟨⟨(R u65 Z450 65),Z7044,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1426 96),Z7805,(R u96 Z1426 96),(R u96 Z1426 96)⟩,(R u38 Z2773 38),(R (R Z4971 u26 26) u90 90)⟩,⟨⟨Z690,Z7171,Z690,Z690⟩,(R (R Z1919 u97 97) u102 102),(R (R u63 Z3247 63) u64 64),(R (R Z5327 u26 26) u90 90)⟩,⟨⟨Z922,(R Z7316 u88 88),Z922,Z922⟩,(R u108 Z2163 108),Z3642,(R (R (R Z5783 u100 100) u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6031,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z951,Z7371,Z951,Z951⟩,(R u98 Z2171 98),Z3654⟩,⟨⟨(R u38 Z256 38),Z6894,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1096,Z7597,Z1096,Z1096⟩,(R u49 Z2514 49),Z3881⟩,⟨⟨Z463,(R Z7051 u118 118),Z463,Z463⟩,⟨Z1452,Z7814,Z1452,Z1452⟩,(R u63 Z2820 63),(R (R (R Z4978 u26 26) u90 90) u126 126)⟩,⟨⟨Z697,Z7181,Z697,Z697⟩,(R u38 Z1928 38),Z3323,(R (R Z5334 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6199,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u4 Z982 4),(R Z7442 u118 118),(R u4 Z982 4),(R u4 Z982 4)⟩,(R (R Z2241 u111 111) u123 123),Z3722⟩,⟨⟨(R Z297 u102 102),Z6925,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R Z7632 u118 118),(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,(R u49 Z2548 49),(R (R (R Z4413 u26 26) u90 90) u124 124)⟩,⟨⟨(R u15 Z513 15),(R Z7092 u88 88),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u96 Z1529 96),Z7839,(R u96 Z1529 96),(R u96 Z1529 96)⟩,(R u49 Z2921 49),(R (R (R Z5114 u26 26) u90 90) u126 126)⟩,⟨⟨(R u15 Z732 15),(R Z7211 u88 88),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2010,Z3420,(R (R (R Z5430 u26 26) u90 90) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6571,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1023,(R Z7501 u88 88),Z1023,Z1023⟩,(R (R Z2347 u111 111) u125 125),Z3773⟩,⟨⟨(R u79 Z344 79),Z6986,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1235,Z7711,Z1235,Z1235⟩,Z2652,(R (R Z4813 u26 26) u90 90)⟩,⟨⟨(R u4 Z567 4),(R Z7116 u118 118),(R u4 Z567 4),(R u4 Z567 4)⟩,(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R u63 Z3024 63),(R (R Z5223 u26 26) u90 90)⟩,⟨⟨(R u15 Z767 15),Z7244,(R u15 Z767 15),(R u15 Z767 15)⟩,(R u38 Z2045 38),Z3495,(R (R (R Z5543 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6659,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1079,(R Z7545 u88 88),Z1079,Z1079⟩,Z2367,Z3847⟩,⟨⟨(R u1 Z411 1),(R Z7025 u118 118),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1375,Z7778,Z1375,Z1375⟩,(R u49 Z2706 49),(R (R Z4900 u112 112) u126 126)⟩,⟨⟨(R u79 Z646 79),Z7151,(R u79 Z646 79),(R u79 Z646 79)⟩,(R u4 Z1828 4),Z3194,(R (R Z5276 u100 100) u126 126)⟩,⟨⟨(R Z885 u26 26),Z7277,(R Z885 u26 26),(R Z885 u26 26)⟩,Z2109,Z3559,(R (R (R Z5579 u26 26) u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6079,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z965,Z7392,Z965,Z965⟩,(R u108 (R u98 Z2176 98) 108),Z3680⟩,⟨⟨(R u38 Z263 38),Z6900,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1119,Z7606,Z1119,Z1119⟩,(R u113 Z2525 113),(R (R Z4067 u26 26) u90 90)⟩,⟨⟨(R Z482 u26 26),Z7067,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1473,Z7819,Z1473,Z1473⟩,Z2866,(R Z5063 u100 100)⟩,⟨⟨Z707,(R Z7188 u88 88),Z707,Z707⟩,(R u38 Z1938 38),Z3351,(R (R (R Z5338 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6219,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u4 Z986 4),Z7465,(R u4 Z986 4),(R u4 Z986 4)⟩,(R (R u108 (R Z2292 u100 100) 108) u124 124),Z3739⟩,⟨⟨(R u15 Z302 15),(R Z6944 u118 118),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1186,Z7669,Z1186,Z1186⟩,(R u113 Z2571 113),(R (R Z4737 u26 26) u90 90)⟩,⟨⟨(R u15 Z531 15),Z7099,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7851 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2946 113),(R (R Z5189 u112 112) u126 126)⟩,⟨⟨(R u79 Z743 79),Z7219,(R u79 Z743 79),(R u79 Z743 79)⟩,(R (R Z2029 u111 111) u119 119),Z3452,(R (R Z5514 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z6595 u118 118),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1048,(R (R Z7510 u88 88) u118 118),Z1048,Z1048⟩,Z2352,Z3799⟩,⟨⟨(R u4 Z359 4),Z7006,(R u4 Z359 4),(R u4 Z359 4)⟩,⟨Z1273,(R Z7716 u118 118),Z1273,Z1273⟩,Z2661,(R (R Z4819 u26 26) u90 90)⟩,⟨⟨(R u108 Z595 108),Z7124,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1770,Z3086,(R (R Z5229 u26 26) u90 90)⟩,⟨⟨(R u79 Z789 79),(R Z7263 u118 118),(R u79 Z789 79),(R u79 Z789 79)⟩,Z2055,Z3501,(R (R (R (R Z5549 u26 26) u90 90) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z6691,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1083,(R (R Z7550 u88 88) u118 118),Z1083,Z1083⟩,(R (R (R Z2398 u102 102) u112 112) u126 126),Z3858⟩,⟨⟨(R u65 Z434 65),Z7033,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z7794 u118 118),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,(R u113 Z2745 113),(R (R Z4923 u26 26) u90 90)⟩,⟨⟨(R u79 Z659 79),(R Z7156 u118 118),(R u79 Z659 79),(R u79 Z659 79)⟩,(R u38 Z1873 38),(R Z3198 u64 64),(R Z5306 u126 126)⟩,⟨⟨Z902,(R Z7288 u118 118),Z902,Z902⟩,(R Z2134 u97 97),Z3579,(R (R (R (R Z5583 u26 26) u90 90) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6099,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,(R Z7397 u118 118),Z970,Z970⟩,(R u98 Z2180 98),Z3697⟩,⟨⟨Z276,Z6908,Z276,Z276⟩,⟨(R (R Z1128 u88 88) u118 118),Z7612,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,(R u113 Z2530 113),(R (R Z4314 u26 26) u90 90)⟩,⟨⟨Z486,Z7078,Z486,Z486⟩,⟨(R (R Z1496 u95 95) u125 125),Z7827,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,Z2878,(R (R Z5088 u26 26) u90 90)⟩,⟨⟨Z715,Z7195,Z715,Z715⟩,(R u38 (R Z1945 u34 34) 38),Z3378,(R (R Z5379 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z6271,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z998,(R Z7472 u118 118),Z998,Z998⟩,Z2300,Z3760⟩,⟨⟨(R u15 Z320 15),(R Z6952 u88 88),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1194,Z7682,Z1194,Z1194⟩,(R u49 Z2596 49),(R Z4774 u100 100)⟩,⟨⟨(R u79 Z545 79),(R Z7105 u118 118),(R u79 Z545 79),(R u79 Z545 79)⟩,(R u128 (R u96 Z1645 96) 128),Z2977,Z5202⟩,⟨⟨(R u79 Z751 79),Z7231,(R u79 Z751 79),(R u79 Z751 79)⟩,Z2035,Z3463,(R (R (R Z5519 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u4 Z160 4),Z6615,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨Z1058,(R (R Z7520 u88 88) u118 118),Z1058,Z1058⟩,(R u38 Z2359 38),Z3826⟩,⟨⟨Z377,Z7015,Z377,Z377⟩,⟨(R Z1286 u90 90),(R Z7721 u118 118),(R Z1286 u90 90),(R Z1286 u90 90)⟩,Z2667,(R (R (R Z4824 u26 26) u90 90) u124 124)⟩,⟨⟨(R Z612 u68 68),Z7141,(R Z612 u68 68),(R Z612 u68 68)⟩,Z1787,(R (R Z3097 u44 44) u64 64),(R (R (R Z5233 u26 26) u90 90) u124 124)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z7268,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),Z3522,(R (R (R Z5568 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6703 u118 118),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1088,(R Z7556 u88 88),Z1088,Z1088⟩,(R u63 (R u15 Z2417 15) 63),Z3866⟩,⟨⟨(R u65 Z446 65),(R Z7039 u88 88),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1414,Z7800,Z1414,Z1414⟩,(R u38 Z2767 38),(R (R Z4966 u26 26) u90 90)⟩,⟨⟨Z677,(R Z7168 u118 118),Z677,Z677⟩,Z1885,(R u63 Z3237 63),(R (R Z5312 u124 124) u126 126)⟩,⟨⟨(R Z914 u90 90),(R Z7292 u118 118),(R Z914 u90 90),(R Z914 u90 90)⟩,Z2146,Z3602,(R (R Z5614 u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z6147,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z7409 u88 88) u118 118),(R u4 Z976 4),(R u4 Z976 4)⟩,(R Z2212 u44 44),Z3710⟩,⟨⟨Z290,Z6913,Z290,Z290⟩,⟨Z1154,Z7620,Z1154,Z1154⟩,(R u49 Z2542 49),(R (R Z4395 u26 26) u90 90)⟩,⟨⟨Z500,(R Z7086 u88 88),Z500,Z500⟩,⟨Z1510,Z7831,Z1510,Z1510⟩,(R Z2885 u64 64),(R (R Z5108 u26 26) u90 90)⟩,⟨⟨Z720,(R Z7203 u88 88),Z720,Z720⟩,Z2001,Z3412,(R (R (R Z5421 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6395 u88 88) u118 118),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z7488 u118 118),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,(R (R Z2342 u111 111) u125 125),Z3764⟩,⟨⟨(R u79 Z335 79),Z6964,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1203 u32 32),(R Z7687 u118 118),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u113 Z2623 113),(R Z4789 u100 100)⟩,⟨⟨(R u79 Z556 79),Z7111,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u49 (R u1 Z1679 1) 49),(R (R Z3015 u90 90) u124 124),(R (R Z5208 u26 26) u90 90)⟩,⟨⟨(R u15 Z760 15),Z7237,(R u15 Z760 15),(R u15 Z760 15)⟩,(R u38 Z2041 38),Z3488,(R (R (R Z5528 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u4 Z165 4),Z6631,(R u4 Z165 4),(R u4 Z165 4)⟩,⟨Z1075,(R Z7539 u88 88),Z1075,Z1075⟩,(R u38 Z2363 38),Z3830⟩,⟨⟨(R Z403 u88 88),(R Z7020 u118 118),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1366,(R Z7730 u118 118),Z1366,Z1366⟩,(R (R Z2697 u100 100) u124 124),(R Z4879 u112 112)⟩,⟨⟨(R u15 Z622 15),Z7146,(R u15 Z622 15),(R u15 Z622 15)⟩,(R (R Z1813 u97 97) u100 100),(R u63 Z3128 63),(R Z5270 u100 100)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z7272,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2104,Z3540,(R (R (R Z5575 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6889,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1092,(R Z7565 u88 88),Z1092,Z1092⟩,(R Z2476 u44 44),Z3875⟩,⟨⟨(R u65 Z452 65),Z7045,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1428,(R Z7806 u118 118),Z1428,Z1428⟩,Z2775,(R (R Z4973 u26 26) u90 90)⟩,⟨⟨Z691,(R Z7172 u118 118),Z691,Z691⟩,(R (R Z1920 u97 97) u102 102),Z3317,(R (R Z5328 u26 26) u90 90)⟩,⟨⟨Z940,(R Z7317 u88 88),Z940,Z940⟩,(R u108 (R u98 Z2164 98) 108),Z3644,(R (R (R Z5786 u100 100) u120 120) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18058 ok18058)
