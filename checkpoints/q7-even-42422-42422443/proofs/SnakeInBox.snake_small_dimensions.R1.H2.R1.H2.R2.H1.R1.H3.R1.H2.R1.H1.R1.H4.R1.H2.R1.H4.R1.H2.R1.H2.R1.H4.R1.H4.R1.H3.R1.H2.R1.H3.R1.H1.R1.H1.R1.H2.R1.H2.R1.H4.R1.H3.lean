import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s19617 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8043708243428550230044) (lf 57349) (lf 57349)) (node (lf 3557187605) (lf 972888583004946506) (lf 3557187605) (lf 3557187605)) (lf 121510666272924) (lf 3391773)) (node (node (lf 13892706443) (lf 119860189937736) (lf 13892706443) (lf 13892706443)) (node (lf 16980074677) (lf 9002983960264349253640) (lf 16980074677) (lf 16980074677)) (lf 16846250187) (lf 3539297)) (node (node (lf 6107144219) (lf 963869282075836468) (lf 6107144219) (lf 6107144219)) (node (lf 99740291179273090748661770) (lf 828755796904312874) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 139104933028083) (lf 900799095143333904)) (node (node (lf 160535408967684) (lf 1099000913752653832) (lf 160535408967684) (lf 160535408967684)) (node (lf 64327672045589) (lf 8117540285406610391122) (lf 64327672045589) (lf 64327672045589)) (lf 16980599029) (lf 109955994976280))) (node (node (node (lf 1105927) (lf 16107044908) (lf 1105927) (lf 1105927)) (node (lf 1098979476296319124) (lf 1062968272133914712) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1990885) (lf 3309863)) (node (node (lf 5570207763) (lf 138552290541646) (lf 5570207763) (lf 5570207763)) (node (lf 1564855) (lf 7305739396888977145876) (lf 1564855) (lf 1564855)) (lf 132507057823949) (lf 3457393)) (node (node (lf 1279072873855819796) (lf 7600977398250670227520) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 15906480331) (lf 1098971775352242218) (lf 15906480331) (lf 15906480331)) (lf 16712130803) (lf 918813493921415184)) (node (node (lf 10994736881380318601226) (lf 1004396186532397094) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 5973401685) (lf 2105583) (lf 900825483422728216))) (node (node (node (lf 9740205143286557491204) (lf 12080283700) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1515577) (lf 6789149491433807593480) (lf 1515577) (lf 1515577)) (lf 16443613413) (lf 3440961)) (node (node (lf 46730922074117) (lf 819754091852234796) (lf 46730922074117) (lf 46730922074117)) (node (lf 1630279) (lf 8117540251321749930004) (lf 1630279) (lf 1630279)) (lf 16040911023) (lf 3539325)) (node (node (lf 10551816850932691550222) (lf 8855419050058031251528) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 647245) (lf 8117459206319666413624) (lf 647245) (lf 647245)) (lf 136905775554777) (lf 7600977371862391160848)) (node (node (lf 16040452263) (lf 1062954526560845862) (lf 16040452263) (lf 16040452263)) (lf 16644776136) (lf 8658067521) (lf 131948912214040))) (node (node (node (lf 13624500363) (lf 119859250413626) (lf 13624500363) (lf 13624500363)) (node (lf 136352328261814) (lf 8117396129536604045320) (lf 136352328261814) (lf 136352328261814)) (lf 66528037642313) (lf 3342673)) (node (node (lf 12282159251) (lf 113255335444524) (lf 12282159251) (lf 12282159251)) (node (lf 7047028807) (lf 8117396146029278461990) (lf 7047028807) (lf 7047028807)) (lf 16443662547) (lf 13422362691)) (node (node (lf 2214797329) (lf 1117010363385823316) (lf 2214797329) (lf 2214797329)) (node (lf 102158438020455122562727954) (lf 8117477228414757322822) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 8255135803) (lf 360472)) (node (node (lf 11289920815357093109778) (lf 1004411580903374904) (lf 11289920815357093109778) (lf 11289920815357093109778)) (lf 6241869901) (lf 3252619) (lf 131951865233436)))) (node (node (node (node (lf 155655) (lf 9298140883638609985564) (lf 155655) (lf 155655)) (node (lf 7852204085) (lf 122609103339594) (lf 7852204085) (lf 7852204085)) (lf 1827031) (lf 3522845)) (node (node (lf 7600842263877932630150) (lf 113263388508236) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16980123805) (lf 9003074032256896827400) (lf 16980123805) (lf 16980123805)) (lf 1941613) (lf 3309923)) (node (node (lf 12550643867) (lf 9150449851752004452406) (lf 12550643867) (lf 12550643867)) (node (lf 120410282221707) (lf 891806191687614506) (lf 120410282221707) (lf 120410282221707)) (lf 139104933028021) (lf 98965710602256)) (node (node (lf 1324114368627269638) (lf 1004400583371014164) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 12618104419557713788950) (lf 1098993765584797778) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 17249050861) (lf 136347495268376))) (node (node (node (lf 9597689991) (lf 109962840309806) (lf 9597689991) (lf 9597689991)) (node (lf 93696104730989123407757334) (lf 122610311299164) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1892515) (lf 3162419)) (node (node (lf 10403094675) (lf 16643981396) (lf 10403094675) (lf 10403094675)) (node (lf 1441222253865320480) (lf 828743702276407316) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 1080994218402152652) (lf 3309941)) (node (node (lf 10805813397) (lf 963875879145603136) (lf 10805813397) (lf 10805813397)) (node (lf 15906611405) (lf 8707691962986127622194) (lf 15906611405) (lf 15906611405)) (lf 16577880279) (lf 1116971880478507024)) (node (node (lf 1053937981793255562) (lf 1004403883113906214) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 66526426882073) (lf 2056431) (lf 927851479636181016))) (node (node (node (lf 9664798854) (lf 136351522422836) (lf 9664798854) (lf 9664798854)) (node (lf 35737953558553) (lf 7305676339897124077576) (lf 35737953558553) (lf 35737953558553)) (lf 7986815079) (lf 3162439)) (node (node (lf 83418980840614172431630340) (lf 927847081589604396) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 118211393167559) (lf 9003001981259928535060) (lf 118211393167559) (lf 118211393167559)) (lf 7584194665) (lf 3441023)) (node (node (lf 1269903) (lf 9150512914241415659596) (lf 1269903) (lf 1269903)) (node (lf 7583948817) (lf 8117477220718175928376) (lf 7583948817) (lf 7583948817)) (lf 141303956283577) (lf 9150512881256066826256)) (node (node (lf 16174669969) (lf 1004411579963850794) (lf 16174669969) (lf 16174669969)) (lf 67626206978123) (lf 1056881) (lf 1117012562409111576))) (node (node (node (lf 13758603409) (lf 112163071557696) (lf 13758603409) (lf 13758603409)) (node (lf 11585104751532957843482) (lf 7748524298456525225992) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 13282196226605860044872) (lf 3424597)) (node (node (lf 14429905047) (lf 136347495596076) (lf 14429905047) (lf 14429905047)) (node (lf 5973286921) (lf 8707755006783841157158) (lf 5973286921) (lf 5973286921)) (lf 16846315699) (lf 14362632278)) (node (node (lf 270353) (lf 1135039055815114836) (lf 270353) (lf 270353)) (node (lf 133055269986450) (lf 8117540278809540624454) (lf 133055269986450) (lf 133055269986450)) (lf 16980598971) (lf 12885426200)) (node (node (lf 133602945179827) (lf 1004421476508172344) (lf 133602945179827) (lf 133602945179827)) (lf 68725718605853) (lf 3178761) (lf 864776894657429532)))) (node (node (node (node (lf 1335431) (lf 12214255660) (lf 1335431) (lf 1335431)) (node (lf 101716973740181) (lf 1004421478253002834) (lf 101716973740181) (lf 101716973740181)) (lf 843877) (lf 3178789)) (node (node (lf 9731956873) (lf 131955086458956) (lf 9731956873) (lf 9731956873)) (node (lf 138551351525532) (lf 7453250299084138692628) (lf 138551351525532) (lf 138551351525532)) (lf 110016824881924623630630988) (lf 3228009)) (node (node (lf 14698111115) (lf 1116992771199762486) (lf 14698111115) (lf 14698111115)) (node (lf 1053962173263995018) (lf 9002920928561263624234) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 9298276040563618513076) (lf 112159850332176)) (node (node (lf 819750800901554310) (lf 972882532805312532) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 118211661586583) (lf 1098997064119681112) (lf 118211661586583) (lf 118211661586583)) (lf 16980484317) (lf 927840484519739416))) (node (node (node (lf 11208351879) (lf 131953073193006) (lf 11208351879) (lf 11208351879)) (node (lf 135802102669479) (lf 134155384815720) (lf 135802102669479) (lf 135802102669479)) (lf 1089999768121016482) (lf 3424567)) (node (node (lf 14161207443) (lf 136353804124246) (lf 14161207443) (lf 14161207443)) (node (lf 581699) (lf 7748542319452104507412) (lf 581699) (lf 581699)) (lf 7449731119) (lf 3449251)) (node (node (lf 14832345237) (lf 927851480038883400) (lf 14832345237) (lf 14832345237)) (node (lf 5302214727) (lf 9002920932959310135346) (lf 5302214727) (lf 5302214727)) (lf 16577650871) (lf 9150404794865009737744)) (node (node (lf 164933992292394) (lf 1004413778718703654) (lf 164933992292394) (lf 164933992292394)) (lf 66526426865689) (lf 2023647) (lf 1117002666804314136))) (node (node (node (lf 1138699) (lf 112162400469046) (lf 1138699) (lf 1138699)) (node (lf 66524816023605) (lf 765686710423339016) (lf 66524816023605) (lf 66524816023605)) (lf 16040911047) (lf 3293511)) (node (node (lf 10470203538) (lf 1135012667535654956) (lf 10470203538) (lf 10470203538)) (node (lf 118210990497927) (lf 6789167522324991524902) (lf 118210990497927) (lf 118210990497927)) (lf 17248952557) (lf 10940022812)) (node (node (lf 1564823) (lf 963883575726997582) (lf 1564823) (lf 1564823)) (node (lf 925769) (lf 8117540271112959230008) (lf 925769) (lf 925769)) (lf 1153058410315284664) (lf 10469212184)) (node (node (lf 16107552912) (lf 1004423674591936554) (lf 16107552912) (lf 16107552912)) (lf 138003407855819) (lf 17249050865) (lf 100066027552796))) (node (node (node (lf 13691486346) (lf 119859653066816) (lf 13691486346) (lf 13691486346)) (node (lf 12550758555) (lf 909801898499457032) (lf 12550758555) (lf 12550758555)) (lf 7315742763) (lf 3490139)) (node (node (lf 48929945329673) (lf 6715425586424339398702) (lf 48929945329673) (lf 48929945329673)) (node (lf 13490512009) (lf 1062940778773151782) (lf 13490512009) (lf 13490512009)) (lf 68727597867123) (lf 16912769148)) (node (node (lf 12953329809) (lf 1004393985495842824) (lf 12953329809) (lf 12953329809)) (node (lf 64327403610195) (lf 8117513259410799607882) (lf 64327403610195) (lf 64327403610195)) (lf 16846250171) (lf 688152)) (node (node (lf 6863008549520194945170) (lf 1004418178912763974) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 8389369933) (lf 3326217) (lf 1134992876326191132)))) (node (node (node (node (lf 89070240874630) (lf 13690830892) (lf 89070240874630) (lf 89070240874630)) (node (lf 134702322573461) (lf 1099000918718709842) (lf 134702322573461) (lf 134702322573461)) (lf 942147) (lf 3309861)) (node (node (lf 1187977) (lf 117661569302606) (lf 1187977) (lf 1187977)) (node (lf 516151) (lf 9002776801278559600660) (lf 516151) (lf 516151)) (lf 139104396091627) (lf 3195245)) (node (node (lf 1279039888305635348) (lf 7600959383852160712768) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 7315497035) (lf 972870984980430890) (lf 7315497035) (lf 7315497035)) (lf 1135043461982748852) (lf 119856431841296)) (node (node (lf 8486322024707295297670) (lf 1062972117538930708) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9076798002144061571222) (lf 1007727) (lf 864791188308672536))) (node (node (node (lf 13356032135) (lf 105565196386356) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651925158) (lf 7748299118475156291592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 860261) (lf 3506491)) (node (node (lf 1220629) (lf 138553095848026) (lf 1220629) (lf 1220629)) (node (lf 1671368) (lf 7969939277134040809492) (lf 1671368) (lf 1671368)) (lf 16175194287) (lf 3219847)) (node (node (lf 221207) (lf 9298086864632337252424) (lf 221207) (lf 221207)) (node (lf 1071978770998051014) (lf 9003001997752602951730) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 66528305946681) (lf 9150449830861283524624)) (node (node (lf 11745452199) (lf 1004421475300212774) (lf 11745452199) (lf 11745452199)) (lf 136903762043081) (lf 9445859000902036996286) (lf 963883575726948376))) (node (node (node (lf 1400971) (lf 136351656640566) (lf 1400971) (lf 1400971)) (node (lf 136902151184567) (lf 9002812823478508863496) (lf 136902151184567) (lf 136902151184567)) (lf 15503777959) (lf 3244363)) (node (node (lf 1237015) (lf 927853678659469356) (lf 1237015) (lf 1237015)) (node (lf 1035941177416278150) (lf 765703203097755686) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 7852679219) (lf 12215148598)) (node (node (lf 2214830105) (lf 8855401038958056620110) (lf 2214830105) (lf 2214830105)) (node (lf 1728595) (lf 8707854095871248138296) (lf 1728595) (lf 1728595)) (lf 1153058410180837560) (lf 85767544340504)) (node (node (lf 1466419) (lf 1004423675128807474) (lf 1466419) (lf 1466419)) (lf 9224371956933029609626) (lf 17248952513) (lf 112160655638556))) (node (node (node (lf 9731956875) (lf 112163608428616) (lf 9731956875) (lf 9731956875)) (node (lf 12953542837) (lf 8707809033486695284744) (lf 12953542837) (lf 12953542837)) (lf 15906726091) (lf 3440993)) (node (node (lf 84628054252200188107210772) (lf 8043699249423435006004) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1663051) (lf 7305739408983605051434) (lf 1663051) (lf 1663051)) (lf 66528305913909) (lf 1135019264605519939)) (node (node (lf 1466531) (lf 972882532000006152) (lf 1466531) (lf 1466531)) (node (lf 64327135158293) (lf 8707854105766852788298) (lf 64327135158293) (lf 64327135158293)) (lf 14020102025499227619436) (lf 16643981336)) (node (node (lf 8929061901273685835922) (lf 1062958370958917695) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 139103053766861) (lf 3408153) (lf 7600959364060951412764))))) (node (node (node (node (node (lf 90117) (lf 1080949679992766492) (lf 90117) (lf 90117)) (node (lf 7852171315) (lf 1004421477716131914) (lf 7852171315) (lf 7852171315)) (lf 138553297944732) (lf 3440925)) (node (node (lf 11745222791) (lf 131954818023496) (lf 11745222791) (lf 11745222791)) (node (lf 16980074653) (lf 8707854069482969071624) (lf 16980074653) (lf 16980074653)) (lf 16846250155) (lf 3162467)) (node (node (lf 6107389979) (lf 981883680853753908) (lf 6107389979) (lf 6107389979)) (node (lf 99740291233316286277107722) (lf 9002839863767970807850) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 136905641320629) (lf 918813493921251344)) (node (node (lf 1315106070263595012) (lf 860278798225293332) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 12544308438262711230546) (lf 9002984000946279481426) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 16980599021) (lf 112155286667288))) (node (node (node (lf 2617319431) (lf 16643981356) (lf 2617319431) (lf 2617319431)) (node (lf 1499191) (lf 1062972122102333528) (lf 1499191) (lf 1499191)) (lf 1876131) (lf 3162411)) (node (node (lf 3422740499) (lf 14362001492) (lf 3422740499) (lf 3422740499)) (node (lf 1564847) (lf 7453313349478921994260) (lf 1564847) (lf 1564847)) (lf 139104396091597) (lf 3482023)) (node (node (lf 10537361557) (lf 8855355995265201438784) (lf 10537361557) (lf 10537361557)) (node (lf 1679563) (lf 7453313365971596410930) (lf 1679563) (lf 1679563)) (lf 16712130791) (lf 927820693310373904)) (node (node (lf 129205167055019) (lf 860285396503117862) (lf 129205167055019) (lf 129205167055019)) (lf 8120901719) (lf 2105567) (lf 927847081589604376))) (node (node (node (lf 9740205143287027277830) (lf 117659824472116) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 35737953558581) (lf 747672311913824264) (lf 35737953558581) (lf 35737953558581)) (lf 1941733) (lf 3506497)) (node (node (lf 46732801155093) (lf 98961684070444) (lf 46732801155093) (lf 46732801155093)) (node (lf 98531217821735768226848834) (lf 8707836061681529323540) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16040714415) (lf 3359103)) (node (node (lf 1319055) (lf 9298239987019668127816) (lf 1319055) (lf 1319055)) (node (lf 647241) (lf 891813888269008952) (lf 647241) (lf 647241)) (lf 136905775554745) (lf 8855355968876922372112)) (node (node (lf 8781505959233624260750) (lf 1062972118746890278) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1794139) (lf 8658034801) (lf 136347495596056))) (node (node (node (lf 10537279627) (lf 131953878499386) (lf 10537279627) (lf 10537279627)) (node (lf 136352328261812) (lf 828737105206640648) (lf 136352328261812) (lf 136352328261812)) (lf 108807751488355205487820872) (lf 3277139)) (node (node (lf 14429642899) (lf 1080977167783411756) (lf 14429642899) (lf 14429642899)) (node (lf 4899528713) (lf 8707691956389057855526) (lf 4899528713) (lf 4899528713)) (lf 16443662515) (lf 13691543628)) (node (node (lf 4362346521) (lf 1080983764853276756) (lf 4362346521) (lf 4362346521)) (node (lf 133605361344659) (lf 909835983359918150) (lf 133605361344659) (lf 133605361344659)) (lf 16980599027) (lf 12080021528)) (node (node (lf 11289920815357227327506) (lf 1004413779926663224) (lf 11289920815357227327506) (lf 11289920815357227327506)) (lf 8389369947) (lf 3285391) (lf 136349911810076)))) (node (node (node (node (lf 9518817189505810874372) (lf 9298275991627431346204) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 7852171285) (lf 1062972121162809418) (lf 7852171285) (lf 7852171285)) (lf 1827023) (lf 3359007)) (node (node (lf 1187857) (lf 13690896460) (lf 1187857) (lf 1187857)) (node (lf 16980025501) (lf 6789149498030877360148) (lf 16980025501) (lf 16980025501)) (lf 68727060930605) (lf 3342691)) (node (node (lf 14698127515) (lf 7896107283534492270646) (lf 14698127515) (lf 14698127515)) (node (lf 1053962173398221003) (lf 8707755008982864412714) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 136905641205941) (lf 100065222246416)) (node (node (lf 1324114369164140550) (lf 1004411578487455764) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 12618104419557713690646) (lf 9003074072938827055186) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 17249050845) (lf 138546786959384))) (node (node (node (lf 10134560903) (lf 112161863598126) (lf 10134560903) (lf 10134560903)) (node (lf 101717107957927) (lf 1062972122370768988) (lf 101717107957927) (lf 101717107957927)) (lf 1990891) (lf 3309875)) (node (node (lf 12013707411) (lf 16912449620) (lf 12013707411) (lf 12013707411)) (node (lf 1581241) (lf 8707691946493453205524) (lf 1581241) (lf 1581241)) (lf 1135037413930598604) (lf 3252619)) (node (node (lf 10805813397) (lf 9298239982621621616704) (lf 10805813397) (lf 10805813397)) (node (lf 1810637) (lf 9002839868166017318962) (lf 1810637) (lf 1810637)) (lf 16577880247) (lf 1134986279256424464)) (node (node (lf 1053944578863022218) (lf 891817740720455718) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 5973385289) (lf 2056415) (lf 109956800512024))) (node (node (node (lf 109960827576454) (lf 138550545711156) (lf 109960827576454) (lf 109960827576454)) (node (lf 66524816023607) (lf 7453250292487068925960) (lf 66524816023607) (lf 66524816023607)) (lf 7047274567) (lf 3211591)) (node (node (lf 83418980840616371454885892) (lf 105558753935404) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 127007486189767) (lf 1062930883168501780) (lf 127007486189767) (lf 127007486189767)) (lf 8657969257) (lf 3506559)) (node (node (lf 1564827) (lf 981896874993287244) (lf 1564827) (lf 1564827)) (node (lf 630857) (lf 909828286778523704) (lf 630857) (lf 630857)) (lf 136905641107641) (lf 981863889644453904)) (node (node (lf 16174817425) (lf 909832139498405930) (lf 16174817425) (lf 16174817425)) (lf 51133398212635) (lf 8657969217) (lf 1135026961187029016))) (node (node (node (lf 10470162570) (lf 113262583201856) (lf 10470162570) (lf 10470162570)) (node (lf 12550824107) (lf 7969885227341442498568) (lf 12550824107) (lf 12550824107)) (lf 13282196226605860028488) (lf 3424599)) (node (node (lf 963870385950048390) (lf 138546787287084) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7047028745) (lf 909818391173873702) (lf 7047028745) (lf 7047028745)) (lf 16309182643) (lf 14631067738)) (node (node (lf 532513) (lf 1135043453861691476) (lf 532513) (lf 532513)) (node (lf 133055538421906) (lf 972886378143219782) (lf 133055538421906) (lf 133055538421906)) (lf 16846315739) (lf 13422362648)) (node (node (lf 102816485367955) (lf 1004423675531460664) (lf 102816485367955) (lf 102816485367955)) (lf 6241820749) (lf 3211529) (lf 927827290380140572)))) (node (node (node (node (lf 1204363) (lf 12482723884) (lf 1204363) (lf 1204363)) (node (lf 134702591025331) (lf 1004423677276291154) (lf 134702591025331) (lf 134702591025331)) (lf 942183) (lf 3195173)) (node (node (lf 1187983) (lf 136353133035596) (lf 1187983) (lf 1187983)) (node (lf 138551351476380) (lf 7969759133148945661972) (lf 138551351476380) (lf 138551351476380)) (lf 110016824881924623630630956) (lf 3309929)) (node (node (lf 14698373275) (lf 9150449853951027707962) (lf 14698373275) (lf 14698373275)) (node (lf 1053962173398212746) (lf 7969939289228668715050) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 1135043461982863540) (lf 113259361976336)) (node (node (lf 1035927981531652258) (lf 1004421474092253204) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 135804116066455) (lf 1062970465587101788) (lf 135804116066455) (lf 135804116066455)) (lf 9445872513900345131228) (lf 98961684070424))) (node (node (node (lf 13355835527) (lf 136351119769646) (lf 13355835527) (lf 13355835527)) (node (lf 100617327796375) (lf 6272559592575707807752) (lf 100617327796375) (lf 100617327796375)) (lf 1876069) (lf 3506487)) (node (node (lf 12013756563) (lf 138552827412566) (lf 12013756563) (lf 12013756563)) (node (lf 614467) (lf 909808495569223700) (lf 614467) (lf 614467)) (lf 16175194347) (lf 3506553)) (node (node (lf 14832345237) (lf 8043708267617806041160) (lf 14832345237) (lf 14832345237)) (node (lf 5302214671) (lf 8707809056576439468082) (lf 5302214671) (lf 5302214671)) (lf 2039929) (lf 837748701165731856)) (node (node (lf 1433647) (lf 945860936248999974) (lf 1433647) (lf 1433647)) (lf 8120901705) (lf 2023615) (lf 927853678659469336))) (node (node (node (lf 5033517067) (lf 113261912113206) (lf 5033517067) (lf 5033517067)) (node (lf 66524279119897) (lf 8707628889501600137224) (lf 66524279119897) (lf 66524279119897)) (lf 16040911015) (lf 3342663)) (node (node (lf 12080816274) (lf 109956800512044) (lf 12080816274) (lf 12080816274)) (node (lf 127008023109831) (lf 7305676356389798494246) (lf 127008023109831) (lf 127008023109831)) (lf 140753663541484) (lf 1335340)) (node (node (lf 1826967) (lf 981897974504915022) (lf 1826967) (lf 1826967)) (node (lf 598033) (lf 972878681561825336) (lf 598033) (lf 598033)) (lf 9445854497302812229816) (lf 85764859985944)) (node (node (lf 131954281660560) (lf 1004411580500721714) (lf 131954281660560) (lf 131954281660560)) (lf 9224371956933029675210) (lf 17249050817) (lf 102265050841116))) (node (node (node (lf 13691486352) (lf 131954281152576) (lf 13691486352) (lf 13691486352)) (node (lf 16845856939) (lf 8707773004689676255240) (lf 16845856939) (lf 16845856939)) (lf 7181262891) (lf 3318163)) (node (node (lf 48932092846101) (lf 9150449847353957941294) (lf 48932092846101) (lf 48932092846101)) (node (lf 119310502125705) (lf 6789203553321033809962) (lf 119310502125705) (lf 119310502125705)) (lf 68727597867093) (lf 927851485340483656)) (node (node (lf 105563922071696) (lf 1004411577682149384) (lf 105563922071696) (lf 105563922071696)) (node (lf 48933972369429) (lf 9002956974950468698186) (lf 48933972369429) (lf 48933972369429)) (lf 16846119099) (lf 14362001432)) (node (node (lf 8929061901273753084066) (lf 1004421477447696454) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 6241755165) (lf 3457297) (lf 8855247889082935050268)))) (node (node (node (node (lf 1409359877) (lf 13825065004) (lf 1409359877) (lf 1409359877)) (node (lf 12416622741) (lf 990910678095855704) (lf 12416622741) (lf 12416622741)) (lf 13060808272824844976194) (lf 3326245)) (node (node (lf 1319057) (lf 119860592590926) (lf 1319057) (lf 1319057)) (node (lf 516143) (lf 6789203541226405904404) (lf 516143) (lf 516143)) (lf 132507057873101) (lf 3244397)) (node (node (lf 10478164982626875818004) (lf 900825484228100160) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 59929625469003) (lf 990885383489945642) (lf 59929625469003) (lf 59929625469003)) (lf 8121147479) (lf 131951059927056)) (node (node (lf 1400875) (lf 1098983322371915796) (lf 1400875) (lf 1400875)) (lf 9076798002144061472918) (lf 14093889000144529899582) (lf 918834384642424856))) (node (node (node (lf 1122313) (lf 109963242962996) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651925142) (lf 8117233999950018412552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7852630117) (lf 3350935)) (node (node (lf 29139004497941) (lf 136355548954736) (lf 29139004497941) (lf 29139004497941)) (node (lf 15302492360) (lf 8117513229723985657876) (lf 15302492360) (lf 15302492360)) (lf 16040943823) (lf 3375485)) (node (node (lf 221199) (lf 981894675970031688) (lf 221199) (lf 221199)) (node (lf 999912930287337614) (lf 1098976173398753330) (lf 999912930287337614) (lf 999912930287337614)) (lf 66527500640313) (lf 7527172381168909221904)) (node (node (lf 11745452175) (lf 990896932522786854) (lf 11745452175) (lf 11745452175)) (lf 14564376776) (lf 8658067577) (lf 1080977167783411736))) (node (node (node (lf 1663115) (lf 138550679928886) (lf 1663115) (lf 1663115)) (node (lf 105565532897460) (lf 7305739390291907379208) (lf 105565532897460) (lf 105565532897460)) (lf 1108016365720617126) (lf 3178833)) (node (node (lf 3691192343) (lf 112155823800364) (lf 3691192343) (lf 3691192343)) (node (lf 1035945575462789254) (lf 9002812839971183280166) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 8255332435) (lf 12483584058)) (node (node (lf 2214830097) (lf 8855419053356566134862) (lf 2214830097) (lf 2214830097)) (node (lf 50033618231379) (lf 1062950674377801784) (lf 50033618231379) (lf 50033618231379)) (lf 2056315) (lf 981870486713761816)) (node (node (lf 32439284441139) (lf 122607492726834) (lf 32439284441139) (lf 32439284441139)) (lf 9224371956382669815962) (lf 3162371) (lf 113260167282716))) (node (node (node (lf 9731956871) (lf 113263120072776) (lf 9731956871) (lf 9731956871)) (node (lf 12953542813) (lf 9002956938666584981512) (lf 12953542813) (lf 12953542813)) (lf 15906726059) (lf 3473761)) (node (node (lf 84628054252200188107210760) (lf 927840484922605620) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 50033081294923) (lf 7453313361573549899818) (lf 50033081294923) (lf 50033081294923)) (lf 68727329169461) (lf 9663873040)) (node (node (lf 6778429485) (lf 1004423672310235144) (lf 6778429485) (lf 6778429485)) (node (lf 64327672078421) (lf 1062960569982451786) (lf 64327672078421) (lf 64327672078421)) (lf 14020102025499227619420) (lf 16912449560)) (node (node (lf 1482805) (lf 1062972120894373958) (lf 1482805) (lf 1482805)) (lf 121510733389981) (lf 3424537) (lf 900805693018800156))))) (node (node (node (node (node (lf 548869) (lf 1116978477548601372) (lf 548869) (lf 548869)) (node (lf 64324987412501) (lf 1004423676739420234) (lf 64324987412501) (lf 64324987412501)) (lf 138553297830044) (lf 3473693)) (node (node (lf 13892706439) (lf 136352864600136) (lf 13892706439) (lf 13892706439)) (node (lf 12953493661) (lf 9003001974662858768392) (lf 12953493661) (lf 12953493661)) (lf 15772246187) (lf 3195235)) (node (node (lf 10537361555) (lf 1080962874132299828) (lf 10537361555) (lf 10537361555)) (node (lf 120410416455883) (lf 7453376411968333201450) (lf 120410416455883) (lf 120410416455883)) (lf 139104664576181) (lf 1116971880478343184)) (node (node (lf 1368103) (lf 1004393986301149204) (lf 1368103) (lf 1368103)) (node (lf 12544308438262711230484) (lf 9003002015344788996178) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 16980599005) (lf 5637505048))) (node (node (node (lf 4764803079) (lf 16912449580) (lf 4764803079) (lf 4764803079)) (node (lf 31339772796967) (lf 1098997069152944216) (lf 31339772796967) (lf 31339772796967)) (lf 1925351) (lf 3391789)) (node (node (lf 5570453523) (lf 14630469716) (lf 5570453523) (lf 5570453523)) (node (lf 1441187619047669792) (lf 7969822183543728963604) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 139104127590605) (lf 3539313)) (node (node (lf 1286299) (lf 8855365002464456196160) (lf 1286299) (lf 1286299)) (node (lf 14832738507) (lf 7969822200036403380274) (lf 14832738507) (lf 14832738507)) (lf 16712130775) (lf 79170474704912)) (node (node (lf 837765199679471754) (lf 1004400584578973734) (lf 837765199679471754) (lf 837765199679471754)) (lf 5973401625) (lf 2105535) (lf 963875879145439256))) (node (node (node (lf 9740205143287027277828) (lf 119858847760436) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 31339772813337) (lf 8707610875103090622472) (lf 31339772813337) (lf 31339772813337)) (lf 2007269) (lf 3522881)) (node (node (lf 46732801187861) (lf 900825483422728236) (lf 46732801187861) (lf 46732801187861)) (node (lf 98531217785703672605851654) (lf 9002983966861419020308) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1974385) (lf 3383707)) (node (node (lf 1564833) (lf 927853679062138956) (lf 1564833) (lf 1564833)) (node (lf 925775) (lf 8707755016679445807160) (lf 925775) (lf 925775)) (lf 136905775325369) (lf 9150503874056812068880)) (node (node (lf 12953444497) (lf 1098983323579875366) (lf 12953444497) (lf 12953444497)) (lf 51133398278219) (lf 1056889) (lf 138546787287064))) (node (node (node (lf 13758505099) (lf 136351925076026) (lf 13758505099) (lf 13758505099)) (node (lf 1531963) (lf 8707691939896383438856) (lf 1531963) (lf 1531963)) (lf 13282160193960349040712) (lf 3342675)) (node (node (lf 12282159239) (lf 1117005965339246636) (lf 12282159239) (lf 12282159239)) (node (lf 57729259986953) (lf 7453376409769309945894) (lf 57729259986953) (lf 57729259986953)) (lf 16577880243) (lf 13825761358)) (node (node (lf 270361) (lf 1135026961187029076) (lf 270361) (lf 270361)) (node (lf 133055538446547) (lf 8707773038774536716358) (lf 133055538446547) (lf 133055538446547)) (lf 16980599019) (lf 12214255640)) (node (node (lf 102816619602099) (lf 1004418177973239864) (lf 102816619602099) (lf 102816619602099)) (lf 6241869853) (lf 3326211) (lf 138548935098396)))) (node (node (node (node (lf 1138823) (lf 11677319212) (lf 1138823) (lf 1138823)) (node (lf 11363716797751741530132) (lf 1099000918181838922) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 761945) (lf 3408159)) (node (node (lf 1140973577) (lf 117661435084876) (lf 1140973577) (lf 1140973577)) (node (lf 105565599989916) (lf 9002758786880050085908) (lf 105565599989916) (lf 105565599989916)) (lf 62129722466349) (lf 3178857)) (node (node (lf 12550627475) (lf 927841584434233398) (lf 12550627475) (lf 12550627475)) (node (lf 981897982156300426) (lf 7969903260431649685546) (lf 981897982156300426) (lf 981897982156300426)) (lf 139104664461493) (lf 105562780467216)) (node (node (lf 100617059360903) (lf 1004413777510744084) (lf 100617059360903) (lf 100617059360903)) (node (lf 119311441748119) (lf 9003002018643323879512) (lf 119311441748119) (lf 119311441748119)) (lf 16980549869) (lf 900818886352863256))) (node (node (node (lf 11208302727) (lf 11677630510) (lf 11208302727) (lf 11208302727)) (node (lf 101717107957911) (lf 1099000919389798492) (lf 101717107957911) (lf 101717107957911)) (lf 1925283) (lf 3424565)) (node (node (lf 14161191059) (lf 119861129461846) (lf 14161191059) (lf 14161191059)) (node (lf 1581217) (lf 9002839851673342902292) (lf 1581217) (lf 1581217)) (lf 1957999) (lf 3375481)) (node (node (lf 1319069) (lf 7600977402648716738632) (lf 1319069) (lf 1319069)) (node (lf 1941709) (lf 8707755013380910923826) (lf 1941709) (lf 1941709)) (lf 16577781975) (lf 810727103401459728)) (node (node (lf 8633913991695749628042) (lf 1004411579695415334) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 8120901717) (lf 2056383) (lf 981894675969933336))) (node (node (node (lf 13422895238) (lf 105565330604086) (lf 13422895238) (lf 13422895238)) (node (lf 66524279136281) (lf 7969759126551875895304) (lf 66524279136281) (lf 66524279136281)) (lf 7047274535) (lf 3227975)) (node (node (lf 99516339626131) (lf 963875879145439276) (lf 99516339626131) (lf 99516339626131)) (node (lf 113812943986823) (lf 1098959680724336660) (lf 113812943986823) (lf 113812943986823)) (lf 13577380161132323242088) (lf 10939924496)) (node (node (lf 1826971) (lf 9150666036628746534988) (lf 1826971) (lf 1826971)) (node (lf 925773) (lf 7969939296925250109496) (lf 925773) (lf 925773)) (lf 141303956054201) (lf 1134986279256752144)) (node (node (lf 12886327440) (lf 1004413778987139114) (lf 12886327440) (lf 12886327440)) (lf 12765696388745191309338) (lf 1056833) (lf 10469343260))) (node (node (node (lf 112160656195722) (lf 12885590080) (lf 112160656195722) (lf 112160656195722)) (node (lf 12550824091) (lf 8707754990291166740488) (lf 12550824091) (lf 12550824091)) (lf 1925227) (lf 3490135)) (node (node (lf 31337759301653) (lf 1117010363385823276) (lf 31337759301653) (lf 31337759301653)) (node (lf 57730333745161) (lf 8117540261217354580006) (lf 57730333745161) (lf 57730333745161)) (lf 9224480056519836713138) (lf 16107462768)) (node (node (lf 10805813393) (lf 8855419057754612645974) (lf 10805813393) (lf 10805813393)) (node (lf 1089990970954113170) (lf 8707854103567829532742) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 16846315707) (lf 13690830872)) (node (node (lf 133603213631667) (lf 122607895380024) (lf 133603213631667) (lf 133603213631667)) (lf 8389369941) (lf 3227913) (lf 85767544471580)))) (node (node (node (node (lf 1335435) (lf 12885426220) (lf 1335435) (lf 1335435)) (node (lf 12148170901) (lf 122609640210514) (lf 12148170901) (lf 12148170901)) (lf 843843) (lf 3227941)) (node (node (lf 9731956873) (lf 138552156323916) (lf 9731956873) (lf 9731956873)) (node (lf 532543) (lf 8117333085738890510356) (lf 532543) (lf 532543)) (lf 110016382146554406048989228) (lf 3342697)) (node (node (lf 8043618171440365453450) (lf 927843783457488954) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1679437) (lf 9002956957358282653738) (lf 1679437) (lf 1679437)) (lf 1117027414004498612) (lf 9664364560)) (node (node (lf 1035923583015338118) (lf 1004423673115541524) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9076798002144061571270) (lf 9003074078436385194076) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1056891) (lf 981883680853491736))) (node (node (node (lf 11208417415) (lf 100067638165556) (lf 11208417415) (lf 11208417415)) (node (lf 135801968418983) (lf 6789068426640514777096) (lf 135801968418983) (lf 135801968418983)) (lf 7315726437) (lf 3359035)) (node (node (lf 14161240211) (lf 131956025983066) (lf 14161240211) (lf 14161240211)) (node (lf 680003) (lf 8707773011286746021908) (lf 680003) (lf 680003)) (lf 16175194343) (lf 3539321)) (node (node (lf 1810589) (lf 8855365006862502707272) (lf 1810589) (lf 1810589)) (node (lf 5302181903) (lf 8707836078174203740210) (lf 5302181903) (lf 5302181903)) (lf 66528306077785) (lf 7527136352371890192400)) (node (node (lf 11142328850567594852366) (lf 1004418176765280294) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 5973286937) (lf 1958111) (lf 112155823800344))) (node (node (node (lf 1171595) (lf 12214501430) (lf 1171595) (lf 1171595)) (node (lf 66524816023577) (lf 9002776794681489833992) (lf 66524816023577) (lf 66524816023577)) (lf 16577781959) (lf 3162443)) (node (node (lf 98966516703378) (lf 1117002666804314156) (lf 98966516703378) (lf 98966516703378)) (node (lf 1035945575865450695) (lf 7453250308979743342630) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 1990771) (lf 11678277678)) (node (node (lf 1564815) (lf 1135020364117213262) (lf 1564815) (lf 1564815)) (node (lf 925713) (lf 8707836081472738623544) (lf 925713) (lf 925713)) (lf 1121531563521802424) (lf 864776894657298456)) (node (node (lf 131954281660560) (lf 1004413779524010034) (lf 131954281660560) (lf 131954281660560)) (lf 8191345281055680184474) (lf 17249018097) (lf 105563585773596))) (node (node (node (lf 3154255887) (lf 136352327729216) (lf 3154255887) (lf 3154255887)) (node (lf 102816351084699) (lf 9002920909869565952008) (lf 102816351084699) (lf 102816351084699)) (lf 16040960235) (lf 3375457)) (node (node (lf 48932092846089) (lf 6863008549512073887796) (lf 48932092846089) (lf 48932092846089)) (node (lf 14564270217) (lf 7453286339975785627690) (lf 14564270217) (lf 14564270217)) (lf 68727597867061) (lf 1080973872671359048)) (node (node (lf 1368227) (lf 1004413776705437704) (lf 1368227) (lf 1368227)) (node (lf 64327672045651) (lf 8117540281008563880010) (lf 64327672045651) (lf 64327672045651)) (lf 2072701) (lf 14630469656)) (node (node (lf 8929043885775664726162) (lf 1004423676470984774) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 8389369885) (lf 3277077) (lf 7379562406379015110684)))) (node (node (node (node (lf 73733) (lf 688172) (lf 73733) (lf 73733)) (node (lf 16443187381) (lf 1004423677678944344) (lf 16443187381) (lf 16443187381)) (lf 1892581) (lf 3162407)) (node (node (lf 1204243) (lf 131955220676686) (lf 1204243) (lf 1204243)) (node (lf 1581247) (lf 7969795161945964691476) (lf 1581247) (lf 1581247)) (lf 139104127639757) (lf 3342701)) (node (node (lf 1279072873855819802) (lf 8043681241621995257920) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 7315628109) (lf 9003001993354556440618) (lf 7315628109) (lf 7315628109)) (lf 8121147447) (lf 136349106503696)) (node (node (lf 32438747504683) (lf 1099000914557960212) (lf 32438747504683) (lf 32438747504683)) (lf 9076798001593970114710) (lf 2105595) (lf 927841584031383576))) (node (node (node (lf 40133852274697) (lf 112162266251316) (lf 40133852274697) (lf 40133852274697)) (node (lf 9076653869361651826838) (lf 8707529810309797806088) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 893029) (lf 3375425)) (node (node (lf 46731190542357) (lf 138554572243056) (lf 46731190542357) (lf 46731190542357)) (node (lf 1867976) (lf 945837292588253204) (lf 1867976) (lf 1867976)) (lf 16040943791) (lf 3391869)) (node (node (lf 188431) (lf 1080973869248577608) (lf 188431) (lf 188431)) (node (lf 1071978770998050958) (lf 9003074055346641010738) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 113643749955258445950812216) (lf 7600959357463881646096)) (node (node (lf 16040452267) (lf 1004423674323501094) (lf 16040452267) (lf 16040452267)) (lf 16644776150) (lf 8658067569) (lf 1117005965339246616))) (node (node (node (lf 11476787339) (lf 109963645616186) (lf 11476787339) (lf 11476787339)) (node (lf 1116998273120780468) (lf 7453313342881852227592) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 66528037642343) (lf 3211601)) (node (node (lf 5838675991) (lf 1080976068271767596) (lf 5838675991) (lf 5838675991)) (node (lf 1035945575865442438) (lf 7305739406784581795878) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16577896691) (lf 12886237248)) (node (node (lf 4362346525) (lf 9298140911126400680014) (lf 4362346525) (lf 4362346525)) (node (lf 63227757764691) (lf 9003074058645175894072) (lf 63227757764691) (lf 63227757764691)) (lf 8389615707) (lf 1116978477548142616)) (node (node (lf 63225610018867) (lf 1098983324385181746) (lf 63225610018867) (lf 63225610018867)) (lf 1810525) (lf 3187075) (lf 10469670940))) (node (node (node (lf 13892722831) (lf 13422461000) (lf 13892722831) (lf 13892722831)) (node (lf 16980123835) (lf 972852293282758664) (lf 16980123835) (lf 16980123835)) (lf 16040943819) (lf 3490145)) (node (node (lf 1269787) (lf 7896134304032744914996) (lf 1269787) (lf 1269787)) (node (lf 58829979607051) (lf 7969822195638356869162) (lf 58829979607051) (lf 58829979607051)) (lf 112434528969722038816768052) (lf 819734300642705424)) (node (node (lf 160535408967724) (lf 122604674154504) (lf 160535408967724) (lf 160535408967724)) (node (lf 51133264076821) (lf 1098989367538286666) (lf 51133264076821) (lf 51133264076821)) (lf 14020102025499227553884) (lf 98959536521240)) (node (node (lf 3825639475) (lf 1099000917913403462) (lf 3825639475) (lf 3825639475)) (lf 139103053766813) (lf 3490073) (lf 8043681221830785957916))))) (node (node (node (node (node (lf 90119) (lf 1134992876326518812) (lf 90119) (lf 90119)) (node (lf 3825639445) (lf 111063493050442) (lf 3825639445) (lf 3825639445)) (lf 1827035) (lf 3490077)) (node (node (lf 13892968591) (lf 138551887888456) (lf 13892968591) (lf 13892968591)) (node (lf 16980123829) (lf 1062924286098735112) (lf 16980123829) (lf 16980123829)) (lf 9224444023324234301610) (lf 3228003)) (node (node (lf 10537361547) (lf 7600923349557583544374) (lf 10537361547) (lf 10537361547)) (node (lf 113813212455051) (lf 7748524317148222898218) (lf 113813212455051) (lf 113813212455051)) (lf 139104933028069) (lf 9664036880)) (node (node (lf 56628540137479) (lf 1004396185324437524) (lf 56628540137479) (lf 56628540137479)) (node (lf 48934106587207) (lf 1062964968028962898) (lf 48934106587207) (lf 48934106587207)) (lf 17249050869) (lf 117653515894808))) (node (node (node (lf 4765048839) (lf 105564793733166) (lf 4765048839) (lf 4765048839)) (node (lf 93696104730989123407855638) (lf 1099000919121363032) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1990887) (lf 3359023)) (node (node (lf 10134659219) (lf 16107044948) (lf 10134659219) (lf 10134659219)) (node (lf 11806492703664705568800) (lf 8117396136133673811988) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 1135039063399416036) (lf 3277173)) (node (node (lf 14832345243) (lf 9150512907644345892928) (lf 14832345243) (lf 14832345243)) (node (lf 15906480331) (lf 828760194950823986) (lf 15906480331) (lf 15906480331)) (lf 16712130743) (lf 1080943082922672144)) (node (node (lf 1053944579064422562) (lf 860288695038050342) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 66526426882121) (lf 2056439) (lf 1116998268757737496))) (node (node (node (lf 110510650499207) (lf 131953475846196) (lf 110510650499207) (lf 110510650499207)) (node (lf 66524279136309) (lf 6789167505832317108232) (lf 66524279136309) (lf 66524279136309)) (lf 1892455) (lf 3547567)) (node (node (lf 83417800140907063963435012) (lf 918839882200645676) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 98531217821732469624815622) (lf 8707854076080038838292) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7584211049) (lf 3408255)) (node (node (lf 1269911) (lf 8855365009061525962828) (lf 1269911) (lf 1269911)) (node (lf 647185) (lf 7969903268128231079992) (lf 647185) (lf 647185)) (lf 141303956283609) (lf 8855364976076177129488)) (node (node (lf 16174817455) (lf 1099000915765919782) (lf 16174817455) (lf 16174817455)) (lf 67626206978131) (lf 8658034753) (lf 1117010363385823256))) (node (node (node (lf 13758603403) (lf 109964048269376) (lf 13758603403) (lf 13758603403)) (node (lf 11585104751532957909018) (lf 9002839845076273135624) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 13282196222757368004680) (lf 3391829)) (node (node (lf 14429642887) (lf 1135020364117164076) (lf 14429642887) (lf 14429642887)) (node (lf 7047159881) (lf 8117459196424061763622) (lf 7047159881) (lf 7047159881)) (lf 16846315731) (lf 1335380)) (node (node (lf 4362346513) (lf 1117024657037197396) (lf 4362346513) (lf 4362346513)) (node (lf 119861130453138) (lf 945864780378947654) (lf 119861130453138) (lf 119861130453138)) (lf 16980599003) (lf 12482723864)) (node (node (lf 100617462112403) (lf 972882535221231672) (lf 100617462112403) (lf 100617462112403)) (lf 51133398294557) (lf 3350935) (lf 810733698323677212)))) (node (node (node (node (lf 1204359) (lf 12080021548) (lf 1204359) (lf 1204359)) (node (lf 12416622771) (lf 972892981051457618) (lf 12416622771) (lf 12416622771)) (lf 1585337443753328672) (lf 3490079)) (node (node (lf 1224996691971784712) (lf 119860458373196) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 138551351525556) (lf 6789167512429386874900) (lf 138551351525556) (lf 138551351525556)) (lf 68726792233005) (lf 3211625)) (node (node (lf 14698111123) (lf 9150512902146787754038) (lf 14698111123) (lf 14698111123)) (node (lf 1053955576194228362) (lf 909820590197129258) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 1135043461982863588) (lf 109960827043856)) (node (node (lf 127005875364007) (lf 1004418175557320724) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311441649815) (lf 1062968266563846232) (lf 119311441649815) (lf 119311441649815)) (lf 16980549853) (lf 918833285130780696))) (node (node (node (lf 13355786375) (lf 117659421818926) (lf 13355786375) (lf 13355786375)) (node (lf 101717107859607) (lf 129757338239080) (lf 101717107859607) (lf 101717107859607)) (lf 1990819) (lf 3359031)) (node (node (lf 12013723795) (lf 131955757547606) (lf 12013723795) (lf 12013723795)) (node (lf 2105537) (lf 9002902902068126203924) (lf 2105537) (lf 2105537)) (lf 7584210991) (lf 3424633)) (node (node (lf 1286293) (lf 8855355999663247949896) (lf 1286293) (lf 1286293)) (node (lf 1695823) (lf 9002902918560800620594) (lf 1695823) (lf 1695823)) (lf 16577781943) (lf 7084369458605781860368)) (node (node (lf 7315234859) (lf 909832139229970470) (lf 7315234859) (lf 7315234859)) (lf 5973385241) (lf 2023663) (lf 1080973869248479256))) (node (node (node (lf 13422952585) (lf 109963377180726) (lf 13422952585) (lf 13422952585)) (node (lf 35737953542169) (lf 8117333079141820743688) (lf 35737953542169) (lf 35737953542169)) (lf 6912794663) (lf 3260743)) (node (node (lf 98966516703378) (lf 1116998268757737516) (lf 98966516703378) (lf 98966516703378)) (node (lf 127008023060679) (lf 9003074038853966594068) (lf 127008023060679) (lf 127008023060679)) (lf 16175194349) (lf 1335320)) (node (node (lf 1237135) (lf 9298239989218691383372) (lf 1237135) (lf 1237135)) (node (lf 630801) (lf 8707809059874974351416) (lf 630801) (lf 630801)) (lf 1153058410315284696) (lf 9298140877041540218896)) (node (node (lf 16107700398) (lf 972882534281707562) (lf 16107700398) (lf 16107700398)) (lf 121510733439179) (lf 17249050873) (lf 98966515908636))) (node (node (node (lf 13691388042) (lf 117660629778496) (lf 13691388042) (lf 13691388042)) (node (lf 16845856947) (lf 7748542312855034740744) (lf 16845856947) (lf 16845856947)) (lf 7315742795) (lf 3539287)) (node (node (lf 31337759285257) (lf 1135026961187029036) (lf 31337759285257) (lf 31337759285257)) (node (lf 14564270279) (lf 8707836071577133973542) (lf 14564270279) (lf 14564270279)) (lf 2007157) (lf 16644333688)) (node (node (lf 12953329821) (lf 860278797419986952) (lf 12953329821) (lf 12953329821)) (node (lf 51133264076883) (lf 1062958370959196230) (lf 51133264076883) (lf 51133264076883)) (lf 16846250203) (lf 13825064984)) (node (node (lf 133603213598867) (lf 1004413780866187334) (lf 133603213598867) (lf 133603213598867)) (lf 6241820701) (lf 3293449) (lf 981870486713892892)))) (node (node (node (node (lf 1335443) (lf 13422362668) (lf 1335443) (lf 1335443)) (node (lf 16443154611) (lf 1062972121699680338) (lf 16443154611) (lf 16443154611)) (lf 942187) (lf 3260709)) (node (node (lf 10805715081) (lf 13825114190) (lf 10805715081) (lf 10805715081)) (node (lf 516155) (lf 765693307493105684) (lf 516155) (lf 516155)) (lf 110016824868412175078228012) (lf 3178861)) (node (node (lf 1286173) (lf 7527172407557188288576) (lf 1286173) (lf 1286173)) (node (lf 6241755211) (lf 8117540263416377835562) (lf 6241755211) (lf 6241755211)) (lf 1135041812513980596) (lf 117657408552976)) (node (node (lf 1035927981061849222) (lf 122605479460884) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8191327264458147414166) (lf 1099008059235991656) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1007735) (lf 1080962874132037656))) (node (node (node (lf 13355901063) (lf 102266661453876) (lf 13355901063) (lf 13355901063)) (node (lf 7010591510958326464662) (lf 7453151213295266594824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7852597349) (lf 3391803)) (node (node (lf 14161436819) (lf 136354072559706) (lf 14161436819) (lf 14161436819)) (node (lf 15369609417) (lf 9002920916466635718676) (lf 15369609417) (lf 15369609417)) (lf 16175194319) (lf 3187075)) (node (node (lf 270363) (lf 9150512912042392404040) (lf 270363) (lf 270363)) (node (lf 131405532717255) (lf 9002983983354093436978) (lf 131405532717255) (lf 131405532717255)) (lf 66528306077753) (lf 7600923328666862616592)) (node (node (lf 11142328850567594819598) (lf 972882534013272102) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 8120901657) (lf 1958079) (lf 113255335444504))) (node (node (node (lf 1269899) (lf 131953610063926) (lf 1269899) (lf 1269899)) (node (lf 136901614297269) (lf 6789203534629336137736) (lf 136901614297269) (lf 136901614297269)) (lf 16577781927) (lf 3195211)) (node (node (lf 12080873621) (lf 1135017065582231596) (lf 12080873621) (lf 12080873621)) (node (lf 963883583378350214) (lf 7969759143044550311974) (lf 963883583378350214) (lf 963883583378350214)) (lf 7852679251) (lf 12080930868)) (node (node (lf 8191210140627507527822) (lf 8043744299713359953998) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12396716463577138528272) (lf 9002983986652628320312) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 1153058410315055288) (lf 900805692213133336)) (node (node (lf 16107700368) (lf 972882534818578482) (lf 16107700368) (lf 16107700368)) (lf 9224371956933029675162) (lf 17249018049) (lf 109961632350236))) (node (node (node (lf 5301985295) (lf 138551351017536) (lf 5301985295) (lf 5301985295)) (node (lf 9224227823600260169882) (lf 8117513223126915891208) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16846266603) (lf 3408225)) (node (node (lf 84628054144109948558278664) (lf 918833285667848244) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 118760746303624) (lf 9002812842170206535722) (lf 118760746303624) (lf 118760746303624)) (lf 66528306044981) (lf 1080976068271767619)) (node (node (lf 1400995) (lf 1004418174752014344) (lf 1400995) (lf 1400995)) (node (lf 51132995624981) (lf 990902975675990090) (lf 51132995624981) (lf 51132995624981)) (lf 68727329366109) (lf 16107044888)) (node (node (lf 8929061900174174208146) (lf 122608834904134) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 68725718556701) (lf 3293461) (lf 8043645193033766928412)))) (node (node (node (node (lf 172037) (lf 14362001452) (lf 172037) (lf 172037)) (node (lf 16443154581) (lf 122610042863704) (lf 16443154581) (lf 16443154581)) (lf 1925349) (lf 3211559)) (node (node (lf 3422724115) (lf 136353267253326) (lf 3422724115) (lf 3422724115)) (node (lf 1564859) (lf 9002812830075578630164) (lf 1564859) (lf 1564859)) (lf 139104396091621) (lf 3285391)) (node (node (lf 1279072873654468628) (lf 8855337980866691924032) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 14832738507) (lf 1062942977796407338) (lf 14832738507) (lf 14832738507)) (lf 7986667575) (lf 864770297587662864)) (node (node (lf 10994736874783114616842) (lf 860280998456541222) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 1777753) (lf 2105591) (lf 1116992771199516696))) (node (node (node (lf 9740205138888510980100) (lf 113261777895476) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9076653868811560468630) (lf 9002677715489687502856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 958565) (lf 3408193)) (node (node (lf 29138736029701) (lf 138555109113976) (lf 29138736029701) (lf 29138736029701)) (node (lf 1867980) (lf 8707809040083765051412) (lf 1867980) (lf 1867980)) (lf 16040911055) (lf 3416479)) (node (node (lf 516111) (lf 1117002666804412488) (lf 516111) (lf 516111)) (node (lf 1071978770998018190) (lf 7969885253729721565240) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 113643749955258445145505848) (lf 9150485859658302554128)) (node (node (lf 11745419407) (lf 105014501376038) (lf 11745419407) (lf 11745419407)) (lf 136354006221000) (lf 1056893) (lf 119852807913496))) (node (node (node (lf 11476885643) (lf 117660227125306) (lf 11476885643) (lf 11476885643)) (node (lf 136351858475188) (lf 7969822176946659196936) (lf 136351858475188) (lf 136351858475188)) (lf 66528037642341) (lf 3244369)) (node (node (lf 5838921751) (lf 1135019264605519916) (lf 5838921751) (lf 5838921751)) (node (lf 1646665) (lf 7969822193439333613606) (lf 1646665) (lf 1646665)) (lf 16846332147) (lf 13423108168)) (node (node (lf 270365) (lf 9298239990318203011150) (lf 270365) (lf 270365)) (node (lf 63228026216531) (lf 7748542346939895201862) (lf 63228026216531) (lf 63228026216531)) (lf 8389615675) (lf 1134992876326060056)) (node (node (lf 11289920813158069854226) (lf 1099000916571226162) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 6241869909) (lf 3219847) (lf 119857237147676))) (node (node (node (lf 11745222795) (lf 117661166649416) (lf 11745222795) (lf 11745222795)) (node (lf 12550840477) (lf 8707836055084459556872) (lf 12550840477) (lf 12550840477)) (lf 16040943787) (lf 3514795)) (node (node (lf 3959660571) (lf 8043708256622689763380) (lf 3959660571) (lf 3959660571)) (node (lf 99740291233317385855918146) (lf 8117396148228301717546) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 112434676543674628493180980) (lf 864770297587499024)) (node (node (lf 160535408902148) (lf 1062972116733624328) (lf 160535408902148) (lf 160535408902148)) (node (lf 64327403610133) (lf 9003074068540780544074) (lf 64327403610133) (lf 64327403610133)) (lf 14020102025498824900700) (lf 105557411594264)) (node (node (lf 31339638579221) (lf 1004418179181199434) (lf 31339638579221) (lf 31339638579221)) (lf 138553297944780) (lf 3375389) (lf 927827290783072284))))))
set_option maxRecDepth 524288 in
private def p19617 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe562048394872f10241cb413f896e04fa1edc40707b50f5e20383d687ab101c1ea43d9880e0f625f9c17717e52f5e2048bd697cb0a845f24c2181f219e42fdc6b10bf5183630681408cdb18cc33f866c8c631ac431846a98bee1aa25dac4431769307e24c849f0861020e01c845905b901fe041807f003130763008c0898371734207468f869a1a3a60ccc0f09a5305e433876b0492213a60ac3ef1805304e2e283ad07de30240af8c118d02046c304c6470c11300e0b58c02981f12d42598430981b041400c4c0b8cf21abe35886ae9813057c1f7840e980f301c3b4824b0ec9301e12a824d10993016016804897ff2ffc3bc4c038b9a103c2f58518980312142184bff90ea092442c4bfd815a0daa5fdc00f00912fe620483bc97ef00b40cb4365880e10241b24bf588ae114c2dc46738d2617be33985ee97e7121403081aa97e316ec27a857a950b130425e843094f7169c2ce85568bef19cc2fb4a7794ee0e041bb8a7a94ef29dc1bc8a848cc711643314bef818a046a5f3c3ad081d0aa62df829502d60aa25f1c5c1054d2f862b185cf0b712f7e205840905b92f56029819e8c531adc3144bcd816e0db2113c299044d1ed61d083a50f692e6614a8b98975f00cc04382dc969b08ac33147a787420e943e246f980b60c3237bc10b020e0c3234dc409174e006408281568d1f0d541a287408cfb18f4313c6c50c4d180633b85658d7e18022b1c5650ac610c20cac1750329199602d830e8cc705d43d3433d8816021c19e461d80b60c422f5c6430bcf19fc33e45e38ac2040c1334571853e15c425985b88bc3101c14f85730b71177e21c81808bbb05fc2acc03f0aab184c278c6b90bd502460488b528927026402443c381561552048c44316aa0f0c2218b550122297c2498adf0046113400e8423083e06bc5f08afd17aa06a430881b30bba18740c443c38122297c2498adf0046113422283d1003a0f0c5a38b570866108c210817f0c22177430e868303162fc411184d917de2c940fa81f90502208c27888248927024452f801d0866110c5aa855902fe18542f0869b07862d1c2228b57092615d42bb8b51065604d4202449388de132424945598846107c0d78be1179a2bf22aac12f019d0f462ac859f0aa90f0e02d844516ae107c1e182b5169a110c5aa832306220f3c1e88b510aee0c7426486f90dee10662e885928787016c2228b570866110c5aa83230832186c2f38665078510660c0820b00e204bc55243c38992024452f82eb083e016c187832f06220f0c2228b570866108c30985df0cba1a3c23284130896113459f8adf0072006404e8419063a2d441e78b4d06c20de4552813100e110661ab808b00dd025e5f486148123024404b809108862d545f0844516ae178c26b8b4d0832105c0288013086610841b583c3063213241818baf0929178e2f1844316a9178e048843317c2178c159846f0cc60bc459f83190992112c24a841b0d2e1adc341466388de0c645ef45e38122025e02d8b46812311145ab84330846107c5f3809708862d5400c8091154a007c5f78be315be11345ea86110c2e17742f186830d4e2fb45a8866317e30acc237841a97c711145ab8be7084600645f78be28cc72d1c18f866297df135c26c8b4d016e2c925f1c091154a007c2228b5717ce025c21981810c2e178c353844316aa2f8c5f6832b16a12fb62bb838109fd2f8e0488aa5003e11145ab8be7012e10cc0c086110bba1a0c30b85e308862d545f18afd08e22fbc5a382b30836112c5f68b3e97df10cc20f86638cc60c425f1cbe7084610745f14bed85e20ae2048cbe7084600644f389e90121025e211820b04062a9459280ab0031024604b812f17960244035412380d6048c094815697d709c40ab4be98d561a6a5f3c02b0052279c4f48be6812f04b404b806a97cf0264035812d024a055a5eac44516ae10cc211841f08862d540bf8181035e080c57e81ab04d62c92331c66307020de45a883cf1699198e33186a717aa13fc2bb8b5097cb14c4074823a97c706e40ca4bdf88862d545f08b530866107402882b309922f7c24a8baf06012f860d7805915f92f7e006832f06620b6459f4bdd88422f6e19582be97b310fc105818297af14c4074839897ab0f0c1e78b4d056a135c05083608beb185c34f85f48d6717f433f86b297a718bc36286ac97a3159c1eb433580b201aa002c31900090cce199833516c90c6e237831b092d2f3e02c8bcd837206a25e5c0a9014e055a5e0cbc10c390cf6261833c976300dc00c4ba182f208645d04005800a000c5d84bc988160cf2328c6730ca1195635b86548c9317743244bc780022f162268188978719245e0c6b70d19188e35b8622977f192c32b4bbd8556098a5ddc5e30cc52ee60028001176f112c1624bb586520afa5d9c5df0d1d192e2ef864a976311bc1804baf8caa1adc34b461f8d72187a5d6c445057d2eae155828c97531adc30e45f38d4617ca5d3c0e301ce00625d2c0e501c20062484c56702160f5a3d3c039032d04fe2038305067904ee09f813b0abe09a42be879f8c6a1b1435d4519852a0aa2289c5190842144a3ccc79f0f4e094c12387988f4f1e7c48482450f4d1e7e1288243049e1e7a5d1c3af075a0e843e34ba18156138c0fa4b9f820e042c1884b9d806200d40ab4b9b86460afa5ccc16b054d) (ReplayFast.packedGroup 6 0x32a600f8ca5118207ec6544caf993a007c46081fb195a060a64ec29f053a326c4cf81af1382164409a8290992f007c46081fb193a271421f8181193a2714650843f194a007c46081fb0c32185c2fb869f192d3276652801f118207ec64e896f195332ac30c85f7019203bc6544cab803e32ac656c439137d32ae46081fb030132a610e89a6993b1114478840d136d325e06584ff0aea32a2489c53506fe13f2479c44517b5209e64b89bf11820a7c2d285b305460a7464d899f104e260c10d821f134e27142a8853712260674479482785460a7464e882699330cb415f4827994a007c64d899f137e10e446081fb05460a740c086110c52326410e820f138a268c65081e1033a209a64cc96f053a32644d34ca9822e0a7c14e8290994f13842874ca189b232844d14ca58142027c4d989a319470a7c15080b709d607e2650c29f0542135426b81f9016e26ca64ac471192a267a64fc32d0575327604c81cc99370a7c1518c8e993303bc3b44c97853a205264ac29f054611b423781ad00c226ba336c66d1909324e29a88488beb03242fa85de992314cc12e42c785ca112c01282c6991717d40c04c89815a034a635c44511e30bd415e48c191e2268c63588c091eb1a7c30b48f185420a7464488c185420a8c64588f1053e23d4460819d133e323e02c81a499170a8414e825b19160a744d38c8d8ec6092441c4c8b98d6268c150829d191307f412d89a698d70a7c15081f318d6138c4c1820b1389320e1d48c8289d318bc31e44e589d21392643c0410aaa06025d8c15701622ec2632c5bf18c9321628f80df045131160ce8c44823b0fd408e4c8381ba146c1c4459b8c6e166a5f3c3f5115523be5d2801903ce08ea3f8c15f02020f945f3840e8f63093406d851d04511eae3d587c307561ec23f7c7ef11de0f943f847ef87c60fd43f74c81891615fa63fc0e907391d7e1f1875e98fb059407d40b58a3614f2058c0b50162055a49fc3b5075e24fa3d5c3b3075a1eaa63dc1630b82093c1534749869e0d043a44c79853e04240ab4c4f810a12dc6274c5987da0ebc6014bed835212ec62c42698986021c19f412b82562f2a081c16b033a15840818bed04d218dc31f4c7788f606a233ec67d036931d60b58bec879b15841e6473d86820d3c1a5873c98e7138c28a4c718046062a637c483035531b605d8159023515f62ae857c986f30dc09041db83b6178a633c3ed02ca319a635c0ab03e131a6074839a98cf0ebc632c40f176e15ea09dc19d02750c26184811107b117e61828c64823317e408c4c658b3a168461ac3d902922f22304c6090239179607f855f186a0472133c2970c6a179413380d903b208ea631cbb30d0931562e88c5498c30ebc60d468b8d16006262fc68b009131765db840e98b717ec32082a698b312145e44c57859a0cea62ac4b718a7128c2694c518cc60bda627c2cd067d313628c811d020f181c3214105820a041c00c4c4b888a1452294c5290b71139627285b89893119c623cbb30c25311607f855f04d1310e22282bc988315f461fc6a70c7d30f60ce8268985b042c6164c3b854e2f5407d4c39974a08f20f7c56d021a07bc13b4c378c0617ec07c4c358afa182630486c09867040c2b08268879b040c1e64c3182160f62617c45905b530b618283d88d770c1419e413b8abe15f409d86bb0c4e06d2615c3051853044c2b983d8984f0b2419d4c25817a046a611c15d180f172c28c4bff8972134a5f6c5cd0a312f9e300811c827f01f409f4be381fe04725ecc05b00e11a9632286a48bf315942fc4bd58bfa190a0dbc4b1036d2f3e207857d176f1a9c33b46cb80ba01845e4468b805200ac0ab414182821a2a364c4b7067d1b1e03586c5801a0122361c4b709a51afe1fa840e8d7b02dc27581f68bbb00742ee46b98b8a2f9a35bc43b17d91ac66038bfe8d570a545f146a388e62f5233fc2b1176d19c600f8bd88c8f05dc5e741b5853606d2161c2b105850b1e15882c684530a6411441b7853606da180c2b306010a9e14a82a6854b0a5415242c585620b12322c6470c89050633f81408c0f19fc303463b8cfe19c22fec67f0bf9002e31d800a8c3718ec30d45f18c7617c2350c6a30d4119a635886688c5b1ac4316466b8d6219aa353c6bf0d79199e35f86668c6f1afc31b46258d7e1892343c6c50d0d179636285e48c6b1b1431a462f8d8a18ba34fc69f0d4d197e355865e8cb31aac32c465d8d721972341c6b70d05176e35b85da8b371b1c2cd468b8d96166a344c6c90b351a1e361859a88371a1c20d46858d0a106a341c6830835183e345841a8c171a2420d41418c1e05022f2c60b0281002e2f2800a8bb7176c0054267852e099a134c29704d10c0e159830285ff0acc17f4361856a0d8260dc16b18352f462038bd097ef05d45fb4c0182ee30025a6c45916992f362e68b98921313ac5e645e3852e178a1fec3fd1211070e15181c2834b05dc0d241a982ee06a20d3c177034d0f4e20383d28677102c19d433988160ce219fc40b067d08e61508238847b0a8411e423f854208fa13bc29f04ed065e0ba8196832705d40c9419982ea06620d5c177035507c60bc81f083eb05e40fa419182ea06421cec40907390e6e204839a873310241cc4237854208da11dc2a1047507e60bc81f883e705e40f941f782f207da0d6c1770359)) (q (ReplayFast.packedGroup 6 0x8c2ee430b86420c2a504c1fb01a5113e198844e93ef2fec06947b9870e1ee24f9c9fb0106270a002c2e1000927b640a85eb82d6173415385eb1835265e15581d688c70e8c23149858812102c226844b130a020c4c5497d88120eea1e5c3470e950f26204840b089a112c4d8808313dd0bce204840b05e505061e583c9028125a6204840b1372020c4f94961805a013229cc4090816271c04189fc88071024205844d089626f404189f4863f0edc20483a512c104ce4b4813314520c7c4cb83ff843e166a18fc9ed081a287a099c9691986285429c8409080e102c2c7840307fe04cc18f8997141227b450f837301e225f43cb89f7070e0cc44a849ed92d214e42048c6b077a25f42a580ef13d926be436824910a9113e013844f058925a63e48a29135e28c42da85ab0b46102c6058a2f0b26134c2bb8955068a25a2605c4431931276e204840706ce0d94007842717bd26be51889af132e0de41c08a1514522f741b249af946202b450a83750f9228a24b6c0dd02ca0e942df8c21081d1f2e0178bde8f93101c195875c8f2f102420587968f8b10744d747c1868a258a3dfc32d17591e5e01782f105ad1e56203880707ca25923c9c4070816018424283128f23138c0fb478f801a01aa29cc78f065614e23c7c539080e1d7609a84008eb7101c20586f88d53102c3db83450f8114e629c8a29080e0f8c4b6467d84d60a3a29cca29080e14e43c987ca8a7328a435489970a7219f410089db0eb228541bb87708eb3102420389088d5314e42cdc12f01ad14e629c8a290b3607ec2ba820f0b1a086c4ed8a31132e027c26c8381087e007c06486a909fd166e2d585a3043a164a29cca290b4616c4203859b0aa21d643ad828b0a721f241f2875c8a7327b42d185b10b361544518853917f2287a3adc59b0b56168c3ac8593146227b45148209080e102c3ca879107c21e3c25183450f2d1d6651487c51452101c605459b9452101c2cd867d198e1d643ad83e507ea1f2a3acc409080e14242828365077a285450f836f0f7e0f943ac4cc78b3619f4514840705161f14605c7cb12db0fb43df47c587c61e4e1ef87c48cfb28a4203879507be1e4a2cdc1fb13da166c10380d7132d166e4f6812f040e265a179c2f3181515862e68b99096301dc258867c83b715842cd81da92af1024203840b12da0d144ab4cc58b962e62056c409080e02b2661c4e106c902b605683669983082c0c04c2f8a662fe2185c407081611e41854591880e16441ff4c0b805e0b5a2bfc5bf0afd03ee28d80dd0b8e095415386410bf619ac35780fb07160b9429f475f807230ba35cc3ed09e61ae4605853c8eb71d7c3ad4cbf8baa155a489c437122532f613281aa9977175465cc54f196f16bc2694cb588f612aa659c43902fd32c62128194995f10d45df8c4702fd32b61e085250775209e23784c9104d06262268023031126ce22582e5004a0b12327c44b05ca26ca1b0c3610c9e19fa655c22b032d32a62268c70994b112c172846699430bac264846498ff14c463f4219843231ca64ec01300e1187e30f86129917057462640cb9916032a64bc4410a2d325623c84aa8d6b1ad432282a6991b02b4068450f883e10ac2874c49802601ba5fec00d00dd031e19380c6937f0bac225802508ca00fc1a482c4892b025c24a49b3804a26fa001c003065a16dc2d284d313652efe22584c905c211925ddc03f0ce611924e2c53b08cd270617b82bc937f0cc41624005866200145df8bb89377112c23249b7977e0c024d9c2a3053a073a305c6510c1526be21284aa9357037405a86b38d6603e24d3c4790cc9267e64688349307007c0778c8692df10ac28849678b1a145a4a7c02501de01020d6c48500c206b2001c00305420a8c15f841d0325244600e82030bbd209e18c84948dff311c23246fd88e60c0234bc6110301193e5dd864e8beb10e462485de8b5b15540bf43cf8dfa092c37f431b803e081c07785f4818f11e430e4003879e26ec00180c7063a2704181c443057d031e00182bf00062eb41e785ad0b6e169422189bf09a627042c984c9104e253a001c315065a270421e8c95104e000c32a86971222125a001c31b065a270464a814b079e16b419183d9135e00744b78003062a26ec063898306020c0c19883c5135626cc1788bfd08420af218dc31b065a2702460c2f105790c6e1e789bb118207ec19189af104e0c6c488cc9b035e267a18dc43d0306025c18d4827879e26ec0638983118215dc10f89c4879f0cac2db81550b4a16cc5d682bf176a271420f82b9138226fc26984c9104e0c644d786650c3a0cfc1e782ef136626dc2a783710a6a259a413cbb513820cac4df84c9192a0afc2198c9d118207ec24a869d0c3605f2083c1070235031e41380c7138a244422189c1192a107c1c089bb193a32bc4df861517d20de44d9843f0992125418a8319135e0f3c30e4911904e031c4e2838117b626ea063c827194a007c46081fb122223cc4dd8cab0c3217dc1f780c69347014c23983029223230410e89a701de03cc4b78c6b136d209e652801f104e23040fd82a1192e26ec65786110c32185c31485f70d3e032c0648cad1346271410e89a701e6092412a89b71222142c65449a3904e057446081fb194213fc27e85c104aa0a9c4d38641041e18c44d187b103bd32a665488f112dd) (ReplayFast.packedGroup 6 0x286215ac409080e102c4848cc306ce0d94009842b06260c6c1c0898113be283421c801d04020cc415a8180863728b44bd8a0513b20cc448882b59366194430c42118422330c15a8a2d06fe287215ac38106fa289a108c21104570df41bb8a108423284c1b98a1c829b27ac4bd801b129d02ae18d841b015602b45fc40ab863602ac4b9801d0872029415a835d0a72135c0a689ad04221a0c30881811222183c315421188da264c11589ee829b0d7429c84d7056a0c6c21c80a50812101c205808306da031c4d8814d0d0611b423989a100b206ac221832d09560a0c038414d815625cc00e84390c220604104821108860cb40a682df05750db61ae853909ae0ad421c80a513860f24341868d06d90f26236846f132626c21aec31b06ba102420587bf088a1be45ed82bd190e0f2404182ef137a10344b443c9880e27ec1e489ef078a13244b1436d815625cc21c80a51942270a1aec41b015a2fe4205840908720db404185f7056a02ac4b980a50f7e1be41e489fb13de321c1e2846f12ae32841ae8c628bef14e41ba87c913e90db620d80ad17f226b41b6853906e225a4177897c86db106c0568bf9135a11145ed82bd137a0bbc1b78968863717dc4b4831b06da2fe41bc83770a720f2427ec2ef18850f2647989f486db10242038cc306ce0d9429c800f084e0e045ef8bdd13e90c6e1b685f712d202ac4b9801d08721f0c0c086170d3e0c6c108898b0a720f2461784fc86db028404f836d17f213ac31547c38bee25a410582070a72262c10840098872081c18d8009130517de055897301e210242cdc77307421dc2055c79701550db62048407013a02841b68bf8888f16342534415825e01aa1e4c409080e135c26c8bf9121218aa115c4730c8e27220f0c01f19810326314868303c211b465e40ab930a26b2052c447089a112c05281fb015625cc3e5859b089a112c0558973014a111c4d68201040e18ac06482108157113422580ab0c5602940fd82010b3502ae2fb87c7073e112c22685a30b6202ac108855701ea14ec3e140ab8bee0e7c225844d0b4616c405580f1045614e42a785350ef108ae271844d089602ac05281fb088e0f244d6822b03ea003c65543c9889a112c3ac8bf9014217dc078801b014a07ec20a84470812102c0418bdf142a008400785e90bb607dc13589a100a61be41e440ab883602ac50480a48c5710242058c928bef112c2268969014a112c2268447175617dc1088207014a07ec225841b03fa0f0c4e945f78bee111c5d580a503f6112c226862b0a72152c222851509c608044e9462b841602922fbc0a503f6166e2cd841a814b112c2268447081202944b48bab135a17dc4b98c0b003a0ef44be89f30a6626a22fbc2f512c1100e12b83bc863f23d40c040a5863e112c22680a50a7214d41cf85b10b46153c3e387c2863f16c41cf85a3014a153c3e3831e819300b465540a5889611340528cc317f102963e38409193e02941d28900814b327c3e380a5089a112c4b98445073e1044223801d030218642f78a1513810296201844b089a104c2238797135a2fdc0168cab0446274c05281df0c5617dc064841b175a301403480d68193007c0644c9f843a100a643c5b50b46134a4f0cbe909211f1e225844d13c21f1c29c49e1889611341b8837f193e2fe23e3c44b089a330c5fc836f190d100e225844d13c225a43e38bf919920dbc1b8840311e614e2664c44d089608444f089690a7616c42d1855711511f1e3e38c9f815a106a649c9d3010626923e3c9e1089611344b4821101e616c42d185570a7610243e383a10f85321e479840297f3102420589b5010627c25d5c40908160bbc16a4a158812102c16a8bdf05be008402049738812102c4b9808312e12786225840913322fe41dd85330f7e27cc4d4801d05de31ac4b949a985be10440c086131766132423549998b4610242d885510779183e20d80ab14110bce155825a8423102420589e1010626a20a6c407018e106c0a682110f7e0bcc02c812f065a01c2179c1330a7210dc204840b05e6020c4cc89ef13a6272415984d908e6183c30d8911013225ca179c1330a7210dc20d85a30b6226c44d689a513420acc26c820308e6183c30d891112e20bcc2a789690436324a4ccc4370812102c04189ef13a6272415984d908e6183c30d8911180a25ca0a6c2110f7e106c0998407088e1054226844b0a72031c1e4814d135a26945ef8021005e25c400e89110c2218642f7803f011626644d080530bb6029405689b4933304bc19a414d933216ac0a68277043604bc5d54211883608441e1499d80b206a24ccc47b0c8d259e2208966931b0f0c4ec498b8a962fe24c4c5f10ca525764a983ed12b9261e0118c86930b00b424949418886327a20dc41b1816266220dc41b0df2263220dc941026610e44c38985133a2624159841b17d20c6426484910aee1f244ca4941928211144c54993880e102c02d8312930f11bc238898d0f26261a4c5c2df0579250650a8489026616d42d18407081623cc4ca86f9131a0f1426984c912b62504198840d13160bbc4c946f9880e102c19186f89313102420384d709b2263c4848988998f0cc449a4c9985de0af262dc12f052528c61278c5b01f128be50583c5142d28a600980d0943f0d1c4734a159986263a4f9c4090816113422589f28bbb))) (q (q (ReplayFast.packedGroup 6 0x1aac32086430bf6181c4ea46b381b614743594ccd849e2122665c23b047203940ca4cbd8b7e02ec1fa8cbc91d316a42d781ed199608fa3c2c78511d21e22655c5bb02be32aa5f7c0ff17dd332e0a382768d73059435c4cc982ea05e411c4cc188fe267265ec159081e32ce33c86770bf615944eac9d501f132ae1fa84f50b2f165c2074ca188ea12a264fc01d0ab2240228fc4bf0a3d324e2db85b517960342643c0c309f21aca073c399072a039c16c4785875a23a43c24127824e01c2640c1e9047530861d78165017a30846044c6988c22082633c4e10a29318627c84f511552fc61f583ed11bd165e33c86770d5e1a9c29e859717e1317602e81a8989b030c3ee49bd81ba26f2306cc4501fe183231bc4f509e62102306c6370c1930ee05080ca8533030c14c4c3787e205943f94c2f82ca1ae42798597127d30b605e811e8d671acc29e41db8a3a076a606c013001e02225fcc0e9047d2fde1a787c2920b05642dd83f5076e1fce62e857e8fdb24143f687f2920b02ec05e89048fdb030c40147e797ee1fb43f34bf7817602f4461429987da25b20edc29903b52f8e1aa83450e452f7e300840e9783171445d4bbf804a0b1c4c4803e975700bc19d4a2f8b7e0fb42074a2381b6089a50bc15f17c528561ec83d3021e0da208cc0db01760462504c51b071504660ac811901f1280e02b8423181919ce0128673137509d613a815693f71474126853e91d723ac1f888da91d30ebc1db88e88343188c0d049f38166055a4f7c113021a0daa4f2c01d12020b94012855893c703a411e4909876e23b2304c0b3121104de08086090af904861a08890823f047c09b812093bf031460949d58272046a4e9c1350525273638d83450e2527261a2886a938f09fc03849c3806a065a4e0c77710e6092442b49bd82c630ea4dcc32b00e1260e02b8982936b1dac05d87d693671ddc1d788a693630fd42f549ad822609da4d5c039032924961a18924935308742a58262930300d44c049a58916123444a4747889a06245e0846489d3171c0b184e88e871d1c1a087429343147435c490984da07da3d5c9090f5526662fd86310d5e089c07c82050a7900ae016802b047d264e12788148f0f0e8c3c3498b84a6203a476c789074a23b24c1c12500d5260611781968f63015c092807089d31ec427482a692ff0934408497d87661e024bbc13500e519ce339803e819f04bc0678975802601aa4b9c159186d1fb606187ec92e31d841d2881e92d30d1c4714963864a1992356c05900dd18be31786ac92b72084448848f11791ab6356853c92b30ea44d543a7886a328207dc3a701f51ae62dd86b892af081c4c1494f8b7a320208ec15f023924fe2df8c668b23057c2c84911813201aa17ec01f05f9111e2208446921b10d45df4827886a209a484c3b7127d240600e8cb291eb0fec61648f180fa1b221fec40707f91f2e14781098526042413b47c786462f623e1c34711111efe1ef8c608f6f14c4634474189c6084c28a46b9875a1ae2113c51d044d13b608583d688fb16bc2d484ed181d0c4e23e83128d0b114416c466d8066055a329c34b06a60d0c3a0462b87560ed43db460f82da01ec0ab460b881601f40ab45f782c603e22c8c3e5081d0d961d183648a730ebc1f78ac08a3f12ec21844378b522f221e4c15f0b9a31321c4c05903550db62e7854e86cb171405a41df89b2077a005c4451986002c05588f3057e1be42da85a30812102c19684d3081a284c5028a2b09920cc41c38958801723cc37c8cc3001602ac203840b1406287450883c51816321c51184c90662256a1afc46f0921053627185108197007c065400b81560d7c01282e5088a330c203840b0f7e321c005801d17b61be45158a0b145e0cc44d9895b0ca60d542f8803e8017262c1af84350156002c5df868d0d2a192430d89b3066210d437c89e3003a05fc0c081af03fa27340a689d486bf11146358cc30156101c20589770f7e2f6c37c8c8712fe25ec4ba84c906620f144ad435d912e0d14453431b868a1f6a17ec20703010ad62e287f0842308745de414d84d601640dc81a48017002c20d80ad136a053410885b50b46101c37c88f3181626c426989bd13860f1426488b48423271c1ba82b4829b16d42d18c0b09a6270c26488a680170d944da835d029a0c6c4dc80ab080e102c1b68c6b12e2006c37c89b10662002c4a98435078a270c10889bc8017009415880a50812101c205833112a2254c4d9835f0ca6192c00582fd0d090db61b289b5029a0c6c4dc80ab0562029420589c7086e135c17086f913620cc449882f512e20db44d9846d0c150db600d80ab004a0d944da84d7086e0d740a682b1014a101c20589b312a6194c325800b0d0a014417e831313610d960a6831b137202ac0a984090b62101c2058359121208fc661836506ce2664215801304820c4c4d8833112a2243428f80df0cda0e221aec409080e028404f89b51212269218dc40d056b1f244de4211865216420a6c14d08420d9422287c9063505360a688f117b608420a6c0ab17b6084415a831b029a0ddc4bb8439003a0b94012835d008203bc4c589e486bb17a42f886490d2a26cc5df8331142e0c2c4ff414d84220c6c052897b08720b940a685e90be2192434a89b3068a11920a6c98b02990c6e18d8a2d06f2284a18dc38106ee) (ReplayFast.packedGroup 6 0x14f622c82d889b709cc63744c789ca07ca1e3c79f0af506de26f84dd0b7101de03b81b686b71024203840b11fa23fc1ad88fa86c327a44f38156852b17340b582a70c821abc28d853f0a7a0374504846104aa146c2e6816b052a0d1426385eb054e190431e85fb0cd61a1c2fb86b51906136c1e380a1004a0d82504c255141133be2918521086133b62ea8c1f0a4214042a84bd58a360ea429f4a0998fa2f545e6453d81ba146c2e382a70c8217ec33586af0bee320c1bc853c8d6b03741d48a0886cb171412886b506c9333e2e78592989f0b2413443fd84aa2f3200bc017096e17441b1c94109a5005e25b85d1002e134a188c50106d9005e25b849f093223c41658c4f00fa2f2400b843100c6031c00c836307f9005e25b88f1094601f45e4849905920054188801707f93276592820316ad005e217801706d101162e884d2808701140008042990311542dc4c65883e0af2630cc61109222a427d88be97b705d40e1416782ce14625ecc429199d2e8e017804a970b056c09b4a238b52167426944b1896231d2005c00b026524ae2e485bf12551fde1f783df0fed278e2958c8093570934511493f803a177a484c53113c523b622c89aa8f0f23b44848786826304c449f4ae5835e2c22192c32517b1237646c834511b9251e441834d10f1245e1a8834b0686251a37ac3450de90486090834d122d100604c840095770d0c4354861820203fc430445388a6064a352c6a519c92a26433888504aa1daa53acba3146f1dc41db88a8937306bc580497388de11c457d496388720b940128558925f1db4434824910a11e6e449879b10d1248e40a876104aa208a090c1211139245e1a288888f6b297c1758b528d4b1a9467747af917621cc12a87768e5f0b8452846fd98421eba07dc16301f51b9e491892e8a1b014c37e437d86e60df45c2437186fe0dec1b88aba8a0b20841a2881a89ff1ed444644018a0a245c049809b0396100428685091a020afc03486e68803258c2db85b50b5216842c9832b0f62055c51b8ced01b20a2c64e8bdf07ba0a043e38d03096e0b7c2ba81fb0116100417b839f057e2f7449f843318ca0da4397897309fe29ba397c72f137229be3b6889304aa21a2200c4b70b52100251bc0d9051616842d48593065632745ef8d030b5e28dc684836c946f16a42d0821b04820a2c2c9832b193a2f7c1ee87c712c6340c25b82df0aea07ec04585af19fa338c17b839f057e2f742198369137225ce4b984ff95120c6453a8a3709fe29ba4dcc9730e5f1564685872f004a0c6457249738fb2222c4b9876c92c712e42d485a102ea3284680800d051626e42c94917899e141648b828b050e258c28285090dce33da4b1c963122e16a42d08bdb0b25342e67a8cf3087e10e45cb4cf7950a073a650c4530329324e22981c10329258e48b832d1941245e286841f1a0616dc2d485b50b42110c143828b0b26024c04d8cf7039e130c4b182b717be1ec40ab891705ee10062008ce307220f6a48bcd03056e0a2c2db85b50f62055c64e8bdf1a06324c48b8ced1a130ee412b80ea922f143414082870842245c6328d0889ff007c1bc831f863e13fa544ca6d147a2a2453c8a7306620de444b472f8e5e156248bc261122d2b4657181af15a131962d78cfd0442278c6324d099a120ef227fc4d709fd24f649e83451261342612b8cec9a0f10e42ee4d058f420ebc48d4d038572302c681850d0579340e2d485a10656164a680c50d0a0a303a373c6e70dde0eb437386dd182a1b4267fcc03102933f6130820f17f133ee25d861d16d524d61a0893499f314241b64cf783820a1c0e74973817a25ca3cec24b0f3933d6011855899e7008c39c4cf1971e0bac53f4739887a156600e855903010dae0bc873885ab1a1416a800f06d51cbe012802315d113ae275872e982310f40c04ad9835e2b62492c1af148d245e63282208d431a841a68351122d241e12689068d670934359491f802a01c216ac5af08a2039c16a4919924a246448f492586a22492491c34512591e6e12582550f3524661a289188c4b30442074539817a14e20d8c62503611a86491834b123d133635084cc99df172c2664ced8b4216bc46ac5090aa11e263c483b511a933ae182833a99d301945d2497d876e25f24f9c5a9021a27cc13b4c6593e607e2612c4f3075a0fb4632473b8d7a31fa35fc3f7184916ee2dd83b70d7d1ce64f980188e6304b40b9472f816e0daa382c73d0ca61cea1e7c705079e0954126872e8e0b1ce438282490e61339e303811e8b5b16b40204c2186a230824f9c5b70b6a02bc4f94ce58b960a9a671c45105b9338627181f496d701f419d4a6b96d60bac1708a6a96d729f41718b6a8eab05ac0af81650ea9337e1f283ef12750b5622882d49217037406d890a98bb16dc2da8bf780ae01540ab471397ee337c3894beb8b6e16d466a8c5d17d5337e1a0871099bb0d0c3894cdb816609b40f8403380660b6266cc47f0351335e1f9888a80bf017c0ab4bdf801a01c20f7c01703de303a49fca2900e11aae2af893e876309541d886aa8b2f13d42e28596823b0fd45ef811c934305a44d04cd588fe069a643c0dd0a360ec41298c8699a702f44204c21868a1ea209ccc210272334605e8c129333036c28e8998999f004416c415d82ba0a9a4eac3ed0bd51aae05e816307ee)) (q (ReplayFast.packedGroup 6 0x13a612484e893a301f45e446e982f205d406d80dd0db206a437441d583660752496c92d0da9273e36a81b30399269e1d785ea932b067436d46d58daa0dce1b989950ddb0d1c366437386e6072437283450dd926561b986e493231744629498d88020a321b9c08709860dca488c113122112f625e81c292f71ee41e8852704b5165e1db859692f3120c4ce496f8baa30622a3c1b9039d15062a085470b7125a6226843908cd25462d785a10a9d2496291845a922305e40bb857304ed23561ed83d50ace101244ec7dd10da26c4455489596aa21360d78afc8f7317542a74797924a29923c9c527197d1e361f78bee8d7b173c46a46b98a4e08f233ac5bf081d15f628e824d0d7115ee2df8c1b176e15f208dc3e50235089e05a8bd3044d041e08381668abb15742e0857a8473149c11c417f803a10f424a817e823b16fc08e42318462065a11dc4b7067104ce0f28132840b1e4435e80b317a1054e12c8527054208ec11c815301ca324c2dc411b81fe057c2e283a30b2219e433a86770d5e18d42b285e3023607fc10280b48eb30ee45ce43b387660edc3c647418a160f4239dc7d913622252393c1e504c51be61f883eb11551ade1278245109911d623a84770b711aa61db80db049a31f234bc2531071199e27d83af0ccd19c62708516875b0eb4420466787da1fca13ac23304e918561d68a368bbb173c2ab45db86c61dda0aac33d02a916c64b487268aa7107c4b74529868e227205bc0b717ad13662d785a10aad125e2808507086112162eb85b086c722ec129884686c31db41db8892863f115429282dc844b0c9c4d3407980fa01e4187421b896e338a0efc07d1a1906b640b8707007a1d820d4c53117f1061e22689c482ab0d8c041406180c212140d44151888a145a0a5c1fb18c104de1f48136828b1cec5f240a1883e10ac28b40518142286c6058a211936273c0d7843d028a014414f829d051a0a3c09785751322007c0bf861517d20c7424b40a1826a02820a2c29f054611c423789cf035a2802050c051053a0a7c146405180a2275c65181451436283c0fd8217042a28944c8843f003e0dd4050831f07ea032a0a2c05113ae05440aa85a5028a052c15085b3053a23cc107852880a3000c0a88155028a052c028821b06c208940c38a2103be06bc64d89ce830f014410f8a25087e07ec001812f12821cf416f808b013233d44bc40519322007c0fd85db0bba08745128671087e184430b869f0aa6136464d89cf00061adc2388a1b026a0cac19280711402014415981868bbb000c0a88155028a052c1508361044a20422edcc9b139e06bc2a9cc0b144114a61b085530d61077e1508810830f18a426c809f0d06176c0c381de8017002c0db4409881214a21c9c39305b916d6164832316d5135e0dc8cb10c8d0e1620783850cce19da0f4c5c102020fa464541a78a5608f411f81e904c5017e0d281a70026135a02ec1a500ba017a2d8c2590a4e155a26bc425085607dc66543ff907a094c449438785ea0ae21b9c17717b50d8e5eb866286b71edc47689088267149c11d40c983ce08da055c44d08c902962388496800b04cc064800513ea1e5c4bd80ab08720bac05283550bb90016099843906b60324205800505be02942648a2b065a0d3446e400582661be450280c9128228ac0028cae86b70d6c26283630266029637c8a0501920294232868d0d2a192430d817f120200044bd879713ea0cc433f43638b6a168c16f836286b710e409940c986b6032409982e705d62874635897a86b703246618a13088a302c51581af13a201641c3835b13ea0ffc4ca897b0b6a168c15e82ef09a6287407883730d510d6e0648c0b145606bc4e88059070e1be4502843d06620d6c1ff899486b725ec0128cc3142611144ab89eb043a135c50e854b06b61d0410089d889af102420580f10f710e1e37c8a051986284c204840b0f2e31ac48889f5143a04bc1988387132a0dcc4a840c9945a03244e881af1456135c0fd820b040626344ca44d793a2101c0638a0508e60acc51684d7087e250419685b112f6007468c45b1945a168c2d8840b01320bc417a89f5026628742a783310a6a1d244a440c9945a345410587590f26281415984d7087e016468d89d90d2e345c06446978416007c21f86969a370164105801f0f26281415984d7087e09ac0d5846d1a33345c34186969a2f0294099431f887e0c7a68aca2d026626543c98a050566135c21f80a500b204bc038832d145611bc34189110d1a0e9c4bd47598142027c3ac44d789b2135c3acc9d90eb2284a3f9c5bf0fe501b6191806c9a2710e44808c4719491fb63f687769a2317642694d0f854613042dc4219843e035a088c21917c9043e088810e8d83137c27084ec8a331b0432285189883085c5f2410f821e006221bc147029e10dc1ed456f98820a9a2b5c56b0ade10c2686c4b71791342e03e833e9a130a1c0e64d03837223b267bc65f0c99320e26785b898ef04d43e3465d8cba195a637c4b7174717542694b9d8baa14942a7479f805e1e7a504c2f5009d27a61788ba293cf016c037492d8366074247fc05500b62f2247ec2ef1281198601f85f10cc11e7e178804c8e7b0cb403947058cbe1a42365c4b70d9631da343c7050e7a0d1c49645f78542149c2dc453d807214f20cccb9d033114fe384803d0ec5) (q (ReplayFast.packedGroup 6 0xebc1d0447582ca199a228c4b903661b54151849f10010da61518451175d03ce23a8a3d01e629fa058c0b106d1162e2c585aa900b25ac1fa880490170fb440548ef88a20b62456c52f0a5610c2451c1af14a1226e2b58743821e0f62347c68f0e851ba62e781b30daa150c374849681d7312403780eb0dc91d0e1a7874291330804594488f8a8615242d5488d802603aa138c27102ad16262c185890b5515362a2854d0b551a464f0869090df33bc2a8485f80ae01aa118c457046111d607a80ef158508d60c2800309ca08d423a84308def23fc041430f94a214dc52a419980b60c3c03884250dee0662093c057024d20be29880e90dca23ba2d0c5a1044906660c2800302ae2e940cc465b832e04145d28156882f0d5c32d86490caa105c341480399ee0d5a400ccef0cc11ffe196806e8fd7069c13047c9836e10c23e0c38f05ad1ede011844d17751e96372806e8f2b026c04981568eb700a45d54671888a19c21d9c3b310911d3e2b583d28e9b249c124890e83c310fc0f0474b87ea0d0c3f5474984162ac23a2c70f068e21ea399c201040e2c92396c3f507c61ff238cc35319b91bb642089a11069137e0b686d6897701fc0e14481806a00c40ab43d782921bdc5cf84bb067d038e1cc80e301a50c36187830d09020f5a220c441192e028426e84df0ace129a0b3c5250772155a002c00502cd1bae0028c5e88a300142284567800a159a2a0c0050a81131e00284c688eb001423a4275800a09d202ec00500b91ba60028d0e8dcb00145fb41b7800a06da0ccc005033117de00285f68c1f001430744e5800a139236dc005176104ae002812a8daf001463c40b1800a02c2345c0050d15048e00281228d9f00145fa4661800a2f822b8c0050ae116e60028bca8b5700142dc4157800a055a1d0c3a10f49166e2cd83af074a228a2a9c2e30aa5168e19e8bec8aa70cc4012866106ad111e002816705b1105e20b84130602001c162429584aa0a5220dc74912920d1c3a2440b81321b1403744079786113a1f3c613176626ea1e5c01d0be90dee00e8986815b14cc5de4005815a1f24002436f8aa6111a020c01d00460102185c215078502960d780a485071dac127886684570a240eb421985c2331a056c0ad0506101c3ee83e5114902b6056822b06ee0a0c10c841a845702b46618283045608644c7422b815a1114141837b19861b3c115832313fe0af419886e8815b0dbc1ee85ab0b46164c18580ac86df0a0c1b786eb0f290dbe1ef840707de0fb440440ad85060f2c056837b06620dbc1ef83ef080e0d0c3fe437b8db60f9c1bd40ad941a0dd4056437b880e102c1f7880086df0dec1ba836f13fa0bbc51340ad93fe02b436b437b8dca0dec36b80ad14221ba617789f08dcb28644ed89fc8db7101c20583df10011b5e1c0841a87970a0c37587950d9e128c1e583e50dad0f2e36784a30506102c40183450ffd0a0e14186cf00d2101c1ef871907be101c205834711350a0e367806907961bac37486db0d9e01a4205828310da0a2437242838506178e47d83470e590a0e1038201179a18f431a85e30dda0d1c3a682830e651bb64aa828312291bae20383e311490f2e203840b0796254a374c12f08351b6e14586cf00d21b6a06ec16301b91b6e20586db07be0f8c372c955068e1d3236dc40708161b6c1a3895c8db71d2c1f6874e8daf101c20587c112a51b3e20386cf11160f7c44746d18856108425446cf8eb6302c18e831714151b3610e8c408acf134464144a589361284218449d880e100428485cf0ace164c2dc849d094a33ba285c50b0a0610c230ac61511520ebc3bc463b83961ac2306c8ed0f6d0fa649b83b70f510a6e0968334836b06d42cc8c3c802b005414d86f0802b005436b86d50366342214dc6cf0daa005436b81b305361b4414281cc85371b340b086e90da61b5403a80150dae0a6c1f482790c1a1b6a1f4c1170aea1b7414881e912221baa00ac015048205e40ba86cf04a6091437782390db1005600a83e90daa273c155827b0da6265431d4015802a01aa336c20b15350f3648086110c262ea45d98ca904460f3206ec0dd146118ee0bc817715e6080c581442f875226f21f4c92d0c7607ec1f4842f0baa259c361463b83f610bc211851487d31bb437241d5898a07521e6cc9108cd059e01b866c82070fa45c24017944a226447a88ad0512005c446806910be1c5c43785cd103e040c0b3882f0c8618ec19e82f9143a0f3200bc34f002e1c5a47ac8f5144b1c5c034888d1456005e00b8a2c91eb23d444cc347113123d62b388f5144928b61a688ae94570d0444c4a25869e223242fc28310bd28860428018943b0f7c451453d91da0cf429e45a180b60c8c03787c7088611e42558017095111ae2d785a10aa111a6235841108d111462288c808aff30fc2bf4a1b860a274237ac4d917451bce37a86f294270f941e44a0f88022642502c525077232fa3c6c3bd05ed04760af811c8d0f057c3c641538bae054a005c0030015194e329868693b306f44ec413384ae04ca1c9c45507250bf621c82fc80db016c03640c981c20322188c521062124ae2e6892a9403016426d407f83661b5403f4999848e26624fac5bf186d0466122811893d733ec68546bf82b21afa4ecc47f17d504e62e2813893af0b945df437d86fe0df22ddc1590b75) (ReplayFast.packedGroup 6 0x33d20c9c2eb0f6d05062cf8cb68147109416e4061847a1c9c11f40218396072426288f100c2134c25a80990126026c0c9898f03322dbc5368cc1161627e42db84ad0116007421c87b715d205d42298ca1044600840068035090200fc307822d0bd217b42f8890f062a18a432a865f0d2a0994089826d06ae11942348313165a0ccc3aa85c5082611245b2832b03c6268c5b680a30281066604c8193131e018426981c9198212cc47884c5011603540cc81eb05f207ac0128b7b003a143418b8315172604d45ef8ca115e200fc4c4844e83d72a1c53984390a1a0c5c18a8a83026a2f7c650840714890666045894905f22c7a0c9c06109a60724660809b0126026425a85b70b52072c262872f032620ac572819908a632840728021001a12040ba8435011606bc00e803f03d6183c3d885ed0aea1f1c18a8be906be2c120ccc06109a60724660819315ca0264415872f098a022c21a81af003a1edc56941938132018426981c919821cbc04d8093096a12cc2db88f103961314045819308a63284072800d09020ac421a844b05f205d42db808b0c1e243c089831303310ac626281c911e2018426984b30132064c2db809b19421204660808b114606bc00e87b101aa0c542a98b0e83273304397808b032610d422580d505f2022c0ccc1af0561064e660872f01162b6406a81af12d62c3a06ac3230cc9018647881cb039213142cf859d0b4a17442ea809901aa01840c98a6d16de263c04d80930116007421c87b715d205d436c879504e207aa0c9c061168a092c5368b6f131e026c049808b003a10e43db8ae9032607ac3ca819104662e9413b8986832726746478425032501864c7808b00c20664208841701160be220bc08b163e105c5bd850d062a0c5c3d8892d172510464c782f9004a263c5ad801d007e17a43248559082210cc162833117362dea2acc9570ab22b2c0fd8c5a833301844c7808b14a62a1c0cc8797082e29cc2868315062e1ec44968a82833310e44dd868d0d2a192430d82fd147a04bc3e3829314e607ec1988bb9030101864c7809b0126022c0bb805900c22674647846d085606642b089550f2a1b5c038832b05f20c545bd8b93066226341e289ef170d15864ce8425191e01644c7808b0f321ac45ad82f98872271a0cccc8f133a109402c81770136024c4ca8a650f321ac206ac0990baa17442d2859d0b3e23c40e581c9098a035439c89b71056026c049808b035e10f400e8b090f6e2b4c0ba8199160a0c640f5879505f21b6457c41eb811604943d8829303d607ec010855885f305d404d8795043e064206ac4c50392072c478859f0b3a16942e885d501321ce44db808b01aa090420b82f9035e10f44e3801d135a2c3a17cc2f91145105e19187b10cca1e54216887a85f3112c21a81af05620be4191895d063a1582158c2b1149619742378319082d26f618c850c90f7051c48a806312a91b66117826081ab1ce44db809b0126022c06a430f8b720342125c6dd0dde332412586d8843f33a453740d5835e10f406a8025138e2c0443d8559164207ec28940d5887a06bc3cb8a5113761a5430d82fd146604bc2dc80d50f8e087c32e830f113d1ce64db809b012626f439c49c7803a19ca4dec05902ee026c049899592aa09c239cc99d084a323c02c808b03261e64358873915ba2d0c52d843d04eb00743db4193832609d46654739933a10946478059011610f43cc81930e7226ec34686490d6226f400e8994937b018452e844f14811ce6030873913791e660bb8ccb04ea30e239cc01d004a1ce43cc89ad169526f6030817714e209c418c8803174a270c52149b785be1cbc632899c8e5f1cbc0d78a4905d62c22397c1af05c61cba4d6c3190aa526863b7889f04aa21aa4cac4350ce5263e4c78b6f05d629b24c7c2e105c62a1a32eca4b06622922286c33106ae1974286419982ea0c8c0cc498d86ae197417f498780c60a424b5c3191005259e588820b152125765258c77149d25565d282609007113c1988802896306bc258495188e625424a9c2930522083c2b9495180a60cc44db844e92930264529487b84121ce2415c1af149120a61508431115a1394665456190d222242b0882a8b171dc43b48c150ea112c6433887b096220a202ec1a50b1601721d2c76b074a21fa3e0c0050f82055a3edc3430fb509463b1876904a21de22c1c84b0ef6094c45f45638932127c2b181ec88ef160c23b84aa925b04d448a4407880e26ea20aca2908291bb6376884a807b1c7401e888483e709ac0f9842b0711121e2438430922b0a4c48a82908c1f05b4092860f0cb524a60f28290924f01644e38c8e8ae3243c66089f2816f02dc5f2452d853e16ac2b8852c84e309c402e492199de153a48ac20f04ed1a6e031869a8ae715cc4d640eb825a03aa375c9830dd508b6372807083d701940348019052204340f541f5845a07d2446c70b048a1bea2c5c00d11190c1e1838bc8832312040c845858b0a162a488c49f0b0607b645685aa82130a3c0f68108921f26341484369854616ac298836891eb08f411f820f04c522664a884d90a16096a400c89915551b3e2e785f6832f1b3c0cb417382e6098411781568d17198c36680828adb16e434541eb83d609da296c56d08611026204852d086115ee1f1857a87430e843b883a51251199e1a389208743))))) (q (q (q (ReplayFast.packedGroup 6 0x2042068c00300361b4c2ea810909a6034467685230d79034600180d1073e175400d86d30212134c24481cb0226126c2508cef10de13bc03482910eaa0a7c2f085670ab6043446888cb0fee1fca089c39f0266205437c8c02821312cc25a850b08d503462ea801b0da60f4426c8cbf0e82140c2698523094a0afa001c109073e044c00185d10482006c36981cb1352064c14682f30ad2034415885928327000c20085d10323302c26941098396000c2e8801b0da604241318261027f100406884d28213006c369810905e610042e88cf90622134c2918c1e8227000c0e5828b04c6044c001828b05e6006c36980d10a960e7c12081cb14460ac4667411380060a2c00d86d305e60426293836d062216042838c0f0d9d041609287948007000c08483c1020a072c084826103520a4c1078003048207240ef82a70396006c0c8827506861fbc09f874b11cd04260d481cb05220414001824100361b4c2ea8109073e151408981ef032620944d887cc83df23c425b86c305a6128429641138396006c36981050352044c084c5d505260874084854f0936128467741a980d204120c8c8d70f02231462c88d282671e0c46f88c718b2236a089c003077504262ea8293043a32e2082c2b9000704cc084824100361b4c0e581c904c204146748191073e050447a81ef00d20a442f5800302261fba082c1cb021209841508263041e07240c8822d02da0ef40d48105083a0afa116c1331446072c08482610542098c00d86d30392026c493887b0459064608481cb04c6083c13081c90322077e30681a883230424099809900361b4c0e581c90282288c0c882f682670cb422184ab08f2077c65a84770f8a134426780990212072c13082a10b5614c43c6813305b90a9e00d878683df233c3bf88d1185e232a0f4c32119290426120801b0da6072c2ea8c0b09a6050451181e9073e07bc14982f302da0a9c67482b713b204244b741ef8baa302c2698141144607a42a583b9073e006c36984b30482072c0e4820f054e0adc23e8069052226742b981ef06cd09d62f582750efe232c05e87e885630f744f642a793da2fc447541e9896617540e581c90f7207a4222851709c626743e542758bd623343bf896d11a104ce09987b102da24520c8c8ed04c223d40a780e510f6267402c842517da0b72001c1850006026c3ca8ce9032109b644383f50fad092e16782d11135043e08783d4843f087c114cbe70fb9087e1ef83ed117107ae3eb876b110e32f441d410d980631d461f84890b9a15e4086896507de20220cac5bf179d064e55d886682f31e9c459417787de0fb43f24147828e1f641f587dc828f0fbc66b41338f620012086c3df07ca201a082c1950f62120200dcc0b0035034615084d1099e126448840218e7621a200dc1c9003617542698cc1096a12cc361810d0136024c0a0802111da072c0828193028e04943d88571121e04cc149832b02260b7c0f4817717b20e7c285855101a209043ed889d017a0fbc56341058392006c2ea84d3198212d425986c3021a050401088ed039604140c98147024a04ca0a3c09b088e05e417781e9051d04ce0e58021039223b40a0810d0036175436184d3096612d46608193121e0a4c0bc8147022604cc0f4839f05de305c43388870e5a17aa0f4c54f043a13620c9c5a9032601a409a8bad199d064e20085a9121e05e40a387b104da0cac11f8ccf05e6111464c855682f316a404d8795000a111c13b82dd05de05e4074889882ef1d443bd876903d21dd2082c1c9003617542698cc1096a16a4361810d013602640a0802103960b7c4778447001e04943d882bd01a2243c1958421088a09b42b989ef199e041416a8551073e090444e410d8b4a16dc2694105820a06bc1758a9716420e0458d410594ee06bc519401b8396006c1318261048205dc0a081c9004223b467e88f5028e00dc10d84d30b3a174443d891514ea1b7437880690bd60fc4371401b80360b7c0bb80990392008447681cb098a022c08281930d62242453a81eb043e0ef40868aee843f0bbc5c741eb877a29fa0c9c79715a22d6c086c01d08721eda082c1c9004223b40a081cb020a092c3588909047a087c01b848f0436134c2e88877117e09543bd41058132072401088ed00360b7c0bb84c501161e5c4dc843504ea2b4200dc021020a00dc0a081c911da072c00d88f504c1006e0828011001a05dc04c81410392008447684c5011630e431d879700362b8c0c98b5a803702640bb81050022072401088ed0282003461c863b0f2e072c262808b137210d417588850ed6219c42781630b8e0a9c06d851d0c8217ec31887ab01f208a400d87b6820b05040e4802111da072c082826111ea072c082826102ee0084074821b05b6134c214859d0ba221ea082c1050d86077c2d2810d0f2a0c8c3e38a030575043604c81c9004223b408287ab03be016c0bb814103961314045810d05b60efc21481eb171e2bbc53f8193887200740c941eb909a30e4358410d82ee072401088ed12120e3c31d8894820b02640e4802111da026c04981cb17b21a1416b84d3121216942e8863b0f5607ac1c787c10dca0414148810d003107ae5aa87b5096105de04d80930392008464d8177006e09c20bbc1c9193605dc02c899d084a024c5f6802105ba2e9c04d827083c7087417941998872) (ReplayFast.packedGroup 6 0x77434141ad89161a942cc81ca8227044c21281ad14bd039e0cb80e705ce0ba40018499032e0b9c073833785d20cdc1cac003085d0cde001825306a61c72174c36309610b9e07381970f561ed2073c197076a11440cb87ab01ce2d420b5cbe50e661acc427414d8ed6059444285c510760244277816b12b2219c4da873305120532073c83b110a0244173887f01ce161c28940e780a2145443e842709ba13840db83df01ce0e541cc8337086e2202173c76b02ca1714643887c83d72f5c3318395072e115c4e1419785ce12cc299845109b229ec2298197098a000c2ea8cbf002a17dc0f5809114be2d4c677883b0dc21dac427843908d211b40b2868d01f21d1c22681b30d0602540eec1dd164a2e842638aa504f626d20f5ccbf0a4a0e920cbc2e7096614cc22882e914be2d4c3b5888302ca0db407c85d70b9e075c0f58069128d03e656f883b08a629ec26c85570bee1494427887f121632140cb8633001e17f4670873301f10db600e896900461a4c2f78355007d0ba61b682e789661ed425982e905ce298a068c29d01a112ce13a84b3093212cc2178a7b09b2093c25e86b7005617542fb44bd890a0d4c44644b3896609d613a883b0ed60914242884e8967000c1d98003094212c61a887768753091436786b710aa0a241d487d0894309141278003005612141a8885688a30f4422881a78f562d5c0d3847b841632741858aa4835b06b44118817000631a45a9445187a20ed423d845109330d4c384445188f6114201ec03d085d11ee1da87ab00060ecc22d800306c61de4230877688b708245c844518f560eec01e876b085f0d4c37d403d84a600f21ddc20915010ed6228888487670d44423436386a20d8a1d5ca610aee2992169c2d306db1dac1d7887c85a70ed41d58770839f073c2eb85f7101e0a8e3b082451021087605981f6839f0eec40741cd934a256a0d3c3b30f6a20ea0c2c3550e39002e00580d18546025624c81cc80932fcc19e400b80160264027404788560db2015c35110e5002e0d3879f0016000c0e6802b0421002e0d38211039e069c3cf84450a92150c0d986d500160e4c0de854708b61f22005c1a70a9611140eb81b30daa025400584bd038616a42608a85113223a4374850b051d002e0d385430a921e7c22281d703661b5402381851926002c024825b085e145a024c21d034d00ae2a184450092034428184e300550346024802d17f601fc00a8a85111e070c24180d0834f069c13184b105ea25ea140c985097506ae1a783410e6d069e25881a7028212cc13080990d8a00540248ba5005a23d20d3c0990f3e12cc25881cd099e2fec36281a70886012403f802d038611ec0d582810955069e26884cf04c21b1400a84a109360b4c45681ed09b630140e1845b034d12ce25885d50966026418184a48967026400a81d70baa0bd415b8cbb09362482258c09903ad10fe21f8b96885f10bc33044a78436134a252c1cd17fe075a24cc003039d121e1a388c8849327041a2824888ff04b4092815682ab0554476424d909220d4126876288fb0d0447140b3815e02ca229c5b30b4a155a121c76504861da2228c83b04a61daa223caa904022c9a218c8ab075e1dea217c18f1249059e0b3859a8853091442c44259046262c3b044178b9e1542208c87d06a2229a204c94706a22242203c6fd18420d0c3dd43f3869e0d3438d4349911222441a48710877f245c37343bb93261d821dbc83f068a211a128c251076e095466643b78d2e21d21d4c0d70a71065e2fb819687470cf41b2402b8056096a1c9c48308fe223a0f6c2a103d90e3e494822084931dbc429824910d5034600a804901a210c21b6c421094d0d964e6852906aa27321afc5a9067d0cce44883550e210c4e392834711c1069e0a781a705ad0be617282f885bb126422840a5887a029216bc2d709490b6e01b839285af000c00a42d5893e1264001801508610b4e00181cc820f056c083429587520a520b5c16b06c90aee1a387b28563199c39a42a7962e2da4576895116e90726001801503910a7e07f8c6c850729bc0104275850620ea116ccc9187102ce059815683df26bc3b841df8baa15420e5c5c10add0726607848683530e7c31587a9126214e43fc4193881216aa09fc77f0f1626c43a940fb8972114a06dc0630031036614984df051d03460168924817f1d841d7881c80ef171c5cc401b8656049a001c01b01a2203c0e5881500061314045876102c6093c15286410c7a189c03b80d91046171c1db8999017e04fa06cc01b03962054068880f0ec2093c0b182a50c7a189c03b8003032603ec06c80db0d72204207dc80f049e058c15286410bf606a407c40778036072403b880c817f171c1278163054a1904357866b01f6037405a86b517aa10bc05f84f70ce506a6061881c8327006c1cf8cbf0a4a25c203bc18511da01dc478881a827f207c484881081a3064c09f80d10006072c0e4801b104620940d48cff07da20720d4c39f07460d6c40f413f80361b4c2e8813e8327064c50780d10036208c4088761104a15f440e419383260e7c0e5801b103233fc1f883f3104a0a2c3e6419381a2000c00d81cb0132064c31d81130f6a205a0c9c08b05be2054411881118ea19042fd86af0ec217341db89fb09d2341c3544133889a1bfa089c97d0f11043640a87610492)) (q (ReplayFast.packedGroup 6 0x126c19e882880ef00ac0238017029a01dc52f8b530872007400184c505be0bdc05b87090f6e02d456f81eb19122a940618714816f0d1c1a780dd02822d5405b81af107e20f457e84b711fe340c4c8822d0dd9037600184cf065a1ffc47f87c2816f000c0a08b55035e2bf40678d0300b22a9411681f30e6502d61608003098a1c5c3db86b515be19bc4768645038e0ff438640779092000c38e82f7068e0d3c44f8893096e0b244c888b111520a6445f4017802e1d8400b8821008e005c212802b00ee297c5a989011046203c3088649016a207c1638b3f0592141205ac1650b86321c40e4077808e1e1400bc047029a005c2ed8077016a094414488490f9e1d8c4208cd101fe09f441b40b58ec6176c1288583109202bc3e78165109209ec41b855f184a2102057c48b02ca17141fa85bb120a065433d85370b32133203bc047002e038c128814d00a201dc3bc80b5051202bc05b820701b902de2e9835b0a6224245f280b70f2215a40e085aa81bb1d443bc82510ee6035c13e858f03fa1d9c54e811b040a1dd2057c25105121d4405780c50ee102be10480ae816b160c24584f5016a0dbc10381fd03962b0a05ac0b5040e2b1205ac1fd06162cda03bc047002e09440a6825300ee0a2405a87e3032e22a205ac2510512082412987e3017602be06b8ac480ef094c2c1848b08ea22a200bc0470056054404a801710921d8c4238839052a0edc6278842802f05340a881d7008e005c45d877710e607742e28077015e19040e7862d0d5e13bc0b380b5041a22bc0ec8be4802f05340a881d7002e0d343b680690b15005e023814d02a2075c04a80dd0122073405781cf09de059c5528111002d059e04a81b30daa0244028873309c6161c2c08a850b5607b42978166802f05942e48aa512b2005c06b40af839e02bc5528ba1025e068a057c0510e66338466d80af0f2903762e48875179a0d341a286431126227c2f380690d761f8c2c888b6816b037410580b482a3053402381b70ec6093c14487cf108202f40a8424f908e2124425848b16aa0dbc31b8b56836f06dc3bc824f05121d4413e876701fe277c3b8424f8eee1de43bd848b09ea2d541b78b56836f06dc45d81dd05121f8409c88a683bb22ec0b28091117a32ac27a85970fc22d5c1ee83e30a221b0445a41b7839a07745a9858d036d07761448b57041605420e6cb53039a073e23d8b56839b0dbc0dbc4c916a9068e399815181ae2a920a6c0470c29039e144875081c7038c3bc82470ec9038e129842881b30eb4424404780560b7c29984d914f6038c02381cf16a6297c4808d130c262cfc5d9896915be198c24286cf029a2052023c0e307a21364299802b05be011c2628003197e1484291852702f6036441e876301ce267c0a881a310950546247815081cf2d4c52f8469188e24fa06cc02b09b2011c65f85210a4605ec293800301c60f4427780d90486039c0d1c28900e5039e001888d02d2039c3bd876d091e0fc43f940e7848a216c428848f13e9036665f85270a42131416f8b5314be10e406c809503661d1c6288ade81b3175422984d907a2039c06c417b85ae2e8a06cc0910a2d011e07183d109de29ec26c802b008e1d8c423816501b205ec41c899f0d9e17dc425848b0af61fcc4fa884507ba20f42fc83b682f71d8c1e8817b10960a2442087cf032f035c2c7853882f7122c0a8c16509de1fcc1f6884081b314cc16f8b5314be0f2c1b6844b15be2cfc06c8662808f038c1e88a7b09b2011c0a886cf04860a2406b817b0ee21d441f780c50b1e2b020bdc58f0751054602380e307a205ec0cb87770ed21dec2458c030af60f741fa877502a21b043a84197849e21cc43b848b03b905ee1e8845309b2175c0db8150808f038c1e8845314f6136402385cf06221774367852301ce02540d986d5092e059e04a81b30daa075c048858d16aa06bc57e8c010346044c14680690241039e14480d7154a1ccc13e84c6808f039c0eb8293008e2d5403481cc81cf0f44048845309b2175c0db851681c7065c05f802b01c628142cd40e380560f440b384ef01c609d40bd87770ed21dec07382a882f7093c0b5c3af10d9059e2e7816681c70f4427782d302f60b4c4d983af07a213bc0b5804701c6122c45540e38a4a0f4453280f1155619c4071404787a2011c64b42d3805609d62eb816684871adc12141dd88ea21b20e5c30b166906f602c81a7837a33620cbc763075e21020bdc7770ed203e43bd416b874203e40bc414d904a275440e40d994f6136424285270d9e025465f81b9037e03640eb41138a3e274206cc7cb0466036207ccbcd01cf18fc353840d129d00ae0158197022500f61a88820805700ac41d80e7076620ea015c02b0f5603e40a683b5077605ac001803c82d700ac0a683b50f5603e40b587790eee118422d416b829a00ac1b183b4829b00ac0d380f980561eac07c883b0f6a039c17440f980561eac07c83370f6903e63d584ef076a22143b580910b8a05940a6887f18e605aa015c0f900560ecc073c003093100ae07380f900560d441ca8776805729ec26c82450056000c2ea85f706a61c2a015c02b094212f2015c24f005503e613a80e785a61ed4169809100a214cc07383dd0dbe20ec370876b02f605942f588670bae0f4426c8b5301f212142ab8969089a213c677868d08da) (q (ReplayFast.packedGroup 6 0x2a10dc79d0f450856177833a83df0a840f741e583ca1d320ccc917033102160428c56841b0d84141420582ea196a0f7c5d10ac507b61fc849c83d72d245a08aff12a22b820f2c255120d0776166808083b32f8c2d8417b82d605ea0e7c4270a56332a0b3c59f02cd073605981f083970b2c25f8338809700b40254197867a23b40cb41b795822e341bc8b808103020419f41ab80320204183417782ee08a20d1c80507de202a0ccc3bf069a24d20cbc33b0672021465041958d1e0d220c9c943068a24e20c7c3f3066502060408a2082fb2e9411f417b92060f8447b416b87d60f7c47c41678b4e16bc2d98192829b09a4331808682670d4c388411b87de17aa084c5d5000600542808507183103ae08484d2801b01cc037800d01d504561e08016821b1c643a240ed91b20d1c39040e38e2a0d1c44b40cd887a12540c140c994ce082c51a40c181c6093205fc1ab056102de121899e807b1764361402b855e25e42d54017802e00ac05b80bf007a1d0415e83d1103a1d84284882507da20842e484ef0a6607ec06488150bd6043416f8165104a28bc33c86690cd60fb441085c9070a0e0c06080ef01da0d6453e8bd70bea207c2258449071503261e8881d02ca142441283ed09de0a143e680bd070900f600b802b016e02fc01e89231046297c410835516a6117c22e8c6903f605f40668613176614141a683a7067a20641908b54807b02dc0158823007a00ac3b080b71042172400b811512fe09e4409829701920a1c0e28825101a0d6c2af84af103e146c344866b0d6a0b0417b411585be02dc0158821017e005c0fd8a5f16a6117c064808b038a033667a89e515be23b459f40c9805602dc41083550e0d02fe01580be816f00ac00180c9012a02dc38340c98bb2005c142800300561cf400187070d8602d61a3881a807b00f440b407f816a1ca2015cc0b005501461a2876e8057014400b83d10e8213640bd8b9b057a274417b868b002e01441e8802b02f601fc3a082bd042e2e6c26c89d1029a04cc11c811b049102be134836480a3302c028408384fe0e22028c02b00fe014400b814d02f6024c04d80c902ea059c06680af012a1ac454481c1031e063417b882f0106274447f865b0f8d02be0e28287050a23b417b80ae8193005c015807f029a05ec02881fb032a1ebc04a86b10366242406486d502d61234537806500d20c8c1958ce9045a1e544f182370b4e079408a4195802e00ac03f814d02f60714143828504f2323c0668133015d033606681af19e102be441876b110a221c05787d6826705ec045802b002e07ec16f8133171e29fc0cc8aee82f701fc00b81d103ae0a143e383a282d72e3c53f8aef127e187c0c4414d83f6297c5a98b55112a24fc0b3861315be2ecc22683a6826706bc56b8cf31499021e2618086822321e4074c34f0e1d01fe03f8003002a005c65f81090e821484291817b057d01fe00b807f02ce04cc0b58095037e2504001802b002e225454486b10e62063425c805117fe29ac2e8875f029a1b34074811082d704cc00b807f000600ac0e3828504f223b43c780731942344424484a3064e29ac19c819702d62174443826d0fae05942e285e482d724dc1a3873e826701fc00180150266025425c81a309a2110c3ff816b0329068e03f8017026602540df8167000600540158051112a1ac4398818d130620bc0ab8195174904ce0e388ed05ed033652682eb163101fe03f802b019a02544a08132810f021c0e14133897206cc262814102662a243588a6b036e08b402c81c28267297c56f87b516a610e43a340f38df61c7412a870c819b01fc001802b00a2005c2ec82850f1e01cc18a89410f8e0cac42f833514461b0c1ec88ef14d61f5c66f82a680ff00ac00b81fb0266000c06680950d6212e4064807f038601643ff81410459033616f8003002a00ac02880170bb20a1439e87c70f1e0cd4035807306560adc17b84d3094e033412582ad034631740798391035e2c4c5498b19149a2c5c1bb8008836f24240a78baf0a5e08f20d1c7790ea20ad43ba413385be131452f8adf16a610e4099893e832f1c041a387a8832b003417b821b0ded05ae17b82cf0cc608d45f2402b805618520b3c1b9012a09e464740cd80ee0334033801882a313ac110402b805632fc292859a829b05d410a85b917ca1bdc00c411b84f207146474115942a0452088c47f071d03e609780e781a201da023c12f066a034402340dd82de075a061c12f00ef1054023c09b01260c3a015c615002e00ac4d983d109de14242cd84310a4a122c2ab85d7008e1dc43b483ed0afe0aa2023c3af0d9a07ba015c01707a213bc284859b136614942ab85d7086203e40b58768802f011c03b8425029a297c00b8003098a00ac16f870716a6240421c8613176626ec2328b3f089a2b7c47680b7868e0d3c40d881906460cf205ac34711c901de0a68077002e000c02386fb0ec61de40b485c5016a1dc427c80b7040e0e1205bc25107da0fbc0738582816b053403b80470ef2005c00186fb005602dc17b4077808e01dc00b8003005602d412987090186000c1298709049a0bdc12885d9002a0adc1a381c7107e12dc16586c3093620a205ac02b008e01dc00b80030e3a02d4061c34f07fd02d6001871d109210a417b82510bb2005415b8347113e12dc16586c30642) (ReplayFast.packedGroup 6 0x77206fc3ed01bd00ae14e802a81db05b434d40df82ca0ebc33a40d386ea28e2067c443019e044a01fc5bd007d02be0c9834306a2257a056c44303d102a6264817e809f0cf4126404d835e2c0a014c37d036d008e0148023147e2b344a08acf099202a40268ab7009e00bc3ad8219155d02a60148323057100a60118029147d01062648331104e030c34c4023804602a45664023959a02bc01180ad008102be410804f8006034c54c86ad18162b3c18a8323156e11bc0278a3f098a05fc05680ae81a7302c5678471009e28fc00184c5035e05fc1a78706809f000c014804e8187112c3258bb308c60b0a057c023159902b64cd81af00622a62014c2f105ea2b1404c8acd015a2ab41e8853b00521c74057809504d202ee1a3889e815f2b142ec840d068e0d3c564889f11260ca436140ad84820a5400540a9899201066058ace804700741758a8d089a10e4011899b18162b3c26483a70f6e0abc34686930d2a022c0d98ba90bde186c0c58041127e240411181fb048a06bc5568a99052a0974660897903a2153465d40a7974e059a044c1d7012a12e40e1407781da0d3c1a0872280bf0aac00b40538a4e017c139826b02a5010e0218c4d0f9d010e05d8cd2807f12bc245813a806b0a2c12840338abe16fc1f183c7186500c60dc84d7012a00c401a82ad04e100a605781d0804f0224525802900a62b540198b05004e00fc1778b0d0cc605545a68af500a62b540cb8027000604840348615191a095c5488201076d00fe0298ad5006614f45824033806607ec012801d004e022c01f85f10d2a2c3c21c80ad194900ce0458963161d009e5878afb00662a440298ad5011610e417e86131766010c52582eb004d010e016879f009a2c1416f82f508962714586403395f6014c56a808b161e0224525803303f601da019c043161a014c56a808b1396034c06b83c30152029c0b6812b15ea182c0fe8963160a116417780328087007421c808b05da03d402184f10c2606040fd81fd07862bd2044c053130a2b5203bc963160a005c177853c804f0bf4077802680a702645258b0f003a008c045844d08720bac67a803f03f617a42f88ba90d2a32a423382230a66091c12f8afa80530bac58740278aaa010a000c00100ee2a7a000cb3b00a62b6c226800114b20bac01180270872255c59582ab005201042f485f117521a540c481d508c900a60298adb000229640118b3b05d610e44ab8b2b005207ec22682ab079a009c04484650e8e1a340d98ba903a631c4111825d0baa030c4a08b3d09a606bc6608af681872cec0298adb000229640148439089a0bac04484650046255c59582ab03f61a345d48c710446097401387470366074c32480f1166e27741778759165e00342278323166102260008a5901e22cdc0298adb16760bac00e80230872255c59582ab004e131426481d3167a06cc5e28621175219442f7868d137e23f4597402985d6008c21c8957089a24fc1bd83cb0c22184c0788ba9176631c423289ab0a3a132c3174001804e2cec00082e113d22cba000c0890186007c54f8001004e00540298adb1676113421c89dd09921194346864917522f1c0d989e9165e113c1628b31065e016c191806d00520f5c094856c8187009c0298adb1676113421c8c0b167a132423286950c36177c11480c2819f11e422183210951009e04c8b3b02462cbc170805315b6009c045844d08722964067801d007e33d43db89d70bd217c42658ba90d2a31c465280df048e089a091cb3b02460bac3cf8a588247022c59d843900a62b6c0918a59019e007459b87b705de13244a08b3c8247014c56d8b3b089a10e401788c105e2107422182b905b22cf418a832f099211943828356819f022c0298adb1676113421c8a59003a008c01f8cf50bd217c40fd8ba90d2a31c42338187044614cc12f8b2a818f0b8c4ab40c383f62cac17e80cf153d02266058b3c80a72cec4c28a5900a62cac03b8a9f044203bc103876280a7261452c80c303722bdc0e081bf0366277404481af167a0aac5da8b3902462cbc22c8039130208c423f85890526254c14881fb018e099449f8b3100a61842091c2c104d20894598831706620cb44444089930a296400e84391202184430c86130c9217bc5d98089137e2cba044c98514b2030c0dc8af70366240430886230d462cc4175881700b610e40df89dd08b226042d08b3d08e2067c0038089193e022c0918a9f01e20bbc59b42cb8872240417283e6858f149c20b40c3849a2cac59d898514b210e44ee88ed165e0b94012895701862a7a03bc12f13ba01da0a2c90911da051215acaa304022c8a158caf9035e2d120abc0b102ad0a862ea82a0855f0bac3a342a989b6333a153c003009d0a862a884d30a42148c16b4299860a30d40e582b70ad50a5e2e48bc0852b0aac5564089803a16b2014c02901110a362408230850701a403b424f8eae1ff43df87fa814701645f6407b849e2e4a03cc07b00fa028c03c40b1871a02c2125c289012905361258408809301240a64275886a1324348890c84db05d401c801884a72bfc0d78b58849f06bc58d41a18f8e08520b3c1670739014e029847303410936155809484970d2c4a342498302304421f413d91ba0d3423e408f827a023a121c315080908e650f872a846f0c341ea42358e120d1c41f42298556)))) (q (q (ReplayFast.packedGroup 6 0x9401d86c514bd00b604882bd005a00945a9803b14be0b7c1788b3f00960d3c0ec81950872015c5aa8895099200741958b4716a200c4036c33102ea2b7c326844e80af0094025832d0329012e01d8a5f05e209a401281d0805b302c0168b55004a0c5418c89e7168d00b65a98b550992009401d8a5f003a2d1c02b802d0096135c3cf82df15fa26f459f4057803a2d1c5a98b55099200ec52f809115be0af446082df10062cfa012c03b0132297a00ec1fd01ed006e1e984ed00d900360318ba503310026061805701da006c20582b9021603a40a7812d175a030c15f8009084202c420582ab003a00340778260803b31fc201401b821604bc09680e9029e0afc1c38bad083e1084211800904fe08841c480b303f2039406d814f050a088411980888013042c097810b00ae0afc20f861d084610842198c0b01960ae416f80c3024a04b4074814f0276085400d8009003a2e541058ac6803b03a409880a9004a022c0d7820b16390026092812d01d2053c09d81170c3a002418e801d01a60814098809f015201c43a48b7281530e2402c8a0101c2069c13d8ba5039a062412e409f840a2e241c08abc80e311bc054807104ea13ec58a401d863a187404f894b128a00741e2833100e22d9a00ec31d11b606bc4b34009803a002406e8ab504162dfa06ec3c5062e252a00ec2050039006e15f841f0c3a10cc605810f01a605ac00d401d97160e0455f401b803a073c30886130c922ecc06e883d0632006c4868b60821f045c30e809f11ee240c46188fb02f6022c17d8c3b16e1042e02b80c300e603b64f5812a81bb2de45b6864f1725032e02b875c813f1ab40ea899c80e329a45af80a9160d015e02b813500e10276389823b031d01c60398057024e015c04d8bdd012604ec19288d480af015c08580c3057e302c210842300e203dc0378bfd021e30c402a8a2301ba04ea038c10b0126026c031813b09da0d7c11b4057923e01cc0388bdf0f8e024c04d80570e86043c273813a80132e2c55f8b8714f200241058b4f0196027404f8b33041e07d2074c105025a0702061c2ef057102ae1a580e8807311542678443002a005c0558cb5011200e411840ab83de0b74130408b952a06bc563404189fe0082003cc0b1556001c18e80ed154d001e5548aab086a1324055841f088a008c02083230656001c5518aa708de15dc24886991766022c3238a8f0152258451a408b95522aac21a84c901162a2a020c041057102ae15f8aa906460cac00382bc8117022c0554007954e2aac18a8aa3000e2a841788206800f132423782df086a0cc40ba864d0c9e19fc51a800705ea0c0455280c30cad05d6237865917d20bfc1f1849081172aa417582e1146a1e7c55040419556010451a8aa90992022c1038aa081170b2c17c81af01161ab4547404195560b7c55482f105ea02645508aa50d5a279c5478aa3035e0102076c31918ee2a8a070c26b071201640f9842b034a07dc30481b901c2060414d40a988e606bc18c80a88193150c0f485010a0e2a12056c131019101e616a80ac80b70c8c02d803908b205d43e3806f01da026c03c818681f70d1c07d40b7877a005a01ac0350482062c1638289051602da01ac289006906d607f819d0369081e1778016822714d400f820b03c217d430b84130d3e244a021c043022506ae0018015035508161ba8377004504c610381308407138c10b851483f707ec13e8587094907ee271821703f625d40fb41a5837606920fdc4e30516062c62540ed812603b20f6c003002a303a002c005063d062e0fd858105121404283824b03da062c08481d703fb026400b41fb8b021404283815d049607b60d986d5150907a62c3858102a502fe05f841b04aa0aec38141e5893e0afa084cc0b021107761208a6f0f2624ba060c6b1050a03020eac1b303a7074c4168003114e07541a6888a83ab000c453877102c6301c32185e706a221f42e5835d00d21f7462786bb0b36164445241d390da071441641b7890e1c7a014c1b700520dc401141cf8bbe09220e6c1cd0046080400041cd840619b2069ca770046034c51d41b7805206dc01183751571034606882828163034405841c381a2073202ec0d100b90036068800c838303443d241b981a20872059c0d1016503b606880ec833f03441c9419981a211fa082c0d1020905ce068817283270344375418b81a2223a0c4c0d10a99061e0688204830303443ca417f81a211020b3c0d103d90016068800482bb03442a0415b81a2131a0abc0d109c9055606886da82a703442d5413d8202284a09dc0d102ad04c610480228257000c09041298332000c329412384d2025207bc32313cd00ee01d801680630344018408f82b6047c30186050bf617cc04780f682271dc43a880c50ec503ee0f2821b0f7903d60ba8c0f0972073c07d40f18b960572077c3b905ed031e2ea8bfe80ef000c3bb402980520df41c083771705010621a80408057335401540278a6a2532012c13d000601da00dc319063a2ddc09a831d16ee090c18c831d16ee0c54098831915660c745bb801b01e20c5401389d1011623cc5be843b140e026404d87950b0a29c416d8b63004a0b8c10580c719ea2d2c0778aea804f23cc5be8401026a035c559820b00e2016401381af0fce1df2078c319063a2ddc18a897681df16cc14640118022) (ReplayFast.packedGroup 6 0x12b425a8d0104fa332c0018011003600b411a80e301521f443e987df0b8a076a054c02d018a218460940a38ba2302c5ff824c810b302c0848a23199d01e600188210a0a25c41a880cf102d00ee2ec827b007500be075802f00f202140518250810b0214051c16f0145021600180eb003a00bc03c8c0b01b2025425c8bfb13ee0a0402285130cfa000203ccc0b0de9014e2ea808e805f00bc14280b300a6242406e86b0805f00bc15382f5003900be001801500a60e7c3628c0b09262e9c01780a880a70a9c06e80b3050a302c00183bd14ea00740a08053062a01e411e814f0e260bc4364405381ba0ef453a82a7010a02fc17884b700a502fe00e828503b9021606e83bd14ea00741428003017e302c06e83bd14ea05040598285000600740428067045902ce0018c04815305041cd40a79816050204ecc0b1745025e60586c2811f000c60584a4811b302c0634079879e0d3c3cd407782ee07aa038c005018d01b6241850f033e057400b405f86a21f5a027cca7077a143c0534039812e060a012cc2b121d00161268025009e0cb400282ef04d21c4a002c32d00be08a4155804f05ee134425c8443004a01b423b833d02a600e40a4814306d20014130404f80660c8402780250219017e155802503ad00ce01980030299017600482f680af313c04a404d809a2d72029c323067100ae01a802b00ae0a24001817f03be01c41e885230a4232b403c82ef013900ae144827b006a05bc01580530556071c09780a300be00d42ea85330006134c51181410d8612d4235800901220c8c2228c431996072427e82df09aa08d402e844710020ad41588469087a25cc159844b18c5017611a888d068e1dbc122885280a71d84407881d104a02a4409402b84f605bc0e3802b00a6149402e405784b20bca01dc03b02b500d63bb803500ae211c45380df0d02191463d88730cee1594054807710c609ec3f04057806a015c14282790fc2218c07f89b3023901de1fb8c2c806b015c45e80770fc2229c1f789b30eee02f401a871b02c209f41438863108e03fc0768687011e04642ca82970bfe023442b82590a4e099a03bc0350455015e0eb8035904203bc3f08057117a0fd407d81010aca19dc03b80ef0fc2056402b88bd006a21cc33a839f01650406077803510e609e43f6811f0fc103ee01a8873038a20c402b88bd01de1f8403b886301fe311431c86070d7e229a077c03510e609ec02b8863050a211c45e8077114e02a627d86aa80af01dc0b2803510e60a1c4238821114e26cc14487e107de09f44318bef01da03fc2ff85950c6a30f40e28830806b229c03b83af006a30543f0403580ee015c01a8c591179015e054805707de224403487e08153269c03b403b83e200ec0e14025865a000c0128003015103b60b2840f0c020a7a000c1cd04120002075c003141100fe21c803e80af03ac37c828907d6015c1a7871481d70c540a340e9866a217c13b40e18896113457340dd800600542ea8c0b01d5036e051801681970cac06540bb896e06aa055c0990d8d00462228c66801f003c008403b800600ea029c25900a5028e04c8192810b03ec1e7407585260a44137822080e311ac1504023860a065a000c023000207fc0e6403f8dfe0bf2019c111015604ca016c033017600fc43a80db005a000c449834f0e3900fe05d80330fc600fc45d80030e3a208c0d181c7106601d40428865142e01c42ff4085814600fc45d80030e3a0d1c44f85d9038e021401f88bb017622fc01987e300061c741a3889f0bb216fc2b988b70202040a051c03f117602ec45f80330fc6000c38e8347113e17641a7889306a6221425b85bf02ae1b0c24482d70206072c18288b6810b1b2c361403f817622fc01987e3104616fc0d1815f09160d340c28351068a224c0b88885113e01940e2807d014620cc01f813710ca22dc50d83050ae602141b5402d806602ec0d188bf0fc600b406e88b6817700cc3f180e9017622ec0c280e101760a5c45d80330fc6057c0768681081e0d143d58a75019e227a076c645184609f443a40e181760a5c01987e302be219407f88a907de1de430a80bd0c4902ee001871d01760d3c44940bb80061c7462a80ba806703b445d80030e3a0d3c1a38893113e12dc0198991117d00ce01980e110e903b601984c501da075a019c03311260d3c076871c8067208c37780ed0e3a06141a983471176221444f84b70512071c13d8285117e20cc4328849033a03bc14c80328203122436140ef917e0fec019c8b7029600ca076c00311760d34034889281d30fbc45440e1915231643bc402d82021734001871d02d200b4601810706fe22a206ec0030e3a300c1a98347110a227c25b830506720b2453a40db917621d40d183550e3a0d34601820d0f5629d41a285b5113d034e29f883a819f01f43e38c268167026402f40b1800602c425b871281630c0c26985d90166048c05840b3800602ca061c009175a0f42059c0c313d2005a058c0030e2502a636880cf0241027e00980590975024622284e303d901c63138635036901b623c84ab03ca12a202bc1d50129012e65084d2807712e425b8c0c8063071c13d8144805b170428c855c804b10b421184a8803b00c401684c50076297c0128b53012210e400e806f0ffe2d1c18a832b16aa2d4415e88c105be2cfc4c2806c8063)) (q (ReplayFast.packedGroup 6 0x3942ea88f4801f0aac029801304c2008c0cc80a701460252006c041000201ac0248055000e023c04485d500b9001e15580008007014c1304001800203742ea8191037a12d423580110142025c053808d002e131406580091886024422284fd0ce2035418a82df199603d40288085000600ac04740039816035c10f804303d6022c15140018006005c0008135025e04541778003002e004404c8009056e019c3c680a70036003401a839d18620542000c0170782005c177801100020a3c4e980950006005c04c80091852019c3c680a7003600d41ce819909d606ec3e540018006004460581c7050a09ec0b7812f191e003c00380b7006200ec2898001101e013c424884b009a002c2798080801f0a1400b80c100620ef2001c041003e005400b80110042000c005839f001d000e00880e7002a007c605800300ea00cc035801d0612087c12940038022007c1488293042e006c001402180d2018c01980bb00c9007e00a8033062a01a40318011181617640e3804b0082026400e80bb00ca005c16f82ef00ed0056019806900c6005c07380111816131400f85d9038e012c020801d0176019416f82ef002a05dc045807b01c200fa00fc01f00162a241a9805e803f017c1a389a0803b0cac0194007800e011c00f4007803e302c00e8007004215d41d58a67140201040de801702ba01b404185128043302c532802108de00e2010cc0b14ca298c2648435007a124434e861b03c209d400b8a6709fa296a00fc01f01f2001a00fcc0b0f2e29945238471007a007c010844514c6132406682011042295c048809d0405008600f80b91816299421e8a47003a00f453380ad0756008200ec8f3007a302c5328a670656002405880c3003a298c2648026807b302c53283190073026452e4015816a0052007c09b00fe01e4049813f07621f32005c00b096e003c01782f100d201ca007c00b00ae005a005c057181600f400582f718de12dc007826304c2302c0a084b711fe006401c81e7047e016c0cb4057981600f46378057077900161558033000a011412684b900e209840a080a3033208bc04f806e8147053c0df88f48007000c074407f800601fa04dc003047101be001806e809f000c069400d801a013a04cc00301ed024e00181b68113000c044406b800601aa043c00d02f9021600182348103000c2f1407d8006038a03cc003062501ce006808080d3000c4ba406580060432031c0030f1d017e00180f280bb000c0b9405980060d92028c00d0e9d0126001885e808b000c4cb404180060cd201cc00d174900d60068ba68067000c039402d8006075a012c00303a100660068018802b000c383400d802a000e042800d062a000c0b68045013201040978063026a04940828093012a06cc36a81d3174a078c02e8155001200a2011c95506e60252006c00d00d2000a006c12b0dc601141558003008a0254006825b04fe0122010c1af00720292001c021028e01040018035069a008401980030242011412088690bd6033c27f4021808a0aac0018035008a0904010802300a20c6c04a81b30daa0d7405e89c901e2190c303811f07ba00940648210804b008c0288003006a0c6c010835d017a0344282804500ca001401282a907de022a012c003006a008c028831b06ba011412081390059008e04a87c7067900863aa8021000600d402282410fca21dc4958351068a024c09e8bcd004a228445c864319d6179c164817702f2103a010c57502ee01141558575000600d40428059069a00840114059800600d40228241068a0214264848b014627b2010c003006a00840cd8755068a01642de805f0faa21ac09b80930b460c14438405f808a09045e685eb0c7e06c403c4021800600d40108351004900860108041838a01f2010c0210129008e00180450482048406780408043000c01a83450eaa0b7c0228241013200841cf80790146122c17b809b0f8e0a9402f833d0c86044c673831a8043000c01a834d068a16f42ba8045048200842f587d510d61fc4043802310e1028e3aa8003006a01141208079035a0e84067886a81370e84164886a810b00940018351006901f61268044804b000c012803480bf15fc6624025808a0aac1208003004a101c48c81630b96339432185e7068a04a400180690ff2017c1f48c091279017e09480030de6017c0578069008a0aac48c840700fa24cc3df893080fb1fe4022824107f2059c49880d70352046a02fc003080e037c49e40258dbe009403482b8804b172402282ab0006017c35087f500fa0f94012891c80fb01f402282ab0f421fd43aa8241081e32cc05e891a80fb01141558d0480bf0ae4022806500fa0904042805f060a286c2d480250bd6028c1e480fd07b6026c0aa40a38eae0ebc3fd40259436011415583dd004902160228241179a190c2f3824f008a09045e686430c0e04f43d68cdf185a24ea02fc07d19d501160018035014601141a8876a808b000c01a80450146017c04c8017073e021420840a3808a026400b80a300fa0682051c00306ba01440018035008a0c6c04c8017073e02162e483ef0109014600180510069021660e8c2c808b026400b806900110036049800c8037302c511401180360044001832b00e5006e09a80118ba2302c5ff8c0b0ba2000c00a8a230496106405181fb012e02140a08045012a) (q (ReplayFast.packedGroup 2 0x92001c02d00030004001802f0155000e114800180020034007800700060044004400380020014009800b001a001c000800f025e0cac1918067014e006c17b8c310032000c047826d05a200dc04385d50fd601841b381f7042600a403e4013801a001c000800f0572004603380a70032000c0478095031a) (ReplayFast.packedGroup 1 0x3800100060ab406d400180020024032832300150006177800104d20012005c33d000900060008058800f000402240058002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19617 : (runProg 6 (evenMask 217) (s19617,get4 s19617 0) p19617).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 53] [30] 0 0 (by decide))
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
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h40 h48 h70 h76 h84 h86 h88 h94 h98 h104 h106 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u70 (R u65 Z68 65) 70) 98)
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u34 := (R u98 Z1712 98)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s19617 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5167,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u18 Z1296 18),Z6610,(R u18 Z1296 18),(R u18 Z1296 18)⟩,(R (R Z2396 u106 106) u112 112),Z3452⟩,⟨⟨(R u79 Z341 79),(R (R Z5272 u20 20) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u94 Z1533 94),Z6877,(R u94 Z1533 94),(R u94 Z1533 94)⟩,(R u113 Z2743 113),Z3764⟩,⟨⟨(R u15 Z622 15),(R Z5566 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1894,(R Z7431 u116 116),Z1894,Z1894⟩,Z2992,(R Z4741 u76 76)⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u20 20),Z6028,(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨Z2155,Z7833,Z2155,Z2155⟩,(R u94 Z3210 94),(R (R Z4942 u76 76) u86 86)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5205 u20 20) u84 84) u86 86),Z88,Z88⟩,⟨(R Z1338 u82 82),Z6682,(R Z1338 u82 82),(R Z1338 u82 82)⟩,(R u113 Z2527 113),Z3505⟩,⟨⟨(R u1 Z415 1),(R (R Z5291 u20 20) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7109,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2791,Z3829⟩,⟨⟨(R (R Z697 u6 6) u30 30),Z5717,(R (R Z697 u6 6) u30 30),(R (R Z697 u6 6) u30 30)⟩,⟨(R u98 Z1956 98),(R Z7487 u116 116),(R u98 Z1956 98),(R u98 Z1956 98)⟩,(R u127 Z3045 127),(R Z4790 u86 86)⟩,⟨⟨(R Z1049 u17 17),Z6236,(R Z1049 u17 17),(R Z1049 u17 17)⟩,(R u48 Z2243 48),(R u127 Z3250 127),(R Z5002 u76 76)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z5228 u20 20) u84 84) u106 106),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1394,Z6767,Z1394,Z1394⟩,(R u113 Z2572 113),Z3616⟩,⟨⟨Z474,(R Z5327 u86 86),Z474,Z474⟩,⟨Z1765,Z7163,Z1765,Z1765⟩,(R u127 Z2850 127),Z3879⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z5780,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u48 (R u40 Z2032 40) 48),Z7656,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,Z3100,Z4868⟩,⟨⟨(R u88 Z1162 88),Z6286,(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R (R (R Z2294 u76 76) u106 106) u112 112),(R u63 Z3268 63),(R (R Z5039 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5253 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6825,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2664,Z3696⟩,⟨⟨(R u79 Z550 79),(R (R Z5390 u86 86) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u40 Z1824 40),Z7339,(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R u113 Z2946 113),(R (R Z4215 u20 20) u84 84)⟩,⟨⟨(R u15 Z763 15),(R Z5841 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2108,Z7772,Z2108,Z2108⟩,(R u63 Z3140 63),(R (R (R (R Z4921 u20 20) u76 76) u84 84) u86 86)⟩,⟨⟨(R Z1260 u17 17),Z6460,(R Z1260 u17 17),(R Z1260 u17 17)⟩,(R u48 Z2350 48),Z3322,(R (R Z5070 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5186,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u18 Z1303 18),(R Z6620 u116 116),(R u18 Z1303 18),(R u18 Z1303 18)⟩,(R u127 (R u79 Z2446 79) 127),Z3458⟩,⟨⟨Z349,(R (R Z5277 u20 20) u84 84),Z349,Z349⟩,⟨(R u94 Z1542 94),Z6883,(R u94 Z1542 94),(R u94 Z1542 94)⟩,Z2753,Z3773⟩,⟨⟨(R u79 Z647 79),Z5606,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1906,(R Z7458 u116 116),Z1906,Z1906⟩,Z3004,(R (R Z4770 u20 20) u84 84)⟩,⟨⟨(R (R Z940 u17 17) u20 20),Z6120,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R Z2212 u47 47),(R Z7841 u116 116),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u94 Z3218 94),(R (R Z4950 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5212 u20 20) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1366,(R Z6692 u116 116),Z1366,Z1366⟩,(R u113 Z2533 113),Z3553⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5296 u20 20) u84 84) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z7115 u116 116),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,(R Z2802 u86 86),Z3848⟩,⟨⟨(R u70 Z708 70),(R Z5732 u106 106),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u98 Z1967 98),Z7576,(R u98 Z1967 98),(R u98 Z1967 98)⟩,(R u127 Z3056 127),(R Z4797 u86 86)⟩,⟨⟨(R Z1072 u86 86),Z6248,(R Z1072 u86 86),(R Z1072 u86 86)⟩,Z2252,(R u127 Z3254 127),(R Z5013 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),(R (R Z5233 u20 20) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨Z1400,Z6784,Z1400,Z1400⟩,(R u49 Z2596 49),Z3642⟩,⟨⟨Z483,(R Z5365 u86 86),Z483,Z483⟩,⟨Z1796,Z7169,Z1796,Z1796⟩,(R u40 Z2871 40),Z3883⟩,⟨⟨(R u79 Z748 79),Z5794,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z2040 40),Z7663,(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z3110,Z4881⟩,⟨⟨(R u88 Z1218 88),Z6316,(R u88 Z1218 88),(R u88 Z1218 88)⟩,Z2303,(R u63 (R u48 Z3272 48) 63),(R Z5049 u76 76)⟩⟩,⟨⟨⟨(R u70 Z288 70),(R (R Z5259 u20 20) u84 84),(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R Z1471 u30 30),Z6850,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R Z2672 u20 20),Z3710⟩,⟨⟨(R u79 Z557 79),(R (R Z5401 u86 86) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u40 Z1836 40),Z7368,(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R u113 Z2956 113),(R (R Z4230 u20 20) u84 84)⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5851 u106 106),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R (R Z2133 u97 97) u106 106),Z7787,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R u127 Z3154 127),(R (R (R Z4926 u20 20) u76 76) u84 84)⟩,⟨⟨Z1265,Z6476,Z1265,Z1265⟩,Z2358,Z3351,(R Z5077 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5195 u20 20) u84 84) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1317,Z6656,Z1317,Z1317⟩,(R u49 Z2509 49),Z3488⟩,⟨⟨(R u70 Z380 70),(R (R Z5282 u20 20) u84 84),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z7074,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,Z2774,Z3795⟩,⟨⟨(R u79 Z659 79),(R Z5636 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1922 u97 97),Z7467,(R Z1922 u97 97),(R Z1922 u97 97)⟩,Z3013,(R (R Z4775 u20 20) u84 84)⟩,⟨⟨(R Z964 u84 84),Z6150,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2230,(R Z7847 u116 116),Z2230,Z2230⟩,(R u94 Z3223 94),(R Z4971 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5219 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1376,(R Z6708 u116 116),Z1376,Z1376⟩,(R u113 (R Z2540 u97 97) 113),Z3575⟩,⟨⟨(R u65 Z447 65),(R (R Z5301 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7146,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u63 Z2826 63),Z3861⟩,⟨⟨(R u70 Z715 70),(R Z5761 u106 106),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u40 Z1978 40),Z7611,(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u127 Z3063 127),Z4836⟩,⟨⟨(R (R (R Z1100 u6 6) u24 24) u30 30),Z6264,(R (R (R Z1100 u6 6) u24 24) u30 30),(R (R (R Z1100 u6 6) u24 24) u30 30)⟩,Z2258,(R u127 Z3258 127),(R Z5019 u76 76)⟩⟩,⟨⟨⟨Z194,(R (R Z5238 u20 20) u84 84),Z194,Z194⟩,⟨Z1407,(R Z6790 u116 116),Z1407,Z1407⟩,(R u113 Z2632 113),Z3649⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u106 106),(R Z5372 u86 86),(R (R (R Z507 u66 66) u76 76) u106 106),(R (R (R Z507 u66 66) u76 76) u106 106)⟩,⟨Z1800,Z7295,Z1800,Z1800⟩,(R u88 Z2900 88),(R (R Z4122 u20 20) u84 84)⟩,⟨⟨(R u79 Z752 79),(R Z5817 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u48 (R u40 Z2047 40) 48),Z7678,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,(R Z3119 u116 116),(R (R (R Z4904 u20 20) u76 76) u84 84)⟩,⟨⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z6336,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,Z2338,(R u127 Z3292 127),(R (R Z5060 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R u70 (R Z298 u66 66) 70) u86 86),(R (R Z5263 u20 20) u84 84),(R (R u70 (R Z298 u66 66) 70) u86 86),(R (R u70 (R Z298 u66 66) 70) u86 86)⟩,⟨(R u94 Z1481 94),(R Z6860 u116 116),(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R u49 Z2707 49),Z3739⟩,⟨⟨Z580,Z5418,Z580,Z580⟩,⟨(R u98 Z1848 98),(R Z7395 u116 116),(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2966,(R (R Z4250 u20 20) u84 84)⟩,⟨⟨(R u79 Z792 79),Z5968,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2139,Z7804,Z2139,Z2139⟩,(R u127 Z3165 127),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106)⟩,⟨⟨Z1282,Z6580,Z1282,Z1282⟩,(R u48 Z2362 48),Z3359,(R Z5087 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R Z5199 u20 20) u84 84) u86 86),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1324,Z6672,Z1324,Z1324⟩,(R u49 Z2521 49),Z3495⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R (R Z5286 u20 20) u84 84),(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7081,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2781,Z3811⟩,⟨⟨(R (R Z692 u6 6) u30 30),Z5709,(R (R Z692 u6 6) u30 30),(R (R Z692 u6 6) u30 30)⟩,⟨(R u40 Z1927 40),(R Z7480 u116 116),(R u40 Z1927 40),(R u40 Z1927 40)⟩,(R Z3017 u106 106),(R (R Z4779 u20 20) u84 84)⟩,⟨⟨Z969,Z6164,Z969,Z969⟩,Z2238,(R u63 Z3238 63),(R Z4980 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5224 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1389,Z6742,Z1389,Z1389⟩,(R u49 (R u18 Z2545 18) 49),Z3595⟩,⟨⟨Z459,(R (R Z5306 u20 20) u84 84),Z459,Z459⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u106 106),Z7158,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u106 106),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u106 106)⟩,(R u127 Z2841 127),Z3868⟩,⟨⟨(R u15 Z731 15),Z5767,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2024 u104 104),Z7629,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3087,Z4857⟩,⟨⟨(R u88 Z1156 88),Z6276,(R u88 Z1156 88),(R u88 Z1156 88)⟩,Z2276,(R u127 Z3263 127),(R Z5030 u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z5245 u20 20) u84 84),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1427,Z6817,Z1427,Z1427⟩,(R u113 Z2636 113),Z3665⟩,⟨⟨Z512,(R Z5382 u86 86),Z512,Z512⟩,⟨(R Z1814 u97 97),(R Z7304 u116 116),(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u49 Z2921 49),(R (R Z4202 u20 20) u84 84)⟩,⟨⟨(R u15 Z759 15),Z5825,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2083,Z7683,Z2083,Z2083⟩,(R Z3123 u116 116),(R (R Z4914 u76 76) u106 106)⟩,⟨⟨Z1235,Z6436,Z1235,Z1235⟩,Z2345,(R u127 Z3299 127),(R (R Z5064 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u79 Z328 79),(R (R Z5268 u20 20) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u94 Z1527 94),Z6872,(R u94 Z1527 94),(R u94 Z1527 94)⟩,(R u113 Z2732 113),Z3760⟩,⟨⟨Z588,Z5554,Z588,Z588⟩,⟨Z1871,Z7425,Z1871,Z1871⟩,Z2981,Z4619⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6010,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2146,Z7813,Z2146,Z2146⟩,(R Z3199 u30 30),(R (R (R Z4935 u20 20) u76 76) u84 84)⟩,⟨⟨Z1287,Z6593,Z1287,Z1287⟩,Z2382,Z3433,Z5149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5175 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u18 Z1297 18),Z6612,(R u18 Z1297 18),(R u18 Z1297 18)⟩,(R (R Z2397 u106 106) u112 112),Z3454⟩,⟨⟨(R u79 Z343 79),(R (R Z5274 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 Z1536 94),Z6879,(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R u113 Z2744 113),Z3765⟩,⟨⟨(R u15 Z634 15),(R Z5567 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1896,Z7433,Z1896,Z1896⟩,Z2995,(R Z4742 u76 76)⟩,⟨⟨(R u18 (R Z889 u17 17) 18),Z6106,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R Z2157 u34 34),Z7836,(R Z2157 u34 34),(R Z2157 u34 34)⟩,(R u94 Z3212 94),(R (R Z4943 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5206 u20 20) u84 84) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1341,Z6684,Z1341,Z1341⟩,(R u113 Z2529 113),Z3517⟩,⟨⟨(R u1 Z420 1),(R (R (R Z5292 u20 20) u84 84) u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7110,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2793,Z3830⟩,⟨⟨(R u70 Z702 70),Z5722,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u98 (R u70 Z1957 70) 98),Z7570,(R u98 (R u70 Z1957 70) 98),(R u98 (R u70 Z1957 70) 98)⟩,(R u127 Z3049 127),(R Z4791 u86 86)⟩,⟨⟨Z1064,Z6242,Z1064,Z1064⟩,(R u48 Z2248 48),(R u127 Z3251 127),(R Z5004 u76 76)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5229 u20 20) u84 84),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1395,(R Z6776 u116 116),Z1395,Z1395⟩,(R u113 (R u98 Z2573 98) 113),Z3618⟩,⟨⟨Z475,(R (R Z5333 u86 86) u106 106),Z475,Z475⟩,⟨Z1786,Z7165,Z1786,Z1786⟩,(R u127 Z2852 127),Z3880⟩,⟨⟨(R u79 Z744 79),Z5787,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z7657 u116 116),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,Z3101,Z4873⟩,⟨⟨Z1181,Z6288,Z1181,Z1181⟩,Z2295,(R u63 Z3269 63),(R (R Z5040 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z5255 u20 20) u84 84),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z6826 u116 116),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,Z2668,Z3703⟩,⟨⟨(R u79 Z551 79),(R Z5394 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u40 Z1825 40),Z7341,(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u113 Z2947 113),(R (R Z4218 u20 20) u84 84)⟩,⟨⟨(R u15 Z764 15),(R Z5844 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2128,(R Z7773 u116 116),Z2128,Z2128⟩,(R u127 Z3151 127),(R (R (R Z4923 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z1261 u17 17),Z6464,(R Z1261 u17 17),(R Z1261 u17 17)⟩,(R u48 Z2351 48),Z3324,(R (R Z5071 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z5192,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u18 Z1308 18),Z6624,(R u18 Z1308 18),(R u18 Z1308 18)⟩,(R u127 (R u79 Z2447 79) 127),Z3460⟩,⟨⟨Z353,(R (R (R Z5278 u20 20) u84 84) u106 106),Z353,Z353⟩,⟨(R u94 Z1545 94),Z7056,(R u94 Z1545 94),(R u94 Z1545 94)⟩,Z2768,Z3774⟩,⟨⟨(R u79 Z648 79),Z5611,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1918 u97 97),Z7459,(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z3006,(R (R Z4771 u20 20) u84 84)⟩,⟨⟨(R (R Z941 u17 17) u20 20),Z6136,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R Z2214 u47 47),Z7842,(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u94 Z3219 94),(R (R Z4951 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5213 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1369,Z6696,Z1369,Z1369⟩,(R u113 Z2534 113),Z3560⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5297 u20 20) u84 84) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z7116,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,(R Z2804 u86 86),Z3854⟩,⟨⟨(R u94 Z709 94),Z5751,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u98 (R u70 Z1968 70) 98),Z7577,(R u98 (R u70 Z1968 70) 98),(R u98 (R u70 Z1968 70) 98)⟩,(R u127 Z3057 127),(R Z4798 u86 86)⟩,⟨⟨(R Z1074 u86 86),Z6258,(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R u48 Z2253 48),(R u127 Z3255 127),(R (R Z5014 u76 76) u106 106)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z5234 u20 20) u84 84),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z1401,Z6785,Z1401,Z1401⟩,(R u49 Z2597 49),Z3644⟩,⟨⟨Z484,(R (R Z5366 u86 86) u106 106),Z484,Z484⟩,⟨Z1797,(R Z7170 u116 116),Z1797,Z1797⟩,(R u40 Z2876 40),Z3885⟩,⟨⟨(R u79 Z749 79),(R Z5797 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z7664 u116 116),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,Z3113,(R Z4884 u106 106)⟩,⟨⟨(R u88 Z1228 88),Z6318,(R u88 Z1228 88),(R u88 Z1228 88)⟩,Z2304,(R u63 Z3273 63),(R Z5050 u76 76)⟩⟩,⟨⟨⟨(R (R u70 (R Z294 u66 66) 70) u86 86),(R (R Z5260 u20 20) u84 84),(R (R u70 (R Z294 u66 66) 70) u86 86),(R (R u70 (R Z294 u66 66) 70) u86 86)⟩,⟨(R u94 Z1478 94),Z6851,(R u94 Z1478 94),(R u94 Z1478 94)⟩,(R Z2673 u20 20),Z3719⟩,⟨⟨(R Z562 u76 76),(R (R Z5402 u86 86) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u40 Z1837 40),(R Z7374 u116 116),(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u113 Z2958 113),(R (R Z4234 u20 20) u84 84)⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5852 u106 106),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z7788 u116 116),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,(R u127 Z3162 127),(R (R (R Z4927 u20 20) u76 76) u84 84)⟩,⟨⟨Z1267,Z6480,Z1267,Z1267⟩,(R u48 Z2359 48),Z3352,(R Z5080 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5196 u20 20) u84 84) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1318,Z6660,Z1318,Z1318⟩,(R u49 Z2515 49),Z3489⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R (R Z5283 u20 20) u84 84),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨(R u94 (R Z1552 u86 86) 94),Z7077,(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,Z2775,Z3799⟩,⟨⟨(R u79 Z660 79),Z5661,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1923 u97 97),Z7474,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R Z3014 u106 106),(R (R Z4776 u20 20) u84 84)⟩,⟨⟨(R Z965 u84 84),Z6152,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2235,(R Z7849 u116 116),Z2235,Z2235⟩,Z3224,(R (R Z4972 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5220 u20 20) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1381,Z6733,Z1381,Z1381⟩,Z2541,Z3578⟩,⟨⟨(R u65 Z449 65),(R (R Z5302 u20 20) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7149 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z2834 127),Z3863⟩,⟨⟨(R u94 Z716 94),Z5763,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u40 Z1981 40),Z7621,(R u40 Z1981 40),(R u40 Z1981 40)⟩,Z3071,(R Z4842 u106 106)⟩,⟨⟨Z1129,Z6270,Z1129,Z1129⟩,(R u48 Z2259 48),(R u127 Z3259 127),(R Z5021 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5239 u20 20) u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1410,Z6791,Z1410,Z1410⟩,(R u113 Z2633 113),Z3651⟩,⟨⟨(R (R (R Z509 u66 66) u76 76) u106 106),(R (R Z5375 u86 86) u106 106),(R (R (R Z509 u66 66) u76 76) u106 106),(R (R (R Z509 u66 66) u76 76) u106 106)⟩,⟨Z1808,Z7298,Z1808,Z1808⟩,(R (R Z2906 u104 104) u116 116),(R (R (R Z4190 u20 20) u84 84) u86 86)⟩,⟨⟨(R u79 Z753 79),(R Z5818 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z7679 u116 116),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,Z3120,(R (R Z4905 u76 76) u86 86)⟩,⟨⟨(R u88 (R Z1232 u86 86) 88),Z6416,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,Z2342,(R u127 Z3294 127),(R (R Z5061 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R u70 (R Z299 u66 66) 70) u86 86),(R (R Z5265 u20 20) u84 84),(R (R u70 (R Z299 u66 66) 70) u86 86),(R (R u70 (R Z299 u66 66) 70) u86 86)⟩,⟨(R u94 Z1482 94),Z6861,(R u94 Z1482 94),(R u94 Z1482 94)⟩,(R u49 Z2719 49),Z3756⟩,⟨⟨Z581,Z5462,Z581,Z581⟩,⟨Z1853,Z7411,Z1853,Z1853⟩,Z2977,Z4558⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z5996,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z2140,Z7807,Z2140,Z2140⟩,(R u127 Z3166 127),(R (R (R Z4931 u20 20) u76 76) u84 84)⟩,⟨⟨Z1283,Z6584,Z1283,Z1283⟩,(R u48 Z2363 48),Z3395,Z5112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z5200 u20 20) u84 84) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u94 Z1326 94),Z6674,(R u94 Z1326 94),(R u94 Z1326 94)⟩,(R u49 (R Z2524 u17 17) 49),Z3496⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R (R Z5287 u20 20) u84 84),(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7095,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2782,Z3813⟩,⟨⟨(R Z694 u30 30),(R Z5710 u106 106),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1932,(R Z7483 u116 116),Z1932,Z1932⟩,(R u63 Z3024 63),(R (R Z4781 u20 20) u84 84)⟩,⟨⟨Z1023,Z6166,Z1023,Z1023⟩,Z2240,(R u63 (R Z3247 u47 47) 63),(R Z4982 u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z5225 u20 20) u84 84),Z141,Z141⟩,⟨Z1390,Z6744,Z1390,Z1390⟩,(R u49 Z2546 49),Z3613⟩,⟨⟨Z471,(R (R Z5310 u20 20) u84 84),Z471,Z471⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z7159,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,(R u127 Z2846 127),Z3873⟩,⟨⟨(R u15 Z732 15),(R Z5769 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2025 u104 104),(R Z7631 u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3091,Z4859⟩,⟨⟨(R u88 Z1158 88),Z6278,(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R (R (R Z2290 u76 76) u106 106) u112 112),(R u63 Z3265 63),(R Z5033 u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z5246 u20 20) u84 84),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6820,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,(R Z2645 u116 116),Z3689⟩,⟨⟨(R u15 Z518 15),(R (R Z5383 u86 86) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1815 u97 97),Z7331,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u49 Z2929 49),(R (R Z4206 u20 20) u84 84)⟩,⟨⟨(R u15 Z760 15),Z5829,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2084,(R Z7685 u116 116),Z2084,Z2084⟩,Z3124,(R Z4916 u76 76)⟩,⟨⟨Z1236,(R Z6440 u116 116),Z1236,Z1236⟩,Z2347,Z3317,(R (R Z5065 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u79 Z331 79),(R (R Z5269 u20 20) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u94 Z1529 94),Z6873,(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R u113 Z2733 113),Z3761⟩,⟨⟨Z590,(R Z5559 u106 106),Z590,Z590⟩,⟨Z1873,Z7426,Z1873,Z1873⟩,Z2984,(R (R (R Z4734 u20 20) u76 76) u84 84)⟩,⟨⟨(R u18 Z882 18),Z6016,(R u18 Z882 18),(R u18 Z882 18)⟩,⟨Z2148,(R Z7815 u116 116),Z2148,Z2148⟩,(R Z3200 u30 30),(R (R (R Z4936 u20 20) u76 76) u84 84)⟩,⟨⟨Z1288,Z6596,Z1288,Z1288⟩,Z2383,Z3434,(R Z5150 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5176 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1298,Z6616,Z1298,Z1298⟩,(R (R Z2400 u106 106) u112 112),Z3455⟩,⟨⟨(R u79 Z344 79),(R (R Z5275 u20 20) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 Z1538 94),Z6880,(R u94 Z1538 94),(R u94 Z1538 94)⟩,(R u113 Z2745 113),Z3767⟩,⟨⟨(R u79 Z645 79),(R Z5569 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1899,Z7453,Z1899,Z1899⟩,Z2998,(R Z4749 u76 76)⟩,⟨⟨Z917,Z6108,Z917,Z917⟩,⟨(R Z2162 u34 34),Z7839,(R Z2162 u34 34),(R Z2162 u34 34)⟩,(R u94 Z3213 94),(R (R (R Z4945 u76 76) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5207 u20 20) u84 84) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1343,Z6686,Z1343,Z1343⟩,(R u113 Z2530 113),Z3528⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5293 u20 20) u84 84) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1627 u24 24) u30 30),Z7113,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,Z2796,Z3832⟩,⟨⟨(R u94 (R u70 Z705 70) 94),Z5729,(R u94 (R u70 Z705 70) 94),(R u94 (R u70 Z705 70) 94)⟩,⟨(R u70 Z1959 70),Z7573,(R u70 Z1959 70),(R u70 Z1959 70)⟩,(R u127 Z3050 127),(R (R Z4792 u86 86) u106 106)⟩,⟨⟨(R Z1070 u86 86),Z6244,(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R u48 Z2249 48),(R u127 Z3252 127),(R Z5006 u76 76)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z5230 u20 20) u84 84),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1397,Z6777,Z1397,Z1397⟩,(R u113 (R u98 Z2575 98) 113),Z3619⟩,⟨⟨Z478,(R Z5363 u86 86),Z478,Z478⟩,⟨Z1788,Z7166,Z1788,Z1788⟩,Z2859,Z3881⟩,⟨⟨(R u79 Z745 79),(R Z5789 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z7658,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,Z3107,Z4874⟩,⟨⟨(R u88 Z1216 88),Z6290,(R u88 Z1216 88),(R u88 Z1216 88)⟩,Z2300,(R u63 (R u48 Z3270 48) 63),(R (R Z5041 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z5256 u20 20) u84 84),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1447,Z6827,Z1447,Z1447⟩,(R Z2670 u20 20),Z3706⟩,⟨⟨(R u79 Z555 79),(R Z5395 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1828,Z7362,Z1828,Z1828⟩,(R u113 Z2953 113),(R (R Z4222 u20 20) u84 84)⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z5846 u106 106),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R (R Z2130 u97 97) u106 106),Z7774,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,(R u127 Z3152 127),(R (R (R Z4924 u20 20) u76 76) u84 84)⟩,⟨⟨Z1262,Z6472,Z1262,Z1262⟩,(R u48 Z2352 48),Z3327,(R (R Z5072 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5193 u20 20) u84 84) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1311 u30 30),Z6628,(R Z1311 u30 30),(R Z1311 u30 30)⟩,(R u48 (R u40 Z2465 40) 48),Z3462⟩,⟨⟨(R u40 Z360 40),(R (R Z5279 u20 20) u84 84),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u94 (R Z1547 u86 86) 94),Z7067,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,Z2769,Z3793⟩,⟨⟨(R u79 Z656 79),(R Z5625 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1919 u97 97),Z7463,(R Z1919 u97 97),(R Z1919 u97 97)⟩,Z3009,(R (R Z4773 u20 20) u84 84)⟩,⟨⟨Z960,Z6140,Z960,Z960⟩,⟨Z2219,Z7845,Z2219,Z2219⟩,(R u94 Z3221 94),(R Z4969 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5215 u20 20) u84 84) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1370,Z6700,Z1370,Z1370⟩,(R u113 Z2536 113),Z3566⟩,⟨⟨(R u65 Z441 65),(R (R Z5298 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z7117,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,Z2806,Z3858⟩,⟨⟨(R u94 (R u70 Z711 70) 94),Z5753,(R u94 (R u70 Z711 70) 94),(R u94 (R u70 Z711 70) 94)⟩,⟨(R u98 (R u70 Z1969 70) 98),Z7603,(R u98 (R u70 Z1969 70) 98),(R u98 (R u70 Z1969 70) 98)⟩,(R u127 Z3061 127),(R Z4819 u106 106)⟩,⟨⟨Z1075,Z6260,Z1075,Z1075⟩,(R u48 Z2254 48),(R u127 Z3256 127),(R Z5016 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),(R (R Z5236 u20 20) u84 84),(R (R (R Z191 u66 66) u76 76) u84 84),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,⟨Z1404,Z6788,Z1404,Z1404⟩,(R u49 Z2598 49),Z3645⟩,⟨⟨Z491,(R Z5367 u86 86),Z491,Z491⟩,⟨Z1798,(R Z7171 u116 116),Z1798,Z1798⟩,(R Z2881 u24 24),(R (R Z3982 u20 20) u84 84)⟩,⟨⟨(R u79 Z750 79),Z5814,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u48 (R u40 Z2044 40) 48),Z7673,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,Z3116,(R Z4888 u106 106)⟩,⟨⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z6320,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,(R Z2319 u47 47),(R u63 (R u48 Z3274 48) 63),(R (R (R Z5057 u20 20) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),(R (R (R Z5261 u20 20) u84 84) u106 106),(R u70 (R Z295 u66 66) 70),(R u70 (R Z295 u66 66) 70)⟩,⟨(R u94 Z1479 94),Z6854,(R u94 Z1479 94),(R u94 Z1479 94)⟩,Z2700,Z3722⟩,⟨⟨Z568,(R Z5406 u86 86),Z568,Z568⟩,⟨Z1838,Z7388,Z1838,Z1838⟩,Z2961,(R (R Z4242 u20 20) u84 84)⟩,⟨⟨(R u79 Z786 79),Z5854,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2135 u97 97),Z7792,(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u127 Z3163 127),(R (R (R Z4928 u20 20) u76 76) u84 84)⟩,⟨⟨Z1274,(R Z6484 u116 116),Z1274,Z1274⟩,(R u48 Z2360 48),Z3353,(R (R Z5081 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5197 u20 20) u84 84) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u94 Z1320 94),(R Z6664 u116 116),(R u94 Z1320 94),(R u94 Z1320 94)⟩,(R u49 Z2516 49),Z3491⟩,⟨⟨(R u88 Z385 88),(R (R Z5284 u20 20) u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7078,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2776,Z3800⟩,⟨⟨Z669,(R Z5680 u106 106),Z669,Z669⟩,⟨Z1924,Z7478,Z1924,Z1924⟩,(R Z3015 u106 106),(R (R (R Z4777 u20 20) u84 84) u106 106)⟩,⟨⟨(R Z966 u84 84),Z6156,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2236,Z7851,Z2236,Z2236⟩,(R u63 Z3232 63),(R Z4974 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5222 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1382,Z6736,Z1382,Z1382⟩,(R u49 Z2542 49),Z3589⟩,⟨⟨(R u65 Z450 65),(R (R Z5304 u20 20) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7150,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z2837 127),Z3864⟩,⟨⟨(R u94 (R u70 Z717 70) 94),Z5765,(R u94 (R u70 Z717 70) 94),(R u94 (R u70 Z717 70) 94)⟩,⟨(R u40 Z1984 40),Z7625,(R u40 Z1984 40),(R u40 Z1984 40)⟩,Z3085,Z4850⟩,⟨⟨(R Z1153 u24 24),Z6272,(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u48 Z2260 48),(R u127 Z3260 127),(R (R Z5022 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R (R Z5240 u20 20) u84 84) u106 106),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1413,Z6792,Z1413,Z1413⟩,(R u113 Z2634 113),Z3661⟩,⟨⟨(R (R Z510 u66 66) u106 106),(R Z5380 u86 86),(R (R Z510 u66 66) u106 106),(R (R Z510 u66 66) u106 106)⟩,⟨(R Z1812 u97 97),Z7299,(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2912,(R (R Z4194 u20 20) u84 84)⟩,⟨⟨(R u79 Z754 79),(R Z5822 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u48 (R u40 Z2050 40) 48),Z7680,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,(R Z3121 u116 116),(R Z4910 u76 76)⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),Z6420,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,Z2343,(R u127 Z3295 127),(R (R Z5062 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z5266 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1490,Z6862,Z1490,Z1490⟩,(R u113 Z2727 113),Z3758⟩,⟨⟨Z585,Z5509,Z585,Z585⟩,⟨(R u98 Z1859 98),Z7415,(R u98 Z1859 98),(R u98 Z1859 98)⟩,Z2978,Z4578⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6000,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2142,Z7808,Z2142,Z2142⟩,Z3177,(R (R (R Z4932 u20 20) u76 76) u84 84)⟩,⟨⟨Z1285,Z6588,Z1285,Z1285⟩,(R u48 Z2364 48),Z3417,Z5138⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R (R (R Z5201 u20 20) u84 84) u86 86) u106 106),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u94 Z1327 94),Z6676,(R u94 Z1327 94),(R u94 Z1327 94)⟩,(R u113 Z2525 113),Z3498⟩,⟨⟨Z406,(R (R Z5289 u20 20) u84 84),Z406,Z406⟩,⟨(R u127 (R u79 Z1589 79) 127),Z7102,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2787,Z3817⟩,⟨⟨(R (R Z695 u6 6) u30 30),Z5712,(R (R Z695 u6 6) u30 30),(R (R Z695 u6 6) u30 30)⟩,⟨(R u40 Z1938 40),Z7485,(R u40 Z1938 40),(R u40 Z1938 40)⟩,(R u63 Z3025 63),(R (R Z4782 u20 20) u84 84)⟩,⟨⟨Z1025,Z6168,Z1025,Z1025⟩,Z2241,(R u127 Z3248 127),(R Z4983 u76 76)⟩⟩,⟨⟨⟨Z159,(R (R Z5226 u20 20) u84 84),Z159,Z159⟩,⟨Z1392,Z6746,Z1392,Z1392⟩,(R u49 (R u18 Z2548 18) 49),Z3614⟩,⟨⟨Z472,(R (R Z5311 u20 20) u84 84),Z472,Z472⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u106 106),(R Z7160 u116 116),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u106 106),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u106 106)⟩,(R u127 Z2847 127),Z3874⟩,⟨⟨(R u15 Z735 15),(R Z5771 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2027 u104 104),Z7632,(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3094,Z4860⟩,⟨⟨(R u88 Z1159 88),Z6280,(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R (R (R Z2291 u76 76) u106 106) u112 112),(R u63 Z3266 63),(R Z5034 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5248 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1443 u76 76),Z6821,(R Z1443 u76 76),(R Z1443 u76 76)⟩,Z2652,Z3690⟩,⟨⟨(R u15 Z519 15),(R Z5387 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1817 u97 97),Z7334,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u113 Z2940 113),(R (R Z4210 u20 20) u84 84)⟩,⟨⟨(R u15 Z761 15),Z5831,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2086,Z7687,Z2086,Z2086⟩,(R u63 Z3127 63),(R Z4919 u76 76)⟩,⟨⟨Z1239,Z6446,Z1239,Z1239⟩,Z2348,Z3318,(R (R (R Z5066 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u79 Z335 79),(R (R (R Z5270 u20 20) u84 84) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u94 Z1530 94),(R Z6875 u116 116),(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R u113 Z2738 113),Z3762⟩,⟨⟨Z618,Z5560,Z618,Z618⟩,⟨Z1891,Z7429,Z1891,Z1891⟩,Z2989,(R Z4738 u76 76)⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u20 20),(R Z6020 u116 116),(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R u18 (R Z886 u17 17) 18) u20 20)⟩,⟨Z2149,(R Z7816 u116 116),Z2149,Z2149⟩,(R Z3201 u30 30),(R (R Z4938 u76 76) u86 86)⟩,⟨⟨(R u18 Z1290 18),Z6600,(R u18 Z1290 18),(R u18 Z1290 18)⟩,Z2384,Z3437,Z5152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5177 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u18 Z1302 18),(R Z6618 u116 116),(R u18 Z1302 18),(R u18 Z1302 18)⟩,(R u127 (R u79 Z2443 79) 127),Z3456⟩,⟨⟨(R u79 Z346 79),(R (R Z5276 u20 20) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 Z1539 94),(R Z6881 u116 116),(R u94 Z1539 94),(R u94 Z1539 94)⟩,Z2750,Z3769⟩,⟨⟨(R u79 Z646 79),Z5600,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1901,Z7455,Z1901,Z1901⟩,Z3002,(R (R (R Z4768 u20 20) u84 84) u86 86)⟩,⟨⟨Z937,Z6112,Z937,Z937⟩,⟨Z2191,(R Z7840 u116 116),Z2191,Z2191⟩,(R u94 Z3216 94),(R (R Z4946 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5211 u20 20) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1364,Z6688,Z1364,Z1364⟩,(R u113 Z2531 113),Z3536⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5295 u20 20) u84 84) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1629 u30 30),Z7114,(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R Z2801 u86 86),Z3847⟩,⟨⟨(R u70 Z706 70),Z5730,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u70 Z1960 70),(R Z7575 u116 116),(R u70 Z1960 70),(R u70 Z1960 70)⟩,(R u127 Z3051 127),(R Z4796 u86 86)⟩,⟨⟨(R Z1071 u86 86),Z6246,(R Z1071 u86 86),(R Z1071 u86 86)⟩,Z2250,(R u127 Z3253 127),(R Z5010 u76 76)⟩⟩,⟨⟨⟨Z174,(R (R Z5232 u20 20) u84 84),Z174,Z174⟩,⟨Z1398,Z6781,Z1398,Z1398⟩,Z2594,Z3620⟩,⟨⟨Z480,(R Z5364 u86 86),Z480,Z480⟩,⟨Z1789,Z7168,Z1789,Z1789⟩,(R u40 Z2865 40),Z3882⟩,⟨⟨(R u79 Z747 79),Z5793,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u48 (R u40 Z2039 40) 48),Z7662,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,Z3109,Z4880⟩,⟨⟨(R u88 Z1217 88),Z6292,(R u88 Z1217 88),(R u88 Z1217 88)⟩,Z2301,(R u63 Z3271 63),(R Z5045 u76 76)⟩⟩,⟨⟨⟨(R u70 Z282 70),(R (R Z5258 u20 20) u84 84),(R u70 Z282 70),(R u70 Z282 70)⟩,⟨(R Z1470 u30 30),Z6828,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R Z2671 u20 20),Z3708⟩,⟨⟨(R u79 Z556 79),(R Z5396 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u40 Z1835 40),Z7366,(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R u113 Z2955 113),(R (R (R Z4226 u20 20) u84 84) u106 106)⟩,⟨⟨(R u15 Z766 15),(R Z5850 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z7784 u116 116),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,(R u127 Z3153 127),(R (R (R Z4925 u20 20) u76 76) u84 84)⟩,⟨⟨Z1264,Z6474,Z1264,Z1264⟩,Z2355,Z3328,(R Z5074 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5194 u20 20) u84 84) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u94 Z1315 94),Z6654,(R u94 Z1315 94),(R u94 Z1315 94)⟩,(R u48 (R Z2477 u47 47) 48),Z3465⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R (R Z5280 u20 20) u84 84),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨(R u94 (R Z1548 u86 86) 94),Z7070,(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,Z2773,Z3794⟩,⟨⟨(R u79 Z657 79),Z5630,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1920 u97 97),(R Z7465 u116 116),(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R Z3012 u106 106),(R (R Z4774 u20 20) u84 84)⟩,⟨⟨Z961,Z6148,Z961,Z961⟩,⟨Z2224,(R Z7846 u116 116),Z2224,Z2224⟩,(R u94 Z3222 94),(R Z4970 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5216 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1375,(R Z6704 u116 116),Z1375,Z1375⟩,(R u113 Z2538 113),Z3572⟩,⟨⟨(R u65 Z446 65),(R (R Z5300 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z7144,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,(R u63 Z2815 63),Z3860⟩,⟨⟨(R u94 (R u70 Z714 70) 94),Z5758,(R u94 (R u70 Z714 70) 94),(R u94 (R u70 Z714 70) 94)⟩,⟨Z1977,Z7604,Z1977,Z1977⟩,(R u127 Z3062 127),Z4827⟩,⟨⟨(R u18 Z1083 18),Z6262,(R u18 Z1083 18),(R u18 Z1083 18)⟩,(R u48 Z2255 48),(R u127 Z3257 127),(R Z5018 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u76 76) u84 84),(R (R Z5237 u20 20) u84 84),(R (R (R Z193 u66 66) u76 76) u84 84),(R (R (R Z193 u66 66) u76 76) u84 84)⟩,⟨Z1406,Z6789,Z1406,Z1406⟩,(R u49 Z2610 49),Z3647⟩,⟨⟨(R (R Z506 u66 66) u76 76),(R Z5371 u86 86),(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,⟨Z1799,Z7172,Z1799,Z1799⟩,(R u88 Z2889 88),(R (R (R Z4054 u20 20) u76 76) u84 84)⟩,⟨⟨(R u79 Z751 79),Z5815,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u48 (R u40 Z2045 40) 48),Z7676,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,(R Z3118 u116 116),Z4897⟩,⟨⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z6330,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,Z2326,(R u127 Z3291 127),(R (R Z5059 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R u70 (R Z296 u66 66) 70) u86 86),(R (R Z5262 u20 20) u84 84),(R (R u70 (R Z296 u66 66) 70) u86 86),(R (R u70 (R Z296 u66 66) 70) u86 86)⟩,⟨(R u94 Z1480 94),Z6857,(R u94 Z1480 94),(R u94 Z1480 94)⟩,(R u49 Z2706 49),Z3724⟩,⟨⟨Z579,(R Z5411 u86 86),Z579,Z579⟩,⟨(R u98 Z1846 98),Z7390,(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z2965,(R (R Z4246 u20 20) u84 84)⟩,⟨⟨(R u79 Z787 79),Z5966,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2137,(R Z7794 u116 116),Z2137,Z2137⟩,(R u127 Z3164 127),(R (R (R Z4929 u20 20) u76 76) u84 84)⟩,⟨⟨Z1280,Z6572,Z1280,Z1280⟩,(R u48 Z2361 48),Z3357,(R Z5083 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5198 u20 20) u84 84) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u94 Z1321 94),Z6668,(R u94 Z1321 94),(R u94 Z1321 94)⟩,(R u49 Z2518 49),Z3493⟩,⟨⟨(R u70 Z390 70),(R (R (R Z5285 u20 20) u84 84) u106 106),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7079 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2778,Z3810⟩,⟨⟨Z671,Z5708,Z671,Z671⟩,⟨(R u40 Z1926 40),Z7479,(R u40 Z1926 40),(R u40 Z1926 40)⟩,(R Z3016 u106 106),(R (R Z4778 u20 20) u84 84)⟩,⟨⟨(R Z967 u84 84),(R Z6160 u116 116),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2237,(R Z7852 u116 116),Z2237,Z2237⟩,(R u63 Z3237 63),(R Z4976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5223 u20 20) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1388,Z6740,Z1388,Z1388⟩,(R u49 Z2543 49),Z3591⟩,⟨⟨(R u65 Z452 65),(R (R Z5305 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u98 Z1750 98),Z7151,(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R u127 Z2840 127),Z3866⟩,⟨⟨(R u15 Z726 15),Z5766,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2015,Z7626,Z2015,Z2015⟩,Z3086,Z4851⟩,⟨⟨(R Z1154 u24 24),Z6274,(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u48 Z2261 48),(R u127 Z3261 127),(R (R Z5029 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z5244 u20 20) u84 84),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1424,Z6806,Z1424,Z1424⟩,(R u113 Z2635 113),Z3663⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u106 106),(R Z5381 u86 86),(R (R (R Z511 u66 66) u76 76) u106 106),(R (R (R Z511 u66 66) u76 76) u106 106)⟩,⟨(R Z1813 u97 97),Z7302,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u49 Z2920 49),(R (R Z4198 u20 20) u84 84)⟩,⟨⟨(R u79 Z757 79),Z5823,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 Z2053 40),Z7681,(R u40 Z2053 40),(R u40 Z2053 40)⟩,(R Z3122 u116 116),(R Z4911 u76 76)⟩,⟨⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z6430,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,Z2344,(R u127 Z3297 127),(R (R Z5063 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z5267 u20 20) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1499,Z6870,Z1499,Z1499⟩,(R u113 Z2731 113),Z3759⟩,⟨⟨Z587,(R Z5552 u106 106),Z587,Z587⟩,⟨(R (R Z1869 u104 104) u116 116),Z7422,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,Z2980,Z4611⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6008,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2143,(R Z7812 u116 116),Z2143,Z2143⟩,Z3194,(R (R (R Z4934 u20 20) u76 76) u84 84)⟩,⟨⟨Z1286,(R Z6592 u116 116),Z1286,Z1286⟩,Z2367,Z3418,Z5143⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R (R Z5202 u20 20) u84 84) u86 86),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u94 Z1333 94),(R Z6680 u116 116),(R u94 Z1333 94),(R u94 Z1333 94)⟩,(R u113 Z2526 113),Z3500⟩,⟨⟨(R u1 Z414 1),(R (R Z5290 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7106,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2790,Z3823⟩,⟨⟨(R (R Z696 u6 6) u30 30),Z5714,(R (R Z696 u6 6) u30 30),(R (R Z696 u6 6) u30 30)⟩,⟨(R u98 Z1955 98),(R Z7486 u116 116),(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R u63 Z3037 63),(R Z4788 u86 86)⟩,⟨⟨(R Z1046 u17 17),Z6234,(R Z1046 u17 17),(R Z1046 u17 17)⟩,Z2242,(R u127 Z3249 127),(R Z4989 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5227 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1393,Z6747,Z1393,Z1393⟩,(R u49 (R u18 Z2550 18) 49),Z3615⟩,⟨⟨Z473,(R (R Z5312 u20 20) u84 84),Z473,Z473⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u106 106),Z7161,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u106 106),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u106 106)⟩,(R u127 Z2849 127),Z3875⟩,⟨⟨(R u15 Z738 15),(R Z5772 u106 106),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z2028 u104 104),Z7655,(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3096,Z4866⟩,⟨⟨(R u88 Z1161 88),(R Z6282 u116 116),(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R (R Z2293 u76 76) u112 112),(R u63 (R u48 Z3267 48) 63),(R (R Z5037 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5252 u20 20) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1444 u76 76) u84 84),Z6824,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,Z2658,Z3691⟩,⟨⟨(R u15 Z531 15),(R Z5389 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1818,Z7338,Z1818,Z1818⟩,(R u113 Z2943 113),(R (R Z4214 u20 20) u84 84)⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5836,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z2095,Z7770,Z2095,Z2095⟩,(R u63 Z3128 63),(R Z4920 u76 76)⟩,⟨⟨(R Z1259 u17 17),Z6448,(R Z1259 u17 17),(R Z1259 u17 17)⟩,(R u48 Z2349 48),Z3320,(R (R Z5068 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u79 Z340 79),(R (R Z5271 u20 20) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 Z1532 94),Z6876,(R u94 Z1532 94),(R u94 Z1532 94)⟩,(R u113 Z2739 113),Z3763⟩,⟨⟨(R u15 Z621 15),Z5561,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1892,Z7430,Z1892,Z1892⟩,Z2990,(R Z4740 u76 76)⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u20 20),Z6024,(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨Z2152,Z7817,Z2152,Z2152⟩,(R Z3203 u30 30),(R (R Z4941 u76 76) u86 86)⟩,⟨⟨Z1291,Z6608,Z1291,Z1291⟩,(R (R Z2395 u106 106) u112 112),Z3451,(R Z5165 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19617 ok19617)
