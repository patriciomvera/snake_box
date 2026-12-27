import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s22836 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 138549404860456) (lf 90117) (lf 90117)) (node (lf 8929043885775664726162) (lf 1080969471201902632) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116164807) (lf 105014500835364) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302006923448) (lf 127550328438804) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 5301985295) (lf 1116998271643877440) (lf 5301985295) (lf 5301985295)) (node (lf 136902151184565) (lf 918834385179476022) (lf 136902151184565) (lf 136902151184565)) (node (lf 121510666272924) (lf 972882535221231672) (lf 121510666272924) (lf 121510666272924)) (node (lf 8657969217) (lf 1044932977064558628) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361555) (lf 864770297587630096) (lf 10537361555) (lf 10537361555)) (node (lf 963883583311200390) (lf 113256140800078) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121032745) (lf 1098997069152944216) (lf 8121032745) (lf 8121032745)) (node (lf 3522881) (lf 990889780730888242) (lf 3522881) (lf 3522881))) (node (node (lf 29139809902597) (lf 6862999529118679597084) (lf 29139809902597) (lf 29139809902597)) (node (lf 999912930287337614) (lf 1004411577682149384) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880243) (lf 9002920909869565952008) (lf 16577880243) (lf 16577880243)) (node (lf 3506559) (lf 9002920943954426413126) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1597579) (lf 1080971124630487086) (lf 1597579) (lf 1597579)) (node (lf 64325524332597) (lf 1117010363385823272) (lf 64325524332597) (lf 64325524332597)) (node (lf 16711885015) (lf 127556167467044) (lf 16711885015) (lf 16711885015)) (node (lf 9298289549712696230074) (lf 1098976173398310932) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1543675923) (lf 981897981551394894) (lf 1543675923) (lf 1543675923)) (node (lf 33539064504349) (lf 918836585008037946) (lf 33539064504349) (lf 33539064504349)) (node (lf 942181) (lf 891820491177246788) (lf 942181) (lf 942181)) (node (lf 3178765) (lf 990899676335603748) (lf 3178765) (lf 3178765))) (node (node (lf 85837127663781805736280084) (lf 8855247882485865283600) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7047159877) (lf 1135026961187029076) (lf 7047159877) (lf 7047159877)) (node (lf 16040943819) (lf 990866690986311688) (lf 16040943819) (lf 16040943819)) (node (lf 3408215) (lf 7969876246530466807864) (lf 3408215) (lf 3408215))) (node (node (lf 1035927981061849222) (lf 8043645193033766928412) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 630801) (lf 12817956876) (lf 630801) (lf 630801)) (node (lf 136905641320629) (lf 4026826764) (lf 136905641320629) (lf 136905641320629)) (lf 918841536031588368))) (node (node (node (lf 4764803079) (lf 864791194952532022) (lf 4764803079) (lf 4764803079)) (node (lf 1499191) (lf 837768493180338228) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 972882534013272102) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980549853) (lf 909834881834975252) (lf 16980549853) (lf 16980549853))) (node (node (lf 10182981059645083369476) (lf 981902379597906006) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564859) (lf 8855365002464456196160) (lf 1564859) (lf 1564859)) (node (lf 1990819) (lf 1098986074036666436) (lf 1990819) (lf 1990819)) (node (lf 3178789) (lf 882796790993469478) (lf 3178789) (lf 3178789))) (node (node (lf 1319063) (lf 7600977371862391160848) (lf 1319063) (lf 1319063)) (node (lf 120410282221707) (lf 1117024657037197408) (lf 120410282221707) (lf 120410282221707)) (node (lf 1135039063198040268) (lf 972852292208590856) (lf 1135039063198040268) (lf 1135039063198040268)) (node (lf 3162467) (lf 1044942872669356092) (lf 3162467) (lf 3162467))) (node (node (lf 10994736881380117200906) (lf 1134992876326518812) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605092909203) (lf 115455096930316) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130791) (lf 990893079265738764) (lf 16712130791) (lf 16712130791)) (lf 819744752848519196))) (node (node (node (lf 9731907717) (lf 981891933633462330) (lf 9731907717) (lf 9731907717)) (node (lf 1515577) (lf 98962489638964) (lf 1515577) (lf 1515577)) (node (lf 53332555767885) (lf 882810542271004722) (lf 53332555767885) (lf 53332555767885)) (node (lf 2056431) (lf 1098999263142838292) (lf 2056431) (lf 2056431))) (node (node (lf 12416458889) (lf 138551552344160) (lf 12416458889) (lf 12416458889)) (node (lf 614467) (lf 9298276011418640646208) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 1044946177043005514) (lf 7986815079) (lf 7986815079)) (node (lf 3424565) (lf 1098969576328626214) (lf 3424565) (lf 3424565))) (node (node (lf 4362346513) (lf 1080943082923098128) (lf 4362346513) (lf 4362346513)) (node (lf 6241755149) (lf 105012487421960) (lf 6241755149) (lf 6241755149)) (node (lf 1657395039200723048) (lf 8560117987306438590472) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3424633) (lf 7748542345840383574084) (lf 3424633) (lf 3424633))) (node (node (lf 16174817425) (lf 963869282075574312) (lf 16174817425) (lf 16174817425)) (node (lf 51133264076869) (lf 12818284564) (lf 51133264076869) (lf 51133264076869)) (node (lf 136905775554745) (lf 990902974870536204) (lf 136905775554745) (lf 136905775554745)) (lf 1135014318951071772)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837765199141748782) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538930286643) (lf 112156629106728) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798002144061571222) (lf 122607894986788) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615723) (lf 882796790993436692) (lf 8389615723) (lf 8389615723))) (node (node (lf 13892722831) (lf 963882481382768716) (lf 13892722831) (lf 13892722831)) (node (lf 1531963) (lf 100062001266742) (lf 1531963) (lf 1531963)) (node (lf 138553297830044) (lf 1044957721445335096) (lf 138553297830044) (lf 138553297830044)) (node (lf 17249050817) (lf 990893079265738788) (lf 17249050817) (lf 17249050817))) (node (node (lf 12550627475) (lf 79171279978512) (lf 12550627475) (lf 12550627475)) (node (lf 581701) (lf 981897974907617358) (lf 581701) (lf 581701)) (node (lf 1117024664621465828) (lf 1044957723861254236) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3342661) (lf 9002902918560800620594) (lf 3342661) (lf 3342661))) (node (node (lf 88255274414891845003001860) (lf 810733701276532764) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 647245) (lf 945860934235734024) (lf 647245) (lf 647245)) (node (lf 9224480056519836713138) (lf 8117540244724680163336) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 734172510832263184) (lf 8560280150977884684358) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 1089541) (lf 864790095440904244) (lf 1089541) (lf 1089541)) (node (lf 33538661720085) (lf 1117024657037197352) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584825608357357961242) (lf 105014500868134) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227619420) (lf 945857082320945172) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 5570256915) (lf 1117005970372755534) (lf 5570256915) (lf 5570256915)) (node (lf 68723839311925) (lf 1135009369000935482) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925349) (lf 1004413780731969604) (lf 1925349) (lf 1925349)) (node (lf 3326221) (lf 1044943972181000228) (lf 3326221) (lf 3326221))) (node (node (lf 120957017759898) (lf 819734302656217104) (lf 120957017759898) (lf 120957017759898)) (node (lf 729097) (lf 1117024657037197396) (lf 729097) (lf 729097)) (node (lf 1974507) (lf 74770817384456) (lf 1974507) (lf 1974507)) (node (lf 3391835) (lf 7748524324844804292664) (lf 3391835) (lf 3391835))) (node (node (lf 57727112241189) (lf 9298023790048298139676) (lf 57727112241189) (lf 57727112241189)) (node (lf 925793) (lf 122606686879756) (lf 925793) (lf 925793)) (node (lf 136905641205941) (lf 801731996492808204) (lf 136905641205941) (lf 136905641205941)) (lf 981874338628845584))) (node (node (node (lf 11208302727) (lf 107214598209590) (lf 11208302727) (lf 11208302727)) (node (lf 30239992635415) (lf 864790090139303988) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956382669815962) (lf 1044940128051331110) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007735) (lf 1044942872669356052) (lf 1007735) (lf 1007735))) (node (node (lf 1237139) (lf 1135024764781297750) (lf 1237139) (lf 1237139)) (node (lf 70922862567481) (lf 105559559405632) (lf 70922862567481) (lf 70922862567481)) (node (lf 7047258181) (lf 1004418178912763974) (lf 7047258181) (lf 7047258181)) (node (lf 3309861) (lf 7453286337776762372134) (lf 3309861) (lf 3309861))) (node (node (lf 1269911) (lf 7896134284241535614992) (lf 1269911) (lf 1269911)) (node (lf 8634004080183119200394) (lf 12818571284) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449731119) (lf 6789149491433807593480) (lf 7449731119) (lf 7449731119)) (node (lf 3211625) (lf 1098993765584617532) (lf 3211625) (lf 3211625))) (node (node (lf 11142328850567594852366) (lf 9298140883638609985564) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089990970752647314) (lf 122610311200780) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880247) (lf 111055640952844) (lf 16577880247) (lf 16577880247)) (lf 918841536836894748))) (node (node (node (lf 2885787659) (lf 1080971125435793466) (lf 2885787659) (lf 2885787659)) (node (lf 35737953558569) (lf 981883681256456244) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555702301) (lf 972882534818578482) (lf 53332555702301) (lf 53332555702301)) (node (lf 2023615) (lf 91263491948580) (lf 2023615) (lf 2023615))) (node (node (lf 101165808402568) (lf 1135043456478969976) (lf 101165808402568) (lf 101165808402568)) (node (lf 1663171) (lf 981896874993287244) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 972892974609006674) (lf 15638257863) (lf 15638257863)) (node (lf 3211577) (lf 8560172046994641551398) (lf 3211577) (lf 3211577))) (node (node (lf 10805813393) (lf 9298239956233342550032) (lf 10805813393) (lf 10805813393)) (node (lf 14832738507) (lf 122604673597448) (lf 14832738507) (lf 14832738507)) (node (lf 17248952553) (lf 990866690986704904) (lf 17248952553) (lf 17248952553)) (node (lf 3187075) (lf 9002920942854914785348) (lf 3187075) (lf 3187075))) (node (node (lf 92484965266054652776169490) (lf 837769590141796392) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327403610133) (lf 107758515421204) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303956283577) (lf 990910671452045324) (lf 141303956283577) (lf 141303956283577)) (lf 107214866432040)))) (node (node (node (node (lf 1335429) (lf 95668451049518) (lf 1335429) (lf 1335429)) (node (lf 33538661834789) (lf 113256140750888) (lf 33538661834789) (lf 33538661834789)) (node (lf 5973401685) (lf 107758515421220) (lf 5973401685) (lf 5973401685)) (node (lf 16980599027) (lf 1098969576328445972) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892706439) (lf 112163273048140) (lf 13892706439) (lf 13892706439)) (node (lf 138001260109979) (lf 981884780768084022) (lf 138001260109979) (lf 138001260109979)) (node (lf 778327) (lf 122608834625596) (lf 778327) (lf 778327)) (node (lf 1157563659344281792) (lf 111055640952868) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 14698373275) (lf 783705506442493968) (lf 14698373275) (lf 14698373275)) (node (lf 729159) (lf 9150666037728258162766) (lf 729159) (lf 729159)) (node (lf 136355549880550) (lf 1099005860212703327) (lf 136355549880550) (lf 136355549880550)) (node (lf 3293515) (lf 9003056040948131495986) (lf 3293515) (lf 3293515))) (node (node (lf 25841275035655) (lf 819740899725983772) (lf 25841275035655) (lf 25841275035655)) (node (lf 794703) (lf 1004421473286946824) (lf 794703) (lf 794703)) (node (lf 68727597867061) (lf 9003001974662858768392) (lf 68727597867061) (lf 68727597867061)) (node (lf 783715955024183312) (lf 8117540285406610391122) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 2483134469) (lf 963877534721294388) (lf 2483134469) (lf 2483134469)) (node (lf 93091568025198314593222676) (lf 95663954755630) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 138003542139091) (lf 1004403883113906214) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020088513050675216444) (lf 1098979471933243412) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12013756563) (lf 119859854393428) (lf 12013756563) (lf 12013756563)) (node (lf 11658900736126696767540) (lf 1135009369001033786) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1925351) (lf 972885278027612228) (lf 1925351) (lf 1925351)) (node (lf 3293461) (lf 1098993765584617508) (lf 3293461) (lf 3293461))) (node (node (lf 270359) (lf 837748701165731856) (lf 270359) (lf 270359)) (node (lf 50033081294923) (lf 8855419057754612645974) (lf 50033081294923) (lf 50033081294923)) (node (lf 16980517093) (lf 990866690986377224) (lf 16980517093) (lf 16980517093)) (node (lf 3277149) (lf 9002956965054864048184) (lf 3277149) (lf 3277149))) (node (node (lf 31338833158153) (lf 9298077833243826683932) (lf 31338833158153) (lf 31338833158153)) (node (lf 12396716473472877428752) (lf 12818284556) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 1117027414004498612) (lf 909818389160312844) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 1080971122617221136))) (node (node (node (lf 11208417415) (lf 1080971125167358006) (lf 11208417415) (lf 11208417415)) (node (lf 101717107957927) (lf 918833285667848244) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 122608834625578) (lf 68725987057755) (lf 68725987057755)) (node (lf 909407) (lf 972892974139195412) (lf 909407) (lf 909407))) (node (node (lf 12282159251) (lf 1080983770423492698) (lf 12282159251) (lf 12282159251)) (node (lf 11806492703664705601568) (lf 963875879816708160) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6778560549) (lf 1044943978019749958) (lf 6778560549) (lf 6778560549)) (node (lf 3260715) (lf 8117396146029278461990) (lf 3260715) (lf 3260715))) (node (node (lf 1237135) (lf 9298086833846011674640) (lf 1237135) (lf 1237135)) (node (lf 5167996997) (lf 107764958093380) (lf 5167996997) (lf 5167996997)) (node (lf 16175194287) (lf 7969741112153366380552) (lf 16175194287) (lf 16175194287)) (node (lf 3482023) (lf 1044956066809086012) (lf 3482023) (lf 3482023))) (node (node (lf 1071961176664227982) (lf 9298239962830412316700) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610195) (lf 134153237331980) (lf 64327403610195) (lf 64327403610195)) (node (lf 9150697582724241866934) (lf 891820483057057804) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 963859940924637212))) (node (node (node (lf 13624369291) (lf 918841539252813888) (lf 13624369291) (lf 13624369291)) (node (lf 66524816023605) (lf 1135006070466150452) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718556701) (lf 1044957721042681906) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067577) (lf 990883183660941348) (lf 8658067577) (lf 8658067577))) (node (node (lf 972878685320429704) (lf 7084252365015470014480) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 97926681115943859833552900) (lf 1135019264605585484) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781959) (lf 1044950569250971730) (lf 16577781959) (lf 16577781959)) (node (lf 3522875) (lf 9002956955159259398182) (lf 3522875) (lf 3522875))) (node (node (lf 12953329809) (lf 85767544438812) (lf 12953329809) (lf 12953329809)) (node (lf 5302214727) (lf 860285394489851912) (lf 5302214727) (lf 5302214727)) (node (lf 7852679251) (lf 7748515291257270468616) (lf 7852679251) (lf 7852679251)) (node (lf 3416479) (lf 9002956971651933814852) (lf 3416479) (lf 3416479))) (node (node (lf 102816619602099) (lf 100062001020968) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327135043605) (lf 118760074313748) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303956185305) (lf 97859890610196) (lf 141303956185305) (lf 141303956185305)) (lf 113262784528424)))) (node (node (node (node (lf 1335431) (lf 981891932828155950) (lf 1335431) (lf 1335431)) (node (lf 64324987412517) (lf 131948912214056) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510288981) (lf 115461539381284) (lf 6510288981) (lf 6510288981)) (node (lf 16846315739) (lf 882803388063301652) (lf 16846315739) (lf 16846315739))) (node (node (lf 1140957193) (lf 1135019267223158860) (lf 1140957193) (lf 1140957193)) (node (lf 137451705688218) (lf 864793389479493690) (lf 137451705688218) (lf 137451705688218)) (node (lf 1827023) (lf 120952655151164) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 134148203708452) (lf 3285391) (lf 3285391))) (node (node (lf 33537050976269) (lf 7527082309176361648144) (lf 33537050976269) (lf 33537050976269)) (node (lf 7047012361) (lf 1080981565829988436) (lf 7047012361) (lf 7047012361)) (node (lf 7181262891) (lf 747672307484426248) (lf 7181262891) (lf 7181262891)) (node (lf 3195219) (lf 1098979471933276216) (lf 3195219) (lf 3195219))) (node (node (lf 127005875364007) (lf 8855274910680699322396) (lf 127005875364007) (lf 127005875364007)) (node (lf 6510206993) (lf 1044909887320743944) (lf 6510206993) (lf 6510206993)) (node (lf 112434676557187077582389300) (lf 4026695692) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 837759150552727568) (lf 8560280160873489334360) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 4630814725) (lf 1080962877555081268) (lf 4630814725) (lf 4630814725)) (node (lf 134152768102578) (lf 819754093865517108) (lf 134152768102578) (lf 134152768102578)) (node (lf 138003542139035) (lf 1004410480183771174) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599005) (lf 120952453562388) (lf 16980599005) (lf 16980599005))) (node (node (lf 29139004465157) (lf 131954482479188) (lf 29139004465157) (lf 29139004465157)) (node (lf 516155) (lf 918839883542921280) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 1004423676336767044) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 1044956066809085988) (lf 3490077) (lf 3490077))) (node (node (lf 778267) (lf 864770298930003984) (lf 778267) (lf 778267)) (node (lf 120410416455883) (lf 1080983764853325914) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974477) (lf 828737101985251336) (lf 1974477) (lf 1974477)) (node (lf 3440993) (lf 891820483057057852) (lf 3440993) (lf 3440993))) (node (node (lf 32438747488267) (lf 981870486714220572) (lf 32438747488267) (lf 32438747488267)) (node (lf 102157552558725185994768402) (lf 122608834625548) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147479) (lf 101159096745996) (lf 8121147479) (lf 8121147479)) (lf 89620666974236))) (node (node (node (lf 1122313) (lf 918836589504331834) (lf 1122313) (lf 1122313)) (node (lf 7010591510958326464662) (lf 9298077846437966217268) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398294557) (lf 860288695843356722) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105583) (lf 990910671452045332) (lf 2105583) (lf 2105583))) (node (node (lf 14429905047) (lf 131954482479200) (lf 14429905047) (lf 14429905047)) (node (lf 1153027620231119008) (lf 1116998268757999680) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 2007269) (lf 1098987168514957382) (lf 2007269) (lf 2007269)) (node (lf 3522863) (lf 909818389160493094) (lf 3522863) (lf 3522863))) (node (node (lf 8191210140627507527822) (lf 8043744265628499492880) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 42336231399437) (lf 127556167467103) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 1044909887320309768) (lf 16040911023) (lf 16040911023)) (node (lf 3309941) (lf 7969885260326791331908) (lf 3309941) (lf 3309941))) (node (node (lf 16174669969) (lf 864790088797028392) (lf 16174669969) (lf 16174669969)) (node (lf 51132995624981) (lf 105014500835348) (lf 51132995624981) (lf 51132995624981)) (node (lf 113643749955258445950943288) (lf 1044942872669356044) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 107212853477404))) (node (node (node (lf 81000833945388945089052676) (lf 105564055797824) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416639157) (lf 864791189650931766) (lf 12416639157) (lf 12416639157)) (node (lf 121510733389981) (lf 1004410481391730744) (lf 121510733389981) (lf 121510733389981)) (node (lf 8658034801) (lf 882803388063301668) (lf 8658034801) (lf 8658034801))) (node (node (lf 1946378251) (lf 8855139796094808195088) (lf 1946378251) (lf 1946378251)) (node (lf 1026932878448541828) (lf 1080976068271931468) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 990910678095855704) (lf 1908841) (lf 1908841)) (node (lf 3408193) (lf 1044942872669356074) (lf 3408193) (lf 3408193))) (node (node (lf 352291) (lf 6641611578635998052380) (lf 352291) (lf 352291)) (node (lf 113813078204559) (lf 882780300131205128) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846332147) (lf 7748524298456525225992) (lf 16846332147) (lf 16846332147)) (node (lf 3359103) (lf 8560280149878373056580) (lf 3359103) (lf 3359103))) (node (node (lf 102816619585683) (lf 1080966172666970152) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441748167) (lf 127550328922132) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812360920) (lf 108856349065236) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 13087014952))))) (node (node (node (node (node (lf 155653) (lf 138551552344104) (lf 155653) (lf 155653)) (node (lf 8929061900174174208146) (lf 1116998268757737512) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 118211661586583) (lf 105015306240036) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854496202495295672) (lf 134148203511828) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 9731956875) (lf 1135012670153392192) (lf 9731956875) (lf 9731956875)) (node (lf 16711622837) (lf 918834385984782390) (lf 16711622837) (lf 16711622837)) (node (lf 138553297944732) (lf 1004421476508172344) (lf 138553297944732) (lf 138553297944732)) (node (lf 8657838145) (lf 1098976173398310948) (lf 8657838145) (lf 8657838145))) (node (node (lf 10537361547) (lf 918813493921382416) (lf 10537361547) (lf 10537361547)) (node (lf 1035941177349128326) (lf 1135020364117213262) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108807751488355205487820840) (lf 1098997064119607384) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3547567) (lf 1044932977064640562) (lf 3547567) (lf 3547567))) (node (node (lf 10773132748219717271556) (lf 7084360458003596869660) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1071978770998050958) (lf 909832137216704520) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315731) (lf 8117513223126915891208) (lf 16846315731) (lf 16846315731)) (node (lf 3539327) (lf 8560235114981610897478) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1335443) (lf 1116988376039227438) (lf 1335443) (lf 1335443)) (node (lf 31339638464533) (lf 119853210615848) (lf 31339638464533) (lf 31339638464533)) (node (lf 16644776150) (lf 127558314950692) (lf 16644776150) (lf 16644776150)) (node (lf 2072701) (lf 101159096746004) (lf 2072701) (lf 2072701))) (node (node (lf 3422724115) (lf 113260637192270) (lf 3422724115) (lf 3422724115)) (node (lf 68723570860085) (lf 927843784262795322) (lf 68723570860085) (lf 68723570860085)) (node (lf 942187) (lf 891820484734795844) (lf 942187) (lf 942187)) (node (lf 3244301) (lf 1044942872669356068) (lf 3244301) (lf 3244301))) (node (node (lf 85837127663781805736280076) (lf 9150395787665754980368) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5973254153) (lf 131948912312404) (lf 5973254153) (lf 5973254153)) (node (lf 16846250187) (lf 1044909887320064008) (lf 16846250187) (lf 16846250187)) (node (lf 3424599) (lf 8117450199120411656248) (lf 3424599) (lf 3424599))) (node (node (lf 8486322024707295297670) (lf 864776896805077020) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7584096333) (lf 6375505932) (lf 7584096333) (lf 7584096333)) (node (lf 139104664576181) (lf 107756703219724) (lf 139104664576181) (lf 139104664576181)) (lf 927848735286345744))) (node (node (node (lf 4765048839) (lf 918834390481076278) (lf 4765048839) (lf 4765048839)) (node (lf 31339772796967) (lf 8855274923874838855732) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 1004421475300212774) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606975708) (lf 945863679390810132) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 83418980840616371454885892) (lf 117658683703382) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564855) (lf 9298086860234290741312) (lf 1564855) (lf 1564855)) (node (lf 8929278100447367282850) (lf 1098986069003329604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195173) (lf 909818389160345638) (lf 3195173) (lf 3195173))) (node (node (lf 1319055) (lf 918813494458548240) (lf 1319055) (lf 1319055)) (node (lf 129207314800843) (lf 1135039055815114848) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211023) (lf 990866690986508296) (lf 7584211023) (lf 7584211023)) (node (lf 3228003) (lf 1098986069003108412) (lf 3228003) (lf 3228003))) (node (node (lf 1433647) (lf 963856088607408156) (lf 1433647) (lf 1433647)) (node (lf 1089990970954113218) (lf 118760074313740) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130775) (lf 1044936275599491084) (lf 16712130775) (lf 16712130775)) (lf 837759151358033948))) (node (node (node (lf 79174032212100) (lf 102265520914490) (lf 79174032212100) (lf 79174032212100)) (node (lf 35737953558581) (lf 1080962874132299828) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725987057749) (lf 882803389875388466) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056383) (lf 1099005860212703252) (lf 2056383) (lf 2056383))) (node (node (lf 14563942537) (lf 1117024662070427760) (lf 14563942537) (lf 14563942537)) (node (lf 680003) (lf 927853679867445324) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 1044946171204460618) (lf 7047274535) (lf 7047274535)) (node (lf 3359031) (lf 7305793449980110340134) (lf 3359031) (lf 3359031))) (node (node (lf 6509830161) (lf 1116971880478933008) (lf 6509830161) (lf 6509830161)) (node (lf 51132458639373) (lf 74773166194696) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194345) (lf 882780298319200264) (lf 16175194345) (lf 16175194345)) (node (lf 3449251) (lf 7969903274725300846660) (lf 3449251) (lf 3449251))) (node (node (lf 131954281660560) (lf 98962489376808) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327672078421) (lf 6375833620) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905775456473) (lf 1044946171204288524) (lf 136905775456473) (lf 136905775456473)) (lf 95668450738216)))) (node (node (node (node (lf 1106053) (lf 864786796906020910) (lf 1106053) (lf 1106053)) (node (lf 31339638579237) (lf 1080976068271767592) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002144061472918) (lf 12818284580) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615707) (lf 945847186716147732) (lf 8389615707) (lf 8389615707))) (node (node (lf 11745222795) (lf 963882483530252364) (lf 11745222795) (lf 11745222795)) (node (lf 33539064487979) (lf 1116992771199762486) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826911) (lf 107764957872188) (lf 1826911) (lf 1826911)) (node (lf 17249018097) (lf 1044936275599491108) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698111123) (lf 1080943082922639376) (lf 14698111123) (lf 14698111123)) (node (lf 5973270597) (lf 1080977167783559246) (lf 5973270597) (lf 5973270597)) (node (lf 1117024664621465828) (lf 1098999263142862940) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162443) (lf 8117540267814424346674) (lf 3162443) (lf 3162443))) (node (node (lf 10773348927598900822020) (lf 8855247889082935050268) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6510207053) (lf 945830694914506760) (lf 6510207053) (lf 6510207053)) (node (lf 2007157) (lf 8560262102494514708488) (lf 2007157) (lf 2007157)) (node (lf 878287698908119056) (lf 9003056051943247773766) (lf 878287698908119056) (lf 878287698908119056)))) (node (node (node (lf 1409359877) (lf 918833290969448500) (lf 1409359877) (lf 1409359877)) (node (lf 64325524299813) (lf 1135043453861691432) (lf 64325524299813) (lf 64325524299813)) (node (lf 104576584825608357357895706) (lf 860285396503117862) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025499227619388) (lf 972878680487821332) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 5570453523) (lf 1135020368882270286) (lf 5570453523) (lf 5570453523)) (node (lf 68723839311901) (lf 963872581281824826) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990885) (lf 945863686705791044) (lf 1990885) (lf 1990885)) (node (lf 3178773) (lf 1098987168514752548) (lf 3178773) (lf 3178773))) (node (node (lf 120957017759898) (lf 819734303461523472) (lf 120957017759898) (lf 120957017759898)) (node (lf 860169) (lf 1135039055815114836) (lf 860169) (lf 860169)) (node (lf 16980467917) (lf 882780298318872584) (lf 16980467917) (lf 16980467917)) (node (lf 3490139) (lf 7969885253729721565240) (lf 3490139) (lf 3490139))) (node (node (lf 31338833174537) (lf 918820091528314908) (lf 31338833174537) (lf 31338833174537)) (node (lf 794641) (lf 12818137100) (lf 794641) (lf 794641)) (node (lf 1135043461982863588) (lf 828753594659684364) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 981891930814890000))) (node (node (node (lf 13355786375) (lf 981884785264377910) (lf 13355786375) (lf 13355786375)) (node (lf 65424633258023) (lf 864790090944610356) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810525) (lf 1044926379995160614) (lf 1810525) (lf 1810525)) (node (lf 1007727) (lf 1098986069003108372) (lf 1007727) (lf 1007727))) (node (node (lf 1237127) (lf 1135024766928781398) (lf 1237127) (lf 1237127)) (node (lf 11806208975238779568160) (lf 1080969471202066496) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047258149) (lf 972886377539240006) (lf 7047258149) (lf 7047258149)) (node (lf 3326245) (lf 828753594928267302) (lf 3326245) (lf 3326245))) (node (node (lf 1269903) (lf 927820694518611984) (lf 1269903) (lf 1269903)) (node (lf 8634058123378647646346) (lf 12818571306) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194347) (lf 747672308961034248) (lf 16175194347) (lf 16175194347)) (node (lf 3285391) (lf 990910671452045372) (lf 3285391) (lf 3285391))) (node (node (lf 11142328850567594819598) (lf 1080949679992864796) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8929206034056095482002) (lf 127556167467020) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 120952453562380) (lf 16577781975) (lf 16577781975)) (lf 927848736091652124))) (node (node (node (lf 5033271307) (lf 1135009371618508858) (lf 5033271307) (lf 5033271307)) (node (lf 66524816023607) (lf 9298140896832749518900) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057693) (lf 1004423675128807474) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958111) (lf 882796790993436708) (lf 1958111) (lf 1958111))) (node (node (lf 118757994446984) (lf 1135043458626453624) (lf 118757994446984) (lf 118757994446984)) (node (lf 1728707) (lf 112156629172300) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 990907373118521426) (lf 15638257831) (lf 15638257831)) (node (lf 3359035) (lf 9002893904764476096550) (lf 3359035) (lf 3359035))) (node (node (lf 12953329821) (lf 810733698323644444) (lf 12953329821) (lf 12953329821)) (node (lf 14832738501) (lf 860278797419986952) (lf 14832738501) (lf 14832738501)) (node (lf 1974505) (lf 1044909887320457224) (lf 1974505) (lf 1974505)) (node (lf 3219847) (lf 7969939303522319876164) (lf 3219847) (lf 3219847))) (node (node (lf 92487031319406406334308386) (lf 864791188308672552) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 64327672045637) (lf 108858027065364) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641238745) (lf 1044953867785797644) (lf 136905641238745) (lf 136905641238745)) (lf 105564055535656)))) (node (node (node (node (lf 1597573) (lf 107214061338670) (lf 1597573) (lf 1597573)) (node (lf 33538661834773) (lf 1080977167783411752) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510288983) (lf 122608700391460) (lf 6510288983) (lf 6510288983)) (node (lf 16980599019) (lf 101158828195860) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892968591) (lf 1080976071694614604) (lf 13892968591) (lf 13892968591)) (node (lf 104466155454618) (lf 1116992771199860790) (lf 104466155454618) (lf 104466155454618)) (node (lf 778319) (lf 115461539381308) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 118753161871396) (lf 3162371) (lf 3162371))) (node (node (lf 8043618171440365453450) (lf 6715425569931664982032) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 860231) (lf 9298239990318203011150) (lf 860231) (lf 860231)) (node (lf 136355549880548) (lf 1099005867393450088) (lf 136355549880548) (lf 136355549880548)) (node (lf 3342667) (lf 882806686598266936) (lf 3342667) (lf 3342667))) (node (node (lf 56628003282983) (lf 7084387479601361141788) (lf 56628003282983) (lf 56628003282983)) (node (lf 925775) (lf 990866691188293640) (lf 925775) (lf 925775)) (node (lf 66528305913909) (lf 9003056017858387312648) (lf 66528305913909) (lf 66528305913909)) (node (lf 878297594512916496) (lf 9002984000946279481426) (lf 878297594512916496) (lf 878297594512916496)))) (node (node (node (lf 4630618117) (lf 981891933230809140) (lf 4630618117) (lf 4630618117)) (node (lf 134702591025331) (lf 981880382721572910) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510733439131) (lf 105014501015590) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025498824769596) (lf 107756703416340) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 14161240211) (lf 10939531348) (lf 14161240211) (lf 14161240211)) (node (lf 11658900734477227950108) (lf 9298239979323086733370) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1990887) (lf 1004421477313478724) (lf 1990887) (lf 1990887)) (node (lf 3326229) (lf 990910671452045348) (lf 3326229) (lf 3326229))) (node (node (lf 778273) (lf 837748701971038224) (lf 778273) (lf 778273)) (node (lf 99739700883462732043010058) (lf 1080981565830070358) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974501) (lf 1044909887320129544) (lf 1974501) (lf 1974501)) (node (lf 3318163) (lf 8560262128882793775160) (lf 3318163) (lf 3318163))) (node (node (lf 57728185999397) (lf 927827291588378652) (lf 57728185999397) (lf 57728185999397)) (node (lf 1728595) (lf 107764957872140) (lf 1728595) (lf 1728595)) (node (lf 1135041812513980596) (lf 990883183660941324) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 1116999919636250640))) (node (node (node (lf 13355901063) (lf 1116992774085738550) (lf 13355901063) (lf 13355901063)) (node (lf 135802102669491) (lf 8043699249423435006004) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555816989) (lf 118760074313770) (lf 53332555816989) (lf 53332555816989)) (node (lf 115457138689183988937637950) (lf 990907372917112852) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429642899) (lf 1135026963804553306) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705568800) (lf 9150548936441364922432) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1908965) (lf 1044943972181205062) (lf 1908965) (lf 1908965)) (node (lf 3309867) (lf 8560118003799113007142) (lf 3309867) (lf 3309867))) (node (node (lf 1564823) (lf 963849490866536464) (lf 1564823) (lf 1564823)) (node (lf 6241755211) (lf 115461539487826) (lf 6241755211) (lf 6241755211)) (node (lf 16040943823) (lf 8117315064743311228936) (lf 16040943823) (lf 16040943823)) (node (lf 3539313) (lf 1098999263142838332) (lf 3539313) (lf 3539313))) (node (node (lf 1581231) (lf 9298275991627431346204) (lf 1581231) (lf 1581231)) (node (lf 48933972369429) (lf 134148203995148) (lf 48933972369429) (lf 48933972369429)) (node (lf 2039929) (lf 909834881834975244) (lf 2039929) (lf 2039929)) (lf 981874339434151964))) (node (node (node (lf 111061010333835) (lf 927847087293972544) (lf 111061010333835) (lf 111061010333835)) (node (lf 66524279119913) (lf 9150666023434607001652) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718491165) (lf 122607895019576) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067569) (lf 1044926379994693668) (lf 8658067569) (lf 8658067569))) (node (node (lf 118759605141640) (lf 702640712344371216) (lf 118759605141640) (lf 118759605141640)) (node (lf 125358017388738) (lf 963882476886474828) (lf 125358017388738) (lf 125358017388738)) (node (lf 16577781927) (lf 1044957723190165586) (lf 16577781927) (lf 16577781927)) (node (lf 3277117) (lf 8117540261217354580006) (lf 3277117) (lf 3277117))) (node (node (lf 1335331) (lf 85768349745180) (lf 1335331) (lf 1335331)) (node (lf 7449731147) (lf 105012487749640) (lf 7449731147) (lf 7449731147)) (node (lf 7852679219) (lf 7969876220142187741192) (lf 7852679219) (lf 7852679219)) (node (lf 3441021) (lf 8117540277710028996676) (lf 3441021) (lf 3441021))) (node (node (lf 133602945179827) (lf 1080963973643681832) (lf 133602945179827) (lf 133602945179827)) (node (lf 48934106587207) (lf 120952655151124) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956185273) (lf 101158828146708) (lf 141303956185273) (lf 141303956185273)) (lf 10939433000)))) (node (node (node (node (lf 1597575) (lf 95668451147822) (lf 1597575) (lf 1597575)) (node (lf 64324987412501) (lf 136347495596072) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526963769429) (lf 118760074313764) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846315707) (lf 891810587452260372) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731956873) (lf 1135019269370642508) (lf 9731956873) (lf 9731956873)) (node (lf 35738222026805) (lf 8855301948771138011194) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510321753) (lf 127556167467068) (lf 6510321753) (lf 6510321753)) (node (lf 3293443) (lf 891820483057057828) (lf 3293443) (lf 3293443))) (node (node (lf 51129237020685) (lf 7600869285471334072336) (lf 51129237020685) (lf 51129237020685)) (node (lf 729157) (lf 1117010363385823316) (lf 729157) (lf 729157)) (node (lf 1958123) (lf 74770817318920) (lf 1958123) (lf 1958123)) (node (lf 3227987) (lf 7305793459875714990136) (lf 3227987) (lf 3227987))) (node (node (lf 819750800901554310) (lf 9150422815860589019164) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7583948817) (lf 1098983321566609416) (lf 7583948817) (lf 7583948817)) (node (lf 112434528969722038816768052) (lf 107756703088652) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 878304191582781456) (lf 9003002018643323879512) (lf 878304191582781456) (lf 878304191582781456)))) (node (node (node (lf 13221568645) (lf 1135006073083625524) (lf 13221568645) (lf 13221568645)) (node (lf 134152768102578) (lf 7084387492795500675124) (lf 134152768102578) (lf 134152768102578)) (node (lf 138003407855819) (lf 1004411579695415334) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050869) (lf 127550328635412) (lf 17249050869) (lf 17249050869))) (node (node (lf 46732801187861) (lf 136352529055828) (lf 46732801187861) (lf 46732801187861)) (node (lf 516151) (lf 9150503900445091135552) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 1044942878508122180) (lf 1925315) (lf 1925315)) (node (lf 3522845) (lf 1098999263142838308) (lf 3522845) (lf 3522845))) (node (node (lf 778263) (lf 8855301925681393827856) (lf 778263) (lf 778263)) (node (lf 129206509478091) (lf 1117012562409160794) (lf 129206509478091) (lf 129206509478091)) (node (lf 2072805) (lf 74770817515528) (lf 2072805) (lf 2072805)) (node (lf 3490145) (lf 909834881834975292) (lf 3490145) (lf 3490145))) (node (node (lf 58827831894059) (lf 85768350105628) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438020455122562727954) (lf 111063492804620) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147447) (lf 882806686598234124) (lf 8121147447) (lf 8121147447)) (lf 107212853018652))) (node (node (node (lf 2751602697) (lf 918841538850160698) (lf 2751602697) (lf 2751602697)) (node (lf 9076653869361651925142) (lf 927840484922605620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605901) (lf 105015306321970) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105567) (lf 1044953867785797652) (lf 2105567) (lf 2105567))) (node (node (lf 12416376969) (lf 136350381572192) (lf 12416376969) (lf 12416376969)) (node (lf 1597507) (lf 1135012667535917120) (lf 1597507) (lf 1597507)) (node (lf 1876165) (lf 1099000917913403462) (lf 1876165) (lf 1876165)) (node (lf 3162419) (lf 972868784883204134) (lf 3162419) (lf 3162419))) (node (node (lf 2214830097) (lf 963849491537641488) (lf 2214830097) (lf 2214830097)) (node (lf 51132458688525) (lf 105012487356424) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040714415) (lf 7231952413996934955016) (lf 16040714415) (lf 16040714415)) (node (lf 3252619) (lf 8117459212916736180292) (lf 3252619) (lf 3252619))) (node (node (lf 1581201) (lf 918833285130780712) (lf 1581201) (lf 1581201)) (node (lf 64327135158341) (lf 105015306240020) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445950812216) (lf 1098986069003108364) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1080953531236483100))) (node (node (node (lf 9887797105876965343236) (lf 107215269396544) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12953526455) (lf 864791190456238134) (lf 12953526455) (lf 12953526455)) (node (lf 139103053766813) (lf 891817741928415288) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034785) (lf 891810587452260388) (lf 8658034785) (lf 8658034785))) (node (node (lf 3959660571) (lf 9297861653864642740240) (lf 3959660571) (lf 3959660571)) (node (lf 127008023109831) (lf 1117004865827766348) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121098345) (lf 1004423677678944344) (lf 8121098345) (lf 8121098345)) (node (lf 3440961) (lf 990910671452045354) (lf 3440961) (lf 3440961))) (node (node (lf 417827) (lf 6862972507520915324956) (lf 417827) (lf 417827)) (node (lf 131405532717199) (lf 1004410478170505224) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662547) (lf 7969885227341442498568) (lf 16443662547) (lf 16443662547)) (node (lf 3383707) (lf 9003002007648207601732) (lf 3383707) (lf 3383707))) (node (node (lf 133602945163411) (lf 918839882200645672) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804250415315) (lf 127558314950676) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302812360888) (lf 115454224138260) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 131952334995496))))) (node (node (node (node (node (lf 155659) (lf 810743601377476654) (lf 155659) (lf 155659)) (node (lf 8929061901273685835922) (lf 927853678659469352) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061571270) (lf 122607492284452) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056315) (lf 828753594659684372) (lf 2056315) (lf 2056315))) (node (node (lf 9731956871) (lf 927853686511222860) (lf 9731956871) (lf 9731956871)) (node (lf 16711688377) (lf 9150503894947532996662) (lf 16711688377) (lf 16711688377)) (node (lf 1135028616763637916) (lf 1044940129259290680) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 17249050873) (lf 101159096746020) (lf 17249050873) (lf 17249050873))) (node (node (lf 12550643867) (lf 927820693310341136) (lf 12550643867) (lf 12550643867)) (node (lf 1035945575395639430) (lf 963883576398102606) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803303) (lf 1044956072647655516) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260741) (lf 1098976173398392882) (lf 3260741) (lf 3260741))) (node (node (lf 10773348927599102173218) (lf 7527082315773431414812) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1071978770998018190) (lf 909801897895477256) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315699) (lf 8560235080896750436360) (lf 16846315699) (lf 16846315699)) (node (lf 102265520676922) (lf 9002956972751445442630) (lf 102265520676922) (lf 102265520676922)))) (node (node (node (lf 1597587) (lf 1135002774548742190) (lf 1597587) (lf 1597587)) (node (lf 64325255864357) (lf 131948912312360) (lf 64325255864357) (lf 64325255864357)) (node (lf 1794139) (lf 134153237332004) (lf 1794139) (lf 1794139)) (node (lf 70926889558077) (lf 882806686598234132) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 5570207763) (lf 113262784675918) (lf 5570207763) (lf 5570207763)) (node (lf 68723570860061) (lf 102261024522298) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 1004411581708681284) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260685) (lf 1098986069003108388) (lf 3260685) (lf 3260685))) (node (node (lf 10738704538) (lf 9297969740255699828752) (lf 10738704538) (lf 10738704538)) (node (lf 7046995977) (lf 136347495694420) (lf 7046995977) (lf 7046995977)) (node (lf 16980517099) (lf 74769206771720) (lf 16980517099) (lf 16980517099)) (node (lf 3490135) (lf 8560172056890246201400) (lf 3490135) (lf 3490135))) (node (node (lf 31338833174565) (lf 8855301932278463594524) (lf 31338833174565) (lf 31338833174565)) (node (lf 6510190609) (lf 12818087948) (lf 6510190609) (lf 6510190609)) (node (lf 139104933028069) (lf 127550328438796) (lf 139104933028069) (lf 139104933028069)) (lf 107212048072720))) (node (node (node (lf 9597689991) (lf 918841538581725238) (lf 9597689991) (lf 9597689991)) (node (lf 31339772698647) (lf 9297996781644673400884) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029675162) (lf 990896932522786854) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 972885277557686292) (lf 1056891) (lf 1056891))) (node (node (lf 10182981059645553156100) (lf 117660831187030) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1564847) (lf 963875879145603136) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 909835989198389318) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 990883183660974118) (lf 3227941) (lf 3227941))) (node (node (lf 1564833) (lf 918813495263854608) (lf 1564833) (lf 1564833)) (node (lf 8634058124478226456770) (lf 105012488036360) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584210991) (lf 1044909887320260616) (lf 7584210991) (lf 7584210991)) (node (lf 3309923) (lf 1044943972181000252) (lf 3309923) (lf 3309923))) (node (node (lf 25841409253391) (lf 981870487116922908) (lf 25841409253391) (lf 25841409253391)) (node (lf 981902380672499858) (lf 120959097602060) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130743) (lf 1098979471933243404) (lf 16712130743) (lf 16712130743)) (lf 864780749122306076))) (node (node (node (lf 1138699) (lf 107214866743354) (lf 1138699) (lf 1138699)) (node (lf 31339772813353) (lf 1135006070466052148) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332555767837) (lf 891817741525762098) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023663) (lf 91262283989028) (lf 2023663) (lf 2023663))) (node (node (lf 14564139169) (lf 1135039058432458864) (lf 14564139169) (lf 14564139169)) (node (lf 1614019) (lf 8855365009061525962828) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 1044957722653294666) (lf 16040927463) (lf 16040927463)) (node (lf 3424567) (lf 7748515307749944885286) (lf 3424567) (lf 3424567))) (node (node (lf 6510092321) (lf 1134986279256850448) (lf 6510092321) (lf 6510092321)) (node (lf 121509793849541) (lf 122604673466376) (lf 121509793849541) (lf 121509793849541)) (node (lf 1974511) (lf 891787497708158984) (lf 1974511) (lf 1974511)) (node (lf 3473785) (lf 8117477227315245695044) (lf 3473785) (lf 3473785))) (node (node (lf 1466419) (lf 1080962874132037672) (lf 1466419) (lf 1466419)) (node (lf 64327403610181) (lf 14965768212) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905775456441) (lf 1098989367538040844) (lf 136905775456441) (lf 136905775456441)) (lf 98966985670696)))) (node (node (node (node (lf 1138821) (lf 918829992434565166) (lf 1138821) (lf 1138821)) (node (lf 31339638579221) (lf 1117004865827602472) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798001593970114710) (lf 14965768228) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615675) (lf 990883183660941332) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892706443) (lf 981896882039767116) (lf 13892706443) (lf 13892706443)) (node (lf 94905178124558541550665754) (lf 1135007169977679926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794719) (lf 107758515421244) (lf 794719) (lf 794719)) (node (lf 17249018049) (lf 1098979471933243428) (lf 17249018049) (lf 17249018049))) (node (node (lf 12550627467) (lf 1116971880478474256) (lf 12550627467) (lf 12550627467)) (node (lf 7047012421) (lf 1117005965339394126) (lf 7047012421) (lf 7047012421)) (node (lf 131957033582820) (lf 1099000919389798492) (lf 131957033582820) (lf 131957033582820)) (node (lf 3244363) (lf 9002983983354093436978) (lf 3244363) (lf 3244363))) (node (node (lf 1368103) (lf 9297969746852769595420) (lf 1368103) (lf 1368103)) (node (lf 7583948877) (lf 1004418174752014344) (lf 7583948877) (lf 7583948877)) (node (lf 68727597867109) (lf 9002983960264349253640) (lf 68727597867109) (lf 68727597867109)) (node (lf 89619861667856) (lf 9002956974950468698186) (lf 89619861667856) (lf 89619861667856)))) (node (node (node (lf 2483101701) (lf 918841538447507508) (lf 2483101701) (lf 2483101701)) (node (lf 64325524299797) (lf 6862999539014284247086) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825607806998102042) (lf 1004400584578973734) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 114852675792889672658288700) (lf 990893079265738772) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12013723795) (lf 117660831105108) (lf 12013723795) (lf 12013723795)) (node (lf 68723570810909) (lf 981886979791339578) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876163) (lf 945863680263340100) (lf 1876163) (lf 1876163)) (node (lf 3227925) (lf 990907372917112868) (lf 3227925) (lf 3227925))) (node (node (lf 14765236378) (lf 9150404794865009737744) (lf 14765236378) (lf 14765236378)) (node (lf 7047159817) (lf 1135043453861691476) (lf 7047159817) (lf 7047159817)) (node (lf 2072811) (lf 909801896485748744) (lf 2072811) (lf 2072811)) (node (lf 3539291) (lf 8560181064089500958776) (lf 3539291) (lf 3539291))) (node (node (lf 57728185999399) (lf 8043699236229295472668) (lf 57728185999399) (lf 57728185999399)) (node (lf 925713) (lf 105015306240012) (lf 925713) (lf 925713)) (node (lf 9298276040563618513076) (lf 91263491948556) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 89619862126608))) (node (node (node (lf 11208351879) (lf 100066497658934) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730989123407855638) (lf 8855301945472603127860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555817045) (lf 1098983323579875366) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007711) (lf 945864778902454292) (lf 1007711) (lf 1007711))) (node (node (lf 1499287) (lf 119857706958938) (lf 1499287) (lf 1499287)) (node (lf 11806492703664705601592) (lf 1116998268757901376) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564549) (lf 1004421477447696454) (lf 7852564549) (lf 7852564549)) (node (lf 3162411) (lf 7231952430489609371686) (lf 3162411) (lf 3162411))) (node (node (lf 1564827) (lf 8855364976076177129488) (lf 1564827) (lf 1564827)) (node (lf 8634058124478159274122) (lf 105015306608690) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194343) (lf 7231871349203642138632) (lf 16175194343) (lf 16175194343)) (node (lf 3408241) (lf 1044953867785797692) (lf 3408241) (lf 3408241))) (node (node (lf 11745419407) (lf 1134992876326617116) (lf 11745419407) (lf 11745419407)) (node (lf 51133264076883) (lf 127550328922124) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577781943) (lf 127550328635404) (lf 16577781943) (lf 16577781943)) (lf 89620667334684))) (node (node (node (lf 5033517067) (lf 1135014320964337722) (lf 5033517067) (lf 5033517067)) (node (lf 66524279136297) (lf 1080962874132398132) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718556749) (lf 1044940128856637490) (lf 68725718556749) (lf 68725718556749)) (node (lf 1958079) (lf 909818389160312868) (lf 1958079) (lf 1958079))) (node (node (lf 118759605141654) (lf 6641530507245635469328) (lf 118759605141654) (lf 118759605141654)) (node (lf 1613893) (lf 1080976068271833164) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 1004423677276291154) (lf 16040911047) (lf 16040911047)) (node (lf 3391803) (lf 8560181054193896308774) (lf 3391803) (lf 3391803))) (node (node (lf 1319057) (lf 837755296490520604) (lf 1319057) (lf 1319057)) (node (lf 120960038027460) (lf 1004393985495842824) (lf 120960038027460) (lf 120960038027460)) (node (lf 2105585) (lf 1098953083654209544) (lf 2105585) (lf 2105585)) (node (lf 3375485) (lf 8117513256112264724548) (lf 3375485) (lf 3375485))) (node (node (lf 92487031301390908245950482) (lf 918834384642424872) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132995510293) (lf 122608834625556) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641238713) (lf 1098999263142838284) (lf 136905641238713) (lf 136905641238713)) (lf 107215269134376)))) (node (node (node (node (lf 1138823) (lf 963865988708352046) (lf 1138823) (lf 1138823)) (node (lf 64325524299827) (lf 1135020364117164072) (lf 64325524299827) (lf 64325524299827)) (node (lf 66526963769431) (lf 108864469516324) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980599003) (lf 4026875924) (lf 16980599003) (lf 16980599003))) (node (node (lf 7600842263877932630150) (lf 1080976073842098252) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 137451705688242) (lf 9150666024534118629430) (lf 137451705688242) (lf 137451705688242)) (node (lf 1827035) (lf 118760074313788) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 120952453562404) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 6862999522521609830416) (lf 1286173) (lf 1286173)) (node (lf 581641) (lf 981902372551442516) (lf 581641) (lf 581641)) (node (lf 7449960491) (lf 74768132964360) (lf 7449960491) (lf 7449960491)) (node (lf 3211601) (lf 990893079265771576) (lf 3211601) (lf 3211601))) (node (node (lf 30239724199943) (lf 837755298235498524) (lf 30239724199943) (lf 30239724199943)) (node (lf 647185) (lf 1004423672310235144) (lf 647185) (lf 647185)) (node (lf 68727329300533) (lf 91262015406092) (lf 68727329300533) (lf 68727329300533)) (node (lf 810737552788455440) (lf 9003002015344788996178) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 2483200005) (lf 98966986031156) (lf 2483200005) (lf 2483200005)) (node (lf 12349513906) (lf 6863008549512073887796) (lf 12349513906) (lf 12349513906)) (node (lf 138003542139083) (lf 882810541465698342) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599029) (lf 108856349261844) (lf 16980599029) (lf 16980599029))) (node (node (lf 14161436819) (lf 13087014996) (lf 14161436819) (lf 14161436819)) (node (lf 1564735) (lf 9298276008120105762874) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 990899682979577924) (lf 1892547) (lf 1892547)) (node (lf 3375389) (lf 1044953867785797668) (lf 3375389) (lf 3375389))) (node (node (lf 221207) (lf 9297996761853464100880) (lf 221207) (lf 221207)) (node (lf 99740291179273090748661770) (lf 1117010363385905238) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16980517069) (lf 1098953083653881864) (lf 16980517069) (lf 16980517069)) (node (lf 3375457) (lf 8560280143281303289912) (lf 3375457) (lf 3375457))) (node (node (lf 57727112224777) (lf 8855364982673246896156) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033618231379) (lf 107758515421196) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982748852) (lf 1044926379994693644) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 1134996725959720976))) (node (node (node (lf 13356032135) (lf 1135007172595253302) (lf 13356032135) (lf 13356032135)) (node (lf 135802102669479) (lf 918833286473154612) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398294605) (lf 122610311200810) (lf 51133398294605) (lf 51133398294605)) (node (lf 2105595) (lf 1044950569250865172) (lf 2105595) (lf 2105595))) (node (node (lf 12282159239) (lf 1135026965952036954) (lf 12282159239) (lf 12282159239)) (node (lf 12953526433) (lf 981890278326222912) (lf 12953526433) (lf 12953526433)) (node (lf 16443580645) (lf 1044957722384859206) (lf 16443580645) (lf 16443580645)) (node (lf 3359023) (lf 882796790993616934) (lf 3359023) (lf 3359023))) (node (node (lf 1826967) (lf 79171280338960) (lf 1826967) (lf 1826967)) (node (lf 5167996941) (lf 118760074371160) (lf 5167996941) (lf 5167996941)) (node (lf 16040943791) (lf 8560036922513145774088) (lf 16040943791) (lf 16040943791)) (node (lf 3178869) (lf 1099005860212703292) (lf 3178869) (lf 3178869))) (node (node (lf 1433745) (lf 819754091852234792) (lf 1433745) (lf 1433745)) (node (lf 51132995625029) (lf 12818087956) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306077753) (lf 972885277557686284) (lf 66528306077753) (lf 66528306077753)) (lf 981891931620196380))) (node (node (node (lf 42333143965709) (lf 927848738507571264) (lf 42333143965709) (lf 42333143965709)) (node (lf 66524816023593) (lf 9298239976024551850036) (lf 66524816023593) (lf 66524816023593)) (node (lf 105180088500219139439820828) (lf 882810542673657912) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8658067553) (lf 828760191729549348) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269787) (lf 8043483056850111528976) (lf 1269787) (lf 1269787)) (node (lf 112163408068740) (lf 981896875395989580) (lf 112163408068740) (lf 112163408068740)) (node (lf 15503777959) (lf 1098993770618060882) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 8560262118987189125158) (lf 3350935) (lf 3350935))) (node (node (lf 303139) (lf 1080949679992406044) (lf 303139) (lf 303139)) (node (lf 61028197556295) (lf 122604673794056) (lf 61028197556295) (lf 61028197556295)) (node (lf 7718199347) (lf 8560172030501967134728) (lf 7718199347) (lf 7718199347)) (node (lf 3506557) (lf 8560262135479863541828) (lf 3506557) (lf 3506557))) (node (node (lf 102816485367955) (lf 1116992771199516712) (lf 102816485367955) (lf 102816485367955)) (node (lf 103367511432038939215151126) (lf 122610311200788) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956054201) (lf 4026826772) (lf 141303956054201) (lf 141303956054201)) (lf 119857706909736)))) (node (node (node (node (lf 1204363) (lf 107214061436974) (lf 1204363) (lf 1204363)) (node (lf 33538930286629) (lf 138546787287080) (lf 33538930286629) (lf 33538930286629)) (node (lf 8120901717) (lf 122610042732580) (lf 8120901717) (lf 8120901717)) (node (lf 16846250203) (lf 972875381952888852) (lf 16846250203) (lf 16846250203))) (node (node (lf 87970662170760) (lf 113262784577614) (lf 87970662170760) (lf 87970662170760)) (node (lf 35738222026781) (lf 9150449853951027707962) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471084095537184) (lf 127558314950716) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3318163) (lf 945863679390810148) (lf 3318163) (lf 3318163))) (node (node (lf 51131384569877) (lf 810727103401459728) (lf 51131384569877) (lf 51131384569877)) (node (lf 860229) (lf 1135024762163740756) (lf 860229) (lf 860229)) (node (lf 2056427) (lf 882780298318807048) (lf 2056427) (lf 2056427)) (node (lf 3277139) (lf 7453367412465659838520) (lf 3277139) (lf 3277139))) (node (node (lf 1035927981531652258) (lf 9297996768450533867548) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 794701) (lf 1098953083654496264) (lf 794701) (lf 794701)) (node (lf 112434676543674628493180980) (lf 91262015537164) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 864780748316999696) (lf 9003056061838852423768) (lf 864780748316999696) (lf 864780748316999696)))) (node (node (node (lf 13154451589) (lf 1135014320561684532) (lf 13154451589) (lf 13154451589)) (node (lf 16376045746) (lf 7527109350565335220276) (lf 16376045746) (lf 16376045746)) (node (lf 120410684874907) (lf 945860936248999974) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719069) (lf 134148203708436) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10182836931262867980292) (lf 138549404860500) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 516143) (lf 927847081992372288) (lf 516143) (lf 516143)) (node (lf 1925283) (lf 1044942872669577284) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 1099005860212703268) (lf 3359007) (lf 3359007))) (node (node (lf 86441664369572614215221262) (lf 9150449830861283524624) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 113813212455051) (lf 1135026961187078234) (lf 113813212455051) (lf 113813212455051)) (node (lf 1876173) (lf 882780298319003656) (lf 1876173) (lf 1876173)) (node (lf 3514795) (lf 972885277557686332) (lf 3514795) (lf 3514795))) (node (node (lf 10994520702000933650442) (lf 1080949679992766492) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 102158438020456222074355730) (lf 122609103093772) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986667575) (lf 909828284765110284) (lf 7986667575) (lf 7986667575)) (lf 783715955829489692))) (node (node (node (lf 9740061023700435124228) (lf 927848738104918074) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 9076653869361651826838) (lf 927840485727911988) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398229021) (lf 97862910705714) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105535) (lf 1098997064119549972) (lf 2105535) (lf 2105535))) (node (node (lf 14563860617) (lf 136352529055840) (lf 14563860617) (lf 14563860617)) (node (lf 565315) (lf 9150666030031676768320) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 972888583004946506) (lf 16443547845) (lf 16443547845)) (node (lf 3227955) (lf 990883183661121574) (lf 3227955) (lf 3227955))) (node (node (lf 4362346525) (lf 981863890047156240) (lf 4362346525) (lf 4362346525)) (node (lf 6241755205) (lf 74773166129160) (lf 6241755205) (lf 6241755205)) (node (lf 8855513644349823500462) (lf 7305739390291907379208) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3375481) (lf 8560181070686570725444) (lf 3375481) (lf 3375481))) (node (node (lf 1974465) (lf 927840484519739432) (lf 1974465) (lf 1974465)) (node (lf 46734814781461) (lf 105015708942356) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445145505848) (lf 972886377069330444) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1080971123422527516))) (node (node (node (lf 9887797112474035109892) (lf 1080969474624847936) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16711622839) (lf 8855301946572114755638) (lf 16711622839) (lf 16711622839)) (node (lf 139103053652125) (lf 1004411580903374904) (lf 139103053652125) (lf 139103053652125)) (node (lf 8658034753) (lf 972875381952888868) (lf 8658034753) (lf 8658034753))) (node (node (lf 6107144219) (lf 810727101253877776) (lf 6107144219) (lf 6107144219)) (node (lf 118211393151111) (lf 1135019264605683788) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642281) (lf 1044953867785855064) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473729) (lf 828760191998033970) (lf 3473729) (lf 3473729))) (node (node (lf 1368227) (lf 783712102706954268) (lf 1368227) (lf 1368227)) (node (lf 131405532684431) (lf 891817738707189768) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662515) (lf 8560181037701221892104) (lf 16443662515) (lf 16443662515)) (node (lf 3408255) (lf 9003056050843736145988) (lf 3408255) (lf 3408255))) (node (node (lf 6863008549520194945170) (lf 105558753935400) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804250415303) (lf 134148203995156) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812229816) (lf 118753161674772) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 131954482479144))))) (node (node (node (node (node (lf 286739) (lf 819750800632234030) (lf 286739) (lf 286739)) (node (lf 1482805) (lf 112155823800360) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 105015708942372) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615731) (lf 91263491948564) (lf 8389615731) (lf 8389615731))) (node (node (lf 11745239183) (lf 112163272949836) (lf 11745239183) (lf 11745239183)) (node (lf 1116998273120780468) (lf 981884780365381686) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1135028616763637916) (lf 1044936275599810616) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 17249050865) (lf 882806686598234148) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698127515) (lf 79170474672144) (lf 14698127515) (lf 14698127515)) (node (lf 8486466157489704943750) (lf 8855401038958056620110) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803301) (lf 1044956066809110620) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293509) (lf 9002893911361545863218) (lf 3293509) (lf 3293509))) (node (node (lf 10773348921001831055364) (lf 810733700471226396) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8781650092016033906830) (lf 1004413776705437704) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16309182643) (lf 9002956938666584981512) (lf 16309182643) (lf 16309182643)) (node (lf 105564055560256) (lf 8560262136579375169606) (lf 105564055560256) (lf 105564055560256)))) (node (node (node (lf 7158066364012550996100) (lf 837768497676632116) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 64325255864341) (lf 136347495694376) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398278219) (lf 134155384815652) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329235005) (lf 891813885987192852) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3422773267) (lf 1080977173353726030) (lf 3422773267) (lf 3422773267)) (node (lf 35738221977629) (lf 1116994970223018042) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892581) (lf 909834883244310596) (lf 1892581) (lf 1892581)) (node (lf 3293453) (lf 972886377069330468) (lf 3293453) (lf 3293453))) (node (node (lf 120957017759898) (lf 7084369458605781860368) (lf 120957017759898) (lf 120957017759898)) (node (lf 860249) (lf 138546787385428) (lf 860249) (lf 860249)) (node (lf 16175161549) (lf 828737101985120264) (lf 16175161549) (lf 16175161549)) (node (lf 3359067) (lf 9002893914660080746552) (lf 3359067) (lf 3359067))) (node (node (lf 22542605918217) (lf 9150449837458353291292) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583932433) (lf 105014500835340) (lf 7583932433) (lf 7583932433)) (node (lf 139104933028021) (lf 91262283989004) (lf 139104933028021) (lf 139104933028021)) (lf 963877532305375248))) (node (node (node (lf 10134560903) (lf 927848737836482614) (lf 10134560903) (lf 10134560903)) (node (lf 65424767508519) (lf 7527136372163099492404) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956933029609626) (lf 1004423674323501094) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056863) (lf 990899676335603732) (lf 1056863) (lf 1056863))) (node (node (lf 5838921751) (lf 1080981571400237142) (lf 5838921751) (lf 5838921751)) (node (lf 1581121) (lf 981890277923520576) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 1004413780866187334) (lf 7852597349) (lf 7852597349)) (node (lf 3260709) (lf 801731997163995174) (lf 3260709) (lf 3260709))) (node (node (lf 1826977) (lf 8855355968876922372112) (lf 1826977) (lf 1826977)) (node (lf 8043708269824413548682) (lf 12818571276) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449960495) (lf 1098953083654012936) (lf 7449960495) (lf 7449960495)) (node (lf 3342691) (lf 990902974870536252) (lf 3342691) (lf 3342691))) (node (node (lf 61026049810471) (lf 8855419025868775440412) (lf 61026049810471) (lf 61026049810471)) (node (lf 1089988771729391762) (lf 120952655151116) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880279) (lf 107756703416332) (lf 16577880279) (lf 16577880279)) (lf 918823944650850332))) (node (node (node (lf 1812045835) (lf 1080966176089964602) (lf 1812045835) (lf 1812045835)) (node (lf 66524279136309) (lf 963869282746941492) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057741) (lf 1004411580500721714) (lf 68725987057741) (lf 68725987057741)) (node (lf 2023647) (lf 828753594659684388) (lf 2023647) (lf 2023647))) (node (node (lf 14564139145) (lf 1135039060579942512) (lf 14564139145) (lf 14564139145)) (node (lf 1630403) (lf 963882476215369804) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 972892981051457618) (lf 16577798375) (lf 16577798375)) (node (lf 3506487) (lf 7969876236634862157862) (lf 3506487) (lf 3506487))) (node (node (lf 1319069) (lf 9150666003643397701648) (lf 1319069) (lf 1319069)) (node (lf 13758980293) (lf 105012487553032) (lf 13758980293) (lf 13758980293)) (node (lf 16175194345) (lf 972852292208787464) (lf 16175194345) (lf 16175194345)) (node (lf 3539321) (lf 8560199085085080240196) (lf 3539321) (lf 3539321))) (node (node (lf 32439284441139) (lf 1135006070465789992) (lf 32439284441139) (lf 32439284441139)) (node (lf 48933972254741) (lf 107764957872148) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956283609) (lf 1098993765584617484) (lf 141303956283609) (lf 141303956283609)) (lf 102265520603176)))) (node (node (node (node (lf 1204357) (lf 927848737299611694) (lf 1204357) (lf 1204357)) (node (lf 64325255864371) (lf 1135019264605519912) (lf 64325255864371) (lf 64325255864371)) (node (lf 1777753) (lf 107764957872164) (lf 1777753) (lf 1777753)) (node (lf 8255135803) (lf 1044926379994693652) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745222791) (lf 112161125564492) (lf 11745222791) (lf 11745222791)) (node (lf 94905178124558541550600218) (lf 963870382258569270) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778331) (lf 108864469516348) (lf 778331) (lf 778331)) (node (lf 17248952513) (lf 107756703416356) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698111115) (lf 783705505637187600) (lf 14698111115) (lf 14698111115)) (node (lf 4765294601) (lf 1135020364117311566) (lf 4765294601) (lf 4765294601)) (node (lf 136355080093924) (lf 1099005865245966440) (lf 136355080093924) (lf 136355080093924)) (node (lf 3260747) (lf 9003001997752602951730) (lf 3260747) (lf 3260747))) (node (node (lf 30239724216359) (lf 6863008536317934354460) (lf 30239724216359) (lf 30239724216359)) (node (lf 5302231057) (lf 972852292678778888) (lf 5302231057) (lf 5302231057)) (node (lf 68727597867093) (lf 8560280116893024223240) (lf 68727597867093) (lf 68727597867093)) (node (lf 107212047712272) (lf 9003002010946742485066) (lf 107212047712272) (lf 107212047712272)))) (node (node (node (lf 1409392645) (lf 107214463991860) (lf 1409392645) (lf 1409392645)) (node (lf 64324987297813) (lf 918829987132964910) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510733439179) (lf 860288695038050342) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227422780) (lf 1044936275599491092) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14161207443) (lf 119857706909780) (lf 14161207443) (lf 14161207443)) (node (lf 11658630518499585720348) (lf 1080966172667281466) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1876131) (lf 972885284470063172) (lf 1876131) (lf 1876131)) (node (lf 3277077) (lf 1044950569250865188) (lf 3277077) (lf 3277077))) (node (node (lf 14765260957) (lf 7084387473004291375120) (lf 14765260957) (lf 14765260957)) (node (lf 1663051) (lf 981902372954128470) (lf 1663051) (lf 1663051)) (node (lf 1925325) (lf 945830694041583624) (lf 1925325) (lf 1925325)) (node (lf 3244381) (lf 8560235107285029503032) (lf 3244381) (lf 3244381))) (node (node (lf 57727112241161) (lf 918820092333621276) (lf 57727112241161) (lf 57727112241161)) (node (lf 7584096273) (lf 105015708942348) (lf 7584096273) (lf 7584096273)) (node (lf 1135043461982863540) (lf 882796790993436684) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 107212048171024))) (node (node (node (lf 13355835527) (lf 107214598307894) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123407757334) (lf 9298023803242437673012) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555817037) (lf 107764957872170) (lf 53332555817037) (lf 53332555817037)) (node (lf 974943) (lf 1098987168514752532) (lf 974943) (lf 974943))) (node (node (lf 1761431) (lf 119859854442586) (lf 1761431) (lf 1761431)) (node (lf 96718788228421268288241696) (lf 1135012667535818816) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564517) (lf 1004423676470984774) (lf 7852564517) (lf 7852564517)) (node (lf 3244331) (lf 7305739406784581795878) (lf 3244331) (lf 3244331))) (node (node (lf 1826971) (lf 9150512881256066826256) (lf 1826971) (lf 1826971)) (node (lf 1679437) (lf 12818571324) (lf 1679437) (lf 1679437)) (node (lf 16175194319) (lf 7305658325498614562824) (lf 16175194319) (lf 16175194319)) (node (lf 3457393) (lf 1098997064119550012) (lf 3457393) (lf 3457393))) (node (node (lf 16040452263) (lf 9150666010240467468316) (lf 16040452263) (lf 16040452263)) (node (lf 48933972369477) (lf 127558314950668) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577650871) (lf 134148203708428) (lf 16577650871) (lf 16577650871)) (lf 107212853379100))) (node (node (node (lf 13624270987) (lf 918839888039215168) (lf 13624270987) (lf 13624270987)) (node (lf 35737953542185) (lf 1116991671688233012) (lf 35737953542185) (lf 35737953542185)) (node (lf 51132995575837) (lf 1044932977064927282) (lf 51132995575837) (lf 51132995575837)) (node (lf 9445859000902036996286) (lf 972868784883023908) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 118759605059720) (lf 6862891436130552741904) (lf 118759605059720) (lf 118759605059720)) (node (lf 5704884293) (lf 1117004865827668044) (lf 5704884293) (lf 5704884293)) (node (lf 16040911015) (lf 1044950575089516626) (lf 16040911015) (lf 16040911015)) (node (lf 3506491) (lf 8560235097389424853030) (lf 3506491) (lf 3506491))) (node (node (lf 1581217) (lf 918820090991149084) (lf 1581217) (lf 1581217)) (node (lf 1695823) (lf 105012487602184) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 7305793433487435923464) (lf 1990771) (lf 1990771)) (node (lf 3391869) (lf 8560235113882099269700) (lf 3391869) (lf 3391869))) (node (node (lf 92487031319405306755432466) (lf 100061195714600) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672045589) (lf 115455096930324) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905641107641) (lf 91262015537172) (lf 136905641107641) (lf 136905641107641)) (lf 112161125400616)))) (node (node (node (node (lf 1204359) (lf 981880387217866798) (lf 1204359) (lf 1204359)) (node (lf 29140480991253) (lf 6443139112) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901719) (lf 122608834625572) (lf 8120901719) (lf 8120901719)) (node (lf 16980598971) (lf 97860561813524) (lf 16980598971) (lf 16980598971))) (node (node (lf 1187857) (lf 1117004870861127756) (lf 1187857) (lf 1187857)) (node (lf 1126004372998078618) (lf 864793388674187322) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1827031) (lf 122610042732604) (lf 1827031) (lf 1827031)) (node (lf 3227907) (lf 127550328635428) (lf 3227907) (lf 3227907))) (node (node (lf 33537319477261) (lf 7084360451406527102992) (lf 33537319477261) (lf 33537319477261)) (node (lf 7047159879) (lf 117654187327572) (lf 7047159879) (lf 7047159879)) (node (lf 8255266859) (lf 74769206706184) (lf 8255266859) (lf 8255266859)) (node (lf 3162451) (lf 1044936275599523896) (lf 3162451) (lf 3162451))) (node (node (lf 56628540137479) (lf 837755299040804892) (lf 56628540137479) (lf 56628540137479)) (node (lf 7584096335) (lf 1044940126038065160) (lf 7584096335) (lf 7584096335)) (node (lf 68727329169461) (lf 101158828015628) (lf 68727329169461) (lf 68727329169461)) (node (lf 878301992559493136) (lf 9003056058540317540434) (lf 878301992559493136) (lf 878301992559493136)))) (node (node (node (lf 4630683653) (lf 107214464090164) (lf 4630683653) (lf 4630683653)) (node (lf 134152768102578) (lf 7084369478396991160372) (lf 134152768102578) (lf 134152768102578)) (node (lf 121510733373595) (lf 882796792805621798) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245789) (lf 111055640952852) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 945853788618670227) (lf 131952334995540) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 532543) (lf 918839882737614912) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 990899676537126980) (lf 1892515) (lf 1892515)) (node (lf 3391773) (lf 1098997064119549988) (lf 3391773) (lf 3391773))) (node (node (lf 221199) (lf 7600923328666862616592) (lf 221199) (lf 221199)) (node (lf 99740291233316286277107722) (lf 1135024762163822678) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 2072817) (lf 747672307484622856) (lf 2072817) (lf 2072817)) (node (lf 3408225) (lf 9003002001051137835064) (lf 3408225) (lf 3408225))) (node (node (lf 57728185999369) (lf 963856087936303132) (lf 57728185999369) (lf 57728185999369)) (node (lf 102158438020456222141603906) (lf 108858027065356) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2023543) (lf 97860561813516) (lf 2023543) (lf 2023543)) (lf 1135014318145765392))) (node (node (node (lf 7305658333200028598407) (lf 864793393975787578) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 135801968418983) (lf 8855355988668131672116) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605909) (lf 127556167467050) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105591) (lf 1098993765584617492) (lf 2105591) (lf 2105591))) (node (node (lf 14429642887) (lf 131952334995552) (lf 14429642887) (lf 14429642887)) (node (lf 17248559289) (lf 1080969471202164800) (lf 17248559289) (lf 17248559289)) (node (lf 15638241477) (lf 1098987173548294214) (lf 15638241477) (lf 15638241477)) (node (lf 3440943) (lf 891803990382575654) (lf 3440943) (lf 3440943))) (node (node (lf 1564815) (lf 1134986279256752144) (lf 1564815) (lf 1564815)) (node (lf 51132458688581) (lf 120959097626716) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911055) (lf 882780298319052808) (lf 16040911055) (lf 16040911055)) (node (lf 3277173) (lf 7748524331441874059332) (lf 3277173) (lf 3277173))) (node (node (lf 1974447) (lf 837768490630152232) (lf 1974447) (lf 1974447)) (node (lf 64327672045651) (lf 14965571604) (lf 64327672045651) (lf 64327672045651)) (node (lf 113643749955258445950943320) (lf 990899676335603724) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 89620667432988))) (node (node (node (lf 9887580933094851559428) (lf 981890282822516800) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11511308765289750364200) (lf 7527136373262611120182) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 139103053766861) (lf 882806688410271800) (lf 139103053766861) (lf 139103053766861)) (node (lf 8658067521) (lf 97860561813540) (lf 8658067521) (lf 8658067521))) (node (node (lf 1946378259) (lf 702640713149677584) (lf 1946378259) (lf 1946378259)) (node (lf 125357547602052) (lf 9298140910026889052236) (lf 125357547602052) (lf 125357547602052)) (node (lf 9076870068535266164902) (lf 1098993765584724050) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375425) (lf 8560280133385698639910) (lf 3375425) (lf 3375425))) (node (node (lf 319523) (lf 1116978477548240924) (lf 319523) (lf 319523)) (node (lf 131405532717255) (lf 882810539452432392) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577896691) (lf 9002893888271801679880) (lf 16577896691) (lf 16577896691)) (node (lf 3539325) (lf 9002983993249698086980) (lf 3539325) (lf 3539325))) (node (node (lf 133603213615283) (lf 102261024309288) (lf 133603213615283) (lf 133603213615283)) (node (lf 103367511432038939215052822) (lf 127556167467028) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136904835801273) (lf 107756703219732) (lf 136904835801273) (lf 136904835801273)) (lf 10939531304)))) (node (node (node (node (lf 1335435) (lf 1080959579020197934) (lf 1335435) (lf 1335435)) (node (lf 33538930286613) (lf 117654187327528) (lf 33538930286613) (lf 33538930286613)) (node (lf 8120967257) (lf 122610311200804) (lf 8120967257) (lf 8120967257)) (node (lf 16846119099) (lf 1044932977064558612) (lf 16846119099) (lf 16846119099))) (node (node (lf 1204243) (lf 963883583041880142) (lf 1204243) (lf 1204243)) (node (lf 68723839311931) (lf 9298023806540972556346) (lf 68723839311931) (lf 68723839311931)) (node (lf 876645) (lf 134155384815676) (lf 876645) (lf 876645)) (node (lf 3211529) (lf 972885277557686308) (lf 3211529) (lf 3211529))) (node (node (lf 51131384569869) (lf 810727104206766096) (lf 51131384569869) (lf 51131384569869)) (node (lf 565257) (lf 119853210615892) (lf 565257) (lf 565257)) (node (lf 1925323) (lf 972852292208394248) (lf 1925323) (lf 1925323)) (node (lf 3342675) (lf 7748515317645549535288) (lf 3342675) (lf 3342675))) (node (node (lf 1035923583015338118) (lf 864776895999770652) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 925773) (lf 1099000913752653832) (lf 925773) (lf 925773)) (node (lf 139104933028083) (lf 101158828146700) (lf 139104933028083) (lf 139104933028083)) (node (lf 878307490117713936) (lf 9003056064037875679324) (lf 878307490117713936) (lf 878307490117713936)))) (node (node (node (lf 2617319431) (lf 837769597188259894) (lf 2617319431) (lf 2617319431)) (node (lf 16376070325) (lf 837768492375031860) (lf 16376070325) (lf 16376070325)) (node (lf 138003407790235) (lf 1004418176765280294) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249050845) (lf 891820483057057812) (lf 17249050845) (lf 17249050845))) (node (node (lf 10182981046450943836164) (lf 138551552344148) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1581247) (lf 927847082797678656) (lf 1581247) (lf 1581247)) (node (lf 1990851) (lf 1044957722250641476) (lf 1990851) (lf 1990851)) (node (lf 3490079) (lf 91263491981350) (lf 3490079) (lf 3490079))) (node (node (lf 1319067) (lf 9298023783451228373008) (lf 1319067) (lf 1319067)) (node (lf 129207314784459) (lf 9298239996915272777818) (lf 129207314784459) (lf 129207314784459)) (node (lf 2072781) (lf 909801896485879816) (lf 2072781) (lf 2072781)) (node (lf 3539297) (lf 990899676335603772) (lf 3539297) (lf 3539297))) (node (node (lf 10994736874783047434250) (lf 1116978477548601372) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605361377491) (lf 115461539381260) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130803) (lf 945857082320945164) (lf 16712130803) (lf 16712130803)) (lf 810737553593761820))) (node (node (node (lf 9731907719) (lf 981886984287633466) (lf 9731907719) (lf 9731907719)) (node (lf 9076653868811560468630) (lf 8855364995867386429492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605853) (lf 122607492366386) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 1044956066809085972) (lf 2056439) (lf 2056439))) (node (node (lf 14564139159) (lf 138549404860512) (lf 14564139159) (lf 14564139159)) (node (lf 581699) (lf 9298239982621621616704) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 1004423676739420234) (lf 1892455) (lf 1892455)) (node (lf 3277107) (lf 1044926379994873894) (lf 3277107) (lf 3277107))) (node (node (lf 6509830173) (lf 9298140877041540218896) (lf 6509830173) (lf 6509830173)) (node (lf 5167947789) (lf 122604673400840) (lf 5167947789) (lf 5167947789)) (node (lf 1974385) (lf 7969822176946659196936) (lf 1974385) (lf 1974385)) (node (lf 3408249) (lf 9002902928456405270596) (lf 3408249) (lf 3408249))) (node (node (lf 1974417) (lf 98961684070440) (lf 1974417) (lf 1974417)) (node (lf 64327135158293) (lf 122607894986772) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554777) (lf 972888576092618764) (lf 136905775554777) (lf 136905775554777)) (lf 1134996726765027356))) (node (node (node (lf 3154255887) (lf 1080971125838446656) (lf 3154255887) (lf 3154255887)) (node (lf 12953526453) (lf 9150449851752004452406) (lf 12953526453) (lf 12953526453)) (node (lf 138553297944780) (lf 945860937456959544) (lf 138553297944780) (lf 138553297944780)) (node (lf 8657969249) (lf 990889780730806308) (lf 8657969249) (lf 8657969249))) (node (node (lf 6107389979) (lf 819734300642836496) (lf 6107389979) (lf 6107389979)) (node (lf 1035945575865442498) (lf 9150666036628746534988) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584161833) (lf 1044957723592818776) (lf 7584161833) (lf 7584161833)) (node (lf 3506497) (lf 9002839868166017318962) (lf 3506497) (lf 3506497))) (node (node (lf 1466531) (lf 6715425576528734748700) (lf 1466531) (lf 1466531)) (node (lf 1071978770998051014) (lf 891787499385962504) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880275) (lf 8560199052099731406856) (lf 16577880275) (lf 16577880275)) (node (lf 3441023) (lf 7748542346939895201862) (lf 3441023) (lf 3441023))) (node (node (lf 8929061901273753084066) (lf 105559559241768) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 119311441649815) (lf 134155384815636) (lf 119311441649815) (lf 119311441649815)) (node (lf 9187586568371679461560) (lf 120952453365780) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 136350381572136))))))
set_option maxRecDepth 524288 in
private def p22836 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcce1708332866f0b8419b43bb85c60eea24ec48d09391d261728748a09305948244ea185823a8217bc2e505ed3ee624a8fb885b30afc16c502d82fa40b2807c497201d415613f901e9fcb1a0c7f2500b8a32402a7f9c5871fe53f1e16e8fc69f8b05fc7e2505389ae1c4253fc47b14fd074616281d0870f12641c34441892a1102179c2e505e50d36174834c868f0ba41a3434585d20d121c0c49907010dfe24c837e870b12641c2425d8586097212fc2c304bd0f0e17583c2852b0b0414a429385820a4a0d0c17d034106760be819c834705f40d141fd82fe07f2100c17f04010f2e17583ca878b0bac1e2419b82fa066a182c2e70609103624b840c8817125c2054409892e102212dc2c304b508160bf820483ff05fc0ff420382fe080a181c2e706050bfe17382fe86030b9c180434985d20d221a5c2e906950f2617583c8880b125c2024407892e101a828c54f13e9112624a8448888b12542224443892a110a223c495088d3eb61748fac860f0b9c183504b84fa412a815c2eb20553efe24b8fbe9fc305fc7f04fd385863f4a373c6e70e4b1cf439246e58ec61b92708c1050249382e7058e108e93136c3a4504f8a4a14c4261430780aa13d4183408f811e022c013504d896a006c0cf504b85861714066825aa0931234341849c9fe30e8c7f84e459c8a0f441f483e51c85394614e90469c8b39441ef83db1c89394672883f11ed53b9630a847b0c850f1e17583c69c17412470583f11dc941261ef83db1c11411e2328e0ca08b03ec090504387be3db27b7c3f107be3dba820c10f01060562801c67b092240f41da87270e521dec3b887350e42400c09883f4a07f134c28746bb8e061aea706c1651c1940f607f860f076a10a281dc16d01d13a8630b82949bff37fc74e8df707b23a8217bc03b05ed3e6624b84229a6713ac2874d319eea396c1f68f988a9715342a584c284b30b0c06682589a37057c232848d0cf6400c2eb87390ec31d8c3b047e9891a057c232849c8f771eec3f687f91a361fa2690cd6b1a4604646994d1b853a383268acd1b1a42047408f8d149a4334c408c8d20a07313ac2854d1b9a52346c08d8d68a06f392c7bb83d31ee140d67308f7b07ba3e521e3c587078d3bc608181249c23384477883dd1dd53d2671e8f4907ba3d0a1e3c0b5078d38362468683093a3fa41684db39c1a36cc08c8edc852f0b0414b5033827e05240745031828e0554074502fa05240b602481a0a057125424b83c2a05313cc277866e83db05ec0f64ead82ce03a2553c9bf154e0a745664dff9d5a37ec1ea8dfe9d5b0fb41ee8eac85b31a2416c502785d60f1a812c0cd04b9408e7af83711ed140860be84eb0339407e15f816f05b1407603f81ca85330b0414c501b8582185c14c50198ce21644316501782f201a40de45558ab21554261501582f201a40e04f6586c20d7c1aa8f64a0271b3435050118ce618b2807c0cf0811403609f814901d5402e0bc806d03811c1e3998706a013029401a822f07be3f046c8cfbb01811ac639986b08d671bd43594d839b060fbc1ec8d869b07360c1ef8d90a00f12c42598620940713d4501500581760482801c41b093940062a282bd00fe07223a6c76f0ee21d327ffc677059d3ff636686c08be70b9c24c8497060d17962f285f30cdd3fee0e8806f01260d227fcc06d037d1b6e3b486da9fef05b47fac089013903ce261859f0a8103be077814101e53fce05a83ca849b0aec1264fe5856e3f927f8c3af072e250236ac77b0da91ade0a281570139184e3b886b68c23184c30884c2833f05f40cf4a0382fa280a7f7c2bf05b13fb626a85ed0a153fae07e842a8707126404983829fd31bfc39dc73d0e753f9e15d82691fcb05941694fe3892a0b0430f866e9fc3161c05a8200825f15dc26185c10b6104b6096813f025d3f6e26581888d3f1b0c3b5869e9fa33f6c7e846038c2e19ba2ffc6030cae17fa7efc1b5030d3f7604c807a9fb70c7426d8f20830b05d40c2418b82ea00c40c54fd982ea08ac0c54fd7861a3c827eac04b06263caa7e9c5cf01b2096a7e8c4d31e653f3e18e8f329f9b0c247954fcb82ea062a7e4c015001a018a7e3c4cd006e0fc417845698ad2158c3374fc58b0a187c1014fc387be02940614fc1899e08bc0c54fbf8b9e036420446bd82be04f424e86bd0ef61cd27dec0c31f771b1c357c74b0d5d3ee630a84448bc7178c2f8866e8707156c1c14fb78932156c1c342f585ca0bd27dac053004d3ece24c83829f63157c286470b8ed21c2a17cc2e505f11b363b486cc8e3b033c0ac46998d321c723a4c36b05f11a5634a87488dbf1a6436f4faf8e1a1d6c38d471185ca0bda34ec69d0e211b7636e86cf8eb61b3a06ac0d501a2009a065c0cb0192009a53fc615020e1112501c055034127d624a8339070516d6375877b0ed90b4615b82d08b5f16d425585ae93d727ac138826304de27d24f5c9eb14fe099450149eb84ce09cc4f54fad8206041c1a54fa78286052c0954eff864e3d020c3c175030d083e77f820f1f4d36de6db8da10432373a107c20f1d32082c7824eff9dfe0884104821d1d053eae1da888a9f53197432a8105052d083e10782251ced3e9e7d38eff9dfe08541158e749dff3a341088efe9f4f3a1477e82191e313e961d4839315c53e8e1ce83a10712252a7d0c165059d) (q (ReplayFast.packedGroup 6 0x81c7e550eb980200d4373820721ce30d426890eb0d923f2a875cc01185600d4373820721d31ac40618ba782362e9a619cc33017930f62bd85aa98672e9c5ec8119186530ae05280a3187a437c61550e589ae0bca86fc2c10586437605a858704091b7628f8540800700ec17c40018002000c0e086dd03dd436e2be81fe948b0a7452250d980d201f2362c6a30d8926064c18981053e26327ddc4db06d60bca614c03501823eec0c446e785820b0c60086e7185607fc7f0857d187a2f643a88c4c8dcf300486c86e718660b0c1608a35051630a2620c4b3207d1c8e20780ea8dcf437460087230dce31048728bd921d2437c26584cf21b543a61f383e9186a3134873c4dd05ed437e5ec90e7180200d486f80c10d5e1b1c7e550e785820b0c04f80a303fa30aa872c6e721c7054c0a280ea93c31b2c7e546e78e46098460090dd21be103c2fb80e7084231245b581b5063227842de80c7049e1b9c1fb4723a1ba054c32e81450cd21c8c2fd90e3186a438407450e3857e437c617872321c631341f88bd8a1c7277c1348a48a1c3135c17b4723a1be0afc6178c0121ba054c0a28bd901d203b420785eb084231240d989d913c2277c4f185bd018e4384391907d18691c8e1f683dd0e464122870c03b063a30d286ed0df05860afc4918287185e09ac13689d8a1b3436486e8c2aa1bf43646158c0121bb085c5ec50d985820b0c86c50db989217b462650d983fe15f45ec8c4d045e300286bc2c3058a4356024819aa1a70aa43ad50d1857218343a150cf8286052c09250cd853e031c2de81e704c609343ad90cb8dc61bda4a4d0cb07560e444a450cb92b60e5458245818b0a1602864c60d0c5d431e01a8182a18b1aac06050c382921122860c0cf01d542fe0b4812a9f6b05640578fb4a17b044430f8444a13f19d484f40838106021401350bb80c2017c01350b981f61834146424f8b7a031c12750b788d6048a85ac46b143929ce1528a72a167117c22c8b2692cf0ea44b350b187520e444da4dcd9ea2373408d8e3aa15f036420650ad8b72176a057c0b3015e0562855c46708d2113c4e450a988ce11a423089c0962309fc074496787222c424a7c94f1682259c1cc8b10929f253c1d7839b1619253e4b18397129d426e2ad809307094026063909a8ddb1bb437c492d82ca4022289c2631259144628884a70a254296852810b03f942967f090a503fd429e305862ea11f423c09050a58b0a11127e2c65f1f8a096a851c0d908154286067840aa13f12747f5862ca13b0bac1748442a13716f412650998672424a84bc5970176398284ac10b02b1424e32a8659088e42460a58fb2a11f1ae43774a7381f6183453981229fcf00fc2718fe6a11b052c223508b9ad23b740d38e94a11300ec17a50878ad6373281bc615206d421606680eca10713542d8428f819e1032081c0fb051d04060808103004d0a3e152828ea103041480d469d8b8e19ba2c0c5810cdd1a5634a86c28d371a7434d507f8d261b047e5505985564162833c2a520cd0a3e306828ea0fb1374388471d892e1c7283dc67720f30b4483bc62f20eb1d5c37c5073820e40da838c14b1f7141be0a880e8a0db183c198842aa0d7187c22450698a66130a833c60d08d619d439b87570c5d4196066825a94e718bc537c6bb0eed248e5378a730756248a831c0ff085541860a1815101d5417e275905d8092067a539c1df14e5416e26d82f2a0b319dc1685057820e111a820c4f5060940f60a5809ca073182c2154a7394e60ea453750378672111a817c33907054096088861f088d407634082d0a0131a0c168500389aa143a3a9c7010ea5011e02380629fff15240e54ffb89d2143a391c7390e460fd27fcc15101e13fae3ab8736808f011402381589fcf002434d4fdb89a6142a7ecc13d0e8d3f062a783849f43134c81c47338c161cca68dc6eb05191e0e05a8587040503ce26c80f28d7b123435e47818b72400a3bfc2c320491df60be902e8ef70ba47fd47718836346a3b7ce45206d1dae24a90408ed3123c81e4763857a40723adc2b71ffd1d460ba90088e7b14647fc4733891e3faa395c0351f811c0e2678fd885a705d47ed41e98d063f9a0bdc17b03d1060e0ba818285770adc16941c9857a07220e0c179038106fe0bc81be849f0aec12741cb857a072a19ac2e1066906260ba8188837b05e40de41ef82f607ba0f5c17b03d50bc615b8fa0859f0adc16742cd856e0b32165c2b705950b7616e82f0876f0b8c1db43bd85c60ef21dcc2e3077110ae247842a8e031c0c38046f18e061bc236cc7030db104f639e813c8d731cf435c46f58e7a1caa365c6f50d951aa637a86a880131ccc00446a78e661a9a3a7c7510e9d1b863b186e08e471d8c39147578ee21dba394c7710e511bb63b886ec8e871dec3a147278ef61c9a375c77b0dd51b8e3bd86e28e971d2c3ab47318e961cc2379c74b0de51cbe3ad872e8e1b1d6c38646a38eb61a8a38ac76b0e291ba63b586e88e831da43a046938ed21a4a38bc7690e2d194e3c186528ef31df432947478f02194a3a2c77f0ca51d0e3bc8652894b1d0c25247418e82129235fc74709491a6e3a284a4827b1afc09e40098d36002234bc69700111a4e3498008851b0ae4146428f85720a3a216c48f085910a6247842887eb12441fa43f789220fda7d2c39f1f49) (ReplayFast.packedGroup 6 0x1e624b8499221d001e5e7800700f2342466a8ce5205633cc5fd8147029e125408d8127084e0f644dc4079892a190403c8cbf06d611fa03ccbfb0c82252403c82070b5e2f14259857b0afa33cc63883f3041a17bc644407997f602fc320802f19aa339403584950906446408a80c50d561ab4357870b0d461c1403c8c9d093e0e5419a4007800e1a946844c9d86b20b72395c5fb1f311a9668980bf17f600bc0a3814f092a1a94679872b0d5e1c147e38cbf06d6308e09284808e5700bc7e18c9c8d4b1a9424b849505d63fcc1e28c71001e027c10d8749018232fc35787051f8d1a9624b849507e20f7c65f8cf30e92003c1e2435b814a089c06040bf99aa0d5467240079a263354672806b06b6308c5fd811b07de01f435286a70d5e1b2405f80070e55308e0178bfa8e571cac6114cffa15e1c221f9c497093233fc17f83f2a23712544e08b2108a62c9a66ad11306ce32fc184911b19a90d1e24a8499068e0d1400684a905f1447624b84951771446e24b849509320bfc18084b1002a0d32583c36305b90fce1f98cd492932c1c24c849712912c1e0ef8b06a2330fc41ee8d13205633ca583d1190932125c5838391166544661d4849709322c141c98b32a22f1a041665115a0ea18b2815c57b20552ee61758ff297532ee41838ba8a227125424c91118a3e0d12887c04b060141e633a8632a083270481ec4511371360e30f81110531360633b860b20f135b602a90409a8f1a2c30046038d0e180a692c13f20790eee01d83b320b634941dd836b1b0534fe2748302877700ec1dd8d471a4a029482d834f005234b46c0806b1ada08a408c807d01861abc3524d2d86ce416a1ddcd2520b60d3c01d80290ae20f7c1b3836b0ea2029469f8d4300d6046c21383bb0e3e1c6c354870d0e5e01e4199839908e9349601d8d351a4a416c1a7802906ce0dac696806b1a523454267822b16d63f2a7e1c22d02323f0a886c6150881442e2138ae89f7b08a408c8fbd1f9502a60ba872a80cf0b8c05480670d254426345866ea20f039406f8158a20b11fc0838488a207041c22451018cfa3f6287fc115090d43f612881a0a15f1acc0604cb5819e101a36fc5cf215d1b4600a8348894300c40168d1c800b02ac10881ef196a3f2a000c0010942061436086cd0db60012000c1eb00021b7c363818282f700d414580a303821b4436686df0d8207bc2508fca800b07ac0bd84a3000a070287dc2a50b3943e626880391f9543de2678573031207b465ac6db0d812ec61fc8384931f263c5d84bc58c822e9626c85b2931f2e945bb8145029a2ecc5d68ba1024a00e4268821101463f2c36086c70db61bcc4c78235047a32d40f7856f178a17bc2f68bc306422f2a5e2c4d9186a16ac5e28623023a0aca4c7c97f131e32d61458baa931f1b9c160898e84ef090c13b4a2d8d921ac405e49d78e021d9a4c7c2c5145a063c4eb496d931e063c4b64a358ece1c0415d497f85820b0c15f8a35146e0a744bf4caf854a2a5a5bbcba521be07943738b77098a323c26884cf195631146608207046615f463a8be7034a00d466890c70d921ac406083d907a632d487b8cae96ef2e845bb90f91765334604f8cd0a1f31b9c01c81a50446062436486b121be2efc05283dd01812dde5bb8bb2a1ef19042f585aa96ef2e84373803921be05dc5df8baf1b222f441178b770e55364616082c30afa08cc0ff4b7787be02946c846e796ee1b9c86b86b7058a0afc87ac53903c543ce036851906e20cd2876c00b0e2140861628d0f857e1adc0f1402b806a00ac5b04cf58af6409a5d3c0a501812dde3738ba716ed335e2f5850899a3029416082c321be08142be8cf49833028c0528c0321be3062650c069189d323e64784cb0992303a647ccbb09a23082600c4b10a812dde3738c0116ed319626c85ab09721502624c269151530d626c86410b55305616182bf050d1a561038c490d2a303c6308bdb8422322a34acbd90d2a30841868c148d2b081c34a8bdb04222f6464d830d191d2f6e6248bd9186a0c346364695840e312410c822f17b5140e34a8502989b0b0416182c50336005c10284b30339312616082c3058a07fc0fe84b3002e068a622c2c10586330486d8c60986b0b041618c6521b6335a5bbcbd916ee32ec66890d7061e2e5a5bec06900f52dde61a8b7d21ae2dda5becbd9061a435c5be4c3597b20c641928ca098031b9c16182c51802129c0ce4c3380160be2617c519066900ae016802b17a9300660086e68d3f1a7c0c34c2b899e343a600c2c3058a0be4005819a97b30b0c16284f500aa068a5d3c2c3058a4082373c6e717b1278616e89e10e112dae36486a700f91b9e61786e7189a0fc461a84db185e1b9c62683f1186a0bcc61786e7189a0fc461a83ef06d63112373cc2f1856300401a86e7040e30cc62283ed186a137417b8b6b0d921ac45d380bc986730ac60080350dce081c62486c90d6230ca875c3f921d3012c182433780da146419b4c2f9856300401a86e7040e30bc6228d9118912aa614e82ab15513126600803502ea1b9c1038fcb0e5613142688c4d186a2dac1b58002985f30040ba8c2f189a1cac6008c2b006a1b9c10390e90d9130be6158c01006a1b9c10390eb1b222dae5b58c01006a1b9c10390ed0996312486381b1185e43c62f690ef8ad61442876cc010dce))) (q (ReplayFast.packedGroup 6 0x35aa8b9cf4d1e7a0c946b3517189aa454a8b3c4ed05fd2b7e56f89a5054a2a6a4cec29b054e0aa44ce4ad395a6105c8b3516f91220e24452516d88e6117c57a509795922b6c5259097134545ae8b5898b053a290a8b5c2a7053626628adc4b522b5068e33686610cd619640d143498a420d227c4c4fb1b1e3e241878f78920b24241c88904a2d311a45034a21944e104c510516788222b32569cad3083a2b120d1d0290345347e1928d1e8b6b16d4864516588ce1144529516385d642f446a50b983ee42e28b0c18f049d457e272850ca2bb0064181514b84f2452a82bc46320ad275e0ae82ab0eb6275c8a8455d896612e42ae5155892641b430791548c9319c40af8648a2b712ec2ae500581f60a848025159820a07c414b4649855a11ac2c886490939455e868860d054a1db431651558e521de2847d073054a03ec847515389ca1422616c55718594546338858f0bb5035e204840501ae0c0a8a7c2eb05ce10128a6c17f05d6161c26141f383e6096a8a5c1f320c9452610d8e7ca28f0a7c306858f0c591ce62c985911439192639c87370ec21d5c2ed86492031034e20580d3080945168138448a28711240a4840c94df29bc090513d8b2e248a82bc2a91fd13d7e6388ee89a27344c7be83131ebd37e623d905687eb036412f40c7818e0fd2679ccf31bf244f475e51419cc60c74725513f8eae41e289ec21b045e3a0289dc3091d4544e623582ab1fd1034e06983c8a26f052412f5135888e110408590269bf333cc7004d099a1237e2899c393157d44c60588158819712bc25680caa25f044408483c8a25b036412e512b82ba44a6155875aa24f1ca437c5125815e0f22891c03116fa1b140c351218bee144288fca5f12420e645364927924e099c48b4a7d84da29f24f9ca0104d627ca755c051034139ee14285109bf33aac6fc821b1cf544663c1825ea217442c194831b1a79442e6a0831f1d3d43f602a819e95832b041c88ad6929b25344b0838b128d177616789d70bb943ee7248ce51cc53fa68248fe905e143de0258d3ea173041414b50b782d204922bac04b06050176016805c800b15d4002417b842605ea859c21921ed3ef60188fbca15f057c85b508584f2421284bc471212d1e0620a87808efb435c3be477b858a1dea628c0b118a1278626889e0993b00cc64e46038582180a7e1c02f1f852c1e0198b06a147114c8594b1182de2c42836c0ff20d917ce23785f2894300e42505073854a42e282cc15d20b140de23b90368e7b11e4839417982f21cf2178c68305e13f060448fc0a0ab1a2482a4a7f892a29fa84ad095214621ac14e87dea1470a7c15587c2a12b215c44182a50f8940b6189831d1d353fce26883ed13c13f7e217834a9f47173c8514d3389aa17ac6994f8b89ca139c33742778afa08cc2d8420b834a082c13b4f8389ae000a126c5bb0499361608384449af3361419583131af136167c183151b0935ee6bd831f062a3d626bdcd7b061235ca784cf091f160e541d68b0a9f173c244a5839312c13c261d583a90722253272fc4ed0605386e027815892833e8c4a08945072a2b8a4a0c3ab072225026becd7d07560ea41ce89469afb35f44b0839f128935f61d683a115f133961f583f11cbd31f66728d7d18fa0c4c6ba4d7d9afa339618f8ce49afb31f46b74d1386120c747c54d099a12086410b8e4e9a13386c1178f0899e733cc788822f1c3d33ce10c82171cc5339619583151eb931f618e83091af931c6192830f1dd9317e34f86e7190a315c636828b0486000234fc6e703520694642405d834e1a7c02e4c51829e05342c08202987f12640448158987712342488b3498630a6c14e8988985b154c2614ba98cc23eca5c0c57d0b552db603884370695278601c89e092931a142fc476b82da1dac85d849521291cae0b48ff48e4705ac7f740cb819603a2356c28301d9196e0af812083db15cc0f6459b84f603b227cd04113750f4e1e98c050452317a1e9c217042630321e5c36b17f5030618980c0868f0d9c1a340c181822db2183c02d18e10906128828682ab051c0aa8722818301e464880791752305c06084b309f2132c5e78241045200d408c8a2d1f95090624b8495013e02941e5872a818b14042cd40c1818a305c0628c3b09f203045c08bce818313e45e780c501820c7465240c184820c1c88e872b185a30c401a81b30996062436486b101821ab427c865a818302941e980c08483031461d804902aa199c0f2824104b60682120c0c5187640b482e8c171292132c10b81c3187631445d4803500d23f2c36086cd0db606fc2518240985b03146164b81842e088c1838b8118610c1e24b8499060d0906120825118ce028c0f64c2d98762e0602490fc860f319c1838c2c8e57125c24c8c3f060e332232dc65b0cce439c3954b6d8656125c24c8b81060e2db2618c497093231f41838c309753125c24c8ba886af0f541ab910a862f0c5c1868cb2967f2cfc4e84cd588be32fe2358b1e8d531aa45be4b3f967e114c5a14c89854243ea638c4cb1fbd310e26581869847059434182bb1fd241225fdc147029e12546114bcf800e25261898bed00f20cac5b246ad892e1264621830719991aae26d87108d4b311c1838cce8be7125422c846515e9062e265818a87e70da488943358bae1d843a240c5809617ca05fc5ef1f31) (q (ReplayFast.packedGroup 6 0x248c50d85971455279627d89e4a2b705f40e8401980220064031511f91fa0eb44f2491ba23e0eb41c9891aa2970584168512d806a28b40c44e679cce3df288cc4b722b90116031804500960e1287ec04b00c542e650d84fb143142de0a590b69f4709fc3914f2d81b23e8c7df8a8b22313be60b782d89de3033412f4d438182001a614c4d107ba02946144d31850a09fc2d84a9b89d21432272c4e519ad29de1738ef093a30a7c4e84a6f94de456a335cb391686117c4e541718a76350c030853f05f214dc6988f972306017c0b886650cd6075475e8a9b0efe3cb485090b913da29dc79a839d1df142e67cb8f1a9e5b199429685370a7e14ec2768305201e453411b85a3112645e278dcf1b1e4a0c247964781889a1e020f9c5c903e53ed62e4914a9bf3186c85c4ad38c2a37e2549c5cf22592a2e27a90fc950b0b9c7da466b9a86017c030816d1a623e5c8c18665047e08d42d1817f150a266c75e877f013619aa542c2eb05ce463253bca2115a62a4c134827508322a2a4f6c9ed150a29dc55d4a8584d209d45424a7784da29da7cbc563231d3cd679a81b3035a39ba79aceb5034a3bd2778c4ed0985244e33d849c8cd7198433589131c120812768c1ad036639c2744ced11e6a06a47444d3183be34c26acc8c711a20ed445c4d319a6204b43208fa50112156c6a1806100be05a47788a9b122608f2698cfa522ea34c46a1855b0a7614fc8c7851b1536155c001866511260c4418d8327185a3d748c090e9229a403a698cd431f4a156c8ba80890a7614fc001918f01b6350c29f86651ab2081c54d866d1126462c8ca876b1f2e12046984fa58a7e37ee6fd8fa51eaa0e445724f4d9e9a0c7479e51998096397a8cbc4fd057546567cb8deb1d6a3dd48c9c35f13c146463b78e4507ce0f3c72b517581ce350a6d1cda31c1537ee7d28f5515f1368e6d1831d1bf6399a8b9c39f16453e5e57f84ff0a020e745a04f4586120c747a24f559f4a0e741c48b0a9e63136c17b4ebd809235c2758c45d08d22c7a757c0711d1f10f40894e739322063c4be4e679f2e0f747314e09821a0a626fdc3db07e237ec0d48e549b47382c74e8da303523dbc7be4d4b9bf6352c7014dfb87b60fc46fd4e019eaa3b840d48e989b5f3b5474781a91e81368e6fb8e09035239226a8cdaf1b4606a46ec4d4383be354269bc26b13dd348668a8d21023e06d469c4d219a7634846a481191c02069c7074a7b94f62a4e134827515252b666a18d37036a069c77b44ef89de0672165d0cb05950aee56c82ba9acf3b6c6b381a71d252a8e4d9829d154535468c7853f0a7605b41798d5093f327e45004d51813a3fd463e80851cbd27b650689fb04d627b26a0cd8b1aa206a46a04e299abe0cac7994d8fa2ea45ca56cc753230929ee56c826d14f527fe4ff89f104d6289a6a9c3a914212ca628084ff165130be0368c2e9a87354c6a181a91b1d35266d281a71b6905c60b882d89a3334640d48d229a7336940d78d9c9a6f3ae40d78e708fdb382c0d391908f77133475e41b79c4a38c41ed8e2883631eec3fc81650fd906ae0d581b11a8a34dc0d68d38836306c40d981a51aa906c66a48d608357399c0db81ab036239ca733ceaf1cce06bc7454eaf836a069c7694d879c020f747574d7189de067a6a4c1a91a9135ae20184489a5f34bc1f883dd1e6134be79383df1e3d34ae6b58d2b1a5e0f6c69a4d6b9ad60fc41ee8d869ad735dc1ef8d709a970f74758459d8ae2167269dd1931ad634ec0d48d4aa327464c74b81af1cd1464e0d381b51dbd464670581af1d7a3dbc7004e9d9d3a37dc1ef8ea4a31f1394269850c93f327e414e897480bb00fc02e518d851e108a514c9f31451224e8c6839d0752224a8c6c88f073e235a3f9c7f30fee1fac3dc8e510fcd28865108417083e287a8bbc29d22ed28161c98a04a3173be41ce83a914153be6512839f141135662d3894895ff140427f8afe9aaf3be46ab831d1ab13be61958ef8924f249c6b5831d1ac5249e195831f1e81244e0bf89268b0f161c489518988a62ba278dc31d06263c6a1e2c0af0789459e33284ed01ae459a729ce5307b6391a899c0fd08a6196a560cac1075244ca15dc6810575461e57c82ef16453be618f8ef8a30b1a042b051838cb2199480ec5a70bf53d1e34085610ea640720a0c14102a2027279dc4fb0ac12ad655a835d06a63cea55acf4706a23cfa537ca6f053e0aac4cb4a6f95620a744e649d38c1a03ec537862e933715642d1917892cf259c5a08393161924fe49f829f0556266a49fc9d3053a2ad2146c8ef127d04d612681350519427e2c7841b08c6427a497c93f055a245a477c8ef11e20a9449745b58b6a040a8c0c5a3047926a615082a31351455622a915491df0a7c15588eea2ff13b41be82fea2fb0e3c585517b8a3615024d0c45113413bf67118efd042e3a128bcc51b127b14ec26149278cd6009a489c0b50791144e28989271279144e289827104d6244a289c513124545de2dd826b0bb9249649282a9055623b2492c8fb054e24928b7d16f07220e7444251438cc219948a1508f83ce423a7ebcf2b1fae3cca335c66d0cd602b4898516b8cfa0b3a54dc2e71535456e4d18a99054a2b6a54dc2e922b629360448380934b45ac5268a9b054226922eec67d0bb945d68ba8321065a358a8bacf410646) (ReplayFast.packedGroup 6 0x123400f8b00968b0fc41f78cb695d31c5424684930672174c1d88ae9161e14d42884b318d0e19ba574c48d0672124c2c78b008e2b003406283b1091e123438a801f163d1c56247848d163e123424783b10e2a2cec2c78b3d09262c2416985351672454c28483ad09d225744acc08907091c5621087308d330bdc5b18bef062a0fe45f5401f97a6341a006c48f09221234006801f165e124c248835b891a0ce4582401f801a007c1a2c493092212345798b05073e0e845998fc112b501be66983091979007e0068491091a2bcc00682e909261244246801f086a01bc5828377068a0d6c1dcc39f16650d6e248848d11860b4c2458423234e44221a2c0c505a619741a282f321d22d145a84345891613a42788b590cdd01be258834305fd007e006848f09220e7c1d08b3103be2562006c2e9018a0b4c247848b091a147c1dc835b15d21c541a2834b001a007c03782f9197a2d4463b8ba3070a1a6457a839f07422ce44ae81690ad218e42424ba3891e12342a78af5073e2ce238ac36506b6031465e83b905a6124c247848d0e2a2c2459c83ad12ba131604484c48e2b0d6c1b283b90a3e0ba40628cbd05a6124c247848d119a2c2463b854f14461c5427484eb1946426c1c28c37062a28cc0a88b79031e10340738a910b0e3f4a574c35b0772147c06282d3029601c41a5834d06ca32f4262854f070a0bec38a4705a2a614242748384898b2a6c8af838486b70ee428f84c506b601c41a683b1091e123458f83f107b61c141fc8bee8e0b052c1c2854f018a0b4c57444c587720ec4247848d0e0a131458f4b478cca0ddc206470585a603141dc8493091e1234584814307f20e1432c86610a9e0ec458f83f10e092ba6184915f19a51c160a2848b084228ac5fc435b87720d6c1fc83b1091e123458f83f106122faa34cc3ff06f20562266c48f091a2c7a1adc3b1099a0ee428f8ae9069e2d1c1ed835b0d321c147e382dd00662e8a5a3c3b90762123c2468bef07e22c7a574c48f069601bc5a38bef17820fc41af8ae8968f13341ed835b0d321c145a3835f00660b725a3c48b168e05641ff8309176d330e18f8b98968b0c7c5a243b987620ee421784c5076203141dc8cc3091a2bac1af8b47179a0b4c174851f091a22cc63b83b90762330c5758435091615a48b94cc3885e124c2468339160213161f883db17dd0ee621783b1092612341dc8365067232b42628b00886f3e2c26143b9877210bc16983b105e611d21dcc437077131de27385c709850ee6169848d15d6124c58082f3019e2d441d083b912a92d762b58cbc8e63123c248848d165d1c5e17b8b7e8e1f0d9417940c596ba1cc41d880c5063a0cac5bc831319461c5c23ac4c519590316062873108ea2d741a783b1063a2ed465383330e1e1a641ad832b195a2de438b8c118626328a38bc717182111d618e83b1018a1cc45ae8c77176a0c4c65184750e5f0cac5bc447586d232dc1a7848f091a330c656835b0e361cbc23a811b17d1330e247849107f2443c19c8b1498ef0da418e83b7876e32da5c2c3e3196d2d763988327063a32c2398c0c5069e0dac1b382d30e620bdc1d88b5d07de0cac5b14b5d86562e4a398c2d305ee1cc41958b5c8e630bdc398833306562e12398c2f70e1e1cc41958b9305ee123c246847502362d8a5fec51f09851d562b2866e8e3f00c438140c585a60ec418e831306560c9c1798ca316f232c46088717195a13140624717a1d60fe425984f5078e409c61b8c6317d2027c0d480352166090c0738c76818b0d6c38b87550e3e1b2c2b884c7018a2fa2169c4db05a52f4e1f78bf8973b0f7c5fc471985fe15d45c783f91715031601a80c48bab00ec87e44c587be2fa21dbc3ef17d10b4e16983b08667124c247833286b7123c2488571076d0b4e25384d305a60c7c18e831b06122e6467e8cd321d20fe467884910ae2123c1ed83b70e3e1acc0738bf9190e00dc1ad42d389a6129c65e831306560c9c6518b79196243a41fc84c51959031611780c505a5131624680e708422fa463b83df0baa2c921dcc16d187d0ec61d883b919850ec61d8835f17a50ee626d83b1069e0bca199c06b06650ec65fe83b1198600dc18f831d06360c245ce8d111a06336427490e907f233dc1ee83b90d321c1416e84c50e2b108428743b197fa3cc45ce832b062a0ca46888cd91a06135c274871100160c145e983f9013233dc1d883b907b243941b58d0a8763135c249848d0e321c547d883b08773123c24880a5077146562e1900ea27b174c2c785af1f3941a621091949cf3167c2d28c2c9c330b0c2e2866e9bef14a48344ded80aa37b2283c5070a0a130a6f2cde5045e086470c4ded89ea0c0a6f3c5cb081537966fb821b1cf1376e25884a90a1d23ae2c081fe917722ec45f88eb0b2620f245dcddb117616444174ddb8b1e44f22bfc5830afe19ba1abcde51bda376c1ab8de6a26715e42bb866e9fff2cdc14f8aaa810302047ff4c83855644ca640cc83190205628d3c5c10b7e130a49ec52d12793b9634285a71dc90a0634682810e454696345904f0b7e167c2fd51a3850614428d0c27d0efd467e00f834a975f2ebc1af8c74a33b167c4a4519b8806014c18251958b86102a8c7c51f0699460e278866e94573e2c28447398e7228aa8bcc6ab06d945d627e8cf2a2bb399c7b790fa9457)))) (q (q (ReplayFast.packedGroup 6 0xb4c7d983fb0812171c5fe43fb891e123424880cf165d0fa6203840502a219941c24365891a123c00f800d07620d9459e43c1891e12342488b2f0cca403a1b2c48f091a12445978b1f0b1e465459d42cfa0ee0b3a1a2d19f09850cee00680c519fa0c6c65e401f801a0b4c1d88493091e12442468b2f16120d1417e82fb07f6007c0ab8089011a25741d083ad15ea2ce419d800f0792123c245848d06ca15fc3458b3a8677123424788cd09222cbc17580270782149c261401f891e123400682d30762007c57a8b1f05de0bcc65883e917d1007e249848f091a2c241fd8fb309222cbc1a2840105f62334175800d018a0b4c1d8848b0676130c2c18b1f003e14341b28b3b0d1619bc70c8a23058a1b9c548818f14650d96247848d163e122c2c7841d167a2d54343857e803f007c67e836507ca32f21fdc48f091a124459783450802124c584800d018a0b4c32c854f163e457c247848d0bf233f420e8b3a868b123424784931612124459782eb001a0d141c2866521410d16246848f119a124c5848491165e003416981510112379c205895d0cca171c1d0837f09860cec57a404f8676130a006c493091e1244246800d009e2cbc584834507f20dfc526854f12ba0eb459c4345801a124c247848d009e2c244668491165e233c5a282d30762122c09c83fd05f60fec7d9814b0286055c044895d075a2ce409283450c222cc22c4cb9d19e10fee246804f091e00342488b2f09262c2409c82fb07062d14169854f16720eb44ae83fb138a1cac17b905d14462a6c6d143fb891e12340278491165e124c584854f16720eb44ae8b45076204541a2817114d2164c2108b3a868b123c24689c5167a120c2388bb682730dfc1c0866502a21032027c3fb001a0b4c248848d009e04e41758589068a2cdc46f8ae8868b0fec006804f027216242a782eb05a61ad45d88477068a224c57446b5801a0fec02781390b12153c5a280c50762124424683f916660e7c57984771f2e007a2c4c491091a3ecc1bf814b01120fe44ad8b37074240dc5794139809e0fec00682d3091a258c1db82e702723ecc313814b11be11d630a844882730034330844922060fec0278963076e0df433683ff07fa0b9c5518569091a11d41cf83ad027211dc4b288df178104e62a7866108962d14169864d027204cc2468893091226bc5508d7d185a05c42c48a5503ca40141508d1b0d6911d600683fb0a9e013c5518b4505a60ec42468b4308ee0bcc8c3847492c72a8c248848d166e185423b844915e6052c1cf8fb30a9e2cca027c3fb168a00341d88491091a165c02789630846299c1418b410cc2155c2a78449166605240a583ad0702256c874903a96833ecc1bf814b01221124182865f0caa13a42fd4963801a013c1d882d3168a0fec2c7848d076e0b9c4b18bc70c4d258e5a283fb0762163c006804f076e19845a0844906fa19b41ff848d075a258c5e08bc78842236a5e0c13f05ce1dac7fa4b418a9e12342108b4092c712342108962809f0ec416980c5001a2d141fd8bc10b2e188c24682eb009e0fe41df837f149a153c61687ad075a235a027c491091a299c0278a8586fe29342a7895b075a2cca027c48d0922108c1e3904b151e0a0c6b6804f09d231bc64382431895013e2118283092212344618433091643ac8cd83051d5a002c00a804f09123ecc828866d16662a141d6816d12b52f062cb8491091a007c55182eb17620fe427488c30846299c875835b050640cc2234bb186fe0e04330908c95471104221866121210fee249848d09222c141d88b4507f62c3c2c78421161915a6088906a87f7124c24688a5114612445828b45001a031416983b109161854551847715c60fec22482f3029a1a642108f550ad2376c63b43fb892612341d882d3018a00345a28aa308ee18542488b0507f60efc569c493091a2b8c45288a309160bcc7aa82ef0d0e152c5a8866e954712342498ad309222c14207864f026640942108b0d0b26297482a8abf154617745d1c27514212d16249848d160212442468b17099a2d1400682d3091a22cc45a8b270c4e18542a78c2d16460efc1cf844108ee2baa5a2c48f091a2c7c249848d16020b4c0068715091a2d141bf82e71166189a5a2c6610cca0b4c00687150c9a191c24688b3116a30b41df8441220611242c4844b137604440f28aa520e60a94375876d0c5d2ba61df8c2c8e2b12442468b168d33338c1a88cbc8c4f0dfc7d983f905f6052c1ad8448886f0ff433743b7a2860dfa1adc6190c3a130a19fc54f1f65003619f82d305e60edc1ad848d067e00341d88aeb168a0fac5f9435b8762003419f835b076e10da2f8c0891af910de65b848d09262b8c2478af5191a189c57e86150c8619645da811f135e36147d38bb0876f0cfc1db835d06c210da2cec4cf07ae189c115859c886f416c5da43b7867e0b4c179800d196e0d7c5e3435b891a124458b833f15e6003416983b105e60bbc1db433f8926124419f835b0e290cfe5d18ae90e2a0ce419f800d05a60ec4249848b091a228c58685f116021a645ab8437176f33ac1ef8bf2886f0ba421b46998926123438a833915d22c345808ba30be2228c19f82e905a60ec424583eb07ae0fbc34c8b51195a10de21d83bf086d2e8e38a8339001a03145d183b095d31c5419c800d018a0ec45748ba38926) (q (ReplayFast.packedGroup 6 0xba42e58157091600348998089001a12341de837d0d32130a200c65f08020d921fdc08902ae0544245866f07f60b9c17d800d091a0df426c835a87f7103421d837e86fb223c1d087ac86f7034c0ab848b001a0ccc89980890296123419c903706fe0b9c17d837b0842170c337861d0e1a136426187ad0a560eb438b88d686f7003419dc4d90b550cce06981510cca0df420584210cca034c0a8837d081a00342bd837b186a2ec2069c4370666149c069800d091612341fd83f907fa1c6c7d98339111e0ef438785eb086a2d44899833a886b122c18e8cf116b20f5433784351a0d1c3e246800d077a103c57d872b0e5e041c0b3870f0e391cbe2468afd135e12242388ceb196e0f745f9472b891a3f8c550848b0266185453f866f135e0afc1618b5115722a0c18e91768e37034c199843707f60ffc1fc82e7001a1234330866d0a9e0ddc8818aa30ad21c6c8b8872b111e0ef44d78489154235f43b58171124e0a8452a472b8a9e45c433083770892042c087813f0ad22a8c881855b05ce123423b85af0e321cac39790bb01ce3fbc0f1472f962229bc493472ba1ce3fdc58881e28e3710840694589863a1cba1fdc00d07020e1419c83bd07f617ac03744378a4e003406784370b120e041c28b470af60cea2c4c00d0666162406983f907fa1c6c1bb864115451c6e30a800d091619bc320814d088910de006834f077a0ccc2c4861501a6122c449854f05de0e145a884368e3312bc26085aa8b13034c210834f001a0ef42c483fb01a60034245838507f213642d591330e1f2d4c5a883dd169116267d983c10a9e45ea1dec4dd05e50cce19983bd1f6616241c0470d89ba1c4400884c28b13154c006848f091a233426c8a76877b0ba4199852701a600342c483bd07920fe40118385185a1a6626a806e8b8f13542d545278aae0bec1c243fb801a153c1bb917100df01bc18e8c10877b0034199848d091e23340678b47070a0bec19d43b187ba2fe2199c333001a0ec42bd848b019e2d1c5a49132876300342bd84ab0916033c5a3913316a60f741ec8b510e1e2d5a199c0d31f66153c00684ab09ca123c246833316710b4e006857b0afa12ac2b782d3069e0bcc34c4333801a15ec2be856f073e0b4c18e832b066602ac63143338af612ac87382f306d62e2c5c983d916c502ae2478491194e32b45da80ab077a3ebc19942d3891e12446718c6f19e202ac1de871b0e1a0ccc5e640d3801a0b4c1d8866501a615ec80740d38cca453c2a9800d01a60fec26e8711002229da1fdc00d0b8e0fec61643b185a600342458fb3070a0ec417d85268b8f123c24688cc8b130ba426e871105e600440274527801a123c24688cd06770ba426c8bfc85a70034245833b1f660e14174833906860bec20382f305a60ec426182ef1962224c1938b5c876344cc2bd858885a70e1417d8fb306860ce4174800d091612341d8852709860b4c2c4c57702a61022293c48d111d0ec6174857b111e130a19dc407001a0ec42bd8665229e154c2ab833b0985101e00684dd07f713541f4c3e919620c9c65e43e9863a0c6c67e43c189b200321d8c66507f60fa219dc33b069e153c449433b8cc2123419d8149111e0ce46b58380867700442a7866d0cca1234205840906ee1c4444788d7075a1eb40b68c3f08660db2169c35b0cde3ecc2e383430985035e25984b705f60efa00fc10b004d003600682d3003e03164b182f7018a0c441948b7e818b332c18a8b8e803f007c00680c505a613a467e833b0652162200fc48d0926007c2488b05001a0b4c1d8830300160f0406b85c3161a12342498b010e22107467483db19610f06181800b0aea003416983b30e22149c38c831f19610efe616837f070a0d0c0a88de70985007e1e0801f080e0efc175800d05a61cac4b182f30e220ce40088c2d06fd258e4b18cb10612332a4b1c3110636328a395c3c1003e101c1df82eb001a0b4c1d8848d05f61cac19c8343085e0bcc261888f11660bbc5c28cb08e57101c17d83c1003e0efc17582d30e560bcc3888011185a0d6c7d9814b06d6111a395c40705f60f04200801f05d60b4c19d89630636149c35a8fb3011214345a8848b0e55258e19d840705f60f04200801f05d60034169848b16aa32c418f8b8f0d6a3ecc044850d0e57143c38bc68b0cde00641ad46b58a9e457a203c01f001a101c19c87170d6a0cec27490e90a551ad600f840706721c5c00680c505a61ad467e84e90e551c5e248848d15091ad6169831106521c5c06282d30d6a1cae87683048d6b13a42c4c2f71731101e248848d0b110f0600f8491091a0f0420383390b132bcc1cf83a11666077c4ad452b8a4e32c418f8b8e8a4f0ca418d8b78880f124424683c1003e031416983b1080e11240a58fb30a9e2c5c8af8588880f007c248848d0782230c46280c505a60ec4330835b06fe13a42c48b16880b05240a88ba908910f0600f800d07d20f0433283fb8cc20ddc86184088783033c00683e905f60b9c00f82d30812197c2e383651f660d0c19c84c300220be419d800d07d20bec16984090b86143a1b2c14b06f2112200fc00d05a6124c2478491091a007c4678b2f161223341b283e905f60f041fd8405081202242e3895d09860e842958af48783003400f83c0880b1234247800d003e1244597849316120fa417d88cd119e) (ReplayFast.packedGroup 6 0x4d600381a9018104ce635911d19d9049e26d86dc821f099c0f3860d0ce21644087876d0c55043e37186eb0269035e22b8768818b1ca439040ab858a1564337404f89d20bfa00fc10f003d003606280d701560f04006804f0bd63fea027c491091a124c0278b05018a035c05583ff07f20f0445288a3091e2c24006837b0aea12cc093865d0676179c7848dfb0b561dac23b9070824f013c06280d7091a124c1bd8575096646645808491160a02ac1fe83f90782123c584800d0916049c2d5861515a611dc337814d1f71049e02780d7091a124c055849108422c1206bc04f018a37b4246849307821244582848f16120034245871105ee002c1818e5f1a7e12cc2e580d70d6e049c099866f0c2a16ac126c2830b6504ce13083c1009e003432884930266123419d85e905ae2c2c5868abf09f60aea093c1ab1421035e027800d077a14e478440c587820314246804f09260f042488b05001a035c2108b0d0b5616c482a8abf174604cc3238a350665035e246849309222c142bd8577051d032e2bb900e8157013c29583e921ee258a037c10702ce049a027c0cb080e032c0378657049a453c02780ab0cb2035c169837d1126130c1a185f11f650df603780ab06760032169c06f049a013c05586590caa003484c83390c7a0dfc7d982d30b56100c0a185e9019603b21b2c9cb075a23da126c0cb009e02ac0378659001a09341b29099067218f47d985ab028605442f480ec86cb0934248848d015601bc0068af307720cee34586870b55093620380cb809e02ac03786590caa00343278491091a103c2f3824d21320ce439e863d0b5e0dfc7d982d30b56050c0a8808d07f2129c58b89c3166a2cdc81390eb001e032c588826113ae2b42126c00d00de179c055824d0d0e0cea126c00d00de179c055824d0c7a0f042d5424d809e01bc006909309b218ec36e404f891a123c027824d06ca2b5413a8a2286cb01bc247848d0d1e2ce41d681db12b9093602783330eca1d3c037800d0b161944326848f026604ec323848d049a3cec59c424d8d0e1a3c59e824d15a90cce006858b0c9e191c2ed83270bb1093632a875d0ebe1d9c37187570e0218ac86982ab053e29a44e28aad1f5245640f2824d1521013e037873101561964006848f091a233c4668b3b0bce1a2c59c8407073e0eb457a895d0112149c0278fb281570ccc006857b00de195c2478491091a2cbc807848d0666123c037800d0c9e04cc2f380ab16720d941d690e71fee2572055c5e70d0e1a3c0558ad486cb123c2468b3b001a15ec25584b31672142427d8cbd19e20ec458f40ab967a2cec2078b1f0b5e3ed454880ab04d627148a88df90ece2ab4380829f22d50cce03786550cb200342bd82d3067212e431d856d01750b4e1bf83651f6501be006848d00de0ccc1be84ab0af215ec2bb83b702721334202836508123ecc2a78b2309ca0b4c27f8a16876f01bc247848d163e00341be857b066601bc1db80cf168d0ede2bb857d091612348998fe316962d34552828b169d0df6199806f091a0df41db83bf11660f04616862706860ce426185cb07f6149a1dfc40706660df41db806f0916123445983be876f0bac17482e7076d0efe61680d7077e0d6c26183431f66055c200866e86fb01bc266433380de1c5205dc4d90a8102ae13589d680df02ec2e9806f001a123c248848d165e0ccc055837d13860cec2bc857b1b090df6248848d166e122c2388b5706fa153c899833a86fb1244246848f165e319419c8aa30af616ac26e836c815701bc248848d06662cdc2478b2f0176174c006858b0c9e19340998647089630d4314856f0af215ec3b9876d0ec21bac1be89c309120d3c19c836b089215a40a58aab20a20a944e99073166602ac1f384fb0bad0df62bc85af091e12342488b2f09161cf46fc8c650a9e44cc5a782bf1ffe2b42199c06f0176174c0068641091e12342488b2f0c2a230c462848b0666136419c834315e60df44e1846f19320f1c85e8aab05420a7421a8a66878f3264247848d09222cbc30a857b078e10f42d8829715560a7421ad05515a10df630a84d9020e29fc2bd84c3185a04a40a1814523060e12199d1350af62a8a05dc49100de123419989c306fa299c05d8c3b001a10d45f14437850a407a21ac2ad054e2cdc568859f0b4a34c480f437d892201bc2468333138630ec00685a705062cdc1be82ab203e2b421bec06f187612342488333138600342d38b3708e223142d088c30b5230b4141848f165e162c32686470c5a32643bb84890e020ce47d9814301123fbc4ad914b15a10cce246806f092230ec2478b2f001a162c32681330c8e059c1be8b37086a0a0456883330c561ddc168c70105a110d60378491091a00342478b2f1876059c1be8b37020e299c21a83c10b6510d6248848d0afa15e48258297151e2aac15181e718b9102e2bd8ba486fb041c23d812686671244246848f165e360c7ff40d389d243a2037c0d302a2055c044833306fa0034247848b091a233c466895d1676170c1d083ad15ea2ce42a791330cde102c2f584d90a3a130c17d806f06ce0dfa205c5c3001a10241e4800f20fa153c022852a86fb0ccc069800d09b2055c245800d091e1234044895d075a2ce42a7913307422bd42e985350b550dee2c48cc319790cce19980d306f60fec200837f0686))) (q (ReplayFast.packedGroup 6 0x26e2293c4f10b8643a228ec39114d909166f282448a3711ac89482ab227e1be228bc51b0a3a19ba28ac35d06c23752285ce5d1bfa086470e45098a7a14bc26144e5937a2b2c5919139165513763428600899b19d423585b489932b7c264899905562aca264c29d13a102d615a80b51f7d122e33286590c0111ee0b190cc81170b14045807102b110f61568a9e886f170c204443587e2396a218c2131d0110be5c08234880f0d7c6e1440586be367a1fdc35107f5100e480826b11fd0fee1af8dde87eb0da436e43e9819e170c210840886f709b451b43638e9a158215dc0cd1d550ad62e783f4848b091475242b38afe0f22157c4b309561422125c219045608bc70b42498492085c1148f04849338f41088e2083df081c39c41ed9ea60fc479f41c58b8a468208bc68d086d027e64a8145029a2fc4092809f02322f0a04fc09f022e25fc37382c512f2063c4b5411797e208a460d40c3930226744d48992814f0a9451d409f97e2306c04f8c6921be339c0538cf907b2325408e80a5040e1b9c0a98157028a053401a80c30d5e1ac436387590b3a34046c88c81034a431a053cc95014e340404f8c6921be339c5e18bf1005e3f0c35786c70e06306a053c09f18d2029c00082c1058615f4102800f0e91027e60d8c9503ca314c08b8bf1047a00d45e18069013e127c0bd411799f2051464a8c5305160b040a682c517e204a408e82bb12f5029e0538c1b07f631a401c84d1192a07b408b8c53013f08447e586c10db61b34034828b0382001480584a319ce33740f7857b085e027c1e4411799f2306c1fd8c6904220d8c7f98bf0814f306c1fd8c69007213445aa86e7056a340410c85731786325438186c10d8e1b3436d874b0de60abc311859918a615cc145837b202a405c0f782b30562092412585150a2e0714053811722010abe1fd8c690432464c62984d100721c0c3648707080633e436386f30d4e1b0436d86cd07f631a42b9821916aa1b9c15a806905160dec80a9017201607bc124824b0a2a145c0e28cdd014e0abc1b483e921fd100e1f58b0687f7100c68083fb21be339c2018d0107b60bb48c98b768807437c67382ed16ee13442c58bf119a20f747de8c9483db0bb44c741978db605dc2b980a30e821a4c0cb81ec880300dc67f43fb845e2fc21f4c3db07d6339c2178cf887cf37741848dd4878f350c89943c1892e1a721dfc4ab0a810ee643a87f104ea22a21dbc4a7096616ca1d8c2a3021d0df6049857f22490dee2b9828b03d50d1e21883c2836f34bc0db433b8b0e1b7a171c87110de009a068c34f01a10b7e3328ebd04b90b7628f834a85a73d041898f3885930b246dd83511b790b261af83551e39096e8c7836c848f1c6411b42459bca3c1c10b8e4a838f13243dd419595fe283427d8a0a80ef00c47e586c500ed06162698541096212a4285413d896e12bc2854101897a12bc2a040d1897612b42a040a98586034489885c504b5019e08081248003322c62780a9040e303c37382c1058600041458c6121ba2ddc655803100ce33046c88c7517ce069408c80a5145a060a033c001051631845bb8c0f00620b0c16090dd19561c0c36486b11f862f9a000cc0f05820b0c0008c6121ba2ddc655803100ce364416e8be719821b243588fc280cf0b0c160800118c2437465582e3181e2ddc0188ca10152081c373817716a20ad463a81a503061b0436486c70d9a1a9c37981bd0382071c0e28517030a065412382450012019c04f82050afa33041578117027a1d1c164862505610abe1598077055e18940b08fd8830b303c3738c75034a0b0416189e8800302a41038c0f0dce0b4c16f8c75034a090c0c2849f00010b7e1698c0f05ba00c44c742dd8152081c6078fcb0e06323c8788cc085a71b0416986cd202a263a169c6c10db602a410384a303de028c5f340a985a6303c5d9803117b60b4c60786e7058602a466082dd18ea069412189d485bb0b4c5f380a3131e303c3738c150bda32ec64781a905ba44b2054c2d317ce028c4c78c0f01521b2435880bd05bb046464542d3981e0b041618c61188a4374655875117cd0aee37382c1058625b203ec02f023201f2133c5eb200504d606682c30cde1dfc12f827905223142099c9ab15e211ac57540418082307a027c4970932013a021c4eb0a19010602082671971010624c8041172a2f240188043026a43dc6678f83068e2f2466f806b069e0dc4099807b0d421c2c6178c548267126404b80c18ad63c22021c2bb1972010c1a38cde808701045ca82bb1972010c26790e71a19010e5e4806b00822e5415d8cb900f2333c16f803102ea061c3648bf50266002402180c121c2001a15dc041172a2f2401884d1030e1b2438382d3193a0aec66f42d38cce12641698d0d205633b41ee83cf179e33ec87b85eb23190b4e1f88bf485770cec16e404180820aec66f40998132448a15dc2bb068e32e2020c2d31a1a133c5e48041026a069c62384eb06f60aec65c437b89ae0cce2b5850c808301ac1708041006205d40c386c106661a4a169c2d30083125c24c803f00821a92169cbc905a60cec1aa8cde86770d3c88942d397923154034902b19da0b8c169833382662fd2169c03102ea1a5c3518fdc8577125c24c8325061e001c0278cce84cf126418e8309063e001c66790f7172904ce05280a30265) (q (ReplayFast.packedGroup 6 0x58c32688b5116222b407f8197113a04c43a3854910261ab414f8e0c82631cec39286f5093a40e4098837107ed065e38b870d10e9058e17382eb0dbe12443d981230ce2183425f84ad036216ac15c82e90b1e058c46286e3119e035c1da86f51f1a3e143a3837510fe229438688d882c70b9c17586df027704ec091860d097e12b40d885ab0f66065c84f816302ca230c3d3419785120a7c1518239106104ee2488123097e12b40d885ab05121ecc3c0813b053e0a8c11c883282771e042dc858f0ce2183484f862d02c605943b687ab0d5a434438b88190a922282091c1b111c206c44b6410f86da226a050c26b05e101fe087807f03621ecc45f80a111c2057c15e867b093a1cdc3099005107a12fc25685ab051208e2087c7b3036201fc470815f057a19ec45f80a1093a1cfc380829d05e209d440140a188ca238203fc1150d5e0a943d986710c1a06c414482bd097e009423b864d00fe22ec101882f0c5a043c3b988490ec2176c13887bb04b501fe23b820700fe2274050815d02b6096c3d281e1072622e2050c07f092611dc44e864d054a1ecc33880a110261ab416887b30ce21ddc35240a18c1a0ae42a487790eae1a9203fc4770c9a0a943d986710c1a03ec15c82db070e1c5c38688130f4a22e40ad807f0a8a14d409d865322ae1aec36c86f10b1a048c4669001039641cc034802f014206ec0cb90c48a6b0af435e88b488ef12fc25681b10b561ecc152858f05ca0bac7a44475827222aa1c7c15d20f506c63d982bd0a6a1b14225838f08ea06c40ef81db04b6057414e82751c1a1b8c46c84fd0bb906c61c785350d8a112c1758a7f05120af40ed81b088eb14d423a814b05d629fc23b87d90f920b9c174838b07021f2a1c7c53505d629fc23b838f0fb21f241d2878a871f14d423b86c508961ecc15e8679071e224433d815f0fd21cdc3099005105a415446e438f8a6a11d40a582e705d20e041c787af07161e8a33cc53508ee22d444383a50f4919363d982e705d6193229ac6790a6a077c46787ab0e1a0e6445045358cfa19e429a8625112e0af482487350e4e21ec836870d110921ee44b87b3057a0b9c17588870f02222c36f887b1089225e226844f110d22163d982bd113a1e04442467d8a6a19e444888970f6619f438688a5115215240eb881c912f224412d88c1114514d629a86798a7e19e2063c3b5018d221644f887b84d6308a326c5b90b76193233cc67910f6224444a83af0f4121ee3d982e705d20bac44b888510f622e446c88d10f0204e4463487b874621ea44bc38d112d2376728825a8cf31c5c44288dd03aa19e4471c5430a92208233cc67911520e2c46748dd91220e5c44a48a987160ae43d986e322aa22d244bc38b11b1221645288a7074622123d9c7b31332225c46e82e711c63f041c588a88f67264c3d9499d85d20bac22491050881264e46e8999074a225a471c8e3132623724ccc8dd0a72238c4c9c3af0f660e5c38b88a893030dc417282e71c9e0f6c71f497f87220ea4453496d92da0ea4473497b895a12d42874979a22a41624b6c3910e1a22aa11cc4bf004a1ab412d904d02de09fc7f782390cae1dfc102433584ea44e215bc6e3056e0af443f84fb06692306386838e8e47096c34787228dc70b9c17585b90b761b8a248c491091e23024b1c1dd0a8123fe0ee80d0919b0a94822489f85ce0bac42386df113d230e0ed825a914707843d7426584ca45823b2c14901d91a761938f5c857b1d9434e42b7856e0af4356881c8d3b1a7445a487f8a861514452838710391d96209840f0eca231420c88ac90f70e9c3d7487591720ebc3d24871875e0e943868894906f151445347bb84f60b1c356904d04b11e7e30586770c591d9e2688c9c8ecb0b9c1758cb48ddb1bb4839475f829e19ba3aec10505251d66184831d1f0d05d60ba803100d641fa3a6ce9f06123a9a3a0c7f90e7b0e443f843fb87f63d8c1aa8dd48c4b077412d45f18c4a17c239cc42706da2232398c1db00c51cbe17282e71af51cae77a81a71d691ca60da81af1cdd1c860eb871ba09a0712387ce5d07ba3e4a23ec06318f9096e43d870f05ce0ba4526839110e9008623b802105ca11f412d447788ee1b1238bc2e705d22932387c70f0f3d11d617482eb08e91c3e387887a8e2b103c8c8470f875e0e6443f88750e1b0b9c17486508d5b0754356470784960922249c48d09262292381cd39036a3522371c84f0dbe231233fc465089a1e2c34b87aa8cf319e446e867f11c519e633c867b11b10b6642783b1106d05ae0b582d88d5b074c35646c585d20bac886438f874a0e3c45246af8d5e11c423588b48d5f1f3c23187d88d5b075c1c3887510fe0e6c3cf46a5854a43221c3c55b05ce0ba404983868d473e447b983db1f351a761758419083a104446e869987d2231234bc1072139199e09687ce8ca3153c1bf464f81263eda326c8490dbe22b2323c22b1cf9189e2c183c28b33166450446258556030a2f8c0c3133a29122f4c471135d17662ec8a27083a285a2ecc41f0832286a2ebc29f213d171606784210d5916d62da822b049116d62da8e03042a37c22dac213045a3a0a2d4c63f0c7219ba203ce8b1e4a101c4f045a59c5e3c941ee8f2e8b3b107c530459992de44e4507458989e2173c874456f84f609622b0c29f219114ae227846908c2) (ReplayFast.packedGroup 6 0x8604080211039020609182bd05ca0ba4611916f08960db2010c12300420bac45280810dae1b94127869882c7096c356801b096a068401082bd05ca004c17381e10f2e018c3c9872f02c6063c2fb8d4f1aaa0c346a6413183621ec446c82e705d204c20d8c05b0026006c04b813b80c60af4397812300420b941738c7d0bee04ea087c7fd021e0b9c7e0874080b70b9c02d87fd0ff2043c7e0873c821f043c3c7405b8036009425a81a1036208e402d81bb057a0164397802105ca0bac2f785f70fd9016e02d87a48377048c15e805b03761ebc3d2818f0f261ab4611844b0cfd08e602d87968363077c00d8025096a068425682e505ce143442881b1031e075441041bb82460b941738ecf061e3b320d8cf5f18e20c64771416382460b94173813b9ab60c246ae40258042071409d80250e42008209dc6ad20990096010827d05ce0bac36f8123057a12b417284b5004a04ec2868fd68277048c01082e505ce0bac45c8d59036e3ca478f85eb061a3cba012c021209612fc01282e905d615a4434820311b204ec14f829d11ce3b943ee413b82460af417382e91fd225fc2258bb08247058c09d80210e36048a09dc3a90275058e2568163096a143400d82e500260b9c0d8413b82c6008400d84ad05ca12d400982e70a1a04ec0e2904d0363075423e40c78b7a031a091c16302461ff4134885082c71c34010812303ae41340e2813b02c609a40cbc391108d058e010904d038a1cf409dc1230ff209a44274131949a25fa091c25b0036004c39884ad0c4a12d428682e505ce31f2087c3950e1a1fc206bc2e705d20e4c1d48a4d11490346342901c81431c2c617407f8dd21b0a010c0d100fe1ecc17382e905d60084091885b1122035c3e48569112e043a010c131014204ec38b8020827704c4068807f10b604e60b48e1082630344091889107561e82091c53f0141043e240810f0dbe033c422840d0b76195c05080d100fe216c30b8891110e1ecc321858b0a6e1dc427d8894821f0af417584231f2203444438fab01af034403f82e905d6216c2b4888c814303440508887116a065c06b889c81ff120c1b640d7872e14e445c40a1897e12b42d580a101fe035c18483dd05ce393a06bc0a105ce03fc25f84ad0b56035a07fc0a105ce0bac1ed83f10612393206bc2eb06123e12050c0d100fe0ba41758123021e03fc06b84bf095a16ac3d982e505ce0bac050858f11aa23840988f5706e222ac38b870d0f6e0ebc47341318b1e0b9c17482eb07be0ed44658139130222aa050c4bf095a0282087c12301ae12fc25685ab01a20b9417482eb0d2e043c7bd87391ee1043e06887b305ca0ba42c7810e8247035c25f84ad0b561ecc17282e705d20bac09181310276058c2c787e122c611647b68f5b076a0dc423a88ca82c70b941758f7b1ee2109c3ea847122c504ee25f84ad0b5601fc3d982e510da21842c784571ef504c625f84ad0b5601fc3d982e505ce0ba41758569176221b442e858f2045048e25f84ad0b5601fc17282e705d20bac0919023090615a442e88650e2e1c343cd83af10d1048e03f87b305d20bac2c7886d0ad2120a06bc4bf095a16ac17282e905d6035c7b08f6907be390207fc4790ad2216a06bc2e705d20bac06b83db06123dfa06bc4bf095a16ac17382e906123e02068c0d10e1a0d3c8b740d181a22364068834f0716229c38b88710f610346068807f0f660b9c17480ff071a0e9c06b8a4d03b607543e5825b02760ee43f8815d232d035e17382e901ae406c0a583810f4503fe84083a310c9035e1d3879a80ff06c409187b30ce201fc06b88b508ce0d3c45a82bd01fe04c412d40ff8ac23fac82440d781ae0a2401284bf040a12b40d885ab047a01fc0d880d702461ecc47f825b01fe0b62098c4ad0976258a06bc07f024611b43d9858f097e12b40d885ab05ca035c1778f7a81af035c17382eb0dbe01fc091846d0f66163c1a7867103620af40128489133a04c412d80ff228e23143b98761215a09d43fc41318caa058a06bc2eb00fe048c23687b30b1e0d3c25f84ad036216ac17282e901ae3e3c7bd835906ad035e03f834f036211fa050c5ab05ca0b9c4bd8d1280ff028403f87b302461f643e780ff04b607740ed87dd075e1e2a050c12301421a5c09888b5119e115c06b4131814201fc33387b3024612fc25681b10b560b94175858f08c640d2050c2e905d606c4050847f220619543d98123110e224407f825b004a04c40b1c0cd1f4609ec7e2413185d20bac0d880a108fe440c32a87b30246221c44880ff04b621141d88fa31059028605088b5032e0e4444e40a1889611e405087b302460b9c17580d7026216dc1474131889604c4246858f0ce2183415c87430eda18a2098c0ff0d5a0b9c17482eb026204e409dc8e3106e203a098c62501ff18340b285d681af048c3d9860d0dc6233c24780ff01ae40e409888d90e1a22941b986710c1a0ae415e87450e861d843b69151228e098439141318b1e19c415b40d78dc619c430682b90e4e1bd43b68747228e21fc12d81dd11b102860b181230f660af40508131118a1b8c467884f018e031406b413182c604ec050c4910f66048c338860d05720af432688b5116222b4424819701fe227409886ff0e8e152440986ad053e02820b1c7b3024619c430682b9057a0b9c17586df0922))))) (q (q (q (ReplayFast.packedGroup 6 0x63c2b7884c84b309a412c884c848f05fc13f9055048d0af613c828182fe05f412c41638ac236040b14161a30a1d4c88b40fd81fa075407e81d7095e12dc2868161223212bc0088711003231f2126c7031a32345a10cc24d0479058e3d481110f310586049855b22b50316062876881fb206c07e828102c6202c10c87bd02ba05fc155846b02c2202414a860520f5086640d821901fa14e44068467050314dc4124219850220240b0c0fd02c6202c0ef879102c203f40b1880b0a6e209414f860d20f503f640d881f01fa14fc1d1880c841f3d4c74a82191e0103f610781631016209416887bd02ba0aac16d880505961bfc37b86b90dd603f440b8111101241cc09082bd1035048610d824881fb058c405815d05961be43ab86ff0dea1ae437d86e505ca0aac0be80fd08be182c16c9019024210a4411821b076607141f4880720122052168c20f02fe0b8c13082d105cb058c405817d04e2098c41181c5100d0b8e17286f90eae207c41282db05022024402881b05c618340b1880b053e4044231881085cb20940b1880b0502202414f9117103d0b8e2cb881085b7083c15cc17f0479083e0b1880b041e209415c82ab053e1ef414088088573207c10782db104a162c0b1880b0d020ae43de82811012183431587770e02445c0bf826104690ae610788250b16058c40582b9102e0b8c16c42b982c6202c40f820f104a162c34081111012183415c897885c71ddc380905885b7130425785b285b3117c3cf42cb82c6202c154817f02fa1d6c130826304b2201a140c17f0eb9083e40f853f101a0e8c40d416b8c8204b20b1c17f02fa058c2b7880682c7045c0b187e3104605ac13681dd103e04f427e8f1682c709fc402816303ba207a0b1c1631012208c0f387e302d605fc2af84fd027a3c0a0b5c20f02c62024260817f095e05ac140880503ba207c3f1811704f6208c09e880709fa079c2d88f10850309fc0b5c163101205fc0b58805046e415441282a50f7a0a0438c416b82c6202415082a30f7a05ac412420f82fe162c165820f05a308dc40242cb859609fc40242cb822e20442c9882282c705fc0b18293027e0a5432a827f1fdd058e0bf875d0f7a130425788051d420a4c14a8825027e19541568fef02c616cc124c17f04923a620b1c8050b220a1441141118222058a15ec2ab08d6057c4668c830cb6202440b80f502c50ae62388810849b12bc260824d0e310ade142827f0b5d0a5e31986450c610a3e0af846b122509962ad834884b7177c2f3866e849f35b42c4877e847329841d7891c83c3199432c85f883b3170427b41b19c8a1dbc38a870e8043433c01041af8076018a0cbc677222a0b32098cd7b063604c209dc0131bed008600980210a9e054424c868b02ae0fa42bf906905f609f41418fe10b8619bc0a58537032e04ec6fb41978a520a4c31040218a6e14e4010413186520c446b7412387ca0f447b640d787c60f841e68f7080471164238846516790086010854f012202340ab849900461794282830506fe148c1a540238026008404685330a520d2c0118131234d008e009854f011a1a2c1428089012614a41a5837f0a6612142af827d0122066c141826102ae05440a1814b0ba6126433780230c360a4c0bf82011fc2130c00784df008a0be407585ef01ae45746958dff1c16132c0d78503060d008e33790070609008629c8013004604ec0cb81230cbe187430c850705061a2c01085f9091206c20ddc2a5149d06c60a5840b0885008600980230276065c091861d0c32141c14182850c3e024c13e809103360984044814b081e039c2f784890102409c00782f501ae06ec0d880c31a762ad401041bb891229bc84b8d3b156a16620d8c46515b2308c01083a51201048e011854f0d16055c24c866f0b82048a0cbc0130a9e1a2c0ab814b09321854224866f0afe1704827413b804604ec098416382fe187c14b413b802202240a88143084241a487e90c0826312dc091c54f01220c141bf40238026153c345809304fa0244142828304c20224046815702a2126419c834306f241a4091866f0b8216fc2f085330a6e130c6c190950276058c0af81970262008c1d287b50c1a1e62011c023002220ac171888910b222648668842832f1fbc1d2878c82c705fc41a888f0f5a01d46db413182621a0c7f286fb0df21b943ab815b104a20ec42a82651191056e235862e8247004c0a8837920d20ce42a7868b012609f4048819b050a0a0c13080890cbe181430a861f0ad613dc299835b212a04ec091858b0bf2103c0738d3b0fe504ee3c487d70f8a1f0c3df87df0f8211ec3e841238246223c43c88df02ba11cc83d4123824604c643783a50f39048e0af851b021f22641d287b481af035c0878b17142e25545188a6115922a240ad82a705960992087c123021e243c1d28a2e8247281c1d28906821f048c0878ae7074a254a091cab7074a24e2087cfe50df61b9408791611471043e1328a81074a24a206bc9bb12fa26dc4c88971130e267c13290cb03d1020622484430c2a122202dc05b05520a9c4e0405b94ca0aac4c34025942e25c44fe9139143900864ed8a07141e282482b89fa8037134c2a0401380260ea41d680d70f5d004e09881b1021e016c00d80250026058c09d82e71f8207640108197109d0086040818f0041020640e8391101d) (q (ReplayFast.packedGroup 6 0x92207ac0fd0cee059407c88d70dfa151427f874f230902e60ef87db07521f5a03ac019027a03f40e190f48033006409e886f00ea1e741d2887880eb12bc25e81df0a81006625784bd0a82001400481df017212bc0be80110ad600641aa835105f2354200cc075003203d205cc78d0fde0e943fb406b895e12dc2864009800a002405c806b11be0a7c431406b817204f484a80fd038601ac225813703c642fc0838163053e043a0b1c86b08a2217a09bc44b027a425429c8075089e119c03788d280eb226414f885880d702e409b81df0a7201ac14f8074826f02e40ad813d01fa070c0f1813d212a12bc25e85410202048414f829b11a604dc41d415b90020a7c3f34137853e183c831872d0e0207a415e885482430ea443340b9827a21e405c81df075221f2080c10708f242fa05cc0fd03861e740f18539074a21ba004c009000a04f405c88830f8a215c43c810101ef03f40e1844b08a2119c43b886f020e14e407b4101827a220c33a860d0fd603f40e1817d21921dd437a906310ee041c09081011dba3a5485f81a903c615ac7a84101827a12bc0be801108f221bc08082f90ad60d7c6d74121895e05f46e58dad1b9236841fa81a9210d02e600480b90fbe237c0b2880101fa04b403588e50a8a12bc0be88e507ea3d1c76c81a91d21043e469844d117902e6004867701f21be43ab80b9021e1f5c23187cc821f19dc07c86f90eae02e4225812c81f703f40e187b90fee119c12387ef02d243d207cc17f02fa0b34496826104b21fda05cc67700120014317813d01fa070c305860d10be218c3e18107017214e423c80f7a17e078a05cc1650cee216408083a503be058a03ac859074a1e62004c005027a03f40b98115212a01d4087813701f603e407b88570fce1e14431905908d61bec37b86e10daa0e3c32586090c0e072c0e4818f032606440e0883f0da61b3c14082bd0012129413088270302165405c8230821f04f40028115212a01d40be810f0dde1bfc3ba905910ae21e430690730cea057c235862d0b16048415c8829211e164442081c5110104862c5817f043608f4414410f827a001408a909500ea043c37586f70eda416442b88790c1a19d40ad410f8dea1ae409e8005022a425403a80fd038612bc25e817302fa04843c387eb10ae21e4839810308d642bc0dc865b0e66043c01780a310ee078c2a0887d012e0d3c1cb8b7d10e61a8419c869303223b62090c6b902fe416437c875702f6218c235865b20f2162c11e88270496048473b417b80ee11ac23888b2822319cc124410f827a14e417340f582fa15ac29c8d3b0fdd01de82c86f90eae19dc2b0407591be01ac1d488e480d7077c29c810e800b04f40bf8111052a0a4c165860501ea041400288831002215446987df04d201ac03b8075085501de39687011fca237a03ac45311bd01ae144800510020b2c42a817f052604143ef832f01fa063c09e817d00d63afc7348dad2016404c03a406b800a2004165885502fe0a4c08287df065e03f40c7813d110605f4153806b1cca369c08f80751d8a1a9c17886c921f23b02035c005027a05fc14981050fbe0a2440082cb10aa0cbc07e818f02fa402c28c806d0da61a9c035807502f636a203ac4af097a00c417285411132077c03a87b480d705f46ce81191bdd001609e817f052604140cb82d105960b6c17187c501fa04443e9818f01ea0a543028289000a0cbc3eb845103d2449c81c400582fe05f400282e91b3900163e282a901fa1f4c0bf817d03160bac018806b1d863b240349015093e151c0028077085a1d8c36c872c80d700c40be900b00d60b6476282f11d8243e41ac8b6a85b30b643e942eb82fa39948058e6c83171f4c0be86d30d9a1a9c36082eb05e2062c16c8e70831712bc25e817d0062062c17285410f8e15ac22d8ef685d71b3436086d30d4e12bc25e817d05d600c487c818b05ca3ba42b5854085d705f47328e6d05d639aa178c0110e910bae1ac803321b10b8e171819685d336a46d38db10a3201b40bdc17b1b290b9e25784bd10de150403a81df0f390b9607e81c302fa0d3c29c81e3012e2df403d806b1d850b8e15582ad027a20a40bf8219843208d216dc84105561f02168c7eb05561ee20cbc13d01fa0b440cb818f05b50b460bf8293020a0a5430282cb0222210442582d10f81065e0be8e6902fe3b1c09e82db032e085c70342db82fe0a4c08282950c0a04443f587f50f720b460ae845f20f5065e09e811102fe0a543028293020a0b443e287bf0fa609a416c81970b1608f216cc4570f990b46009817d1cd23afc0bf829302960a54330860502220a2409e84c1095e12f425b82d11dba0e3c43b82d910de0d1476c83311f6621ca16cc36906d63b6476a900b1ffa43e2168c11108e2117c457413d83b604f2165c17f02fa0a54149865f226d09261b190a6848f112c22887f5020e04aa09ec1dd059613042578117048e0b6c09e85ad05b220043ff87e50b220b4412442d9895e13042d6817f05c60b64474917511c90b8e171879485b303f40bf817d0b6a38042c8824b05b2214a171c3af10710b6e0bf817d0add0b660c78e6885a305fc15182ad0fce1d743dc42cb91be0b2c1688835022e091a168c17f05460ab4431875d0fad0b2e3fb817d03ba235c165811711b604f427e8ede85971fdc07e817f02fa) (ReplayFast.packedGroup 6 0x1dfc0e284e70a1d0d8e1c9839116850d6e1c989b286b30d641c9851c86b3297c1d48a5c869310fc1a443578ace457a1a4c52306990d064ee839511f9044e30a811280e7007c1a08072821b142c11782171e1904260868109004d0d1e4828395075628421a2c07106950d0e041809c866f050c837433185860334020432f9b06161a043c16d010e01020e0c707038237d2022c95900890c5e18b83a9072624244ac8a10862f2894485839112b2284a187c9f304ea29f203ac13d00ea0742028c051009a0102186c30d061e395c1f58e42861f0f541eb8e4a861b394c73040d98c2e190a05ac5cf01b23cb405a802701060434020426b8cca13c400c830280a727ac4ea892304d62762003c00700a5031e00380c68463001c118425b800e096a183c00711d5022e003808a85f3001c28b42b3800e0aca17ac0070b510bc600385e285d3001c88340ab800e02aa09ac007026902a600380a885cb001c1e242bd800e28aa14bc0070afd05660039132808f001c0234155800e3e2a094c0070c0504560038580815f001c05740bf800e1df203cc0070bc9013e003866e8083001c0ac4037a1560a5a003c079000e013c24c8bcf21ee0c245f6400780f200dc02780bf092e125424c8309063a0c6c020910f199a001c15e8cdb07e23f1c174870918ce1acc5dc8ba71991010624c8497009e443c03c83090252010424a8351022a331a03cc04f0252010403c803b0e9101e60278155196601e4652849905ca32a41b882f10626001c07384d3182631e428684eb187206946a98a128143028436042f18252010429c8bfa85cf077c4a042e582520fcc02042cd896612ac2864155881e0b340aa42e388262c6a166c499009e43dc1888ca482ab0b8c003404f82aa013c1788c12809f05545b482cd000e013c1878c16859b0bb4172415582aa40c416682e70656001a166c2cd16f60bc609483cb00810b365b28b5f017e0bc4166812900821d9c1f98b8685e30fc41ee8b9f20562e32172c32518250b3638486cb21f105560aa82e5059a001a172c04f05ca3332175c4b30b610a3e833828e85cf125c2fb842285c70c8417140bf85d60b9c05f8229179d02fe1758007017e01e41898c9085cf0bd41788c050afa081c0948bc5008102fe05f8b7516d208a45b240bf85d60be41838bcf05ea0b9c11480bf192d0c1e17a82e7017e307217cc2eb065a001a175c2f505d60b9a17ac2f5184e327c1148bfe85eb0bd4606822f17c90bd6115822d17ad0bc6178821304222f5a178c1e507a62f92175c2070bda310484142e981460b42173c2e705d22f7c10e8be485d3088c1148c7285cf30245eb821f18190b96188831517210b361958313059a2e42171c317092e12646598ca5065a443c5bd42db91f623d422888f685b313ec27f897685a310047e342cd80f233320a3c275189104a6094853f028d0b2e4db8415137d04a609482cd0596446a166c49500460b34226845713990b3624a80231392118c4e242cb82521254165903d13750b2e24a8cd4858f0e6455e42bd8bd63e62124c417162d053e20a8b2c828f0924094c44b028e053c09442b995c60e6c57c4297850226c422889ac8503114c2358af68497086452c424984961254124825984b211948c44259935a11344d5424ba2260d4c1b08bbc8493125412489bb135e11544e24249892a17cc0178aea848f156c24c82c506f9058613a84fd02c1043e34f810e846315b43aa421b9b06081210cd16514aa116c53441e989aa16ca029c0531c35072e339859104e218ac83a91168393059c8198124838f063481484eb1a85070674c821b1ced06e60488026832f2a2c1c18dec8327199432c85fa818f13b48c140c5818a031a009c0130a110646009893c8317004c4cd418180260d6a00fc013003d019e009806682f7004c8d241738026469a0b2c0131cf1058e0098c2c82bf004c3b5415b802642ea041c013010504f60098554826f004c2a540f3802603ca097c013025d049e009861081ab004c06a40278026009a091c01309850486155912b20ea0a5a08ac3692221044671781a91be5043e3738c21035a301a081cdab0352370a080c14d0ebd03ee1f1812281f30b1c2f840f78dce0f1a07ac583068d02e626881c6811f0d9c09340778b7e467203ac013038603f4047402f88de3ac2004c29b1351001600285370012224a00cc0891f6500460e181e2801314fc002c009000a04f407e817300320d3c03a80110fd620043f3815b0cee077c30687fb0a8a01dc82c815d005e1bdc37c8f47001a1bac868875709c218ac26380f880ef200409e87eb0fee03ec0b2907a805f117c03b401180ea00640048005027a004408a909501ee077c05c885710fa19cc017842508be13fc07a402f812e0d3c43c846b02be13344e98a73066e00bc3548712817302e4433807708e222da05cc15d017203f207cc2e10c1a41cc081862b0ae6146434d833681ef04f40028011022a425403a80fd110605740ef88e50173151427f8f46802301d400881df11ca0ea446f401180ea001409e817f0022077c05c88570546086441440b9853e04844314011803201d4004832f000a04f405c81010022215c42f88630c1605940b1907a81eb03f443e88770a8a0442008c60d0202077c00880f701ea41ec225917881ef03f443e887910ee151433980f709fe))) (q (ReplayFast.packedGroup 6 0x148e2d98523195e2b3a200c401060916de2db8f4c8b732b04153835a8b6f0c6c77f421b85ba086c36e42a395320a8c56d41398272360c24145b589b214dc2b2856d0959002600480f9152d0e9e1d3917c8b672aa4291439b9a963a72163c939058e2b221ccc3990b6625941cd8b0e8b670e5c1d789508b5b0fd427284fd004916a601789ba8a0b36641aa8e3680ef01dc27685048b3b0844783415d949228fc5328a61130e03e4306846b02b9152e296854a8b333bac7be81a91d4907062da81c086a30d7c1a84105820a0492239c4731bae04746cd4597927e269a239c11f0232391a200d007018d0fbe58e84511629086e255821a87b319a432e85f8873325a45a18399162502b60568472861b100418683ef07b11656491859313be44f44f344918cd219742fd4245848a04320ecc19903b102c605880ad092207fa2c9c9230a0227921e5c3cb0695157e34285fa8a2b43ec2af8514898b134c26245218aba05621e5c521079515be4de88f3075e26ea15cc56f0571163650c83a9142d160650b8a19075e241a2bfca05141515be7f8894707322b92218c50f08623a5a2b4ca610752298a2b3ca5b14c20e5c53142b5a21e43a42ab8018816b02d40bf82b48ac30d4c1d78397124a24da254ca5712320ebc52a439f894e300201ac03900690e261cf83891425006e254801a8abf43ec67283ed1f3d155634283b48aa31a14321407780ee06422a5c53b0a0915260b882f48a8f409c0d844a9896212a42864035806200d46cd42b9857225122a0c65f0caa17e21eac3d51f2514d64fe8a1d055625c21add0b106b6272a295caeb12860ebc57645058d0a1412291c99513820a7c4cf42d985b2273c28089748a3b26d447c83991395146e0b183848a2f136c1b380028a2b3df41f78f78877f12e41df450f8a1e08a41088e1e8a1f3c0c10b8e3a80cf001403342cf88d20b3a05fc657017d0a062348280831700140c541f78c3607da043c2c5010d036634480d885231614148450b8a6214940028122838f06340e3417585c205d2236c46d1399105e1c882cf13750d767e98199229909b6114822b1c61051e0a38a7904da2b321a9c50b0a1e0aa41558988861708ac10a8e7e84eb0d841ae8dc684e70d4c1854271882e09cc1388275141909ce4fd82731575105e4ed8275148d0f661ec84171ee110162028e868a1f292c15689a28a17273456d82a714e1142602d8497959e0ab44cf443d892e10f41b08dba8a0f286c69b89fc899b007c0204473816201020fbc1f7052909261248b24888f1a2c2fd443d892e3c8a150c43d088e292c1508a98888f30c41538a40887b268c6188996859f11bc2398b2682bb057433b82ce883f14546f4835f1ee506ee0dd8a3a8827002421e4401a06a104c821830c872342a420042e38832107c17140a7860e030c07c85b5014e0e42200c13308c611944d8430b899a3d9422342bb8802013a028c2bb02da0144043819e848b34241858244817f05f432f83cd017d109e0b984268a0b05cc2278635009d140e74989e11e790416083810484eb09bc13a892288873504394872a820b05340808105088513fe23d81a51db63b5c1858ed48987130c7428e69035a3a5a261c4c30366069476f44eb9a52381c0d38df4816b0b0c05a43c9815e0f22270c33109bf01c40ad410985820422068c17b0b8203420e3c6e7038d13460638006899b3d946eb44c39d9606a478b410982120df20dace951ad206d47a844c1a16a25c225fc14101d50a4614880b10409035616180d5004e0104058825e803f007c1a244bd840a08d21a8c3511bc50e461c88ac28977428c89c8b2086a70d841a9835d1ba5109e2fd80e7129107c60f88426896b096457a8aeb08b226ba12cc52b04b112be257896f08c225c2257c46522d112b60ac85aa86230c443ac8f5906263dd2188c31b06221a721fac3f51599129618d8fce893f172c27b449d9d9a3a1c0d48f24893306b40d98e6a892f0d741af8dc08207040c6cf44958aa23af2249caf1004a2adc4d58aef066a2baa248c2c10081014e4f58052891f11344e4448d891a0cac18f8f24891b356c18e8d6088ff439c2fd447d894e12cc2d544398872120a1f3c3e706220c6c6e8447b8e9a0c4418d8e9a86f729546118a4680a7014c491827506f504560ac8115047911e62ce892287e30f3483242d187e20b42074c14502a603a223bc1551fd911d659f846b08a2271a233c6650cb217f2227c1730bf1112623589a0888f0d446f0444385f21882216d02d22763aa2215c297204d0cf619e8fb2800f001c182442980a2066a213c27920c910960e381a0882f0fb41864413861a0fc481a44018782172c091410d8a1604348a48eb687ef33cc18e824487eb26fc592913916590fce057902687bf0f7c1f683ef1e4d0f7e79183f11e6d0f4e1f58e2c87a32c94596846b137d0f362e685c9024506060c0801f088d0e967f883a48797148c02743a5874a25321e3c3c71aca0c246b143c7862a0c7c79c43c582ce04921dcc31d1b750b4e7a282d2876b05cc2fd43b39bd6347c6ea43b19f6637b463e4257831a1b9c08a825705f2048a1cac65f0caa17ea1c7c38f1a7a0cac751438f863a0c7c6a242398472298a1c5cf19045e388a1c3c63b02b10df606e80e30081089e1138e9886eb351c2ff84d902e50dce08a820086e3) (q (ReplayFast.packedGroup 6 0x40fc8a98155026a1814174800903c6024c08940099fee020c0fc800904020e5c55e81cb1605080656481cb164d049e2078015003609842fa85f701ca09f409685690382049c32181ef8cc2198c30b8306824f00940e080d90d2a036c0e781cd015a0dca075ca6114c60e8c52840d99a762b6402dc00906a6016c6c18449159d005613f8014816b197c33282ba815f0994186401583a60b5c0ed82d5057e006c0f7811701b2447c13d8239015e02d429686430cc2144410a801508523e9c7d683b081c3118422a8a68816b06141198214815f076c0e980d904f608e408b911f03de0b5c16a801b000a04b41868fe1016a02bc29d8643002a197c33081270c2a189c1fc851109ed02be0c280ae81b3045c0f781d305ae076c16a801b04f60364070827b077e070410080c901d5038613d82bf01c2036606c81c0841f083c2c340af873e067456c8d3b015e04ac083824b0432118453840af872202bc167898883df074c0ed82d5057e006c29f827b022e07bc11c82110466447c2888215845e110a108c27b022e248c11c840f223e04b41868fe1016a084427e91210a290846536898b14ea0a3c52141ef822e09ec29f81d305ae076c16a82bf0036038410d82330a2214fc10a81ef0bb2084210ac22f042908ce8068428845f166456c421b83b6045c2c0851100360afc16a81db05ae074c29f827b022e038410a821b1516067427990a10491086e69d812d15b215bc08f832c842b043406d844281c30984207812d0382099406d830d0ade345410a80e1055a13ac1da822f034e3b8210aca1b142e192450e42119b1a3ddc1928f9c841f360c3c140e1964e255c1d78b2a80ef01dc10740db833a10a406ac291038d032e6c190a4816702cc75740b5852a0a4c30d912f061902be52c8985054a28f203bc30b1d76084478740418082085432340419e1a084475b401b800a006c13c827d01c2039c288804100c2075404d805f06620c445458589016a035403882b48083006c13d80e701c209e46be827d0a7e16bc348834f03c6144409085931e120e6481782470361006e0028261058e0384073858500c2017c033801b0506468c1888077008208cc63291810c6a18ec0c8815d018d010613082c701ce03842c2806100be019c00d828323460c4403b809b01b6001411e8265036201040b8853b0a5a032c80786570cbe02ba065c249056a027c266404180be039c07080db073e43a4807866904d601040568071043501de1a7853f0a7a14bc03b847d0b5630f406590e880ef1a441038005047a09940d880770492403c0f0c65f0cca02be33482ba80ef16b42d9401b8b0a0b1c07380e101b6001414380af003613642f6840b062214b403b815d80020c6c04f401b8136001426f81c100361a1429d852d02ba109a00dc01b073e0c441ec81e10aea057c0208fb30a3e0d12057c2c7050e03842c2809b01ce036c00282610a7e102c26f81c1015e05762628358815f018402f8067000a0f642a0815f00820a54241815d06da06c403880af1d1d137e7f083e909be0b34058c0b10401137e18883d9056a010405684de8b0b0b1c0f18f0908f3426c50180928817039c2f6840b076e0c441f490e8886b07047f08f0907d20fde84d8d6d01250b1e0ed8d7d01ce074c86a82851cf609fc1a7853f056e0b1c1fb424985c609221fbc59312460e6420e85951f3a10d42dd439988f216ca163c1db1cf6039c18890fd001e09fc16b82bf07ee3f841b98f090cca155c80790e88243070412083d6822716bc1cc894f058e044c2b78591024238f408d8dce8ac3360c101451d8126280c32745078ab63c221ebc0931e110cbe1eb8f6a84cb0cbc86e41ff805e36ca06cc64301b216140ff408b8a3e1dec0458264876b3a546fa811b1b41053e58e814f164d044e1cc891b0ac20ab428e4015833a071c30b818d0dce06740cd8429038e005400b811281a314dc06842638412087460140d18aca15ac0ee80d10bfa181c34581c503be001429c85290a660ed45d281590356000413182ef07650f6e7338f6f1caa0f6c72440d18c0e077c002856b0a520dd40e485390a0e034420781dd0bc6180a283c56b0355051e0a385068c17052c0ab84d08c130aec21146078ad6077c0028539091a077429485330bf606ac4f683a10805180e4fd8a09141e25bc50382ab208d17a61c885e915f917f62b5848c8bf70f343bf43b392060eac50442ff85fe0c0425886d0865b0ecc1968d2306423472196c323065a37622fccdc506be3c9a2f9c99f158e117c56745f1a04e06da2f2cc07042231621efc3df07560d4a1efc925125e23c21e9c3df1c4a0f4c71845e387420e7448445e1891209ca285c3870c6a031c28545dd93fa308c50b40579c120a540fa8299004e05240a580568bb7075c54543c3852e0f0a20dc52314de106c2cb44819e420c7c6af442b890210ac0404597927e165a131c9ef13fa098c4ef45d782de1a3c7f745d182863fe2201c4031219173627481308b970554091425d879a0972049c55b012507460e88d8b063a35ca0e8c32b063e3dd2049c09303a1172602780c70ba1170e22f895c87170e2c74245c1815a080a2dfc9bb15920a74552448f8046118c247429f94820a7c53845978b2e2a741528ae0892f016c24b8a488b330f841f185988b773b9c74f81a91ee916ce7ba89e11d69) (ReplayFast.packedGroup 6 0x75402d81d32242004400d812118fa049c2c983f907b500be02d827b0022002400d81e31a4a025c2e7912105860f141748ff7010a01e454583f91cbe0bd40178497124d00be695839b1c1600bc02e40798dbe083c0e0835880b709f4211401184fe002400d805b011601e429e83690022035406bc5cd0a1903561a7820703c6070c6c7832d071e355c250802f13c23f2c03486c10d921b1c36686a70e9605e40df81bd21b23da42518c888023468c0048079003602bc1b4853f00b6081c00840799afa022c02d80090036001405786b7091214ec31c863f02e2035403c82bc81ab14ec29686390c7e05c415d844f04920742065c93911e60a74498408b80b6002400d9121011614fc1b48207002202bc05cc1e307063c22008c34f18fa0e3c4938d57094200bc7e589e10a6a148c36086c905121b3435380b9032e354400890168173025c0ea8a8b16fa3542045c01b011602bc6be408ba242016c004801b0116121c6c18523124d022e6be80090c7e18e4296853b2242006c002808b0d6e34940f080e509a231f2057c169216e0272045c6b70a91016e02d8279047a09940d84077a1363c2203ac31d063e35fa02dc01b047a448413c82651a560cac1ed40419ece0d546ec402f8172133c2658f7c802b348456c4009825a02bc045820f03ca010403a8009002a006c1308077005e03ec02d80d5026a035c06585f307de3f9437d86e520122a1c2288a8c81af09f412881151acd035602d80d4805f02bc045820f008201d40048015003614fc01784af04b2360c30a90a51f72154416182511f7e04fc0a585c1055e0b8c221402f9376044c0178aea811704b402080af00ea002400a8077021a022c02d849b01ab09845648b23164e26ec88b845f0dee2c7c3758d83154a1834839820103ce2c9413e8a88811701d4057804100ee002408680150a7e3a8424d811280ef29844c3846908d6294429f8a64808302bc03a8009002a010410780d700ee0fac197407781ae0f547bb404180ee0104045875d02ce04ac08380d90a7e0354226846314d503660708a53089a2952020c04107c20f8c2ce8ea481ab035415182a905362ac2057c0750012005400d800504c2081c13c8283025a02bc11e826521c6403409980eb07a214f4297810b016a045406c41338a7e406c7dc8259022504560a7846b0595042e07d80eb15922c8c08589bb02c2428c2a18545163e2c0451883390a39044e2df827515d50366075834f0a06148c6c180d90be503ee2608a1681b709642d484b480ef01dc1f083e31e8501de7a783eb1e7901d60048015003601d407d812700ee036c096850880ef09840938077041e04d40aa824102262884096908b022a04ca0aac27d0d0a07bc2a8411584c2090408982cb054e045209ac3e91f7e0a1a099cac9026a0a6c8408aa4824f08e47fb856681f701d400480150036098413c8283025a036c11e826521c64034093852302160a6407d865f201e053c16582ab0229049e09680050a7614fc296901b154e16fc07d8415016a2b9c1d18b18816b033c20486570169045656684151589044e6c48eb30bba069c779410b959226ec1558b2681f737a46118e590232267a06dcf4b1ad20c8c79f4075825a01d206ac29f149501d600480db01aa01d400a80fb0216083c06180f900ee06ea085c0d514de098410382790506099420d85971f36163c08540fb8012036c03a82610c4603ec057820f00ee1064085cde91df63acc7cd8c231e161c7c14586c70de60ac207dc00901b6035403a8015015e0a8206acd830b0e035206dc6a301f63dec1e78f9480eb3d2c7a983e51e7d0026004812d061a02bc10781c100ea022e045846108ca118c4c2853f1319022e4c4847108de29c429f8a5480eb002418680af041e03540e0812d081e005400d8261011601d44d28c23130628ec15283a3149e14fc52340d5852a0a4c2c1912e80eb01d41a940af84f202bc11e408b83da38e203ac0df0a7614b403a85f50aa2108433086630c2a0f0a03ac07504ca08f41434075800a09e41e6820f03823a8412f89e305423e840da4057896a115423789c4804b273422b89c48013103c00a801b04c20024012853f00ae039413c812d047a099403a81d50116313469284288117022c06a825918462b2c1d18ab681ab2bac54489bb1462063c0ff408b9a4a3ee2017cd83005d01d60048015004a14fc13c823d04ca037c072810b03c60b1429580751406073417482910c86195c8c64075811609ca02bca1714320e8c50340258216002420780150036098413c812d047a009427283f500ae06140758ad914063e2202bc261081e009400d803d0d22448413c80e500ea078c02b8c4d01b5015e13c80051a76148c16081f703ea004c04182e90522031c02b40758a7a09e400282c500ea073c0e6811505d203540094075800a34ec29181f703ea01d2085c283001103ae20b813281b312ec8204009881e005400d8261024e0a1c01e812d001214fc07581c10482042c89080d88217285c25785dc81b3083c075812d01ca03340028d3b15b2036409a82591b063ee408584410406022c08981e2826b2b2415389ba822703940fd834281b3185c30a825905410026096840f04c200941fa8009149229845328335130d0026130812d081e0fd434884e5004a0a1c16180050382090412980d909a6)))) (q (q (ReplayFast.packedGroup 6 0x31ea059c1d500ba01c400a81df0a22043a056c51105860afc0bf8147190901c60ea805d0d6e0b04336815705860afc20781df012e01c4210858d062e02b44fa910e8153438423f407183be00540ea805d0d6e018433680970846163418b83f90d5600040388bdd07ba31fa038c2c3057e061202ec1df010e027402f806101ba026c002810902be017416680de80bb05b40438421013a026c06e80b3000a057c172806100be04241be801501f20314080805d0152435202ec00503b603d429f848306da147c038834d0a7a130c28d85a100b9031687480c5094e0bda07cc09d01360374059800502be018402f8109010e00540b6810101f202a6054810b0a7e03fa07cc1db21aa14fc29184c2818b35b407a85e70a7e1002059c09d01360374043842103b60054059800503be163406e806100be103c084815f015902ce0ef8097049e0b7c18b40ad818a02b41d489f8815b0ea40b84087813a03740ed801503be108c0568161026a02cc0b380f907520c3c0438adc82cf077c00a809d01ba108c0568161026a02cc0cb84230a223c6c0b383f90b49065e288817f1c5e370c7698e7302323c5a059c01501ba108c0568161013600140ed81df016606142c685110b4a059e16c83b9063a389408c8f128167018402f810906fa03740ef809707f202cc0c08317149a157209ac09d02030184355409d82da027400a833681e7179c2ef82f901e604842ab863504b5037e29f8f970026401c178408980e2059c080408784d22a5200ac1d5002a0a14141827d0bee039c207816d03be3fdc69290210852077c560835b06b20a9c69d835b158216340b890470726284200ac1db01be06d404381df0a22039c207816d0012065c82d836b02ae022429f81b70b722b041ad8359055609e400a8134836f14441ad89671b9a05fc28084fb02e106d60738d24832f05b404e418f9e360694216418b9c1e3bbc1ee8ee882ff2ca485c40ad8136435c0be805f02be02b40d08a03096613cc0c0840c815b435c0be816d1fa605fc056810b032d061607c83a9145106060b6815f079105fe19d8fd282f318d431d85c882e718f431b810082e32894500904712e9031650f897313e2288c4fb8459018905a62f5851082cf10fc1a54161952607142114155894e0baa00fd0e9056a12c425b801e829f14442c9840682730694774410d82723a2200ac1df1fea34942148d3b002a0d6a05ac0b5021904e675c81a51ded04d61b18a14814f1a347f7402f8c7618d429684d907e217ec2be802e806f029c01b89af139a116c4e24107820e0fc2099c173088d04c60a1815101d904be2648a6f075e035a095c42f047d01061a88040824f15ac1ba412198ca02ec2f385df05f1029e14080a6823b098c2f241158ab20762089c0710691042e0b684e0820f05fc12b40fb86ba2a4a07cca7b13fd009627c848f004903d60db83db035a382a072c0e1023e04746cb40e19c463c5408d8db881b3038406c80e5044e37d2072c221043e380a070c38b04da3a341168df281b7195c0f040d9844608741128e3c814f45b405340d7851a23bc49a829d11f503560ab866d1f6502e600484db05e60d9c05c40c39f660e042ab8304816f052c00f8380816b0c9c679408d87062a2c046403d807a24841d58a6c807b0eb41d4891e804f009c01e833c815713b4874407580ea0c7418f8d92814f2bf422e8b3c81430d3c36e85e0812718d431d82bc80af096402b80da811b0e041bf80911ae1014615c83a500a1022e8078669016901d66bb832b1ef9017602e80c301f2104a02ec0f90376030a02dc3ab0752242a028c3a712960e344a6403d811a06e200dc163011500461c2808d05b9002600d8009002217bc2f6805c8023002400d803d00a20adc26c847d1fb616bc1038c65069e30f434880110262442c6ab81d1095a459c1bb836f00ea0ca402d4051803600f400486350c76014415f847700b9014600484d904ee006c04985770b4612cc810838700a20352049c0090c7618d400d8005032214440558c7c807b002404985af04fe00f203ac075014243e201ec0090126006c26c8277187a16ac348902102b200f400280e5014e141c0f140a78282349405b83428127002431d86350c8214b429f84d904ee006c002902108ee035c2d8812f096615ec1c3805101aa074c053827b084646340ce80df05fa2d1c01e818104e6024c29581950a1e37fa06ac1e3039e0352028c1db1a4a014406a40d78c7618d429684d9000a035c211827f0576062c0f140d782e2182206acef1050d02ae27880c70156343a053c2bf03a6148204fc41d08222cd2049c4a9223e08e40708ad881170bec24f402f838e0642004c01b001204c4042805c8023000404f832306422e5a004c02f0022002400d912101ca022c16281d303aa0a1c2fa8421086a15a463e8a03014e024c6d18340814f03d430584d108660b92045d1210022006c04581db022e108c493838f18fa0fe4053822b04524502053c59307b608e2045c08b01ca448401780110012006c14381e30bea108409c8ff7013a343c4938c7d219e45fc05383528117448401780110012006c29f8c7d0116076c6be408b8c7e18e4072828703c61084305809c810b134c54d40798a7e35f2017c02f003601e426980d680f300bc00d805d83a20ca418d805b864e35d2017c27d005e) (q (ReplayFast.packedGroup 6 0xec05886e717962e5c670803f02e901c605884cb185500e60588b71065631b2019c0010076003c00580b10dce0b0416190df03fa08140198207096600e4181803f00e2338418c8cc480e302c40ba80a51af101b605886e70352069c5cb4033800200ec01480b10dce05dc5ad8bd117962e845dd8bab177e131c01985190ae201b202ec0010076408201cc00107762e22019c0a3014a2eb486f8bbe800302b4058800100660c745cb4033800202c4019803901ce057201cc31d190900ce0588261021e323c00080331936308401c81870d821b6c02e80b11936308410e8261021e000486f8cef18522fda02ec21d18ae09843738c6d18be090c14584a303d500ce13080b7012e01c4019826105860afc02e823500a5017613082c3057e014c16082c3016a08fa019c0b704c2025c03880b1021e000416082c30922263c01980b50ba6098411a807f023a017205bc0b7016209840878001028a053416182bf000e049420190df021e0b0416182bf0922436c10385a701ae302c5f08c29192502de058898f000200cc130810f05860afc00380bb081e08d428985d3016e01fa05dc2610cba0b0c33482bf0c02100a038c6e7031a0b1415f8070816f04741608145029a0afc11a81250542032c48a89171ca223b203fc6e71816316c621807f041502d62be8017040902c616282bf000e15ac0f140ad863e0002053c4d9024e04dc12d408182223812036c2e100da3f9a02fc3890afd015e003803c803312cc7da81a0802b00ec058400d8a660052004c0e501c2370408c8e2c8007129c17b80ad00be155c7d9814b06fe0bec27480190966000c0048057073e00341ca836d0906005c8a2400d8006155c7d9800902a2050c07680ad0006129c258855700320dfc2788fb300be002402b839f09ea0db424184b709662e942c5844b02a209740a180a705f60e0c20785e71fc604bc11a81e50019015e2ab837f09e213a406a84b70a9614fc079855e800714e4001402182723a8a001c0d50aae02b41bf82fb09d215b425b84a709623ecc00c802100be000c0a584f5096602d42b683750266103c28581dd002e409c301808100ae019205ac55706fe0bec7d9814b0032035405a40038aae3ecc0a5837f05f613c400c80d5094e0d3c001827305ea0e7c2b680b5802e10aa02fc557219e3eca006c00d016a0d9405b83ad16862abc02f8ad6816f25844ad8965122224ac49985bd0ce615148ab40b587560ea4706893a8167035c1d58a6e815f17a407540ad8aae3ecc0a8814306fe0bec056842301d902b62ab8fb302960dfc17d801901aa12cc2ea8035002e17540738261001201cc1e281dd0b6a151c02283fb0925012e057804b016602dc890804b015a0cdc02580b3016e414c05a800b000e135c784870508420d9c06140b7809602b469a83291cb902d6872804b816a34d401d8e630096018a057c0af1c9502ce0598d350ad602d61958e62816702b473180b30097012c1898e4e8167077c05781af1c9502c60248062815f0c7c18e8d351cc602b626990e11c9615ac54d83091c9d015626c805509ea0c141fe830317b205f42f382f9024615e41e0855b1515028623a866a813f11ac2e14093800e078a030c4d900c2024a04ec1a50366062a04dc4990939009e32f8657038e009a008c0112221021e26a8cd68107001c87e407b8ad60212031c00700c501ce29c8008803b0f2c00e82b280e303440f1406b800e35f2033c94307562baa032ce891da20432030c68709aa18d42928563070e172a02fc6ed20b101764f183ab11f9011612482e3013d005e007801700c500d629b8008804f09540ce401589b60022003c01500c2017c003816d00cd00560578007800e0054038810102b9001e0ea8007002a05b401390e1097d009e01380ad03be001c288804502da0b34030806b002a021c041805d01a6056c032805f040e417c04b823f09aa169c8af851b014201cc18b835b08f60f9c01a807b0d4e1b2487c847309fe0382043c0c901d901160038027015a417c0ef8511038a005403582cd00c205b404d80b100ba034c1f9804509aa07a428d8fa4808b119c0d88045048a159a013c01502da02b40434007816601c405a800721ce08fa003c01500e2026c18880b7013a02cc24580b50bfe169c030805f02da077c07685c50292032400384b1096e009c05d40b7802a0c4405a8071016600540b680ed210a052406780ab000e12cc11f817908f901ce2418073091102d6059807100be00540b681db016a17fc87383110a4e137407683b7019e0c1205ac0b300e2017c00a816d013603b406780b502aa439c1828310816b01c4059801502da018407680cd00a6033c06481490d56077c1888007096602c42f880b5029d02ce03880610d5602b60ef8008813b443c2ba911909660172043c14101e101c600a816d097d01760678181086d00de0638304803f00dc56c4015802a017400f815300e21adc030866d03be021c210918b1bf60114069810e810f00042888087190a2ebc0ca408785860afc05682ef13d9007e02e809d00c2017c043842103be026c1be801f000a37ec05b8553008902a60ef918a810f07540434071a11240ea02ec01503be0d3c0ea805d057e19a432e866d0d6e01c405984210152000408785eb01a6256456086e7018a06941378bd5184a306416840c58612) (ReplayFast.packedGroup 6 0x35f42b580071afa14a429b8031001a00140ee803900223f24013802b01660f7c6c181f705ba000c0914027800e35f40ee80270bb60062008c007002235f2013c00720b614e405c401f815202f2008c56b0a7200c429c854f03ae14dc01c81dd000e02f400f83df1a76023401385db005e020c1c2801104fa025c830401f800e02f413c802f1a7602cc6c18485003d00be0cd804d00d90096042808680372a2c5018d6d01f63efa00cc311000231f200bc391015602ba004c4ab00110006073800103ba006a000cf3101ce000406c80250a7200bc00080e7047e00040738005004a14a4299803f01b2006406e803b002d00fe2b58132802f14cc2948539000e3f2400b800500a6248c138825d07e21404024856b033e0104259856105b900ee0eb8024805f08fc00388fd0742276a00cc0190a720096073801b800e000403140199e62039c02580071f92000400d801907a6019a00cc0e7081e112c00c401b887a0b2420285f90a3e3f7c3a88f1f06be36fa00cc23f01b20dea000c0190bce000407384d90075006600d80e70032001c80f83d703c5000600c853f0001006e00c85390185006602484d901ce00bc05a80e3000e34cc87380170032179c2ef805500ee045c02781050036122401290bd01660b4a00dc0e309b20124073802f016a00642f385df009e34cc03f803f020a01f400380551f92439c00d8369011a029c0528095014e0734052401b800e3f24024836d0036044c05281cd0129006e19c909b0c4207c40cd40198092136400d8018806b02741d680a0805f05f425980090341006e29f8635009218ec0518005211200d40174009897215f41f840018c820004003816b01ce3be400280610a6e00bc00d857d0b46014c03780b700120b64218896a8037001429b806109b20644002842300360142000c0050c6a13642f7859f0bd601fc000816301363af4037805e804b009426c80b101ce03140c68495009214a405f80190d1602ec07b8621007e07c40eb90d4803316bc00c85aa818b02c4061c0e7004a01bc0ef80bd8bc60eca05dc00500fe04ca05ac09b1ae102ae167846d01d5025e21d918c80db2a2c2778384805700ac79885b680c7036411f803c808f001c784403b825616ba015c0e7098500960128168802b005477e8223041a39da010c16f0bae045c01080ef02de001c05a8046804300ac0778131016a144401d806d14420c446b6831b004100ae003816f022e175c28881d3005602d405580971e6a016a027c635009d016629f853700d500ae0158d5f00b23ccc05d8fd500c502ee0158d5f00763c8425280598056357c02c90e11e4101667e8856b15363f32015c0591abe120471483151e5615ac015409995162b62043c6b506fd01de21090268097365c0438e2f0096349c03b8e25005a0c4c71340878096349c03b90e11c49012e03b8e25065638bc6f9856b09ae0ca418a80431c56389c7028fbb09d2069c716808706c2012c26780991c25013e31d804e816f01dc7988e2480ef01dc18e8e2e80ef001c03b856b1af901de0038539010a144408b807703c5027e04f8488803b10ec00e400182f6149429884b30002155205ac13f0ec902ae0b780cd0b35029e0b98438813f4144241409d85b6027c4af845312c9009669980e703be17ac26a82671882005c012854d09ce05541b881290979026e0e180fd027902260d5805a80cf019c1ce83a112a901be844806e800318d4000406f80de0082040c00321d21942037c007063a039c04480811f920bb40538f1b00de0fe42d2806680df039c04d80a7221e43a405b84b1000601941a583ed023601bc4d5408985da029c073831d061202d404e910f21d202ac25884f100060de405280890ada35f204ec31d05da0fe4033809d1b0d02de88790e90962000c5b68379014902d60c78eec814f039c1a7908900420d7c04dc0a70205008624e809b0041029e05381a5036636d2053cda5035a3672000c001014d01860008060803b000400e4037800200da058c001024102b600082ba814b00041be40a38002109204bc0010851020e000823080ff000412d407d80020be203dc001052d01c60008158808f0004023406d80021c72027c001009d01a60e78ebc804b31042e34023804a428c0118cbf16410176003805b80b624241d68a24807f2e941ca40398a5214e401883c5219e3eb419f40338a6614e4179403185ce37ea016c03b010500ae26b8a9a802b00ac71d8015065634a200ac02b1c7637d42658d99006238540168e330076020c71a8015030e1b0438585171c6e14148794015805a38cc6fa802b1c7606a400a8e06805b00ac18e8e3a805700ac719856b09a62a6c1848e3480574384694807b062a38d2014c21d0412087c6f8400180023cc40748001005200ac87380b1006500ae01680291b22000405890e7077a01b45cb802b16c22dc45ad834f0996085c0c486c90d4e2dbc5b0806900fa2dca016c0291b2200041de832b005a1b9c0d380b117ee31b45e582170146060c36486b10072341408d80bc80730dac000402980521aac00040298162000401d802900672d9c1958c20805301740008d2d000200ec0198157067e00a2019c0b117ee0cac5b0402980e2000401d806d00521b9c0bb80330072085c05181890d9600fc271832b17362e0c5b7857305c2146435f403f8002))) (q (ReplayFast.packedGroup 4 0x4a00cc0070031007654d83c68033005400181e30002008200bc0030356005402e400f802a001c00740158ad6005429c905b0031005600a80010bb6000c01980d0802b14a42998003003614e400a8017003a02042e8833e803b443c1808c3301a1005e2b580390ada159429485330006006c0ef80050a7214dc045807b002e122409d806505f60d1a00ac56d0aca14a429c8533000a005404580db003a02b200ac5290a66000c00d80050ad600e409381dd0a7214dc17f837920b6027c00b8045083e0194301400f80f2002e047800509b6000c0058f0900c60bdc2be8163003d002e01980070006002c11d80150079002e0058003046a15942b680710a6e2e92005c003046a416c29f84db1f7616bc096907d001e002c17b800d0045005600180150052012c11482131ce9008e82580ef066e40cc0118421000e011c1c28d6d0111008e2108fbb000e19643308193006e33d42228f090326001484d81650346008c032805a803f0cdc7d940118332041a006c4d5001a13a4199400da1e2003426a835702620e1400380c0801b17ac8774003801a000c00f400d801a001c039853f0a720d9c1b58f0900b60e0c0468025002200b404c824d1a76047c096856f06ca118c1d588fa80233c24046805b07022ec40488fa7006a06bc56c4003800e) (q (ReplayFast.packedGroup 3 0x54049801507ee011a008c1170845003e00182370013000400a80570012003c00180190036144400889268037045c0044019822e16ba008c48d044201d2004c00900160094000800f002a14f400e89268013000400181c8800b000c07780018002005400180210126001400a8026800b0014008800d001614f429780010006071400480190036045400940058002000c010800b0a7e14f429780150d2200a400f8069000a0062014c0010006008400a8093004f11e40234011800608fc00180d9002a015a005c01500d500160028010800f001c0054009800a0022012c00707bd008e00280da803f00142fd4013800a) (ReplayFast.packedGroup 2 0x5400084d315360044002842100220004269800b002a001429780230006010c549800d001e4632000c059002a001c0008009002e0014008800b000631f41ff84f5140607cc009400f80b209940074009801614fc00440118032000c00880208033))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22836 : (runProg 6 (evenMask 217) (s22836,get4 s22836 0) p22836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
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
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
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
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h36 h40 h74 h76 h82 h84 h86 h88 h100 h104 h106 h112 h118
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u88 (R u86 Z1106 86) 88) 118)
  have u94 := (R u118 (R u88 (R u86 Z1117 86) 88) 118)
  have u70 := (R u118 (R u88 (R u86 Z1118 86) 88) 118)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22836 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4250 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1285,(R Z5265 u84 84),Z1285,Z1285⟩,⟨Z2229,(R Z6170 u82 82),Z2229,Z2229⟩,⟨Z3122,(R (R Z7050 u74 74) u82 82),Z3122,Z3122⟩⟩,⟨⟨(R u15 Z320 15),Z4546,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1433,(R Z5618 u106 106),Z1433,Z1433⟩,⟨(R (R Z2396 u106 106) u112 112),Z6474,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u63 Z3273 63),(R Z7224 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4773 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1813 u100 100),(R (R Z5819 u106 106) u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2667 36),Z6686,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3619,(R Z7584 u94 94),Z3619,Z3619⟩⟩,⟨⟨Z878,Z5103,Z878,Z878⟩,⟨(R Z2025 u104 104),Z5996,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2953 113),Z6862,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3885,Z7775,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4360,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1301,(R Z5301 u84 84),Z1301,Z1301⟩,⟨(R u76 Z2278 76),(R Z6222 u82 82),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3175,(R Z7106 u74 74),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z408 1),Z4632,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1506,(R Z5676 u112 112),Z1506,Z1506⟩,⟨(R u49 Z2511 49),Z6534,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3372,(R Z7253 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z694,Z4823,Z694,Z694⟩,⟨(R u36 Z1832 36),(R Z5846 u106 106),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2738 113),(R Z6727 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3718,Z7647,Z3718,Z3718⟩⟩,⟨⟨(R Z967 u84 84),Z5143,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 (R u36 Z2043 36) 40),(R (R Z6030 u70 70) u74 74),(R u40 (R u36 Z2043 36) 40),(R u40 (R u36 Z2043 36) 40)⟩,⟨Z2995,(R (R (R Z6906 u70 70) u82 82) u94 94),Z2995,Z2995⟩,Z4016⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4426,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1341,(R Z5528 u112 112),Z1341,Z1341⟩,⟨Z2342,Z6274,Z2342,Z2342⟩,⟨(R u118 Z3220 118),(R Z7129 u74 74),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R Z483 u12 12),Z4676,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5729,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2538 113),Z6566,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3488,(R Z7297 u85 85),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z743 79),Z4868,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1906,(R Z5869 u112 112),Z1906,Z1906⟩,⟨(R u118 Z2800 118),(R Z6759 u82 82),(R u118 Z2800 118),(R u118 Z2800 118)⟩,⟨Z3765,(R Z7694 u94 94),Z3765,Z3765⟩⟩,⟨⟨(R Z1048 u22 22),(R Z5177 u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2125,(R Z6079 u70 70),Z2125,Z2125⟩,⟨(R u127 Z3049 127),(R Z6978 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4138⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4496,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1394,(R (R Z5568 u106 106) u112 112),Z1394,Z1394⟩,⟨Z2359,Z6410,Z2359,Z2359⟩,⟨(R u127 Z3254 127),(R Z7169 u74 74),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4720 u112 112),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5752,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2596 49),Z6618,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3566,(R Z7352 u94 94),Z3566,Z3566⟩⟩,⟨⟨(R u15 Z766 15),(R Z4898 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 Z1939 40),(R Z5958 u74 74),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R (R Z2881 u24 24) u54 54),Z6826,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,⟨Z3860,Z7742,Z3860,Z3860⟩⟩,⟨⟨(R u88 Z1228 88),(R Z5229 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2147,(R (R Z6126 u74 74) u94 94),Z2147,Z2147⟩,⟨Z3101,(R Z7012 u70 70),Z3101,Z3101⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4322,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1289,(R (R Z5281 u84 84) u112 112),Z1289,Z1289⟩,⟨Z2238,(R Z6188 u82 82),Z2238,Z2238⟩,⟨(R u63 Z3126 63),(R Z7058 u74 74),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4598,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1447,(R (R Z5634 u106 106) u112 112),Z1447,Z1447⟩,⟨(R (R Z2400 u106 106) u112 112),Z6484,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3294 127),(R Z7234 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4780 u84 84) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u40 (R u36 Z1819 36) 40),(R Z5828 u112 112),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R Z2694 u100 100),Z6692,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3641,Z7604,Z3641,Z3641⟩⟩,⟨⟨Z888,(R Z5111 u112 112),Z888,Z888⟩,⟨(R u40 (R u36 Z2031 36) 40),Z6006,(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,⟨Z2961,Z6874,Z2961,Z2961⟩,⟨Z3978,Z7791,Z3978,Z3978⟩⟩⟩,⟨⟨⟨Z35,Z4378,Z35,Z35⟩,⟨Z1305,(R Z5310 u84 84),Z1305,Z1305⟩,⟨Z2318,(R Z6234 u85 85),Z2318,Z2318⟩,⟨(R Z3198 u54 54),(R Z7112 u74 74),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u1 Z424 1),Z4644,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1513,(R Z5692 u106 106),Z1513,Z1513⟩,⟨(R u113 Z2526 113),Z6540,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3380,(R Z7262 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R Z4831 u106 106),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u40 (R u36 Z1836 36) 40),(R Z5850 u106 106),(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R u118 (R u86 Z2783 86) 118),(R (R Z6737 u74 74) u94 94),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,⟨Z3735,Z7654,Z3735,Z3735⟩⟩,⟨⟨Z974,Z5147,Z974,Z974⟩,⟨(R u40 (R u36 Z2047 36) 40),(R Z6040 u70 70),(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨Z3006,(R Z6919 u70 70),Z3006,Z3006⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4444 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1355,(R Z5535 u106 106),Z1355,Z1355⟩,⟨Z2347,Z6282,Z2347,Z2347⟩,⟨(R u63 Z3237 63),(R Z7134 u74 74),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4690,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1619,(R (R Z5734 u106 106) u112 112),Z1619,Z1619⟩,⟨(R u49 Z2544 49),Z6580,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3495,Z7324,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z747 79),Z4877,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1920,(R Z5883 u74 74),Z1920,Z1920⟩,⟨(R u63 Z2826 63),Z6767,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3794,(R Z7722 u94 94),Z3794,Z3794⟩⟩,⟨⟨(R Z1153 u24 24),Z5186,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2134 u106 106),(R Z6088 u70 70),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3057 127),(R (R Z6984 u70 70) u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4156⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4504,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1399,(R Z5577 u112 112),Z1399,Z1399⟩,⟨Z2363,Z6430,Z2363,Z2363⟩,⟨(R u127 Z3259 127),(R (R Z7177 u82 82) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4730,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5797 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),Z6655,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3582,Z7359,Z3582,Z3582⟩⟩,⟨⟨(R u79 Z786 79),Z4902,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u118 Z1958 118),(R Z5964 u82 82),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2896 118),(R Z6835 u94 94),(R u118 Z2896 118),(R u118 Z2896 118)⟩,⟨Z3866,Z7747,Z3866,Z3866⟩⟩,⟨⟨Z1256,(R Z5235 u84 84),Z1256,Z1256⟩,⟨Z2152,(R Z6131 u74 74),Z2152,Z2152⟩,⟨Z3110,(R Z7027 u70 70),Z3110,Z3110⟩,(R Z4208 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4342 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1293,(R (R Z5288 u84 84) u112 112),Z1293,Z1293⟩,⟨(R u36 Z2244 36),(R Z6195 u82 82),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3151 127),(R Z7067 u74 74),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4608 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1492,(R Z5643 u112 112),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6500 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3316 u112 112),(R (R Z7240 u82 82) u94 94),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4809 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u40 (R u36 Z1823 36) 40),Z5835,(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6707,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3668,Z7631,Z3668,Z3668⟩⟩,⟨⟨Z923,(R Z5120 u106 106),Z923,Z923⟩,⟨(R u40 (R u36 Z2035 36) 40),Z6012,(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨Z2978,Z6880,Z2978,Z2978⟩,⟨Z3990,Z7833,Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4400,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1314,(R (R Z5490 u106 106) u112 112),Z1314,Z1314⟩,⟨Z2327,Z6248,Z2327,Z2327⟩,⟨(R Z3202 u54 54),(R Z7117 u74 74),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4656 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1522 u22 22),(R Z5704 u112 112),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2530 113),Z6551,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3418,(R Z7282 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z727 15),(R Z4842 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1873,Z5854,Z1873,Z1873⟩,⟨(R u118 Z2790 118),(R Z6744 u74 74),(R u118 Z2790 118),(R u118 Z2790 118)⟩,⟨Z3746,Z7677,Z3746,Z3746⟩⟩,⟨⟨Z984,Z5164,Z984,Z984⟩,⟨(R u40 Z2054 40),(R (R Z6058 u70 70) u94 94),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R Z3015 u106 106),(R Z6924 u70 70),(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z4040⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4460,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1369,(R Z5552 u106 106),Z1369,Z1369⟩,⟨Z2351,(R Z6316 u85 85),Z2351,Z2351⟩,⟨(R u63 Z3244 63),(R Z7158 u74 74),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4700,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1630 u24 24),(R Z5739 u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2551 49),Z6590,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3522,Z7339,Z3522,Z3522⟩⟩,⟨⟨(R u79 Z751 79),Z4882,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1925 40),Z5915,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u127 Z2841 127),Z6774,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3830,(R Z7727 u94 94),Z3830,Z3830⟩⟩,⟨⟨(R Z1181 u85 85),Z5191,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2139,(R Z6098 u70 70),Z2139,Z2139⟩,⟨Z3068,(R Z6992 u70 70),Z3068,Z3068⟩,Z4166⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4520,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1407,(R Z5583 u112 112),Z1407,Z1407⟩,⟨Z2367,Z6440,Z2367,Z2367⟩,⟨(R u63 Z3265 63),(R Z7184 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u76 Z616 76),Z4757,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1737,(R Z5801 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2634 113),Z6663,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3596,Z7387,Z3596,Z3596⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5066 u84 84) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u40 Z1978 40),Z5978,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u49 Z2920 49),Z6842,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3875,Z7758,Z3875,Z3875⟩⟩,⟨⟨Z1262,(R (R Z5243 u84 84) u112 112),Z1262,Z1262⟩,⟨Z2156,(R Z6150 u74 74),Z2156,Z2156⟩,⟨Z3114,(R (R Z7040 u74 74) u82 82),Z3114,Z3114⟩,(R Z4224 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4352,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1297,(R (R Z5295 u84 84) u106 106),Z1297,Z1297⟩,⟨(R u36 Z2253 36),(R Z6210 u82 82),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u127 Z3162 127),(R Z7097 u74 74),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u40 Z366 40),Z4618,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5659 u112 112),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6519 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3324,(R (R Z7247 u82 82) u94 94),Z3324,Z3324⟩⟩,⟨⟨Z688,Z4817,Z688,Z688⟩,⟨(R u36 Z1828 36),(R Z5840 u106 106),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2719 49),(R Z6715 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3699,(R Z7642 u94 94),Z3699,Z3699⟩⟩,⟨⟨Z961,Z5135,Z961,Z961⟩,⟨(R u40 Z2039 40),Z6019,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2987,(R (R (R Z6890 u70 70) u74 74) u94 94),Z2987,Z2987⟩,⟨Z4002,Z7843,Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4410,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5514 u106 106),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2331,Z6256,Z2331,Z2331⟩,⟨(R u118 Z3211 118),(R (R Z7124 u74 74) u94 94),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z476,(R Z4664 u106 106),Z476,Z476⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5721 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),Z6556,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3456,(R Z7287 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z734 15),(R Z4852 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1899,(R Z5863 u112 112),Z1899,Z1899⟩,⟨(R u118 (R u86 Z2795 86) 118),(R Z6752 u82 82),(R u118 (R u86 Z2795 86) 118),(R u118 (R u86 Z2795 86) 118)⟩,⟨Z3760,(R Z7688 u94 94),Z3760,Z3760⟩⟩,⟨⟨Z1037,(R Z5173 u106 106),Z1037,Z1037⟩,⟨Z2105,(R Z6068 u70 70),Z2105,Z2105⟩,⟨(R u63 Z3024 63),(R (R Z6971 u70 70) u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨Z141,Z4478,Z141,Z141⟩,⟨Z1388,Z5558,Z1388,Z1388⟩,⟨Z2355,Z6402,Z2355,Z2355⟩,⟨(R u127 Z3250 127),(R Z7163 u74 74),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4712 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1655 u94 94),(R Z5748 u112 112),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6599,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3543,(R Z7345 u94 94),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z757 79),Z4889,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1931,Z5943,Z1931,Z1931⟩,⟨(R u127 Z2850 127),(R Z6790 u85 85),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3848,Z7736,Z3848,Z3848⟩⟩,⟨⟨(R u88 Z1218 88),(R Z5224 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2143,(R Z6106 u74 74),Z2143,Z2143⟩,⟨Z3093,(R Z6998 u70 70),Z3093,Z3093⟩,(R Z4176 u112 112)⟩⟩,⟨⟨⟨Z269,(R Z4538 u112 112),Z269,Z269⟩,⟨(R u76 Z1423 76),(R Z5601 u106 106),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2383,Z6456,Z2383,Z2383⟩,⟨(R u63 Z3269 63),(R Z7217 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4765,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1763 u106 106),(R Z5811 u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2647,Z6674,Z2647,Z2647⟩,⟨Z3615,(R Z7450 u85 85),Z3615,Z3615⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5088,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2016,Z5991,Z2016,Z2016⟩,⟨(R u113 Z2943 113),Z6850,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3880,Z7763,Z3880,Z3880⟩⟩,⟨⟨Z1273,(R Z5255 u84 84),Z1273,Z1273⟩,⟨Z2217,(R Z6159 u74 74),Z2217,Z2217⟩,⟨Z3118,(R (R Z7044 u74 74) u82 82),Z3118,Z3118⟩,(R (R Z4240 u84 84) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4252 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1286,(R Z5266 u84 84),Z1286,Z1286⟩,⟨Z2230,(R Z6182 u82 82),Z2230,Z2230⟩,⟨Z3123,(R (R Z7052 u74 74) u82 82),Z3123,Z3123⟩⟩,⟨⟨(R u79 Z328 79),Z4550,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u76 Z1436 76),(R Z5621 u112 112),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6476,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3274 63),(R Z7226 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4775 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1814 u100 100),(R Z5822 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2669,Z6687,Z2669,Z2669⟩,⟨Z3620,(R Z7585 u94 94),Z3620,Z3620⟩⟩,⟨⟨(R Z885 u22 22),Z5104,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z2027 u104 104),Z5998,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2955 113),Z6870,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3886,Z7784,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4362,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1302,(R (R Z5303 u84 84) u112 112),Z1302,Z1302⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R Z6224 u82 82),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨Z3177,(R (R Z7107 u74 74) u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z414 1),(R Z4634 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1507,(R Z5683 u112 112),Z1507,Z1507⟩,⟨(R u49 Z2518 49),Z6535,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3375,(R Z7254 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z695,Z4824,Z695,Z695⟩,⟨(R u36 Z1833 36),(R (R Z5847 u106 106) u112 112),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2743 113),(R Z6728 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3719,Z7648,Z3719,Z3719⟩⟩,⟨⟨Z969,(R Z5144 u112 112),Z969,Z969⟩,⟨(R u40 Z2044 40),(R (R Z6031 u70 70) u74 74),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2998,(R (R Z6907 u70 70) u82 82),Z2998,Z2998⟩,Z4020⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4434,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1343,Z5529,Z1343,Z1343⟩,⟨Z2343,Z6276,Z2343,Z2343⟩,⟨(R Z3226 u94 94),(R Z7131 u74 74),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z484,(R Z4678 u112 112),Z484,Z484⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5731,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2540 113),Z6567,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3489,(R Z7299 u85 85),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z744 79),(R Z4869 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1911,(R Z5870 u112 112),Z1911,Z1911⟩,⟨(R u63 Z2814 63),(R Z6760 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3769,(R Z7696 u94 94),Z3769,Z3769⟩⟩,⟨⟨Z1129,(R Z5179 u112 112),Z1129,Z1129⟩,⟨(R Z2130 u106 106),(R Z6082 u70 70),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3050 127),(R Z6979 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4142⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4498 u112 112),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1395,(R Z5569 u106 106),Z1395,Z1395⟩,⟨Z2360,Z6411,Z2360,Z2360⟩,⟨(R u127 Z3256 127),(R Z7171 u74 74),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u76 Z609 76),Z4724,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5792 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2598 49),Z6619,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3572,Z7353,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z767 15),(R Z4899 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1942,(R Z5959 u74 74),Z1942,Z1942⟩,⟨(R u118 Z2886 118),(R Z6829 u94 94),(R u118 Z2886 118),(R u118 Z2886 118)⟩,⟨Z3861,Z7743,Z3861,Z3861⟩⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5231 u84 84) u112 112),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2148,(R (R Z6127 u74 74) u94 94),Z2148,Z2148⟩,⟨Z3105,(R Z7013 u70 70),Z3105,Z3105⟩,(R Z4194 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4326,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1290,(R Z5282 u84 84),Z1290,Z1290⟩,⟨Z2240,(R (R Z6190 u82 82) u94 94),Z2240,Z2240⟩,⟨(R u63 Z3127 63),(R Z7062 u74 74),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4600,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1452,(R Z5636 u106 106),Z1452,Z1452⟩,⟨Z2401,(R Z6494 u94 94),Z2401,Z2401⟩,⟨(R u127 Z3295 127),(R Z7235 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4781 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u36 Z1820 36),(R Z5832 u112 112),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2695 u84 84),Z6699,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3661,Z7623,Z3661,Z3661⟩⟩,⟨⟨(R Z889 u22 22),Z5112,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u40 Z2032 40),Z6007,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2965,Z6875,Z2965,Z2965⟩,⟨Z3980,Z7795,Z3980,Z3980⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4386,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1306,(R Z5312 u84 84),Z1306,Z1306⟩,⟨Z2319,Z6242,Z2319,Z2319⟩,⟨(R Z3199 u54 54),(R Z7113 u74 74),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u1 Z426 1),Z4648,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1516,(R Z5694 u112 112),Z1516,Z1516⟩,⟨(R u113 Z2527 113),Z6546,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3412,(R Z7264 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4834 u112 112),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u40 (R u36 Z1837 36) 40),(R Z5851 u106 106),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u118 Z2787 118),(R Z6738 u74 74),(R u118 Z2787 118),(R u118 Z2787 118)⟩,⟨Z3739,Z7655,Z3739,Z3739⟩⟩,⟨⟨Z978,(R Z5158 u106 106),Z978,Z978⟩,⟨(R u40 (R u36 Z2048 36) 40),(R (R Z6042 u70 70) u85 85),(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨(R Z3012 u106 106),(R Z6920 u70 70),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4450,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1356,(R Z5538 u112 112),Z1356,Z1356⟩,⟨Z2348,Z6283,Z2348,Z2348⟩,⟨(R u63 Z3238 63),(R Z7136 u74 74),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4692,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1627 u24 24),(R Z5735 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2545 49),Z6583,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3496,(R Z7332 u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z748 79),(R Z4879 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1922,(R Z5895 u85 85),Z1922,Z1922⟩,⟨(R u127 Z2834 127),(R Z6768 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3823,(R Z7723 u94 94),Z3823,Z3823⟩⟩,⟨⟨(R Z1154 u24 24),(R Z5187 u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2135,(R Z6090 u70 70),Z2135,Z2135⟩,⟨(R u127 Z3061 127),(R (R Z6988 u70 70) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4160⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4510,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1401,Z5580,Z1401,Z1401⟩,⟨Z2364,Z6436,Z2364,Z2364⟩,⟨(R u127 Z3260 127),(R Z7178 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z4732,(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5798 u106 106) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),Z6659,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3589,Z7361,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z787 79),(R Z5059 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u118 Z1967 118),Z5966,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 (R u88 Z2898 88) 118),(R Z6836 u94 94),(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩,⟨Z3868,Z7754,Z3868,Z3868⟩⟩,⟨⟨Z1257,(R Z5236 u84 84),Z1257,Z1257⟩,⟨Z2153,(R Z6135 u74 74),Z2153,Z2153⟩,⟨Z3111,(R Z7028 u70 70),Z3111,Z3111⟩,(R Z4210 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4344 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1294,(R Z5289 u84 84),Z1294,Z1294⟩,⟨(R u36 Z2247 36),(R Z6196 u82 82),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3152 127),(R (R Z7070 u74 74) u85 85),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4610,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5648 u112 112),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6510 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,(R (R Z7243 u82 82) u94 94),Z3317,Z3317⟩⟩,⟨⟨Z669,Z4813,Z669,Z669⟩,⟨(R u40 (R u36 Z1824 36) 40),Z5836,(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6708,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3670,(R Z7633 u94 94),Z3670,Z3670⟩⟩,⟨⟨Z924,Z5127,Z924,Z924⟩,⟨(R u40 (R u36 Z2036 36) 40),Z6015,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨Z2981,Z6882,Z2981,Z2981⟩,⟨Z3992,Z7836,Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4404,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1318,(R Z5499 u112 112),Z1318,Z1318⟩,⟨Z2328,(R Z6250 u94 94),Z2328,Z2328⟩,⟨(R Z3203 u54 54),(R (R Z7118 u74 74) u94 94),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4658 u106 106) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1525 u22 22),Z5706,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2531 113),Z6552,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3420,(R Z7283 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z730 15),(R Z4845 u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1893,(R Z5857 u112 112),Z1893,Z1893⟩,⟨(R u118 (R u86 Z2792 86) 118),(R Z6745 u74 74),(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,⟨Z3756,Z7679,Z3756,Z3756⟩⟩,⟨⟨Z985,(R Z5168 u112 112),Z985,Z985⟩,⟨Z2083,(R Z6062 u70 70),Z2083,Z2083⟩,⟨(R Z3016 u106 106),(R Z6928 u70 70),(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4462,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1371,Z5554,Z1371,Z1371⟩,⟨Z2352,(R Z6330 u85 85),Z2352,Z2352⟩,⟨(R u63 Z3247 63),(R Z7159 u74 74),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4706,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1631 u24 24),Z5741,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6591,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3524,Z7340,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z752 79),(R Z4883 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 Z1926 40),Z5931,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u127 Z2846 127),Z6775,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3832,(R Z7729 u94 94),Z3832,Z3832⟩⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),Z5192,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2140,(R Z6099 u70 70),Z2140,Z2140⟩,⟨Z3071,(R Z6993 u70 70),Z3071,Z3071⟩,Z4170⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z4522,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1409,Z5584,Z1409,Z1409⟩,⟨Z2368,(R Z6452 u94 94),Z2368,Z2368⟩,⟨(R u63 Z3266 63),(R Z7185 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),(R Z4761 u106 106),(R u76 (R Z617 u74 74) 76),(R u76 (R Z617 u74 74) 76)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5803 u112 112),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2635 113),Z6664,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3602,Z7388,Z3602,Z3602⟩⟩,⟨⟨Z811,(R (R Z5069 u84 84) u112 112),Z811,Z811⟩,⟨(R u40 Z1980 40),(R Z5986 u94 94),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u49 Z2921 49),Z6843,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3876,Z7759,Z3876,Z3876⟩⟩,⟨⟨Z1265,(R Z5244 u84 84),Z1265,Z1265⟩,⟨Z2191,(R Z6155 u74 74),Z2191,Z2191⟩,⟨Z3115,(R (R Z7041 u74 74) u82 82),Z3115,Z3115⟩,(R (R Z4226 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4354 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1298,(R (R Z5296 u84 84) u106 106),Z1298,Z1298⟩,⟨Z2254,(R Z6214 u82 82),Z2254,Z2254⟩,⟨(R u127 Z3163 127),(R Z7098 u74 74),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4620,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1501,Z5660,Z1501,Z1501⟩,⟨(R u40 Z2465 40),(R Z6522 u94 94),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3325,(R Z7248 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z689,Z4818,Z689,Z689⟩,⟨(R u40 (R u36 Z1829 36) 40),(R Z5841 u106 106),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R Z6720 u70 70) u94 94),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3701,Z7643,Z3701,Z3701⟩⟩,⟨⟨(R Z964 u84 84),Z5136,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 Z2040 40),Z6026,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2989,(R (R Z6891 u70 70) u74 74),Z2989,Z2989⟩,⟨Z4004,Z7845,Z4004,Z4004⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4418,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1338 u74 74) u82 82),Z5521,(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2338,Z6260,Z2338,Z2338⟩,⟨(R u118 Z3214 118),(R (R Z7125 u74 74) u94 94),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z478,(R Z4668 u106 106),Z478,Z478⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5723,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2535 113),Z6558,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3458,(R Z7289 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z737 15),Z4856,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1900,(R Z5864 u112 112),Z1900,Z1900⟩,⟨(R u118 (R u86 Z2797 86) 118),(R (R Z6753 u82 82) u94 94),(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,⟨Z3762,(R Z7689 u94 94),Z3762,Z3762⟩⟩,⟨⟨Z1038,(R (R Z5174 u106 106) u112 112),Z1038,Z1038⟩,⟨Z2108,(R Z6070 u70 70),Z2108,Z2108⟩,⟨(R u63 Z3025 63),(R Z6972 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4480,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1390,(R Z5559 u106 106),Z1390,Z1390⟩,⟨Z2356,(R Z6406 u94 94),Z2356,Z2356⟩,⟨(R u127 Z3251 127),(R Z7164 u74 74),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4714 u112 112),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1659,(R Z5749 u112 112),Z1659,Z1659⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6600,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3553,(R Z7348 u94 94),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z760 15),(R Z4890 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1933,(R Z5954 u70 70),Z1933,Z1933⟩,⟨(R u127 Z2852 127),Z6819,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3854,Z7737,Z3854,Z3854⟩⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R Z5226 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2144,(R Z6118 u74 74),Z2144,Z2144⟩,⟨Z3094,(R Z7000 u70 70),Z3094,Z3094⟩,Z4178⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z4540 u112 112),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u76 Z1426 76),(R Z5604 u112 112),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2384,Z6458,Z2384,Z2384⟩,⟨(R u63 Z3270 63),(R Z7218 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4767,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1808,(R Z5812 u112 112),Z1808,Z1808⟩,⟨(R u36 Z2664 36),Z6676,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3616,(R Z7479 u85 85),Z3616,Z3616⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5090,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2019,Z5992,Z2019,Z2019⟩,⟨(R u113 Z2946 113),Z6851,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3881,Z7765,Z3881,Z3881⟩⟩,⟨⟨Z1277,(R Z5259 u84 84),Z1277,Z1277⟩,⟨Z2218,(R Z6160 u74 74),Z2218,Z2218⟩,⟨Z3119,(R (R Z7047 u74 74) u82 82),Z3119,Z3119⟩,(R Z4242 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4314,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1287,(R Z5277 u84 84),Z1287,Z1287⟩,⟨Z2236,(R Z6184 u82 82),Z2236,Z2236⟩,⟨Z3124,(R Z7056 u74 74),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z331 79),Z4592,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u76 Z1439 76),Z5623,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2398 u112 112),Z6482,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3291 127),(R (R Z7227 u82 82) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4776 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1815 u100 100),(R Z5824 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2678,Z6690,Z2678,Z2678⟩,⟨Z3637,(R Z7587 u94 94),Z3637,Z3637⟩⟩,⟨⟨(R Z886 u22 22),Z5106,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R Z2028 u104 104),Z5999,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2956 113),Z6871,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3927,Z7786,Z3927,Z3927⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4366,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1303,(R (R Z5307 u84 84) u112 112),Z1303,Z1303⟩,⟨Z2295,(R Z6230 u82 82),Z2295,Z2295⟩,⟨Z3190,(R Z7108 u74 74),Z3190,Z3190⟩⟩,⟨⟨(R u1 Z415 1),(R Z4636 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1510,(R (R Z5689 u106 106) u112 112),Z1510,Z1510⟩,⟨(R u49 Z2524 49),Z6536,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3376,(R Z7256 u82 82),Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u94 94),Z4825,(R (R (R Z718 u70 70) u74 74) u94 94),(R (R (R Z718 u70 70) u74 74) u94 94)⟩,⟨(R u36 Z1834 36),(R (R Z5848 u106 106) u112 112),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u118 Z2781 118),(R (R Z6731 u74 74) u82 82),(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3722,Z7649,Z3722,Z3722⟩⟩,⟨⟨Z972,Z5145,Z972,Z972⟩,⟨(R u40 Z2045 40),(R (R Z6034 u70 70) u82 82),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z3002,(R (R Z6914 u70 70) u82 82),Z3002,Z3002⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4436,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1349,Z5531,Z1349,Z1349⟩,⟨Z2344,Z6278,Z2344,Z2344⟩,⟨(R u63 Z3232 63),(R Z7132 u74 74),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4680 u112 112),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5732 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2541,Z6570,Z2541,Z2541⟩,⟨Z3491,(R Z7303 u85 85),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z745 79),(R Z4872 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1918,Z5875,Z1918,Z1918⟩,⟨(R u63 Z2815 63),(R Z6761 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3773,(R Z7702 u94 94),Z3773,Z3773⟩⟩,⟨⟨Z1141,(R Z5183 u112 112),Z1141,Z1141⟩,⟨(R Z2131 u106 106),(R Z6086 u70 70),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3051 127),(R Z6981 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4146⟩⟩,⟨⟨⟨Z194,(R Z4500 u112 112),Z194,Z194⟩,⟨Z1396,(R Z5571 u106 106),Z1396,Z1396⟩,⟨Z2361,Z6414,Z2361,Z2361⟩,⟨(R u127 Z3257 127),(R (R Z7173 u82 82) u85 85),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 Z610 76),Z4726,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5793,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2621 113),Z6620,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3575,Z7356,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z768 15),(R Z4900 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1955,(R Z5960 u74 74),Z1955,Z1955⟩,⟨(R u118 (R u88 Z2889 88) 118),(R Z6830 u94 94),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,⟨Z3862,Z7744,Z3862,Z3862⟩⟩,⟨⟨Z1235,(R Z5232 u84 84),Z1235,Z1235⟩,⟨Z2150,(R (R Z6128 u74 74) u94 94),Z2150,Z2150⟩,⟨Z3106,(R Z7015 u70 70),Z3106,Z3106⟩,(R Z4198 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4334,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1291,(R Z5283 u84 84),Z1291,Z1291⟩,⟨Z2241,(R (R Z6192 u82 82) u94 94),Z2241,Z2241⟩,⟨(R u63 Z3128 63),(R Z7064 u74 74),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4604,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1470,(R Z5637 u106 106),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6495 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3297 127),(R Z7237 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4782 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u36 Z1821 36),(R Z5833 u112 112),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6700,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3665,Z7626,Z3665,Z3665⟩⟩,⟨⟨Z917,Z5114,Z917,Z917⟩,⟨(R u40 Z2033 40),Z6008,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2976,Z6877,Z2976,Z2976⟩,⟨(R Z3982 u84 84),Z7807,(R Z3982 u84 84),(R Z3982 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4388,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1307,Z5419,Z1307,Z1307⟩,⟨Z2321,Z6244,Z2321,Z2321⟩,⟨Z3200,(R Z7114 u74 74),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z446 65),(R Z4652 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1519,(R Z5698 u112 112),Z1519,Z1519⟩,⟨(R u113 Z2528 113),Z6547,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3415,(R Z7279 u82 82),Z3415,Z3415⟩⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u94 94),Z4836,(R (R (R Z722 u70 70) u74 74) u94 94),(R (R (R Z722 u70 70) u74 74) u94 94)⟩,⟨(R u36 Z1838 36),(R Z5852 u106 106),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u118 (R u86 Z2788 86) 118),(R Z6740 u74 74),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,⟨Z3741,Z7657,Z3741,Z3741⟩⟩,⟨⟨Z979,Z5160,Z979,Z979⟩,⟨(R u40 (R u36 Z2049 36) 40),(R Z6050 u70 70),(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨Z3013,(R (R Z6921 u70 70) u94 94),Z3013,Z3013⟩,(R Z4034 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4454 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1364,Z5539,Z1364,Z1364⟩,⟨Z2349,Z6290,Z2349,Z2349⟩,⟨(R u63 Z3239 63),(R Z7139 u74 74),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4694 u112 112),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1628 u24 24),(R Z5736 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2549 49),Z6584,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3517,Z7333,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z749 79),Z4880,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1923,Z5903,Z1923,Z1923⟩,⟨(R u127 Z2837 127),Z6769,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3827,(R Z7724 u94 94),Z3827,Z3827⟩⟩,⟨⟨(R u88 Z1161 88),(R Z5189 u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2137,(R Z6091 u70 70),Z2137,Z2137⟩,⟨(R u127 Z3062 127),(R (R Z6989 u70 70) u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4512,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1403,(R Z5581 u112 112),Z1403,Z1403⟩,⟨Z2365,Z6438,Z2365,Z2365⟩,⟨(R u127 Z3261 127),(R Z7180 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),Z4754,(R u76 (R Z614 u74 74) 76),(R u76 (R Z614 u74 74) 76)⟩,⟨Z1712,(R Z5799 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2632 113),Z6660,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3591,Z7367,Z3591,Z3591⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5061 u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5968,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z6838 u94 94),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩,⟨Z3873,Z7755,Z3873,Z3873⟩⟩,⟨⟨Z1259,(R Z5238 u84 84),Z1259,Z1259⟩,⟨Z2154,(R Z6136 u74 74),Z2154,Z2154⟩,⟨Z3112,(R Z7033 u70 70),Z3112,Z3112⟩,(R Z4212 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4346,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1295,(R Z5291 u84 84),Z1295,Z1295⟩,⟨Z2248,(R Z6198 u82 82),Z2248,Z2248⟩,⟨(R u127 Z3153 127),(R (R (R Z7071 u74 74) u85 85) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z349,Z4612,Z349,Z349⟩,⟨(R (R Z1495 u85 85) u94 94),Z5650,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6514 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,(R (R Z7244 u82 82) u94 94),Z3320,Z3320⟩⟩,⟨⟨Z671,Z4814,Z671,Z671⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z5838 u106 106),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u49 Z2713 49),(R (R Z6713 u70 70) u74 74),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3690,(R Z7639 u94 94),Z3690,Z3690⟩⟩,⟨⟨Z934,(R Z5131 u106 106),Z934,Z934⟩,⟨(R u40 (R u36 Z2037 36) 40),Z6016,(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨Z2983,(R (R Z6885 u70 70) u74 74),Z2983,Z2983⟩,⟨Z3994,Z7839,Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4406 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),Z5509,(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨Z2329,Z6254,Z2329,Z2329⟩,⟨(R u118 Z3208 118),(R (R Z7119 u74 74) u94 94),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4660 u106 106) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1553,Z5707,Z1553,Z1553⟩,⟨(R u113 Z2532 113),Z6554,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3451,(R Z7284 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z731 15),Z4848,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1894,(R Z5858 u112 112),Z1894,Z1894⟩,⟨(R u118 Z2793 118),(R Z6747 u74 74),(R u118 Z2793 118),(R u118 Z2793 118)⟩,⟨Z3758,Z7682,Z3758,Z3758⟩⟩,⟨⟨Z986,Z5169,Z986,Z986⟩,⟨Z2084,(R Z6063 u70 70),Z2084,Z2084⟩,⟨(R Z3017 u106 106),(R Z6929 u70 70),(R Z3017 u106 106),(R Z3017 u106 106)⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4466,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1376,(R Z5555 u112 112),Z1376,Z1376⟩,⟨Z2353,(R Z6336 u85 85),Z2353,Z2353⟩,⟨(R u127 Z3248 127),(R Z7160 u74 74),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4708,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u88 Z1649 88),(R Z5743 u112 112),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2569 113),Z6592,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3536,(R Z7343 u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4885 u106 106) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z1928 40),Z5935,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u127 Z2847 127),Z6776,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3842,(R Z7731 u94 94),Z3842,Z3842⟩⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R Z5222 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2141,(R (R Z6102 u74 74) u82 82),Z2141,Z2141⟩,⟨Z3086,(R Z6996 u70 70),Z3086,Z3086⟩,Z4172⟩⟩,⟨⟨⟨Z262,Z4524,Z262,Z262⟩,⟨Z1412,Z5585,Z1412,Z1412⟩,⟨Z2370,Z6454,Z2370,Z2370⟩,⟨(R u63 Z3267 63),(R Z7215 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z618,Z4763,Z618,Z618⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5807 u112 112),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2636 113),Z6670,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3613,Z7389,Z3613,Z3613⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5070 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1989,(R Z5988 u94 94),Z1989,Z1989⟩,⟨(R u49 Z2932 49),Z6845,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3878,Z7760,Z3878,Z3878⟩⟩,⟨⟨Z1267,(R Z5245 u84 84),Z1267,Z1267⟩,⟨Z2212,(R Z6156 u74 74),Z2212,Z2212⟩,⟨Z3116,(R (R (R Z7042 u74 74) u82 82) u94 94),Z3116,Z3116⟩,(R Z4234 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4356 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1299,(R (R Z5297 u84 84) u106 106),Z1299,Z1299⟩,⟨(R u36 Z2256 36),(R Z6216 u82 82),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u127 Z3164 127),(R Z7102 u74 74),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4624 u106 106),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1503,Z5661,Z1503,Z1503⟩,⟨Z2477,(R Z6524 u94 94),Z2477,Z2477⟩,⟨Z3326,(R Z7251 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z690,(R Z4819 u106 106),Z690,Z690⟩,⟨(R u40 (R u36 Z1830 36) 40),(R Z5842 u106 106),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6721 u70 70),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3703,Z7644,Z3703,Z3703⟩⟩,⟨⟨(R Z965 u84 84),Z5137,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 (R u36 Z2041 36) 40),Z6027,(R u40 (R u36 Z2041 36) 40),(R u40 (R u36 Z2041 36) 40)⟩,⟨Z2990,(R (R Z6901 u70 70) u82 82),Z2990,Z2990⟩,⟨Z4006,Z7847,Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u74 74) u82 82),Z4420,(R (R (R Z87 u70 70) u74 74) u82 82),(R (R (R Z87 u70 70) u74 74) u82 82)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),Z5523,(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨Z2339,Z6270,Z2339,Z2339⟩,⟨Z3215,(R (R Z7127 u74 74) u94 94),Z3215,Z3215⟩⟩,⟨⟨(R Z480 u12 12),(R Z4670 u106 106),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5725 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2536 113),Z6559,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3460,(R Z7291 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z741 15),Z4857,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1901,(R Z5865 u112 112),Z1901,Z1901⟩,⟨(R u118 (R u86 Z2798 86) 118),(R Z6754 u82 82),(R u118 (R u86 Z2798 86) 118),(R u118 (R u86 Z2798 86) 118)⟩,⟨Z3763,(R Z7692 u94 94),Z3763,Z3763⟩⟩,⟨⟨(R Z1044 u22 22),(R Z5175 u106 106),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2109,(R Z6072 u70 70),Z2109,Z2109⟩,⟨(R u63 Z3037 63),(R Z6974 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4130⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4484,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1392,(R Z5562 u112 112),Z1392,Z1392⟩,⟨Z2357,(R Z6407 u94 94),Z2357,Z2357⟩,⟨(R u127 Z3252 127),(R Z7166 u74 74),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4716 u112 112),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5750,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2575 113),Z6610,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3557,(R Z7349 u94 94),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z761 15),(R Z4894 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z1935 40),(R Z5955 u70 70),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2855,Z6820,Z2855,Z2855⟩,⟨Z3858,Z7738,Z3858,Z3858⟩⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R Z5227 u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2145,(R Z6122 u74 74),Z2145,Z2145⟩,⟨Z3096,(R Z7004 u70 70),Z3096,Z3096⟩,Z4180⟩⟩,⟨⟨⟨(R Z272 u22 22),Z4542,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u76 Z1430 76),Z5605,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2394,Z6460,Z2394,Z2394⟩,⟨(R u63 Z3271 63),(R Z7222 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4770 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1809,(R Z5813 u112 112),Z1809,Z1809⟩,⟨Z2665,Z6679,Z2665,Z2665⟩,⟨Z3617,(R Z7567 u94 94),Z3617,Z3617⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5095 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2022,Z5994,Z2022,Z2022⟩,⟨(R u113 Z2947 113),Z6853,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3882,Z7767,Z3882,Z3882⟩⟩,⟨⟨Z1282,(R (R Z5261 u84 84) u106 106),Z1282,Z1282⟩,⟨Z2223,(R Z6167 u74 74),Z2223,Z2223⟩,⟨Z3120,(R (R Z7048 u74 74) u82 82),Z3120,Z3120⟩,(R Z4244 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4318,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1288,(R (R Z5278 u84 84) u106 106),Z1288,Z1288⟩,⟨Z2237,(R Z6186 u82 82),Z2237,Z2237⟩,⟨(R u63 Z3125 63),(R (R Z7057 u74 74) u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4596 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1442 u84 84),(R Z5633 u106 106),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2399 u106 106),Z6483,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3292 127),(R Z7228 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4777 u84 84) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1817,Z5825,Z1817,Z1817⟩,⟨Z2684,Z6691,Z2684,Z2684⟩,⟨Z3639,Z7596,Z3639,Z3639⟩⟩,⟨⟨(R Z887 u22 22),(R Z5108 u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2029,Z6000,Z2029,Z2029⟩,⟨(R u113 Z2958 113),Z6873,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3931,Z7788,Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4374,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1304,(R (R Z5308 u84 84) u112 112),Z1304,Z1304⟩,⟨Z2300,(R Z6232 u82 82),Z2300,Z2300⟩,⟨Z3196,(R Z7109 u74 74),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z423 1),Z4640,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1512,(R Z5691 u106 106),Z1512,Z1512⟩,⟨(R u113 Z2525 113),Z6539,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3378,(R Z7260 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z4827,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R u40 (R u36 Z1835 36) 40),(R (R Z5849 u106 106) u112 112),(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨(R u118 Z2782 118),(R Z6736 u74 74),(R u118 Z2782 118),(R u118 Z2782 118)⟩,⟨Z3733,Z7651,Z3733,Z3733⟩⟩,⟨⟨Z973,Z5146,Z973,Z973⟩,⟨(R u40 Z2046 40),(R Z6038 u70 70),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z3004,(R (R Z6917 u70 70) u85 85),Z3004,Z3004⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4440,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1350,Z5533,Z1350,Z1350⟩,⟨Z2345,Z6280,Z2345,Z2345⟩,⟨(R u63 Z3235 63),(R Z7133 u74 74),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4684,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1606,(R Z5733 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2543 49),Z6572,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3493,(R Z7321 u94 94),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z746 79),Z4873,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1919,(R Z5879 u70 70),Z1919,Z1919⟩,⟨(R u63 Z2821 63),(R Z6763 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3774,(R Z7708 u94 94),Z3774,Z3774⟩⟩,⟨⟨Z1142,Z5184,Z1142,Z1142⟩,⟨(R Z2133 u106 106),(R Z6087 u70 70),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3056 127),(R (R Z6982 u70 70) u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4154⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4502,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1398,(R Z5573 u112 112),Z1398,Z1398⟩,⟨Z2362,Z6416,Z2362,Z2362⟩,⟨(R u127 Z3258 127),(R Z7176 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u76 Z611 76),Z4728,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5796 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),Z6654,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3578,Z7357,Z3578,Z3578⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4901,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u118 Z1956 118),(R Z5962 u82 82),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u88 Z2892 88),(R Z6834 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3864,Z7745,Z3864,Z3864⟩⟩,⟨⟨Z1236,(R Z5234 u84 84),Z1236,Z1236⟩,⟨Z2151,(R Z6130 u74 74),Z2151,Z2151⟩,⟨Z3109,(R Z7026 u70 70),Z3109,Z3109⟩,(R Z4206 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4340,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1292,(R Z5284 u84 84),Z1292,Z1292⟩,⟨Z2242,(R Z6194 u82 82),Z2242,Z2242⟩,⟨(R u63 Z3140 63),(R Z7065 u74 74),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4606 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1471,(R Z5639 u112 112),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6498 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3299 127),(R (R Z7238 u82 82) u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4806 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u36 Z1822 36),(R Z5834 u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6706,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3666,Z7629,Z3666,Z3666⟩⟩,⟨⟨Z922,Z5115,Z922,Z922⟩,⟨(R u40 Z2034 40),Z6011,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2977,Z6878,Z2977,Z2977⟩,⟨(R Z3984 u84 84),Z7814,(R Z3984 u84 84),(R Z3984 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4396 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1308,(R Z5474 u106 106),Z1308,Z1308⟩,⟨Z2326,Z6246,Z2326,Z2326⟩,⟨(R Z3201 u54 54),(R Z7115 u74 74),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4654 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1521 u22 22),(R Z5702 u112 112),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2529 113),Z6550,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3417,(R Z7280 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u94 94),Z4838,(R (R (R Z723 u70 70) u74 74) u94 94),(R (R (R Z723 u70 70) u74 74) u94 94)⟩,⟨Z1871,(R Z5853 u112 112),Z1871,Z1871⟩,⟨(R u118 (R u86 Z2789 86) 118),(R Z6742 u74 74),(R u118 (R u86 Z2789 86) 118),(R u118 (R u86 Z2789 86) 118)⟩,⟨Z3745,Z7675,Z3745,Z3745⟩⟩,⟨⟨Z980,(R Z5161 u112 112),Z980,Z980⟩,⟨(R u40 Z2050 40),(R Z6054 u70 70),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R Z3014 u106 106),(R Z6922 u70 70),(R Z3014 u106 106),(R Z3014 u106 106)⟩,(R Z4036 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4456 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1366,Z5541,Z1366,Z1366⟩,⟨Z2350,(R Z6310 u85 85),Z2350,Z2350⟩,⟨(R u63 Z3242 63),(R Z7144 u74 74),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4696 u112 112),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1629,(R Z5737 u106 106),Z1629,Z1629⟩,⟨(R u49 Z2550 49),Z6588,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3521,Z7334,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z750 79),Z4881,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1924,(R Z5911 u94 94),Z1924,Z1924⟩,⟨(R u127 Z2840 127),Z6770,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3829,(R Z7726 u94 94),Z3829,Z3829⟩⟩,⟨⟨(R u88 Z1162 88),Z5190,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2138,(R Z6092 u70 70),Z2138,Z2138⟩,⟨(R u127 Z3063 127),(R (R Z6991 u70 70) u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4518,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1405,(R Z5582 u112 112),Z1405,Z1405⟩,⟨Z2366,Z6439,Z2366,Z2366⟩,⟨(R u127 Z3263 127),(R Z7183 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),Z4756,(R u76 (R Z615 u74 74) 76),(R u76 (R Z615 u74 74) 76)⟩,⟨(R u36 Z1723 36),(R Z5800 u106 106),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2633 113),Z6662,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3595,Z7385,Z3595,Z3595⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5064 u84 84),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1977,(R Z5970 u85 85),Z1977,Z1977⟩,⟨Z2912,Z6839,Z2912,Z2912⟩,⟨Z3874,Z7756,Z3874,Z3874⟩⟩,⟨⟨Z1260,(R (R Z5240 u84 84) u106 106),Z1260,Z1260⟩,⟨Z2155,(R Z6147 u74 74),Z2155,Z2155⟩,⟨Z3113,(R (R Z7037 u74 74) u82 82),Z3113,Z3113⟩,(R Z4218 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4350,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1296,(R (R (R Z5294 u84 84) u106 106) u112 112),Z1296,Z1296⟩,⟨(R u36 Z2250 36),(R Z6200 u82 82),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3154 127),(R (R Z7096 u74 74) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z353,Z4616,Z353,Z353⟩,⟨(R Z1496 u94 94),(R Z5656 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6516 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3321,(R (R Z7245 u82 82) u94 94),Z3321,Z3321⟩⟩,⟨⟨Z685,Z4815,Z685,Z685⟩,⟨(R u36 Z1826 36),(R (R Z5839 u106 106) u112 112),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u49 Z2718 49),(R (R Z6714 u70 70) u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3697,(R Z7640 u94 94),Z3697,Z3697⟩⟩,⟨⟨Z937,(R Z5134 u112 112),Z937,Z937⟩,⟨(R u40 Z2038 40),Z6018,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2984,(R (R Z6889 u70 70) u74 74),Z2984,Z2984⟩,⟨Z4000,Z7841,Z4000,Z4000⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4408 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5510,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2330,Z6255,Z2330,Z2330⟩,⟨Z3209,(R (R Z7120 u74 74) u94 94),Z3209,Z3209⟩⟩,⟨⟨(R Z455 u74 74),(R Z4662 u106 106),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5718 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2533 113),Z6555,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3452,(R Z7286 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z732 15),Z4851,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1896,(R Z5859 u112 112),Z1896,Z1896⟩,⟨(R u118 (R u86 Z2794 86) 118),(R Z6748 u82 82),(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,⟨Z3759,Z7684,Z3759,Z3759⟩⟩,⟨⟨Z990,(R Z5172 u106 106),Z990,Z990⟩,⟨Z2104,(R Z6067 u70 70),Z2104,Z2104⟩,⟨Z3018,(R (R Z6960 u70 70) u94 94),Z3018,Z3018⟩,Z4048⟩⟩,⟨⟨⟨Z139,Z4470,Z139,Z139⟩,⟨Z1382,Z5556,Z1382,Z1382⟩,⟨Z2354,(R Z6338 u85 85),Z2354,Z2354⟩,⟨(R u127 Z3249 127),(R Z7162 u74 74),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4710 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u88 Z1650 88),(R Z5747 u112 112),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2570 113),Z6598,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3539,(R Z7344 u94 94),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z754 79),(R Z4888 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1929,Z5939,Z1929,Z1929⟩,⟨(R u127 Z2849 127),(R Z6783 u85 85),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3847,Z7735,Z3847,Z3847⟩⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R Z5223 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2142,(R (R Z6104 u74 74) u82 82),Z2142,Z2142⟩,⟨Z3092,(R Z6997 u70 70),Z3092,Z3092⟩,(R Z4174 u112 112)⟩⟩,⟨⟨⟨(R Z268 u22 22),Z4534,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1418 u12 12),Z5599,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2382,Z6455,Z2382,Z2382⟩,⟨(R u63 Z3268 63),(R (R Z7216 u82 82) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4764 u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5810,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2645,Z6671,Z2645,Z2645⟩,⟨Z3614,Z7392,Z3614,Z3614⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5071 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2015,Z5990,Z2015,Z2015⟩,⟨(R u113 Z2940 113),Z6847,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3879,Z7762,Z3879,Z3879⟩⟩,⟨⟨Z1268,(R (R Z5254 u84 84) u112 112),Z1268,Z1268⟩,⟨Z2214,(R Z6158 u74 74),Z2214,Z2214⟩,⟨Z3117,(R (R Z7043 u74 74) u82 82),Z3117,Z3117⟩,(R (R Z4238 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4358,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1300,(R (R Z5299 u84 84) u112 112),Z1300,Z1300⟩,⟨(R u36 Z2259 36),(R Z6220 u82 82),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3166 127),(R Z7104 u74 74),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z406,Z4628,Z406,Z406⟩,⟨Z1504,Z5662,Z1504,Z1504⟩,⟨(R u49 Z2510 49),(R Z6532 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3352,(R Z7252 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z691,(R Z4822 u112 112),Z691,Z691⟩,⟨(R u40 (R u36 Z1831 36) 40),(R (R Z5843 u106 106) u112 112),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6726 u70 70),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3706,Z7646,Z3706,Z3706⟩⟩,⟨⟨(R Z966 u84 84),(R Z5141 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 (R u36 Z2042 36) 40),Z6028,(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨Z2992,(R (R Z6905 u70 70) u82 82),Z2992,Z2992⟩,⟨Z4008,Z7850,Z4008,Z4008⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4422,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),(R Z5525 u106 106),(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨Z2341,Z6272,Z2341,Z2341⟩,⟨(R u118 Z3217 118),(R Z7128 u74 74),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4672 u106 106),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5728 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2537 113),Z6560,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3465,(R (R Z7296 u85 85) u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z742 79),Z4858,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1905,Z5867,Z1905,Z1905⟩,⟨(R u118 (R u86 Z2799 86) 118),(R Z6756 u82 82),(R u118 (R u86 Z2799 86) 118),(R u118 (R u86 Z2799 86) 118)⟩,⟨Z3764,(R Z7693 u94 94),Z3764,Z3764⟩⟩,⟨⟨(R Z1046 u22 22),(R Z5176 u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2121,(R Z6078 u70 70),Z2121,Z2121⟩,⟨(R u127 Z3045 127),(R Z6976 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4134⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4494,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1393,Z5563,Z1393,Z1393⟩,⟨Z2358,(R Z6408 u94 94),Z2358,Z2358⟩,⟨(R u127 Z3253 127),(R Z7167 u74 74),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4718 u112 112),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5751,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,Z6616,Z2594,Z2594⟩,⟨Z3559,(R Z7350 u94 94),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z762 15),Z4897,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u40 Z1937 40),(R Z5956 u70 70),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2859,Z6824,Z2859,Z2859⟩,⟨Z3859,Z7740,Z3859,Z3859⟩⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5228 u84 84) u106 106),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2146,(R Z6124 u74 74),Z2146,Z2146⟩,⟨Z3100,(R Z7011 u70 70),Z3100,Z3100⟩,Z4186⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4544,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u76 Z1432 76),Z5606,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6470,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u63 Z3272 63),(R Z7223 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4771 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1812 u100 100),Z5814,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u36 Z2666 36),Z6680,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3618,Z7577,Z3618,Z3618⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5102,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2024 u104 104),Z5995,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2952 113),Z6860,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3883,Z7770,Z3883,Z3883⟩⟩,⟨⟨Z1283,(R (R Z5264 u84 84) u112 112),Z1283,Z1283⟩,⟨Z2224,(R Z6168 u74 74),Z2224,Z2224⟩,⟨Z3121,(R (R Z7049 u74 74) u82 82),Z3121,Z3121⟩,(R Z4246 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22836 ok22836)
