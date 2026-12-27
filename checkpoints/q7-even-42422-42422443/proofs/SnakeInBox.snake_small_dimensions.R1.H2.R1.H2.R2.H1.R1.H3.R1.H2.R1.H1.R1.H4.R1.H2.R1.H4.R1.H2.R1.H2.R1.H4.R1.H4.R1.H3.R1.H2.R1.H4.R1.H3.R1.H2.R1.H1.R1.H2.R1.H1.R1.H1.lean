import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s23069 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138553095848026) (lf 57349) (lf 57349)) (node (lf 11289920815357093109778) (lf 860285396503117862) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 139103322218653) (lf 1062930883167944724) (lf 139103322218653) (lf 139103322218653)) (lf 17249018097)) (node (node (lf 13624270987) (lf 131953878499386) (lf 13624270987) (lf 13624270987)) (node (lf 136902151184565) (lf 1004423676470984774) (lf 136902151184565) (lf 136902151184565)) (node (lf 13282196226605860028488) (lf 97863514603556) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3408193)) (node (node (lf 10537312389) (lf 9150566950839874437184) (lf 10537312389) (lf 10537312389)) (node (lf 1035941177416278150) (lf 8707493781512778776584) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16443662515) (lf 990885383489945642) (lf 16443662515) (lf 16443662515)) (lf 3309941)) (node (node (lf 6509830173) (lf 76972190007308) (lf 6509830173) (lf 6509830173)) (node (lf 16309215443) (lf 909801898499457032) (lf 16309215443) (lf 16309215443)) (node (lf 16980599003) (lf 1098989367538040892) (lf 16980599003) (lf 16980599003)) (lf 1490998))) (node (node (node (lf 1409359877) (lf 131951865233436) (lf 1409359877) (lf 1409359877)) (node (lf 31339638579221) (lf 1099000915765919782) (lf 31339638579221) (lf 31339638579221)) (node (lf 106390194929471084095537184) (lf 8707664924895688933396) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3178761)) (node (node (lf 1171471) (lf 138552290541646) (lf 1171471) (lf 1171471)) (node (lf 1126004372998078618) (lf 1062960569982378058) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68727060930667) (lf 129749620326436) (lf 68727060930667) (lf 68727060930667)) (lf 3408207)) (node (node (lf 10537361555) (lf 9150566962934502342742) (lf 10537361555) (lf 10537361555)) (node (lf 6107521035) (lf 801715503818375176) (lf 6107521035) (lf 6107521035)) (node (lf 16443662517) (lf 909824987169898546) (lf 16443662517) (lf 16443662517)) (lf 3441023)) (node (node (lf 30239724199943) (lf 801722103908155412) (lf 30239724199943) (lf 30239724199943)) (node (lf 118211661586583) (lf 666609716570521612) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672121417788) (lf 945864780378947654) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 136351119769646))) (node (node (node (lf 79187223900077411688054791) (lf 7379562406379015110684) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 64325524299797) (lf 1098976173398679602) (lf 64325524299797) (lf 64325524299797)) (node (lf 1925351) (lf 1062930883168141332) (lf 1925351) (lf 1925351)) (lf 3473693)) (node (node (lf 1224996691971768328) (lf 8265069182209072152622) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 516143) (lf 120952655151192) (lf 516143) (lf 516143)) (node (lf 16175194347) (lf 1098999263142838308) (lf 16175194347) (lf 16175194347)) (lf 3293533)) (node (node (lf 85837127663781805736280076) (lf 74773166522376) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1495254456089526284) (lf 7305712368694143107080) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 16712130803) (lf 101160975827000) (lf 16712130803) (lf 16712130803)) (lf 102264245534736)) (node (node (lf 1342104577880973322) (lf 105013293416468) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 104576584825608357357895706) (lf 7305739392490930634764) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457138689183988937637950) (lf 115455700959314) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 136351656640566))) (node (node (node (lf 1188989885118226436) (lf 109962840309806) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 101717107957911) (lf 12818513980) (lf 101717107957911) (lf 101717107957911)) (node (lf 7047274535) (lf 1062930883168501780) (lf 7047274535) (lf 7047274535)) (lf 3309867)) (node (node (lf 12013707411) (lf 9298086853637220974644) (lf 12013707411) (lf 12013707411)) (node (lf 1876101) (lf 129757338239080) (lf 1876101) (lf 1876101)) (node (lf 1974511) (lf 828755793951522858) (lf 1974511) (lf 1974511)) (lf 3211625)) (node (node (lf 1319063) (lf 1004384090159480844) (lf 1319063) (lf 1319063)) (node (lf 15101190289) (lf 9002839845076273135624) (lf 15101190289) (lf 15101190289)) (node (lf 66527500640313) (lf 8707809059874974351416) (lf 66527500640313) (lf 66527500640313)) (lf 8265123208911926280208)) (node (node (lf 1433647) (lf 122609103093796) (lf 1433647) (lf 1433647)) (node (lf 8389369947) (lf 945832893468000268) (lf 8389369947) (lf 8389369947)) (lf 9445859000902036996286) (lf 131954818023496)))) (node (node (node (node (lf 155655) (lf 136355548954736) (lf 155655) (lf 155655)) (node (lf 102816485367955) (lf 122606687060006) (lf 102816485367955) (lf 102816485367955)) (node (lf 778331) (lf 9002758786880050085908) (lf 778331) (lf 778331)) (lf 17248821441)) (node (node (lf 7453250302387237781643) (lf 113262583201856) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 136351858475188) (lf 1062972120894373958) (lf 136351858475188) (lf 136351858475188)) (node (lf 7181262891) (lf 909828284765110308) (lf 7181262891) (lf 7181262891)) (lf 3522881)) (node (node (lf 5838659591) (lf 8265105225299742343240) (lf 5838659591) (lf 5838659591)) (node (lf 57730333745223) (lf 6567707497755597504520) (lf 57730333745223) (lf 57730333745223)) (node (lf 16309182643) (lf 828760194950823986) (lf 16309182643) (lf 16309182643)) (lf 3449251)) (node (node (lf 10805813393) (lf 76972793782284) (lf 10805813393) (lf 10805813393)) (node (lf 1089990970954113170) (lf 8707809033486695284744) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16846250203) (lf 6980042812) (lf 16846250203) (lf 16846250203)) (lf 1687630))) (node (node (node (lf 2483200005) (lf 6715425576528734748700) (lf 2483200005) (lf 2483200005)) (node (lf 64325524299827) (lf 1004418177033715754) (lf 64325524299827) (lf 64325524299827)) (node (lf 15101304993) (lf 7453313349478921994260) (lf 15101304993) (lf 15101304993)) (lf 3244301)) (node (node (lf 5301985295) (lf 123159932829786) (lf 5301985295) (lf 5301985295)) (node (lf 68723839311931) (lf 115461539430482) (lf 68723839311931) (lf 68723839311931)) (node (lf 13429788193594314408036) (lf 1098987168514752548) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3277139)) (node (node (lf 12550627475) (lf 9298167937122211463254) (lf 12550627475) (lf 12550627475)) (node (lf 129207314768011) (lf 74772696563720) (lf 129207314768011) (lf 129207314768011)) (node (lf 16712114357) (lf 945853784188928050) (lf 16712114357) (lf 16712114357)) (lf 1179664)) (node (node (lf 1324114369164140550) (lf 122605479100436) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1108007568553951382) (lf 828739301008506892) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224653533) (lf 1062958370959065158) (lf 141304224653533) (lf 141304224653533)) (lf 105565196386356))) (node (node (node (lf 13355786375) (lf 7896107269240841109532) (lf 13355786375) (lf 13355786375)) (node (lf 134702322573461) (lf 891817741928415288) (lf 134702322573461) (lf 134702322573461)) (node (lf 1876069) (lf 909808494495481876) (lf 1876069) (lf 1876069)) (lf 3178789)) (node (node (lf 9731940489) (lf 9297978767246163886132) (lf 9731940489) (lf 9731940489)) (node (lf 1564847) (lf 129755190755416) (lf 1564847) (lf 1564847)) (node (lf 16040943791) (lf 7453250308979743342630) (lf 16040943791) (lf 16040943791)) (lf 3440993)) (node (node (lf 121506840682637) (lf 1004413776705437704) (lf 121506840682637) (lf 121506840682637)) (node (lf 12322920488879339945998) (lf 8117369107938839773192) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880279) (lf 1098979471933276216) (lf 16577880279) (lf 16577880279)) (lf 119856431841296)) (node (node (lf 12550791339) (lf 1062972117538930708) (lf 12550791339) (lf 12550791339)) (node (lf 138003542139035) (lf 8117396131735627300876) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105567) (lf 1098993765584797778) (lf 2105567) (lf 2105567)) (lf 138550948364346))) (node (node (node (lf 109960357789828) (lf 138550143057966) (lf 109960357789828) (lf 109960357789828)) (node (lf 135801968418983) (lf 6980100156) (lf 135801968418983) (lf 135801968418983)) (node (lf 16577781959) (lf 91266444738596) (lf 16577781959) (lf 16577781959)) (lf 3227955)) (node (node (lf 14161436819) (lf 9298167918430513791028) (lf 14161436819) (lf 14161436819)) (node (lf 56630687883271) (lf 1099008059235991647) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990771) (lf 909820588183748650) (lf 1990771) (lf 1990771)) (lf 3244397)) (node (node (lf 1269911) (lf 1004393985764278284) (lf 1269911) (lf 1269911)) (node (lf 123159128375440) (lf 74772696760328) (lf 123159128375440) (lf 123159128375440)) (node (lf 141303956283577) (lf 1098979471933505592) (lf 141303956283577) (lf 141303956283577)) (lf 98966515908636)) (node (node (lf 11745452199) (lf 6376063012) (lf 11745452199) (lf 11745452199)) (node (lf 6510321693) (lf 1062926485121859596) (lf 6510321693) (lf 6510321693)) (lf 8658067553) (lf 119860592590926)))) (node (node (node (node (lf 1138821) (lf 98966515908636) (lf 1138821) (lf 1138821)) (node (lf 837769598330101906) (lf 1004418176765280294) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1827035) (lf 9002776801278559600660) (lf 1827035) (lf 1827035)) (lf 3195139)) (node (node (lf 1946296333) (lf 136352327729216) (lf 1946296333) (lf 1946296333)) (node (lf 33539064487979) (lf 1004418179181199434) (lf 33539064487979) (lf 33539064487979)) (node (lf 15906726059) (lf 1062950674377408548) (lf 15906726059) (lf 15906726059)) (lf 3260743)) (node (node (lf 12282159239) (lf 8043744299713359953998) (lf 12282159239) (lf 12282159239)) (node (lf 1646791) (lf 7453151213295266594824) (lf 1646791) (lf 1646791)) (node (lf 13724936103172250681396) (lf 990889780730888242) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3375485)) (node (node (lf 15101075617) (lf 1098955282677751820) (lf 15101075617) (lf 15101075617)) (node (lf 2007261) (lf 1098953083654438920) (lf 2007261) (lf 2007261)) (node (lf 2072701) (lf 1062970465587003452) (lf 2072701) (lf 2072701)) (lf 1966192))) (node (node (node (lf 10000375941) (lf 8043591149838238384156) (lf 10000375941) (lf 10000375941)) (node (lf 33538930286629) (lf 1099000916034355242) (lf 33538930286629) (lf 33538930286629)) (node (lf 942181) (lf 8707691946493453205524) (lf 942181) (lf 942181)) (lf 3490065)) (node (node (lf 13892706443) (lf 136354475212896) (lf 13892706443) (lf 13892706443)) (node (lf 35738221977629) (lf 115461539561554) (lf 35738221977629) (lf 35738221977629)) (node (lf 16980517101) (lf 115454627168292) (lf 16980517101) (lf 16980517101)) (lf 3211609)) (node (node (lf 14698373275) (lf 630578720997998600) (lf 14698373275) (lf 14698373275)) (node (lf 128657491845258) (lf 747672308961034248) (lf 128657491845258) (lf 128657491845258)) (node (lf 16443547829) (lf 990889780731117618) (lf 16443547829) (lf 16443547829)) (lf 109960827043856)) (node (node (lf 127005875298439) (lf 1004413777510744084) (lf 127005875298439) (lf 127005875298439)) (node (lf 66526963769431) (lf 76972793561100) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153060609606975708) (lf 1098987168515031110) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 123157382692916))) (node (node (node (lf 13355901063) (lf 8043744272225569259548) (lf 13355901063) (lf 13355901063)) (node (lf 1098979476296319124) (lf 122607895248952) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 7852630117) (lf 9002956945263654748180) (lf 7852630117) (lf 7852630117)) (lf 3309861)) (node (node (lf 1319057) (lf 8855274923874838855732) (lf 1319057) (lf 1319057)) (node (lf 96718788228421268288241696) (lf 134148203995224) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8855513644349823500462) (lf 891803990382575654) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539297)) (node (node (lf 990879889489084564) (lf 990866691188293640) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13893197967) (lf 828737102253850632) (lf 13893197967) (lf 13893197967)) (node (lf 16577650871) (lf 9002902921859335503928) (lf 16577650871) (lf 16577650871)) (lf 138548129792016)) (node (node (lf 15771984011) (lf 122606686879780) (lf 15771984011) (lf 15771984011)) (node (lf 8191345281055680184474) (lf 76971720015884) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056415) (lf 129749620686936) (lf 2056415) (lf 2056415)) (lf 119859653066816))) (node (node (node (lf 2885787659) (lf 123157382692916) (lf 2885787659) (lf 2885787659)) (node (lf 9076653868811560468630) (lf 134155384815676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 62129454243913) (lf 93464394285092) (lf 62129454243913) (lf 62129454243913)) (lf 3424567)) (node (node (lf 1243022086335799314) (lf 8855301948771138011194) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 12027736550504451858438) (lf 6567671468958578475016) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7852679219) (lf 7748542331546732412970) (lf 7852679219) (lf 7852679219)) (lf 3457393)) (node (node (lf 1237135) (lf 76972189777932) (lf 1237135) (lf 1237135)) (node (lf 131956429357200) (lf 1098953083654209544) (lf 131956429357200) (lf 131956429357200)) (node (lf 140754200477880) (lf 1062950674377801784) (lf 140754200477880) (lf 140754200477880)) (lf 113260167282716)) (node (node (lf 1974447) (lf 12818645028) (lf 1974447) (lf 1974447)) (node (lf 15101305051) (lf 1062926485121990668) (lf 15101305051) (lf 15101305051)) (lf 8658034753) (lf 138552290541646)))) (node (node (node (node (lf 1204363) (lf 113260167282716) (lf 1204363) (lf 1204363)) (node (lf 1089973376620322962) (lf 105014501376038) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 70925010313305) (lf 7748434233061047418900) (lf 70925010313305) (lf 70925010313305)) (lf 3293443)) (node (node (lf 86321394720901) (lf 131954818023496) (lf 86321394720901) (lf 86321394720901)) (node (lf 138001260109979) (lf 990902975072010314) (lf 138001260109979) (lf 138001260109979)) (node (lf 16846250155) (lf 115454224334884) (lf 16846250155) (lf 16846250155)) (lf 3391821)) (node (node (lf 1269787) (lf 9298140911126400680014) (lf 1269787) (lf 1269787)) (node (lf 1663051) (lf 8707529810309797806088) (lf 1663051) (lf 1663051)) (node (lf 139104933028083) (lf 8117459203021131530290) (lf 139104933028083) (lf 139104933028083)) (lf 3539325)) (node (node (lf 160535408844804) (lf 860278798225293332) (lf 160535408844804) (lf 160535408844804)) (node (lf 134155184259220) (lf 1098953083654569992) (lf 134155184259220) (lf 134155184259220)) (node (lf 68726792364093) (lf 7748542346939895201862) (lf 68726792364093) (lf 68726792364093)) (lf 105564793733166))) (node (node (node (lf 1006706695) (lf 7084387479601361141788) (lf 1006706695) (lf 1006706695)) (node (lf 64325255864357) (lf 1004423675128807474) (lf 64325255864357) (lf 64325255864357)) (node (lf 1594336947366314084) (lf 945837291111677972) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3277077)) (node (node (lf 7600842263877932630150) (lf 138555109113976) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11658900736126696767540) (lf 1062972121699680338) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 7584211023) (lf 129749620555812) (lf 7584211023) (lf 7584211023)) (lf 3359067)) (node (node (lf 51129237020685) (lf 1004384089891045384) (lf 51129237020685) (lf 51129237020685)) (node (lf 7315480589) (lf 7453250292487068925960) (lf 7315480589) (lf 7315480589)) (node (lf 8121147495) (lf 9003001997752602951730) (lf 8121147495) (lf 8121147495)) (lf 136349106503696)) (node (node (lf 126456052375686) (lf 81370236518420) (lf 126456052375686) (lf 126456052375686)) (node (lf 1549291054346977352) (lf 801717703512834060) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1056879) (lf 1098989367538155594) (lf 1056879) (lf 1056879)) (lf 105565330604086))) (node (node (node (lf 1188959098322862084) (lf 8265123215508996046876) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1499191) (lf 1098983324787834936) (lf 1499191) (lf 1499191)) (node (lf 1941733) (lf 1098959680724205588) (lf 1941733) (lf 1941733)) (lf 3326247)) (node (node (lf 5570256915) (lf 8043645206227906461748) (lf 5570256915) (lf 5570256915)) (node (lf 17248559289) (lf 1062970465587028060) (lf 17248559289) (lf 17248559289)) (node (lf 1657395039200723052) (lf 8117459196424061763622) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3260771)) (node (node (lf 270351) (lf 1062924286098661384) (lf 270351) (lf 270351)) (node (lf 15101190345) (lf 828737104132898824) (lf 15101190345) (lf 15101190345)) (node (lf 66528306077785) (lf 8707773031077955321912) (lf 66528306077785) (lf 66528306077785)) (lf 8043744265628499492880)) (node (node (lf 1941675) (lf 14965768228) (lf 1941675) (lf 1941675)) (node (lf 1810525) (lf 891789697939456012) (lf 1810525) (lf 1810525)) (node (lf 2023615) (lf 1098999263142936668) (lf 2023615) (lf 2023615)) (lf 138551351017536))) (node (node (node (lf 10403029131) (lf 105565599039546) (lf 10403029131) (lf 10403029131)) (node (lf 66524816023607) (lf 1004418178912763974) (lf 66524816023607) (lf 66524816023607)) (node (lf 13282196226605860044900) (lf 909824986230177828) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3440955)) (node (node (lf 99516339626131) (lf 9298167921729048674362) (lf 99516339626131) (lf 99516339626131)) (node (lf 118210990497927) (lf 7453115184498247565320) (lf 118210990497927) (lf 118210990497927)) (node (lf 111830139851395719213236274) (lf 8707773023381373927466) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3424627)) (node (node (lf 8191210140627507527822) (lf 1004413776973873164) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1522266157846519826) (lf 8707754990291166740488) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 8255332411) (lf 990900775847247932) (lf 8255332411) (lf 8255332411)) (lf 136349911810076)) (node (node (lf 131954281660560) (lf 129757338239012) (lf 131954281660560) (lf 131954281660560)) (node (lf 14832853149) (lf 81367887282196) (lf 14832853149) (lf 14832853149)) (lf 17249050873) (lf 136353804124246))))) (node (node (node (node (node (lf 90117) (lf 131956428636256) (lf 90117) (lf 90117)) (node (lf 102816619602099) (lf 1004400584578973734) (lf 102816619602099) (lf 102816619602099)) (node (lf 16980353181) (lf 1098959680723779604) (lf 16980353181) (lf 16980353181)) (lf 17249018081)) (node (node (lf 11476885643) (lf 136351925076026) (lf 11476885643) (lf 11476885643)) (node (lf 105565532897460) (lf 108858631045183) (lf 105565532897460) (lf 105565532897460)) (node (lf 1925227) (lf 1062947375842476068) (lf 1925227) (lf 1925227)) (lf 3440961)) (node (node (lf 12147990677) (lf 9298140903429819285568) (lf 12147990677) (lf 12147990677)) (node (lf 1035945575462789254) (lf 666607514057605128) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16577880243) (lf 828760191998033970) (lf 16577880243) (lf 16577880243)) (lf 3342709)) (node (node (lf 4362346513) (lf 122604942458892) (lf 4362346513) (lf 4362346513)) (node (lf 14430134419) (lf 8707773004689676255240) (lf 14430134419) (lf 14430134419)) (node (lf 16980598971) (lf 990907372917112892) (lf 16980598971) (lf 16980598971)) (lf 1523770))) (node (node (node (lf 2483101701) (lf 136349911810076) (lf 2483101701) (lf 2483101701)) (node (lf 64325255864371) (lf 860288695306485802) (lf 64325255864371) (lf 64325255864371)) (node (lf 12987084341976450695200) (lf 9002812830075578630164) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3211529)) (node (node (lf 3154255887) (lf 119861129461846) (lf 3154255887) (lf 3154255887)) (node (lf 1126004372998013082) (lf 1062972121162809418) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7584194667) (lf 134148203708452) (lf 7584194667) (lf 7584194667)) (lf 3490127)) (node (node (lf 10537361547) (lf 9298140915524447191126) (lf 10537361547) (lf 10537361547)) (node (lf 12175328519692063694858) (lf 828737101985251336) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16980582645) (lf 8117477217419641045042) (lf 16980582645) (lf 16980582645)) (lf 3473791)) (node (node (lf 56628540203047) (lf 1004400583371014164) (lf 56628540203047) (lf 56628540203047)) (node (lf 135804116066455) (lf 666609717644263436) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067245805) (lf 8707809067571555745862) (lf 139105067245805) (lf 139105067245805)) (lf 138550143057966))) (node (node (node (lf 9597689991) (lf 8855301932278463594524) (lf 9597689991) (lf 9597689991)) (node (lf 64324987297813) (lf 1099000916571226162) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990887) (lf 1098959680723976212) (lf 1990887) (lf 1990887)) (lf 3490077)) (node (node (lf 9731956877) (lf 9150512897748741242926) (lf 9731956877) (lf 9731956877)) (node (lf 1581247) (lf 122610311200856) (lf 1581247) (lf 1581247)) (node (lf 16175194343) (lf 129749620686884) (lf 16175194343) (lf 16175194343)) (lf 3318163)) (node (node (lf 86322065875085) (lf 891787499385962504) (lf 86322065875085) (lf 86322065875085)) (node (lf 182526178721804) (lf 7453286321284087955464) (lf 182526178721804) (lf 182526178721804)) (node (lf 16712130791) (lf 990893079265771576) (lf 16712130791) (lf 16712130791)) (lf 105562780467216)) (node (node (lf 1342130966965370923) (lf 81370840555540) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 121510733439179) (lf 7453313345080875483148) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105595) (lf 1062964968028831826) (lf 2105595) (lf 2105595)) (lf 105565599039546))) (node (node (node (lf 79174032212100) (lf 113261375242286) (lf 79174032212100) (lf 79174032212100)) (node (lf 135802102669491) (lf 120952655151164) (lf 135802102669491) (lf 135802102669491)) (node (lf 6912794663) (lf 1098959680724336660) (lf 6912794663) (lf 6912794663)) (lf 3359023)) (node (node (lf 14161191059) (lf 8265123228703135580212) (lf 14161191059) (lf 14161191059)) (node (lf 15302459524) (lf 134153237332072) (lf 15302459524) (lf 15302459524)) (node (lf 17248952557) (lf 7453313361573549899818) (lf 17248952557) (lf 17248952557)) (lf 3260777)) (node (node (lf 1319055) (lf 76972189581324) (lf 1319055) (lf 1319055)) (node (lf 16175079625) (lf 891787497708158984) (lf 16175079625) (lf 16175079625)) (node (lf 113643749955258445950812216) (lf 990893079266000952) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 9298140877041540218896)) (node (node (lf 61026049810471) (lf 115455096930340) (lf 61026049810471) (lf 61026049810471)) (node (lf 6241869853) (lf 945832894541742092) (lf 6241869853) (lf 6241869853)) (lf 2105473) (lf 136352864600136)))) (node (node (node (node (lf 155659) (lf 138554572243056) (lf 155659) (lf 155659)) (node (lf 133603213615283) (lf 1004411579695415334) (lf 133603213615283) (lf 133603213615283)) (node (lf 778327) (lf 6789167512429386874900) (lf 778327) (lf 778327)) (lf 9482761497348356702400)) (node (node (lf 1155085) (lf 119859653066816) (lf 1155085) (lf 1155085)) (node (lf 136352328261814) (lf 1098987168514957382) (lf 136352328261814) (lf 136352328261814)) (node (lf 16040960235) (lf 101160975794212) (lf 16040960235) (lf 16040960235)) (lf 3547567)) (node (node (lf 5838921751) (lf 9150548940839411433544) (lf 5838921751) (lf 5838921751)) (node (lf 48933166964745) (lf 6789068426640514777096) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007157) (lf 9002839868166017318962) (lf 2007157) (lf 2007157)) (lf 3539321)) (node (node (lf 12953329821) (lf 76972794044428) (lf 12953329821) (lf 12953329821)) (node (lf 1810643) (lf 990866690986934280) (lf 1810643) (lf 1810643)) (node (lf 16846250171) (lf 129749620555836) (lf 16846250171) (lf 16846250171)) (lf 1753174))) (node (node (node (lf 9463472261) (lf 6862999529118679597084) (lf 9463472261) (lf 9463472261)) (node (lf 29140480991253) (lf 105014769680426) (lf 29140480991253) (lf 29140480991253)) (node (lf 17248821409) (lf 828743701202665492) (lf 17248821409) (lf 17248821409)) (lf 3293453)) (node (node (lf 9731956871) (lf 136354072559706) (lf 9731956871) (lf 9731956871)) (node (lf 33539064504349) (lf 115455096979538) (lf 33539064504349) (lf 33539064504349)) (node (lf 16175177963) (lf 111056580591652) (lf 16175177963) (lf 16175177963)) (lf 3293523)) (node (node (lf 14698111123) (lf 8855446081551400173658) (lf 14698111123) (lf 14698111123)) (node (lf 128657491869899) (lf 74773770305544) (lf 128657491869899) (lf 128657491869899)) (node (lf 16980549861) (lf 8117513246216660074546) (lf 16980549861) (lf 16980549861)) (lf 98965710602256)) (node (node (lf 100617059360903) (lf 891794096455729172) (lf 100617059360903) (lf 100617059360903)) (node (lf 1108007568553853078) (lf 76969840771084) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664527069) (lf 1098987168514900038) (lf 139104664527069) (lf 139104664527069)) (lf 109963242962996))) (node (node (node (lf 11208351879) (lf 8043681221830785957916) (lf 11208351879) (lf 11208351879)) (node (lf 134702591025301) (lf 1004411580903374904) (lf 134702591025301) (lf 134702591025301)) (node (lf 7315726437) (lf 909808495569223700) (lf 7315726437) (lf 7315726437)) (lf 3195173)) (node (node (lf 10805715085) (lf 7084387492795500675124) (lf 10805715085) (lf 10805715085)) (node (lf 1581121) (lf 129749620613208) (lf 1581121) (lf 1581121)) (node (lf 16040911055) (lf 9002812839971183280166) (lf 16040911055) (lf 16040911055)) (lf 3473761)) (node (node (lf 121506572181645) (lf 945830694914506760) (lf 121506572181645) (lf 121506572181645)) (node (lf 12322920488879339913230) (lf 801715507442368520) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880247) (lf 891813887195267128) (lf 16577880247) (lf 16577880247)) (lf 123154966773776)) (node (node (lf 15772016811) (lf 1098983322371915796) (lf 15772016811) (lf 15772016811)) (node (lf 120410684874907) (lf 828739304229896204) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105535) (lf 120953259130968) (lf 2105535) (lf 2105535)) (lf 109964048269376))) (node (node (node (lf 109960827576454) (lf 102266661453876) (lf 109960827576454) (lf 109960827576454)) (node (lf 7010591510958326464662) (lf 14966128700) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577781927) (lf 801734195516096548) (lf 16577781927) (lf 16577781927)) (lf 3277107)) (node (node (lf 7748434236364146507923) (lf 9298239976024551850036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12027736550504854519879) (lf 1099008066416705644) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 7986913395) (lf 93465468174378) (lf 7986913395) (lf 7986913395)) (lf 3285391)) (node (node (lf 1269903) (lf 765688908842614796) (lf 1269903) (lf 1269903)) (node (lf 131955221397648) (lf 990866690986704904) (lf 131955221397648) (lf 131955221397648)) (node (lf 140754200477940) (lf 990893080071340088) (lf 140754200477940) (lf 140754200477940)) (lf 102265050841116)) (node (node (lf 8781505959233624260750) (lf 14965997604) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725987057693) (lf 1098955282677694476) (lf 68725987057693) (lf 68725987057693)) (lf 8658067521) (lf 123159127523406)))) (node (node (node (node (lf 1204357) (lf 102265050841116) (lf 1204357) (lf 1204357)) (node (lf 1089973376620331187) (lf 105014501244966) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1827031) (lf 801722101559345172) (lf 1827031) (lf 1827031)) (lf 3219847)) (node (node (lf 9887580933094851559428) (lf 138551351017536) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 94905178124558541550665754) (lf 111063492919370) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040943819) (lf 1098979471933243428) (lf 16040943819) (lf 16040943819)) (lf 3293511)) (node (node (lf 14429642887) (lf 8855401038958056620110) (lf 14429642887) (lf 14429642887)) (node (lf 13490512009) (lf 666607517547266056) (lf 13490512009) (lf 13490512009)) (node (lf 13724918087124272316468) (lf 1098976173398392882) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3391869)) (node (node (lf 1008911880453062800) (lf 1099000914021089292) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1810581) (lf 990866691792273416) (lf 1810581) (lf 1810581)) (node (lf 68727329366109) (lf 1098999263142838332) (lf 68727329366109) (lf 68727329366109)) (lf 2031736))) (node (node (node (lf 1155205) (lf 8264952078723155656732) (lf 1155205) (lf 1155205)) (node (lf 33538930286613) (lf 860288695843356722) (lf 33538930286613) (lf 33538930286613)) (node (lf 876647) (lf 9002839851673342902292) (lf 876647) (lf 876647)) (lf 3522833)) (node (node (lf 11745222791) (lf 138553498501216) (lf 11745222791) (lf 11745222791)) (node (lf 68723839311925) (lf 115455701016658) (lf 68723839311925) (lf 68723839311925)) (node (lf 16980484325) (lf 115455700910116) (lf 16980484325) (lf 16980484325)) (lf 3277145)) (node (node (lf 8043618171440365453450) (lf 1004379691844468744) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1053962173398212746) (lf 6789167505832317108232) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 9298276040563618513076) (lf 97863514914866) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 117657408552976)) (node (node (lf 100067236438150) (lf 945837291984273428) (lf 100067236438150) (lf 100067236438150)) (node (lf 66526426882121) (lf 747674509863337996) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153060609606910172) (lf 945866979402203210) (lf 1153060609606910172) (lf 1153060609606910172)) (lf 131953475846196))) (node (node (node (lf 13356032135) (lf 8265105201110486532124) (lf 13356032135) (lf 13356032135)) (node (lf 1098979476296319124) (lf 990893079467360312) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 7315693605) (lf 990873288056700948) (lf 7315693605) (lf 7315693605)) (lf 3326245)) (node (node (lf 1204243) (lf 9297996781644673400884) (lf 1204243) (lf 1204243)) (node (lf 11806492703664705601568) (lf 120953259130943) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1974385) (lf 91265371176998) (lf 1974385) (lf 1974385)) (lf 3162467)) (node (node (lf 990879889489084556) (lf 1004423672310235144) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16040714439) (lf 7305739390291907379208) (lf 16040714439) (lf 16040714439)) (node (lf 9150697582724241866934) (lf 909828285704781880) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 7084360451406527102992)) (node (node (lf 129205167055019) (lf 105015708942372) (lf 129205167055019) (lf 129205167055019)) (node (lf 9224371956933029675162) (lf 76972793757708) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056383) (lf 134148204068952) (lf 2056383) (lf 2056383)) (lf 123158187999296))) (node (node (node (lf 5033271307) (lf 131953475846196) (lf 5033271307) (lf 5033271307)) (node (lf 1515577) (lf 909835982755938374) (lf 1515577) (lf 1515577)) (node (lf 62129454227529) (lf 828760191729549348) (lf 62129454227529) (lf 62129454227529)) (lf 3506487)) (node (node (lf 1243022085866012676) (lf 9150449853951027707962) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12027736550504854511622) (lf 6789032397843495747592) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7986896979) (lf 909820589123387434) (lf 7986896979) (lf 7986896979)) (lf 3482023)) (node (node (lf 1564823) (lf 891789698409218060) (lf 1564823) (lf 1564823)) (node (lf 1728595) (lf 7748524298456525225992) (lf 1728595) (lf 1728595)) (node (lf 140754200461496) (lf 1098979471933636664) (lf 140754200461496) (lf 140754200461496)) (lf 117658213859356)) (node (node (lf 1581201) (lf 6980100132) (lf 1581201) (lf 1581201)) (node (lf 139103322218715) (lf 1098955282677825548) (lf 139103322218715) (lf 139103322218715)) (lf 8657969249) (lf 119861129461846)))) (node (node (node (node (lf 80273610948740) (lf 117658213859356) (lf 80273610948740) (lf 80273610948740)) (node (lf 1482805) (lf 1062972118746890278) (lf 1482805) (lf 1482805)) (node (lf 53332555800609) (lf 801722103438393364) (lf 53332555800609) (lf 53332555800609)) (lf 3326211)) (node (node (lf 10537279629) (lf 136352864600136) (lf 10537279629) (lf 10537279629)) (node (lf 138001260044443) (lf 1004423676739420234) (lf 138001260044443) (lf 138001260044443)) (node (lf 15772246187) (lf 5906071588) (lf 15772246187) (lf 15772246187)) (lf 3490125)) (node (node (lf 3959660571) (lf 9298167932724164952142) (lf 3959660571) (lf 3959660571)) (node (lf 6107553867) (lf 9002677715489687502856) (lf 6107553867) (lf 6107553867)) (node (lf 16712114419) (lf 891810589734125618) (lf 16712114419) (lf 16712114419)) (lf 3359103)) (node (node (lf 1315106070263537668) (lf 747678908379611156) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1761367) (lf 666609713080860684) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419804) (lf 909835982286176326) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 113261375242286))) (node (node (node (lf 2617319431) (lf 7379535384781250838556) (lf 2617319431) (lf 2617319431)) (node (lf 64325255864341) (lf 1062972119552196658) (lf 64325255864341) (lf 64325255864341)) (node (lf 1892581) (lf 81369766526996) (lf 1892581) (lf 1892581)) (lf 3293461)) (node (node (lf 1187857) (lf 7084360467899201519662) (lf 1187857) (lf 1187857)) (node (lf 532543) (lf 1098993765584724050) (lf 532543) (lf 532543)) (node (lf 7584210991) (lf 134148203937828) (lf 7584210991) (lf 7584210991)) (lf 3391835)) (node (node (lf 51131384569877) (lf 860278797419986952) (lf 51131384569877) (lf 51131384569877)) (node (lf 7315628045) (lf 765686709349597192) (lf 7315628045) (lf 7315628045)) (node (lf 8121147479) (lf 1098976173398753330) (lf 8121147479) (lf 8121147479)) (lf 138548129792016)) (node (node (lf 1035927981531652230) (lf 122605479329812) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1549304248956297288) (lf 801717705391882252) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 1007727) (lf 990902975675990090) (lf 1007727) (lf 1007727)) (lf 113261912113206))) (node (node (node (lf 9740205138888510980100) (lf 98967723868206) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 31339772796967) (lf 122608834625596) (lf 31339772796967) (lf 31339772796967)) (node (lf 2007269) (lf 990873288862040084) (lf 2007269) (lf 2007269)) (lf 3162411)) (node (node (lf 5570453523) (lf 8265006135112823734324) (lf 5570453523) (lf 5570453523)) (node (lf 1153027620231119008) (lf 1098999263142862940) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1657395039200723048) (lf 909818391173873702) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3309923)) (node (node (lf 221199) (lf 1062972116733624328) (lf 221199) (lf 221199)) (node (lf 16174932169) (lf 8117396129536604045320) (lf 16174932169) (lf 16174932169)) (node (lf 66528306077753) (lf 9002920936257845018680) (lf 66528306077753) (lf 66528306077753)) (lf 8265105194513416765456)) (node (node (lf 15906201741) (lf 108858027065380) (lf 15906201741) (lf 15906201741)) (node (lf 6510321755) (lf 891789699013197836) (lf 6510321755) (lf 6510321755)) (node (lf 1958111) (lf 1099008059235991656) (lf 1958111) (lf 1958111)) (lf 117661166649416))) (node (node (node (lf 11476770955) (lf 109963645616186) (lf 11476770955) (lf 11476770955)) (node (lf 66524816023605) (lf 108858027212870) (lf 66524816023605) (lf 66524816023605)) (node (lf 13282160193960349040712) (lf 945853783786012708) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3277117)) (node (node (lf 10537312403) (lf 7896134310629814681664) (lf 10537312403) (lf 10537312403)) (node (lf 127008023109831) (lf 630578720528236552) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577896691) (lf 9002920928561263624234) (lf 16577896691) (lf 16577896691)) (lf 3178869)) (node (node (lf 1318945) (lf 945832893937762316) (lf 1318945) (lf 1318945)) (node (lf 1522279351986053138) (lf 9002902895471056437256) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 8255135803) (lf 108858631045180) (lf 8255135803) (lf 8255135803)) (lf 138548935098396)) (node (node (lf 1466419) (lf 134148203995172) (lf 1466419) (lf 1466419)) (node (lf 139103053766813) (lf 891794094777729044) (lf 139103053766813) (lf 139103053766813)) (lf 17249050865) (lf 138552827412566))))) (node (node (node (node (node (lf 155653) (lf 136354475212896) (lf 155653) (lf 155653)) (node (lf 100617462112403) (lf 860288695038050342) (lf 100617462112403) (lf 100617462112403)) (node (lf 1135030266232520860) (lf 747678906030800916) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 17249018049)) (node (node (lf 13624369291) (lf 138550948364346) (lf 13624369291) (lf 13624369291)) (node (lf 1116998273120780468) (lf 108858631249990) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7315742795) (lf 1098976173398310948) (lf 7315742795) (lf 7315742795)) (lf 3473729)) (node (node (lf 12147925125) (lf 9298167925027583557696) (lf 12147925125) (lf 12147925125)) (node (lf 1035945575865442438) (lf 6124985639985762959368) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16846315731) (lf 828760193877082162) (lf 16846315731) (lf 16846315731)) (lf 3252619)) (node (node (lf 6509830161) (lf 990868890211549196) (lf 6509830161) (lf 6509830161)) (node (lf 16309248211) (lf 945830694444744712) (lf 16309248211) (lf 16309248211)) (node (lf 16846315739) (lf 115455700910140) (lf 16846315739) (lf 16846315739)) (lf 1572928))) (node (node (node (lf 1409392645) (lf 138548935098396) (lf 1409392645) (lf 1409392645)) (node (lf 33538661834789) (lf 828755796300333098) (lf 33538661834789) (lf 33538661834789)) (node (lf 12987084341976450662432) (lf 828743699323617300) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3293449)) (node (node (lf 5301739535) (lf 123159664394326) (lf 5301739535) (lf 5301739535)) (node (lf 35738222026805) (lf 1098989367538212938) (lf 35738222026805) (lf 35738222026805)) (node (lf 8389501035) (lf 108857557303332) (lf 8389501035) (lf 8389501035)) (lf 3162451)) (node (node (lf 12550643867) (lf 8855446079352376918102) (lf 12550643867) (lf 12550643867)) (node (lf 129207314800843) (lf 74770817515528) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104933028021) (lf 909824988243640370) (lf 139104933028021) (lf 139104933028021)) (lf 3539327)) (node (node (lf 56628003266567) (lf 860288693830090772) (lf 56628003266567) (lf 56628003266567)) (node (lf 1108007568553951430) (lf 8707529812508821061644) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105067180253) (lf 990900775847395398) (lf 139105067180253) (lf 139105067180253)) (lf 100067638165556))) (node (node (node (lf 10134560903) (lf 9298023790048298139676) (lf 10134560903) (lf 10134560903)) (node (lf 101716973740181) (lf 105015708975160) (lf 101716973740181) (lf 101716973740181)) (node (lf 1990891) (lf 891794097059708948) (lf 1990891) (lf 1990891)) (lf 3522845)) (node (node (lf 1187983) (lf 6863008549512073887796) (lf 1187983) (lf 1187983)) (node (lf 1564859) (lf 12818645080) (lf 1564859) (lf 1564859)) (node (lf 16175194319) (lf 134148204068900) (lf 16175194319) (lf 16175194319)) (lf 3375457)) (node (node (lf 121506572230797) (lf 1004411577682149384) (lf 121506572230797) (lf 121506572230797)) (node (lf 1695823) (lf 7748434226463977652232) (lf 1695823) (lf 1695823)) (node (lf 16712130775) (lf 101162049568824) (lf 16712130775) (lf 16712130775)) (lf 109960827043856)) (node (node (lf 1342130966160039946) (lf 122605479460884) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 138003542139083) (lf 7748461250260765179916) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105591) (lf 990907373722501202) (lf 2105591) (lf 2105591)) (lf 117660227125306))) (node (node (node (lf 900799099506311300) (lf 123156980039726) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101717107859607) (lf 122610311200828) (lf 101717107859607) (lf 101717107859607)) (node (lf 16040911047) (lf 9003074038853966594068) (lf 16040911047) (lf 16040911047)) (lf 3522863)) (node (node (lf 12013723795) (lf 9298140896832749518900) (lf 12013723795) (lf 12013723795)) (node (lf 1630279) (lf 134148204068959) (lf 1630279) (lf 1630279)) (node (lf 1974509) (lf 828755795830571050) (lf 1974509) (lf 1974509)) (lf 3309929)) (node (node (lf 1564833) (lf 122604942032908) (lf 1564833) (lf 1564833)) (node (lf 15101141137) (lf 909801896486076424) (lf 15101141137) (lf 15101141137)) (node (lf 113643749955258445145505848) (lf 101162049798200) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 9298167898639304491024)) (node (node (lf 11142328850567594852366) (lf 122609640030244) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 68725718605853) (lf 990868890010189836) (lf 68725718605853) (lf 68725718605853)) (lf 8658067577) (lf 138551887888456)))) (node (node (node (node (lf 1161938600137375748) (lf 138555109113976) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 102816619585683) (lf 1004413778718703654) (lf 102816619585683) (lf 102816619585683)) (node (lf 778319) (lf 765693304540315668) (lf 778319) (lf 778319)) (lf 3162371)) (node (node (lf 1140957195) (lf 123158187999296) (lf 1140957195) (lf 1140957195)) (node (lf 136352328261812) (lf 1099000917913403462) (lf 136352328261812) (lf 136352328261812)) (node (lf 16846266603) (lf 990893079265738788) (lf 16846266603) (lf 16846266603)) (lf 3162439)) (node (node (lf 12282159251) (lf 9150593976835685220424) (lf 12282159251) (lf 12282159251)) (node (lf 57729259986953) (lf 666607515668217864) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727597867061) (lf 909824986230259762) (lf 68727597867061) (lf 68727597867061)) (lf 3187075)) (node (node (lf 15100813469) (lf 1062926485121916940) (lf 15100813469) (lf 15100813469)) (node (lf 2007251) (lf 74773770731528) (lf 2007251) (lf 2007251)) (node (lf 16846119099) (lf 134148203937852) (lf 16846119099) (lf 16846119099)) (lf 1785946))) (node (node (node (lf 10000343173) (lf 7084360458003596869660) (lf 10000343173) (lf 10000343173)) (node (lf 64324987412517) (lf 990885382885965866) (lf 64324987412517) (lf 64324987412517)) (node (lf 1153045214564941984) (lf 8117396136133673811988) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3375377)) (node (node (lf 13892722831) (lf 138553095848026) (lf 13892722831) (lf 13892722831)) (node (lf 68723570860085) (lf 990907373118521426) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980484331) (lf 990902974870536228) (lf 16980484331) (lf 16980484331)) (lf 3342675)) (node (node (lf 12550627467) (lf 9150593986731289870426) (lf 12550627467) (lf 12550627467)) (node (lf 119860593516682) (lf 1062924286098178056) (lf 119860593516682) (lf 119860593516682)) (node (lf 139104664461493) (lf 945853785262669874) (lf 139104664461493) (lf 139104664461493)) (lf 102264245534736)) (node (node (lf 127005875364007) (lf 1004411578487455764) (lf 127005875364007) (lf 127005875364007)) (node (lf 9076798001593970114710) (lf 76971719819276) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513900345131228) (lf 990900776652734534) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 117659824472116))) (node (node (node (lf 13355835527) (lf 8265042150715703230492) (lf 13355835527) (lf 13355835527)) (node (lf 101167217918100) (lf 945860937456959544) (lf 101167217918100) (lf 101167217918100)) (node (lf 7852597349) (lf 9002920916466635718676) (lf 7852597349) (lf 7852597349)) (lf 3227941)) (node (node (lf 1187981) (lf 7379535397975390371892) (lf 1187981) (lf 1187981)) (node (lf 11806208975238779568160) (lf 129757338239064) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911023) (lf 828753596807315494) (lf 16040911023) (lf 16040911023)) (lf 3490145)) (node (node (lf 720662262378037388) (lf 74773166751752) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13893198023) (lf 8707664918298619166728) (lf 13893198023) (lf 13893198023)) (node (lf 16577781975) (lf 8117459206319666413624) (lf 16577781975) (lf 16577781975)) (lf 131951059927056)) (node (node (lf 12550758539) (lf 1099000914557960212) (lf 12550758539) (lf 12550758539)) (node (lf 138003407790235) (lf 8707691942095406694412) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056439) (lf 1062970465587003480) (lf 2056439) (lf 2056439)) (lf 113262583201856))) (node (node (node (lf 109960827576452) (lf 105565196386356) (lf 109960827576452) (lf 109960827576452)) (node (lf 9076653869361651925142) (lf 134153237332028) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15503777959) (lf 93462515236900) (lf 15503777959) (lf 15503777959)) (lf 3309875)) (node (node (lf 1220629) (lf 7379562422871689527354) (lf 1220629) (lf 1220629)) (node (lf 12027664488512367419398) (lf 5460866824533992112136) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 8255348851) (lf 7453376411968333201450) (lf 8255348851) (lf 8255348851)) (lf 3375473)) (node (node (lf 1564827) (lf 1004400582834143244) (lf 1564827) (lf 1564827)) (node (lf 131956429406352) (lf 74773770502152) (lf 131956429406352) (lf 131956429406352)) (node (lf 1153058410315284664) (lf 8707854095871248138296) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 105563585773596)) (node (node (lf 1581231) (lf 120952655151140) (lf 1581231) (lf 1581231)) (node (lf 8389369885) (lf 990868890815528972) (lf 8389369885) (lf 8389369885)) (lf 8658034801) (lf 131955220676686)))) (node (node (node (node (lf 1138823) (lf 105563585773596) (lf 1138823) (lf 1138823)) (node (lf 1089971177462849682) (lf 122606687289382) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1827023) (lf 7305712375291212873748) (lf 1827023) (lf 1827023)) (lf 3260675)) (node (node (lf 86321394720907) (lf 113263120072776) (lf 86321394720907) (lf 86321394720907)) (node (lf 102816351084699) (lf 111057050468426) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040943787) (lf 108856349261860) (lf 16040943787) (lf 16040943787)) (lf 3342663)) (node (node (lf 14429905047) (lf 9150548944137946316878) (lf 14429905047) (lf 14429905047)) (node (lf 13490512009) (lf 8117233999950018412552) (lf 13490512009) (lf 13490512009)) (node (lf 13724936101522781798452) (lf 7748524321546269409330) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3416479)) (node (node (lf 160532187619332) (lf 81370236092436) (lf 160532187619332) (lf 160532187619332)) (node (lf 16443482261) (lf 8707854069482969071624) (lf 16443482261) (lf 16443482261)) (node (lf 68727329366077) (lf 129749620686908) (lf 68727329366077) (lf 68727329366077)) (lf 2064508))) (node (node (node (lf 1220741) (lf 8855247889082935050268) (lf 1220741) (lf 1220741)) (node (lf 64325524332597) (lf 1004411580500721714) (lf 64325524332597) (lf 64325524332597)) (node (lf 942183) (lf 891794094777925652) (lf 942183) (lf 942183)) (lf 3178773)) (node (node (lf 13892706439) (lf 136355548954736) (lf 13892706439) (lf 13892706439)) (node (lf 68723839311901) (lf 122609640210514) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135039063399416036) (lf 120952453791780) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3293529)) (node (node (lf 1286173) (lf 666607515869544456) (lf 1286173) (lf 1286173)) (node (lf 7315628107) (lf 765686707470549000) (lf 7315628107) (lf 7315628107)) (node (lf 2023543) (lf 1098976173398622258) (lf 2023543) (lf 2023543)) (lf 119856431841296)) (node (node (lf 126456052433063) (lf 1004418175557320724) (lf 126456052433063) (lf 126456052433063)) (node (lf 66526963769417) (lf 7453250294686092181516) (lf 66526963769417) (lf 66526963769417)) (node (lf 1139548161054703836) (lf 990902974870650954) (lf 1139548161054703836) (lf 1139548161054703836)) (lf 136351522422836))) (node (node (node (lf 7305658333200028598407) (lf 8855401011470265925660) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134152566751380) (lf 105015709335608) (lf 134152566751380) (lf 134152566751380)) (node (lf 7852564517) (lf 81370840498196) (lf 7852564517) (lf 7852564517)) (lf 3162407)) (node (node (lf 3422724115) (lf 7379562419573154644020) (lf 3422724115) (lf 3422724115)) (node (lf 11806492703664705568800) (lf 120953259155548) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 70926084186217) (lf 990883183661121574) (lf 70926084186217) (lf 70926084186217)) (lf 3195235)) (node (node (lf 990878240020267148) (lf 74773770526728) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13893165199) (lf 7453313342881852227592) (lf 13893165199) (lf 13893165199)) (node (lf 2039929) (lf 8117477220718175928376) (lf 2039929) (lf 2039929)) (lf 8264952072126085890064)) (node (node (lf 1053944579064422538) (lf 101161445556260) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 9224371956933029609626) (lf 1062926485121630220) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023663) (lf 1099008059235991640) (lf 2023663) (lf 2023663)) (lf 131954281152576))) (node (node (node (lf 5033517067) (lf 138550545711156) (lf 5033517067) (lf 5033517067)) (node (lf 35737953558581) (lf 1004413780866187334) (lf 35737953558581) (lf 35737953558581)) (node (lf 66528037642313) (lf 97860561813540) (lf 66528037642313) (lf 66528037642313)) (lf 3359035)) (node (node (lf 10182836931262867980292) (lf 9298023806540972556346) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 118211393167559) (lf 630578718649188360) (lf 118211393167559) (lf 118211393167559)) (node (lf 8255332435) (lf 8117477213021594533930) (lf 8255332435) (lf 8255332435)) (lf 3506545)) (node (node (lf 1826967) (lf 1004411577950584844) (lf 1826967) (lf 1826967)) (node (lf 63228026183699) (lf 891787498916200456) (lf 63228026183699) (lf 63228026183699)) (node (lf 8389615707) (lf 9003074058645175894072) (lf 8389615707) (lf 8389615707)) (lf 119857237147676)) (node (node (lf 1974465) (lf 14966128676) (lf 1974465) (lf 1974465)) (node (lf 123709890977949) (lf 801722100888141844) (lf 123709890977949) (lf 123709890977949)) (lf 8657969217) (lf 123159664394326)))) (node (node (node (node (lf 1089541) (lf 119857237147676) (lf 1089541) (lf 1089541)) (node (lf 33538930286643) (lf 1098983323579875366) (lf 33538930286643) (lf 33538930286643)) (node (lf 12987084341976450695256) (lf 8117369114535909539860) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3350935)) (node (node (lf 10537246853) (lf 138551887888456) (lf 10537246853) (lf 10537246853)) (node (lf 855786745484361882) (lf 111057654333503) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9224444023324234301610) (lf 120952453562404) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539277)) (node (node (lf 6107144219) (lf 8265123247394833252438) (lf 6107144219) (lf 6107144219)) (node (lf 7181295691) (lf 747672307484622856) (lf 7181295691) (lf 7181295691)) (node (lf 16980549875) (lf 9002902918560800620594) (lf 16980549875) (lf 16980549875)) (lf 3383707)) (node (node (lf 1315106070263537668) (lf 1004393986301149204) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 48934106587207) (lf 6789068428839538032652) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852675792889672658419772) (lf 909835983359918150) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 117659421818926))) (node (node (node (lf 4764803079) (lf 8855274910680699322396) (lf 4764803079) (lf 4764803079)) (node (lf 33538661720085) (lf 1098976173398417458) (lf 33538661720085) (lf 33538661720085)) (node (lf 1925349) (lf 990873288056471572) (lf 1925349) (lf 1925349)) (lf 3326229)) (node (node (lf 1224988445433233416) (lf 8264952088618760306734) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 516155) (lf 1099000918718709842) (lf 516155) (lf 516155)) (node (lf 7449927727) (lf 120953259130916) (lf 7449927727) (lf 7449927727)) (lf 3490139)) (node (node (lf 51131384569869) (lf 1004393985495842824) (lf 51131384569869) (lf 51131384569869)) (node (lf 182526178721866) (lf 765686710423339016) (lf 182526178721866) (lf 182526178721866)) (node (lf 7986798679) (lf 9003074055346641010738) (lf 7986798679) (lf 7986798679)) (lf 85771570872336)) (node (node (lf 1400875) (lf 990873288258060308) (lf 1400875) (lf 1400875)) (node (lf 1794139) (lf 9002812825677532119052) (lf 1794139) (lf 1794139)) (node (lf 974943) (lf 1062960569982451786) (lf 974943) (lf 974943)) (lf 123157516910646))) (node (node (node (lf 9740205138888510980100) (lf 102266258800686) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 93696104730989123407855638) (lf 111057050353724) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892455) (lf 8707854076080038838292) (lf 1892455) (lf 1892455)) (lf 3244331)) (node (node (lf 10134659219) (lf 8855301945472603127860) (lf 10134659219) (lf 10134659219)) (node (lf 1876169) (lf 1099000919389798492) (lf 1876169) (lf 1876169)) (node (lf 1657395039200706664) (lf 91266445148198) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3342691)) (node (node (lf 86441664369572614215221262) (lf 1098953083654496264) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13893181585) (lf 828737105206640648) (lf 13893181585) (lf 13893181585)) (node (lf 66528305946681) (lf 945857082723811384) (lf 66528305946681) (lf 66528305946681)) (lf 8855401004873196158992)) (node (node (lf 1941645) (lf 122608834625572) (lf 1941645) (lf 1941645)) (node (lf 68725987057755) (lf 909804096448970764) (lf 68725987057755) (lf 68725987057755)) (lf 1958079) (lf 119860189937736))) (node (node (node (lf 13624254603) (lf 119859250413626) (lf 13624254603) (lf 13624254603)) (node (lf 106115288719541) (lf 122608834773062) (lf 106115288719541) (lf 106115288719541)) (node (lf 13282196222757368004680) (lf 97862440861732) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3350935)) (node (node (lf 12147925139) (lf 8043744292016778559552) (lf 12147925139) (lf 12147925139)) (node (lf 1035945575865450695) (lf 8117197971152999383048) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16846332147) (lf 945849387216158762) (lf 16846332147) (lf 16846332147)) (lf 3195253)) (node (node (lf 2214830097) (lf 1004418175020449804) (lf 2214830097) (lf 2214830097)) (node (lf 1522279352254488594) (lf 909801897425715208) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 16980599027) (lf 111056580591676) (lf 16980599027) (lf 16980599027)) (lf 1425454)) (node (node (lf 32439284441139) (lf 134155384815652) (lf 32439284441139) (lf 32439284441139)) (node (lf 16980386013) (lf 81369766330388) (lf 16980386013) (lf 16980386013)) (lf 17249050849) (lf 123159932829786))))) (node (node (node (node (node (lf 90119) (lf 138553498501216) (lf 90119) (lf 90119)) (node (lf 133602945179827) (lf 1004403883113906214) (lf 133602945179827) (lf 133602945179827)) (node (lf 794719) (lf 747678907909849108) (lf 794719) (lf 794719)) (lf 17248952545)) (node (node (lf 13624500363) (lf 109964048269376) (lf 13624500363) (lf 13624500363)) (node (lf 1116998273120780468) (lf 1062958370959122502) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7315742763) (lf 101159096746020) (lf 7315742763) (lf 7315742763)) (lf 3506497)) (node (node (lf 810733704834072708) (lf 9298276011418640646208) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1646665) (lf 6272559592575707807752) (lf 1646665) (lf 1646665)) (node (lf 16846315699) (lf 8117396152626348228658) (lf 16846315699) (lf 16846315699)) (lf 3424633)) (node (node (lf 6510092321) (lf 1004423672578670604) (lf 6510092321) (lf 6510092321)) (node (lf 14698569875) (lf 945830695518486536) (lf 14698569875) (lf 14698569875)) (node (lf 16846315707) (lf 120952453791804) (lf 16846315707) (lf 16846315707)) (lf 1638472))) (node (node (node (lf 2483134469) (lf 6641611578635998052380) (lf 2483134469) (lf 2483134469)) (node (lf 33538661834773) (lf 1004411579963850794) (lf 33538661834773) (lf 33538661834773)) (node (lf 17248821469) (lf 7305739396888977145876) (lf 17248821469) (lf 17248821469)) (lf 3326217)) (node (node (lf 3154239495) (lf 138552827412566) (lf 3154239495) (lf 3154239495)) (node (lf 35738222026781) (lf 1099000918181838922) (lf 35738222026781) (lf 35738222026781)) (node (lf 8389533805) (lf 108858631045156) (lf 8389533805) (lf 8389533805)) (lf 3195219)) (node (node (lf 14698127515) (lf 9150593984532266614870) (lf 14698127515) (lf 14698127515)) (node (lf 120410416439435) (lf 891787497707962376) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712114405) (lf 9002920932959310135346) (lf 16712114405) (lf 16712114405)) (lf 85771570872336)) (node (node (lf 1324114368627269638) (lf 828743701672427540) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 999917328870719638) (lf 9002677717688710758412) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141304224719085) (lf 108858631192646) (lf 141304224719085) (lf 141304224719085)) (lf 102266661453876))) (node (node (node (lf 11208302727) (lf 7600959364060951412764) (lf 11208302727) (lf 11208302727)) (node (lf 134702591025331) (lf 101161445589048) (lf 134702591025331) (lf 134702591025331)) (node (lf 133056612319460) (lf 9002902902068126203924) (lf 133056612319460) (lf 133056612319460)) (lf 3490079)) (node (node (lf 9731940489) (lf 7084369478396991160372) (lf 9731940489) (lf 9731940489)) (node (lf 1564855) (lf 6980100184) (lf 1564855) (lf 1564855)) (node (lf 16040943823) (lf 1099008059235991588) (lf 16040943823) (lf 16040943823)) (lf 3408225)) (node (node (lf 88521223348365) (lf 909801897895477256) (lf 88521223348365) (lf 88521223348365)) (node (lf 12322848423038629232654) (lf 801715506368626696) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16712130743) (lf 1062950674377441336) (lf 16712130743) (lf 16712130743)) (lf 113259361976336)) (node (node (lf 1342130966965346314) (lf 1062930883168428052) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 121510733373595) (lf 828739303156154380) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105583) (lf 1062964968028962898) (lf 2105583) (lf 2105583)) (lf 123157785346106))) (node (node (node (lf 900799099506311300) (lf 136351119769646) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 135802102669479) (lf 12818645052) (lf 135802102669479) (lf 135802102669479)) (node (lf 16040911015) (lf 91263491948580) (lf 16040911015) (lf 16040911015)) (lf 3162419)) (node (node (lf 12013756563) (lf 8855446060660679245876) (lf 12013756563) (lf 12013756563)) (node (lf 47834058006599) (lf 134155384815720) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105585) (lf 891806189405831210) (lf 2105585) (lf 2105585)) (lf 3342697)) (node (node (lf 1826977) (lf 860278797688422412) (lf 1826977) (lf 1826977)) (node (lf 131956429406408) (lf 945830694041911304) (lf 131956429406408) (lf 131956429406408)) (node (lf 136905775554745) (lf 1062950674377670712) (lf 136905775554745) (lf 136905775554745)) (lf 1277980)) (node (node (lf 11142328850567594819598) (lf 12818513956) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8389402717) (lf 76972793987084) (lf 8389402717) (lf 8389402717)) (lf 8658067569) (lf 117661569302606)))) (node (node (node (node (lf 1106053) (lf 95667980976156) (lf 1106053) (lf 1106053)) (node (lf 133603213598867) (lf 945860936248999974) (lf 133603213598867) (lf 133603213598867)) (node (lf 1843423) (lf 7453250299084138692628) (lf 1843423) (lf 1843423)) (lf 3187075)) (node (node (lf 1946263563) (lf 131954281152576) (lf 1946263563) (lf 1946263563)) (node (lf 1531963) (lf 945866978798223434) (lf 1531963) (lf 1531963)) (node (lf 15906726091) (lf 101162049536036) (lf 15906726091) (lf 15906726091)) (lf 3211591)) (node (node (lf 14429642899) (lf 9298276015816687157320) (lf 14429642899) (lf 14429642899)) (node (lf 57730333745161) (lf 7305577260705321746440) (lf 57730333745161) (lf 57730333745161)) (node (lf 13724936103172250681444) (lf 97862440943666) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3219847)) (node (node (lf 15100813457) (lf 1062972117002059788) (lf 15100813457) (lf 15100813457)) (node (lf 1728661) (lf 1062924286098604040) (lf 1728661) (lf 1728661)) (node (lf 9298289549712696230074) (lf 120953259130940) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1835104))) (node (node (node (lf 1122437) (lf 7379508363183486566428) (lf 1122437) (lf 1122437)) (node (lf 64324987412501) (lf 1098971775352168490) (lf 64324987412501) (lf 64324987412501)) (node (lf 843877) (lf 828743702276407316) (lf 843877) (lf 843877)) (lf 3457297)) (node (node (lf 11745222795) (lf 131956428636256) (lf 11745222795) (lf 11745222795)) (node (lf 68723570860061) (lf 1004423677276291154) (lf 68723570860061) (lf 68723570860061)) (node (lf 16175177957) (lf 111057654333476) (lf 16175177957) (lf 16175177957)) (lf 3178841)) (node (node (lf 14698111115) (lf 9298276029010826690656) (lf 14698111115) (lf 14698111115)) (node (lf 128656686538890) (lf 1098953083654012936) (lf 128656686538890) (lf 128656686538890)) (node (lf 16980549813) (lf 9002956961756329164850) (lf 16980549813) (lf 16980549813)) (lf 105562780467216)) (node (node (lf 127005338427527) (lf 909808494965243924) (lf 127005338427527) (lf 127005338427527)) (node (lf 53332287348809) (lf 990868890009763852) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153060609606975724) (lf 1062958370959196230) (lf 1153060609606975724) (lf 1153060609606975724)) (lf 119858847760436))) (node (node (node (lf 11208417415) (lf 7896134290838605381660) (lf 11208417415) (lf 11208417415)) (node (lf 134152768102578) (lf 105015709204536) (lf 134152768102578) (lf 134152768102578)) (node (lf 7047258149) (lf 945837292588253204) (lf 7047258149) (lf 7047258149)) (lf 3260709)) (node (node (lf 1187977) (lf 8264979113515059462196) (lf 1187977) (lf 1187977)) (node (lf 11806492703664705601592) (lf 134153237332056) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040714415) (lf 8117396146029278461990) (lf 16040714415) (lf 16040714415)) (lf 3514795)) (node (node (lf 8117288054694580748428) (lf 122604674023432) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16040714443) (lf 9002812823478508863496) (lf 16040714443) (lf 16040714443)) (node (lf 16577781943) (lf 8707755016679445807160) (lf 16577781943) (lf 16577781943)) (lf 136349106503696)) (node (node (lf 15772115115) (lf 105014500835364) (lf 15772115115) (lf 15772115115)) (node (lf 9224371956933029675210) (lf 9002839847275296391180) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056431) (lf 1098999263142838360) (lf 2056431) (lf 2056431)) (lf 117660629778496))) (node (node (node (lf 1138699) (lf 109963242962996) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651826838) (lf 134148203995196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108016365720617126) (lf 909820588183601188) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3326259)) (node (node (lf 1243008891726479364) (lf 8265006138411358617658) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12027736546106405347334) (lf 630578717038575624) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7852679251) (lf 891806191687614506) (lf 7852679251) (lf 7852679251)) (lf 3441009)) (node (node (lf 1826971) (lf 828739303625916428) (lf 1826971) (lf 1826971)) (node (lf 1080987069697294480) (lf 1062924286098374664) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 136905708437688) (lf 9003002001051137835064) (lf 136905708437688) (lf 136905708437688)) (lf 109961632350236)) (node (node (lf 1433745) (lf 122610311200804) (lf 1433745) (lf 1433745)) (node (lf 12839492374438441861148) (lf 8707854071681992327180) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8658034785) (lf 136353267253326)))) (node (node (node (node (lf 1204359) (lf 109961632350236) (lf 1204359) (lf 1204359)) (node (lf 1089973376486105234) (lf 1004423674323501094) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1843297) (lf 7453286327881157722132) (lf 1843297) (lf 1843297)) (lf 3285391)) (node (node (lf 10537246859) (lf 123158724870216) (lf 10537246859) (lf 10537246859)) (node (lf 138001260109995) (lf 122609103208522) (lf 138001260109995) (lf 138001260109995)) (node (lf 16846250187) (lf 111055640952868) (lf 16846250187) (lf 16846250187)) (lf 3162443)) (node (node (lf 963870385950048390) (lf 8265123242996786741326) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1646729) (lf 666607518621007880) (lf 1646729) (lf 1646729)) (node (lf 13724936103172250566708) (lf 891810588660383794) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3506557)) (node (node (lf 160535408967717) (lf 122605478903828) (lf 160535408967717) (lf 160535408967717)) (node (lf 2007189) (lf 1062924286098735112) (lf 2007189) (lf 2007189)) (node (lf 68727329235005) (lf 134148204068924) (lf 68727329235005) (lf 68727329235005)) (lf 98967723868206))) (node (node (node (lf 1105927) (lf 9297969746852769595420) (lf 1105927) (lf 1105927)) (node (lf 31339638464533) (lf 105015306551346) (lf 31339638464533) (lf 31339638464533)) (node (lf 942187) (lf 909808493555843092) (lf 942187) (lf 942187)) (lf 3195157)) (node (node (lf 13892968591) (lf 138554572243056) (lf 13892968591) (lf 13892968591)) (node (lf 68723570810909) (lf 1062964968028889170) (lf 68723570810909) (lf 68723570810909)) (node (lf 1957999) (lf 6980042788) (lf 1957999) (lf 1957999)) (lf 3342681)) (node (node (lf 33537050976269) (lf 666607518017028104) (lf 33537050976269) (lf 33537050976269)) (node (lf 6241738765) (lf 7305676339897124077576) (lf 6241738765) (lf 6241738765)) (node (lf 8121147507) (lf 990889781536456754) (lf 8121147507) (lf 8121147507)) (lf 123154966773776)) (node (node (lf 126455515504774) (lf 105013293285396) (lf 126455515504774) (lf 126455515504774)) (node (lf 12691900407449987498056) (lf 765688908372852748) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1153060609204256988) (lf 111057654448202) (lf 1153060609204256988) (lf 1153060609204256988)) (lf 138550545711156))) (node (node (node (lf 1122313) (lf 9298122869240100470812) (lf 1122313) (lf 1122313)) (node (lf 134152768102548) (lf 101162049855544) (lf 134152768102548) (lf 134152768102548)) (node (lf 16443613413) (lf 1062930883168370708) (lf 16443613413) (lf 16443613413)) (lf 3309863)) (node (node (lf 5570207763) (lf 7600923348458071916596) (lf 5570207763) (lf 5570207763)) (node (lf 12953526433) (lf 122610311299164) (lf 12953526433) (lf 12953526433)) (node (lf 1657386792662171752) (lf 891803991590617126) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3228003)) (node (node (lf 990879889489035404) (lf 74773770788872) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8781650092016033906830) (lf 7748461248061741924360) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926621122649) (lf 909828286778523704) (lf 70926621122649) (lf 70926621122649)) (lf 8265006115321614434320)) (node (node (lf 1400973) (lf 6375833636) (lf 1400973) (lf 1400973)) (node (lf 9224371956382669815962) (lf 1098955282677465100) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023647) (lf 1062970465587101788) (lf 2023647) (lf 2023647)) (lf 136352327729216))) (node (node (node (lf 9597722763) (lf 123157516910646) (lf 9597722763) (lf 9597722763)) (node (lf 66524279136309) (lf 945864779774967878) (lf 66524279136309) (lf 66524279136309)) (node (lf 108807751488355205487820872) (lf 891810587452260388) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3391803)) (node (node (lf 1243022086335799300) (lf 9298140900131284402234) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 127008023060679) (lf 7305541231908302716936) (lf 127008023060679) (lf 127008023060679)) (node (lf 7718199347) (lf 909820590197129258) (lf 7718199347) (lf 7718199347)) (lf 3539313)) (node (node (lf 1564815) (lf 909804096918732812) (lf 1564815) (lf 1564815)) (node (lf 1522279352254513235) (lf 8117459179931387346952) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 8389615675) (lf 108857557303356) (lf 8389615675) (lf 8389615675)) (lf 123155772080156)) (node (node (lf 1974417) (lf 129749620613156) (lf 1974417) (lf 1974417)) (node (lf 16980353243) (lf 828743699055018004) (lf 16980353243) (lf 16980353243)) (lf 8657838145) (lf 131955757547606)))) (node (node (node (node (lf 872488965) (lf 123155772080156) (lf 872488965) (lf 872488965)) (node (lf 31339638579237) (lf 1098969576328912934) (lf 31339638579237) (lf 31339638579237)) (node (lf 12986944728738600517664) (lf 801722104512135188) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3457287)) (node (node (lf 702640716170477700) (lf 123159127523406) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1126004372998078634) (lf 111057654505546) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1941613) (lf 6979813412) (lf 1941613) (lf 1941613)) (lf 3359055)) (node (node (lf 6107389979) (lf 8855419057754612645974) (lf 6107389979) (lf 6107389979)) (node (lf 5302214667) (lf 765686706262540296) (lf 5302214667) (lf 5302214667)) (node (lf 139104664576181) (lf 7748542335944778924082) (lf 139104664576181) (lf 139104664576181)) (lf 3408255)) (node (node (lf 1368103) (lf 1004396185324437524) (lf 1368103) (lf 1368103)) (node (lf 135804116164807) (lf 666609714691473420) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658288700) (lf 945864779305205830) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 123156980039726))) (node (node (node (lf 4765048839) (lf 9297996768450533867548) (lf 4765048839) (lf 4765048839)) (node (lf 64325524299813) (lf 1098983324385181746) (lf 64325524299813) (lf 64325524299813)) (node (lf 1990885) (lf 81370840268820) (lf 1990885) (lf 1990885)) (lf 3391773)) (node (node (lf 1224996691971784716) (lf 9297969756748374245422) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 516151) (lf 120959097602136) (lf 516151) (lf 516151)) (node (lf 7449731119) (lf 1062970465587003428) (lf 7449731119) (lf 7449731119)) (lf 3277149)) (node (node (lf 85837127663781805736280084) (lf 860288693024784392) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 182525104832524) (lf 8707628889501600137224) (lf 182525104832524) (lf 182525104832524)) (node (lf 7986667575) (lf 909828284765143096) (lf 7986667575) (lf 7986667575)) (lf 98965710602256)) (node (node (lf 32438747488267) (lf 1004423673115541524) (lf 32438747488267) (lf 32438747488267)) (node (lf 51133398278219) (lf 828739301277106188) (lf 51133398278219) (lf 51133398278219)) (node (lf 909407) (lf 1098989367538286666) (lf 909407) (lf 909407)) (lf 131953610063926))) (node (node (node (lf 1188989884648439812) (lf 105564793733166) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 101717107957927) (lf 115455096930364) (lf 101717107957927) (lf 101717107957927)) (node (lf 7047274567) (lf 9003001981259928535060) (lf 7047274567) (lf 7047274567)) (lf 3260715)) (node (node (lf 10403094675) (lf 9298023803242437673012) (lf 10403094675) (lf 10403094675)) (node (lf 1646725) (lf 129749620686943) (lf 1646725) (lf 1646725)) (node (lf 16175194349) (lf 9002812842170206535722) (lf 16175194349) (lf 16175194349)) (lf 3178857)) (node (node (lf 1319067) (lf 666609717040283660) (lf 1319067) (lf 1319067)) (node (lf 16175079631) (lf 8707691939896383438856) (lf 16175079631) (lf 16175079631)) (node (lf 70926621024313) (lf 8117513249515194957880) (lf 70926621024313) (lf 70926621024313)) (lf 9298122862643030704144)) (node (node (lf 15839084684) (lf 111057050353700) (lf 15839084684) (lf 15839084684)) (node (lf 53332555816989) (lf 909804097522712588) (lf 53332555816989) (lf 53332555816989)) (lf 1827007) (lf 123158724870216))) (node (node (node (lf 11476787339) (lf 123157785346106) (lf 11476787339) (lf 11476787339)) (node (lf 136901614297269) (lf 990900776048754758) (lf 136901614297269) (lf 136901614297269)) (node (lf 13282196226605860044872) (lf 990889780730806308) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3375425)) (node (node (lf 99516339626117) (lf 8265123235300205346880) (lf 99516339626117) (lf 99516339626117)) (node (lf 963883583378350214) (lf 630578721601978376) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16443662547) (lf 990885382684606506) (lf 16443662547) (lf 16443662547)) (lf 3277173)) (node (node (lf 4362346525) (lf 105012756414476) (lf 4362346525) (lf 4362346525)) (node (lf 14698602707) (lf 8117477194329896861704) (lf 14698602707) (lf 14698602707)) (node (lf 16980599019) (lf 111057654333500) (lf 16980599019) (lf 16980599019)) (lf 1474612)) (node (node (lf 11289920813158069854226) (lf 1004396186532397094) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 15101304989) (lf 81370840072212) (lf 15101304989) (lf 15101304989)) (lf 17249050817) (lf 136354072559706))))))
set_option maxRecDepth 524288 in
private def p23069 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xea2135c2c704d509b6163826c874b104c1d243a788260e9a216c40f08590f5e20883d687a710441e943d188220f421eac41107a9385e2098e169c4f0b1c71346718e1219c2749c12502993a4631d87009d1f04bc0364e8d80a611b41824e8b8b0615f410c40af816602bc00d4e89880e17dc2104e8787fa10b2322c68b0c89301e2c1829e884b101c2124bb3980e334c09b8bb29d0b130c26084468d931b24383c7090e0d3a0e3c282790f012c5604d815495db3a0c58a813b027a2bb258acb15026e2bf2741cb0d15ea04e45b54e81808e00b40314e7f8246025c0a64e7d8bf612c42d742a1858a0a8273dc12d054539e602381b888cf11ac23385e09cef160c1504ce58bf6339216dc5ff05b539d622f803d1ce711f402f86ed8dca189636186248cc71bb43314e718146079a151c2c5054539be1628583054539b609281529cd7133426484468f8301c40e347a58f821ed43d282790f5139a62e685c30ae1399e03a81c69ccb035c01482431c32398e70780f28c771b0c31d463d8cfa18f2730c4410886163a72fc43d087e163a6f3c46d1bcd3976161860903220b6a72dc4070be6108a2dbc09b012e16dc025801a9cb311440118e369caf114c24380711c7a071472acdf90c91394e20a84130609394603a81c48ccf1c343334e4f81d20e2212ec2bf04b938ae15d8e2a9c9b013405b83049c97097c6f34e4980fa0cb2723c12702460cb2722c71d0cc5390e376869e9c8315fc2be84469c7f01f41974e3b85860b6a71cc15b017d38d603e8330870b16141c283d29c67101c0c38e2b084638b634386cd8d9e1b32715c18705a938a62bd811f05253416162858b19cb13042f046d3881e0ffc216468d806a0b8a32dc5230b61055e28480e9042905560aa815f02ad1956227819a8c73118c01f82f08c47066430bc05d0ae7192c1d0c70f0c450e7e6b2839f16b2185c1d086391aa515be2b985c50add185e0118c8a8c1f0d3419743a187420e7c5ac8449087a322c19781990c92183c3468e2b069a0c346a543a1873e2d6403e8bc7003e021c672801508b635a4224843b08b2322c6b384870332192430786d30676358c1c58d5d09de10e422f8d4b062238821cfc45b1ad210fc21d8a4f0c2e005400c806f1c5a10d421b84ef09e2357468284591916359c31c8d53010e01f46728bc7004e38a4324860f0caa196c0e38e35051e333410c8259035200fc6a5831306060e841cf826e9c5b38cc645863908b6185c6b48d5300fa2f1c0138e2d199a38d432d860f0c9238a271ac6171aa6021c672848700de005421d81c503c206da716c61700fa2f1c013808719ca121c22484610332294632486a98c1e1b4c21c461788b635a4224843d1c5a322c71c8459005e359c00d8e3b185600a471f8a51199a118471a86490c9e183c30b86d30d52121421c4a5188b635a4716802f003638fc52846a98d52354a71fc4ef09e235740748d049c47164c28a4a51991638ec615802908b635a47168e390892066c324860f0da6196c3278617005e006c22c8d67087629447118ce5090e38fc6a980750872071422f81e11a9606ec18983030706385a71fc449087a1aa635483309c4738b421d8e229c77116c6b48e2d191638e4017801b01c23414278844908b2359c71d81969c7b009c0ce4e3b8c9e185c37f85150b260e4c6b14e39848608b46158d05005a038400d4e37847e0672716cd4108b635a42248c8b047e11646b38e2d032d1ba638286e89c6b11240cc8c8a9c6711646b34e2d8092352c22f8047199a19243078655006e06a412c864f0c2e1bfc22d8d69089238b46a08e31847e38be2ca85149c5b005c6b4843f09de13c46ae8d05042a0e3c12b4e2b868a0d346a5845f1c2b00f417746a98d521bfc70a85150b26358a714c449033a08fc6a04e278aa204541364e25819e019a711c1e9036d38861a683008c73322c31c8c2b08b2359c1c98e1f866a358a31cc4591ace116c6b480290486386432786170c720cd46b1838b1aba387606b80f28d2f1a5c38686489c37035c07a4e1988aa090c0ce4e178aa204541d44e15877a0f0c6ae8e1389de035c1be4e1181ea383e3278e0d8dd618e2705c03305c501b62c083d280d701b4007806a9c13037c0834e078936021c1974e058b160a7a06fc0df01ba05e26fdcdfb0ca92e6e188834d05c610f41974659882a133c1ab45b78286051c04b817901ba19622dac5b50b8616da32cc09f0036050c0a38b9a8c3b187432c46938d861a4a701c5c109b61c6c376c71d0dd9380638686969bff183c3464dfd8d1a37ee38686de9bf31c3432d4df78c2e1aa26fac3110f0d1b8622f82ee8c27184c370466b8c2e19aa347c6130d1d37ce38686548cd319a432ec7050cb937c6230847c9bdf1b2c317c6f30c5d37b60878113003537ae088810d003537a62c0812707a5379e02981b885a70aec1694de5848a378e07082148f831f046f182770f71378e3eb87c184f609d43e04de182c205a40a94ddf8246049c1984d0b82c605ac0a94bd79a1637846ef4bb997722eac1168bd69bc33784651821f1a25342e6858235043a08c46424de1844608e463a4ddf9bbe342e6858229047e31ca685cc93044a342a6efcc871a0608b46a44b9b809e05e2577caef1bbe007c0118b9a9bbf2bbc581802715d92bbe010802500522bba6eec18705a1) (q (ReplayFast.packedGroup 6 0x6727a9c02f062e0b8a7a4c5590a2528062788f491401283e06b80d5141e28047a8c2c5058e3d3e074850904313d3624784b49e9700bc1714f49858a0b1c27484ef043203a45074f478dd212a2001c003000a071c33482008db7164425a46658cca1b6a7a2ce9101e53d0e15388d29e83121c3e046298c52193279fc14d026e20ae416882b055220da79ec5590f69383e0798e0f0ca90a1e2aa82869e770c3422f8f39807a0bc279bc0291e553cd62e585d90ae13cce27b8f3181b60dea797c5131e5b1b743274a05940a0a12795c0f31c1a193c0ce4f298a263c5e38186530339087e10f877e9bdf37bc78b4a058b9617642b5421f939e3ca450082c70586087c1418a049e530b1416382131df214044cc8a1d0486273a36ac2c70592011c0d942bd857a15dc36a45038a0e140a2d0c5770b413c9e01481949e4b116c7054f238a3a14ac7354f219bee10e278fc05f0ae715cc0cd4f1d87fe3c6e3018e329d333a6416a4f198a9e09c278bc185084919e633886789bb73c5c6b8855d1bb53c5e2ac85611ae93c5623a88ae9e1b20143ef83b30fe91f6e78687da9e2704ec09e8ba09e2311d445c4f0f87ba1dea3edc7db0fc70ec43f14f0d876a3c2e1d787f88ac714ec2b14f0982420532783c317005e01a2782c37f07493c0e1f383e90ef53bd6162812502f13ba609282a28217042c77a4ebd84363be45eb4e97830e3a5a378c3ed094e179c0c08ebd0de21c8a71cc17d0bce0244774467382fa18c43218e388a7f37bc05f425d824a3b920aec10b0a7e0574339825c9e030dfc1d44eff88ae14ca0d4c03b03513bf62ba85a09df700b40324e0583fa381277cc0e104213bde08a83aa9187029405188c28e4717a43914ef58a7e0972779c017020d3bc632281408de31b2c2dd86f08c7f0fac31f4eef86fe385a776c5d30b651c862c581cf0545108639084209ca317f472846bb8d761b1a775c2d30282190c3434ee9894e1c6a773c1ab041a006a772c1c91cdd3b8e090812300353b8627386d29dbf049c0a946a18d761a8276ec60908593b6e0928e6e9db3048407d81509daf17142e685b29dab17f42c185b29d5b17ac1548eac9da715242f04349863612fc1a445038a061782768c4bf03c93b3e23e8ecd8c26192a765c6870d9a1092764c04900c93b1e24c81d49d8b162c1514ec38b020fcc2d94ec183221bfe2fe86fe8e37028c25d871a9d430ad47504ddd9bba02fa75fc0a3017d3af61f585e908453a9615a8ea49d7717ac16985a10d031bac340471f830e1c7a71bce3709b13a762fa8e9c9d73056c7564eb79bde109275ac57b06360f021a5c0a906953a960bf8ea49d6716341eb44af895e111a758c37f07ad3a1e25c8e869d5f00c404f4ead85a63a6405f4eab89763a7674e8ea99cea1362753c4a70bce0fb408e85750636168433e83c08c8b191438c46418282190405f4ea587d61c7a751c047036d1c8e39184229c7338e40a04ea18bd60b4a74fc12707a91c5e23683028cfb19f438b44dd8baa0eaa26bc4dd0b72135a74ec17f1d3717d41694e998c621a1a74bc5f705a51c7e2fb871e9d0f02941a44e838b020f5273ac6890ded39c60c7842c9ca3063c37f4e379c321092719c18d085938c61ff814e9c47108c70cc6cd0de9377634f862c99cb033c0354725897e079a320c62f0c811c8e2d087218dd61b1a38fc2d30d0e1b34211471d808601140bc471b817e136431986f68e2b005403146f18de21362389c0e90a12085a2dbc0310b6d1c3e1868e748c47008c311470d804203ca384c4511c451c1622a8e3085770aec71946ff881e3a1a2bfc57f19c91be61608e708de73a0c3c946cf89123942361c0291c311af622a8e368cb717e432d42d585760b520f2c2c103c9108e203842283cf0b040f3468b85763772168c2bb05a10b3e15d82ce859b0aec16643c188120f021a4c40d06911a2634586888ccb1a2c33246338d1618ca0aec6cf02b9190e36786428d371b3c34d46a38d9e1a8a33ec6cf0d7918c63678630801b19f400646538cfa194a313c67d0c4d19be33e866e8c331b0c30c46c18d861b0235ac6c30d6918ae361862a8d571b0c35540418de60102378c6f30de113e638484f88dd71c5438946bb8e2a1aea34cc7150d3119de38a86768dab1c7436a46b98e3a1ae234fc71d0d3d1b7637586fe8d7f1bac35f46b38dd61aca33dc6eb0cf518a638286288d631c3c358460d8e1a1832352c70d0d49170639185c08db71c942e046d98e3e170236bc7210b811b5638d85c089f31be427c44398db210e233ac6d70871191e36a84388c3f1b7421c461b8db610e20aec64702b9010630f8040801b186c00646198c32003230ac61500191846308800c8c1b1834006463f8302101c21186c70e2a18fc08d813f0e2615dc2cf86c50e3a19d411782929d2b114471b4293857a0a4a1a3c40d068d0d2e206834a8843101c210441d880e107220fc407083d3a3e2088e8e9d13061c7444c07858a301a036c41100d90b6e16182da9cef0b1473b4e4b88da392a733c1851cb538ae2fb8e2a9c9f12247334e3d8a12393a714c4531c791b4e0c686d29c0b0af4714438588220e126f4c2c51c090fee1fd8de883d70b240f54357882a0d5a1e7c411079d09be163826e84e30b1c138429f858a0a7a14ec2c505390eb620983ac8757104c1d543a98826) (ReplayFast.packedGroup 6 0x25b629785b092d303cc49ace910a291c5e0b3816f08221ffc1ef87170ef1042608489350ffa0fac400493587be0f9440347178206054236dc5f5059d018656280608db30ecc1da88a48cef0c3453e82ff05fa003c21d82e281c7104c20884e909de25f407183888ceb1b74371466f8826104406980d701aa25f44b68509071119760f9828c8c3325d474689688b83104420a853d891e0caa200c5fd080238ca29cc3ed012205f42f382b51d723baa25ec58d02620a8a149c2b503770abc3e141a580a61c5a084c7751e1e1dda053c6010ae10106020802f006a2c0c71480a704822c92053c0a70e0200bc2778b29165603662268f48814f00bc01a8b03003a18ec06c40419c52399401a802f00820424714845509de0b7c170801d001e0664324864f0c961a9436e861306f60e6c589839d161e0c0c22e80a7162e2c642ac84790a1e134c36d4109806a00bc06b8e29034a00d401780d708aa13bc00e819d08aa193c36e851302122c4a053c7051619010671484ef005e00d400e804101ae2c0c22a80a70c9e1b7458981a50a2604262ac8b16814f11540dd40419c52010427782df005e00d400e800f014e2c0c588845500e6042432481bb833a069611f8b0c8213110424186a50d5218341bd839b05d23eca053ce291cca00bc22084ef003a029c356863d01b33eb459240a785be00bc007837b0cba2ca2020c02f006a0074247804116062cb42288f991649010605381fb001e004c00e8035005e0b7c582849b091e120c27784550082067406b80d90c92193c49b893516322c1c6fc86a90dba1c1472b87c10a2a144c25e85770bca14e436c86770525029e01780350376010406d80d71611010622a800f0026007401a802f05be2c14277848f0936067432786dd0a2614542f284830c921aa4352844106fa0dec204839b0aea0c0c30c8041166e0e7459d40418a7a01c472b860d058212f408480a7034a0ba402085c08c332cfc5bc807105d218320ddc00f0026007401a802f05be2c1424d848f0882120c2778b03165a2c7c59080d708a201c430c81c503c22ca432e837b0d5a37dc337800d087207fc0d2825903762c7232ec39b073a3ee230cc4410906198432e86ab0c3219d41bd839b05d23ee2582cb051e833d04116822f16053d06584824316412c1610d849b091e111422084ef042e08541478b0516062cb458f80d7047601c47a08b230cc2097c3558619163a0dec01f839b1f730c0c5934b058936123c241824308aa08e458c8b0716163d0412f865d160a19d42308b169c5300bc01a8b1b165e00745cc80d7089e3e9c5b84e119c2238a27dbce1b06fa3ed635286349f670c0c5874fb18d5619b27d7cf5706ed3eb612081371c353eae2c083ce9f53110c0dc4fa7847a04dc7d2ce1103393e8e247832e9f43143c7cfc4a708ed3e7624d83309f373b340cc4e1588be0c3470a4f99848238bc09b87010c76386a7cbc30d1b513e5612f81b8835311840d44f9388be0c3423e4f9186c20c027c6cf8d05d53e3e3708f8d9eae0de27c5c25f04293e26356863d01e53e1e7318e288a5b17342e2852d0b5d231e21e843b069a0c0400a832e8cd70734096829c8cbf00a414880d5038e197c6fc866b0c920804218819c8c3f1154278819b03fe199c32441a382fe3baa0d0c1bf058a0b240d181a10c3e1834241806f03a91c2e344870a918b17c416a4829858a0b1c16188c5118e0a9c4144ead83063ab27aec02b1eb93e160098019013d3e0e205837a9f03035c7314f7f80760162717c4ef1c5d3df62ad85129ef7004c00c8f79819a027a7bbc653032d3dd61868f649ee70b2416181f89ee3158423e4f6f88be11ea7b6c2c705860a2a047c08f0c193dae22084b49ed30b141638f6781c208627b2c03d00bd3cc62ad87b49e3f00a478f4e0f888a14ca527cecd08f1129625286a8949b0b1416382c90366005c10c8443036929261a286e09467126c04381d4843f008c1168654837f087c0df82c9058e10ec0da4a238d5219240cb4a139d9a11ea4e7c4870d51269600782e28dab110419741bf843e273c0b982c50b960b1c2ec82c90586284c17183070daa0eac0d981b5143a00dc00a80170882110c22e857103aa08643798a231466292452a893f149e26945268e0f09ee06fa4d2c38f071a269452c8a0f81aa08bc50787c59d221c320dfc2f10d2a1a446fb81bf134a0e3c7988a4c837f0b14164802101aa00343e281bf0f39283e226822f141d3d8e178843506f53d861788f5f86f63d5e6fb86909d9f113c76786549eab1ffc1ed8804925b113423e86e30dba143c1f383e11259383e524839d149928762e582c70bb20b0c50e46118d1e1842571c05f158b0e843258198943b0a2c14185290ad5286606a822b1c1d284e16382c9001e06ca507c4f11e9128063248dff0dc1273e16382c9133311b402981ba92cf259c4cc8acf0ab62b124ccc5610aba2b8a4b3ca4f14aa156452c493b891e38d210fca19139e113c49d864f0dba283c4cc821f04360e5c50e8a1314023d2249dc9cf1276259c0138f56927703345078999072e287450089cf1432113c509821f0436156428987030ca600d47aa802312760c5c0818f5d80ca3d6e00a809e9eab273c2278f549eb3117c1754a0f939e00a4507821f0436398c4e780291eaf087c10d819d089e28627aac21f0436))) (q (ReplayFast.packedGroup 6 0x175c2e4856b0a26242c1c987168a27117c230866d1442156410f85d70b9215ac289838b0e2f103c40287171659144e22f84610cda28842ac842f086a144c380863b127a26b406b894493632b8450586ab808e3e52336c45f08c219b41c6893c8cdb19b44d6846108be186c187842f0046066c328863b0c4a017c00489b08cdb1aac22f8461086a11745708a0b1cf2011c7ca8259146a26b406d81ff0cda18ec4d8c99f128b00a407947ef9d1a2822355c46108be251449e80e30fde26b448583750c3210bc21a8b11167e0e5c51086ab0df61c0c3528653033600141be83bf12cb0e4c59649458fde1ffe1c7890a8fdf118422f8413082210543f780d701aa24f471e87f9946a3a3450147ef88be118450a80e30bae17242b88561081e201420987f908221ffc2178435082a1fbc1ed8b3f165a39241c88619144200947a28f48927b104c20a8a111d1a29e2355c42f086a3df230dc413082a2514746893c843f142c22f84610b92175c2b58f3d1429038e209841514963a34503400381c6267c4858375138a104422e846108be26b4510861912762cfc0018a0b1406394c01b8049127a008c10f864903b627fc03a860d01b60e3c5084003938a104c20a8e8d03b6117c51a822d082224ec59f84350866289c03a8a5b0522071c0018df90c921af230cc413082a1862071c375138a104c20a80e308c2117c30c89c501c611844cf845f144211744b2890b03b6113c12285d102de0a8c77c825f14162824729823f006e012449e819700462cec32840e3938a2594227890b048a0384584899f06ea10440718993157a00c449d8aa7020e052c56e83bf03b62c2455e85d102de28c41518489042e13a4354861b0c921aac0cc800506f924b601d8ae281c707744cf890b06ea27142e4840f0bae10444d880e30ad6260c2ac892c92cb0dd40ee8964935b104c20a89ac9363242c1ba8393130d268e31386948f5b1ec41d887ac92430e74490499f872e242a063c0c71d012586207841509ca26d2486c4591c15242e1ba8961121607744e4490b938a242c4cb899f142627344d189c5121a113c323861306ea258406689c5132e113c486840f082a26ec1b6855909a611da199c411082a01f4199499f890a121c4d88a6b133d242e48589ba94270dd44b08391137e2c4419a89b0936b03341b649a38826104427784f1136a38f44d146758a2619d423c49cf8896273a1bac3750b821f044cb8a130f820e4c19d89ee8943128423b4a3b88c2117c50a4a298b26143a509c7c113f124e627785128f830dd44e28b1d145224e44e487e30f822ad455c47e388261054230845f0fc51f06509844f082210543e084830655284e013844f133b19240cc47c19bf21aa43e084f709de0a3c51d8b1315d524e61ba89c51c322434013844f081e104420a832d06560054220893909a607dc1b48307142524e6207841506da0d9c05d80cf03de0c1c0db8939133a386e01d86229c3328a41ba89c5156a121c013844f06760e5c1c98add165a2abc2778b7994a2285a514c37514d6267c53589c5089e104420a8ab5065a0cac5148015090611047298a2708be2de432486a909de0e5c5184b79804e285a58ec5c106e9284e50981989633038408341a788c200ec0d34a17889e06623f1ca891d1a286a1bac7e307260dd24e8c0cf06d126b6230845f134b274474689dc922b061c2fb82d51c5a3a221bac7e313620dd44e285c90bae0e444e689bb0ad615641c58915073a26d21bac9b10fc627144d68a1706ea272422c8311082610544d282fe86eb10542098e8d133a2b8449c803b003e0e2c4da8073121a112c24283750c9206644cb43758c1a0dd43544a17938a17242eb841113760e444e6856b0ab21ffa3f1c7e316312436209841508c2117c4ce8e8d1359242e187830912722b844d647e3942e2c7419b89c5154e242c3f18559152d242e2e485d70ad51f8e4e28a97071e2a445bc87e3061e0c244a48ae114e91f8e2078413121a1f8c4854b79881e104c208831114ea0e7449083db124d2cfe209841508c2117c5068e8d14e928562098415142a3a3453e4a8d94123a3452d4a21882610545108e8d15192cde0708216942f2c744e28a9b15ba2cdc4e28add089a17242eb838f155e15ac5618559142e0c3c184895315c22a0250bcb2d0826105448a839d15023a345708a1712a600ec7394b3b8c4a017a48ac41308221054490831b12292cde5968001000a007c4a9838f15c22abc5618a8109de0e741848f60965b104c20a846108be2c8650b8e8d15012c7e70c84d8963b0e5c58cc9b1066e26fa589c50101c2092410b4b11882210547244b0f9bfe1a941bd8379086a0c6c1754063805603240314b05807e118c177493589de24d470d4b03819a0da230acdf70c292b9e0248e5295c3104c20a804906260bfa56bc0d701dd2ad62098411082a0cb41958019088a0e22535c411082a021c24d833293eb140410b47ef881e10443f7831b16091fbe20784150fdd2716535839307220e2c4e28ae7156a39944fa47ef8fd60ec43f74a6b960629ac207880715ae1044400c3db100129ae56b840f08222c0c084816702de29ac0a9859903ba2b82584c413082238f2583c52305192c163fe83b10ffd2c0e58185d10b920e5c2d84b0394d62b5c207816702de10444e2815102762b163bb83db0ee9) (q (ReplayFast.packedGroup 6 0x3eb600f802117413e9e1c183a89f4b061c0c0876c9f3312540ea4f87942a1f6a7bec46505f93d86055811100a9234621d88d09e1b3524612822f1a051f6e3ed8f0c9e9336946e5830d17153d1e28f8e7c907f0a9415882b3107d24be2308cd691a310f4268483d8bd624ba41ac83d106a0a9c468483d85620a9441e4f4580f201dc0bc4f0b9e1622c273bc2031cee05a41364f41822a3afc1384f2b8ab6373a790c3b30f153c7e29785ae958b11945624f0f888611142684e818a5e3a0277ec38d07493bde01881069de3049410182a08e230af42bb82af0e22167a775c0230c2e144a4d6c4cb13593b7610582a09d7f14242234eb9848232ea75ac45303313aae6f683aa87030e041d24ea38702385a350c0b902f1191608f86a1069104fe2ba811d0b3e191409f442188421682333c0d70ccd2de608a8270962327fc501830d16212cbe2e385d50ad527fe4ff8b2f1d4233123fcc03d0ff23cea588cb7916213a86117824319013a4610182549d13057c1e94e81880616c273cc2031cee05a41384e738be61072597c9ff17fd280e5018b2e8ae715cc02c4e6788be3b3a72bc0df022d018601180609cab0bd42684e2f8b3216546b74e29972e2e0419c8afe9c33008c289830d007a185a708c11504dd37ee00b806499533d1c3264bfb823a3bc477e4b799e822c6c1158b4e967f00a40cc463f8bd218fa59dc04f03712cbe6548bfb045e31da596c71304e12c7602981b695bb013c56e4b139bf611ea588cf41165d0b46168870b0ac91a2e457868b111d2b9e008801500d12b7613281b8958b0d4c0298300957b0a3c0e1468b8bee3b2c3454aa78ab63752383c24502991b2636484248ddf1c1c3774a9b81ca0852546c189029929e621f843b04be3e5400b821894d7009c7084a5b804e3e1a32fc2270cbd0576205815c945311445144a4b848238ba30fc22d0c3d28ee2288f98946b08dc78f4a318bea3aaa31fc2ad0c7d14fe0c2853e944f009c0cc461b8052186a1a4c0a90691047e08f8eb49447060c75f4a2182fe3a82345c5f70d150fee20883fa943701c450cc48703890f0e1e18330942b154477b4a13824e0f4a508c05105fd28360b48161029d282e02681789413282460d822517f9282611e822718f9281e13f81b49407280c116822b188d280e60a82431a3927fe4ff8d3b0486307a4ffc22d0456318a4eec503042d26ee20a80ad02f126c60bf81830e4d24d61d88934935b131c223453f814614fc73342bb8bee0aea4d2c1911db90dbe269836e92cb17e42b54945831638ea49ec5290add24d62f785628f8300a41218934863b37fc354831d1c2907fe27881fe8e2f1c5c3e0898307222b0c19b8a970b820cec56647c1871a1f0449e8391155d24f6016839d000600b438b83090f82116c209816702de0e441cb890b029e1dcc4c38025012224f47a98952927b00f417887f99346016a3e0c02d0e2e103c209816702de10441ec87c1073a0e5c0a787ef07d20f8c48e47ef881e104c208885107b6214a3e0c3d90e2e0e340b3816f12fa0dd4076814f0272103c2088ac48e2f00b41c683910e2e1fbc3e08b1115220cd44b08ab88fdf0e341c887c1073a103c20984110fe60f6c3fa47c19622104c2088415155e2a6c1ce87f306361f9a38bc39115861c5c4b08acc8e2f2c4419a8a968d57091c10a466d8a0214ca333c0291f49186e11b819a8c330e342b543339e420dea10fc6c31caa1b3a063c6930ca100b60168413082a2692016c21f121600b41c7893c805b087c1ba8619005a186c011844f0006199c51084ef0cda2de42418333018e29d2336c21f06ea186420984151d1a07743338a2109de087c1ba8619005a186c011844f0006286c5bc8483090a0ccc5064667843e267a289c023142d087e016861b0046113c209841514321c5c584893d01ae3cac11e8a8c81c7008c031c6e70ca6285a016cae114b62b844ee802d00c61862016c02d0886113c3e080e303b700a47d340e38826104406980d7071224f2063c489090a289c0ed8a88805b2b9c4ee80c70e2e26c40718ae7005a08c452d402d818e1c5c2278b09127a2b9c001802d144e087c30c8b1114ea1224289890b072e28842778a22843f031c38b844f161224f43e08027043d00b6063871715ce282c023851306ea242c30c802d01c201ec00d4513818e1c5c584893d0052113c10fcf81033505d631d8e1c818f2b9c505804702ea175c0fd80c704da06e2063cae7141639e475189dd018e00a4115844f03c2282c031861903d2289c038819d0c9237e433381c5086e144a031ca0b008e018a063c0c71415000e22e846108be000c30d8ae71416087c063c3751216031c30c421f88c2117c001861b043e117450589ad045608dc38b86ab01c5000e230845f00061c5c10f89ad045608b43fc890a800728ec22f84610b92103c2eb84110006038c2b8866d0ac228841c88f551659000e51d845f08c217242eb8003144215ac2ac87928007000c10f85010fde08f44d647ef88c2117c10f821b08ba104c20a87ef14161f8e12f8215002e3e52001ca3b061e117c230890b00061f8c3fcc39714411f8e4d680230fc6242c51d842f086a15640cc864f0dba28a44b24717882610543fc466d843e08e44d6421f88be118410f8a148a27096412f8a3501aa07fa10fc45f08c219b45108559043e) (ReplayFast.packedGroup 6 0x3b761cb8abf0b9629845498a2b0522174c1628acf0b62165c3e44a9385920b145198a9303b22b240fd8335157e3b4e1c8839304a9395e1c78aa89643104c76941db8a0608620acc43f0969030606b81db047a10c47db40bd817a056406041a38bd604741f281a28d77108c35d83c095c3161c76e4ac38a8e15c20cbc44f032d23464688fc0955f123c1984a819cae05e2314c027033a18a40494a6588760c0a51cca15163a3842135c20504d5204e162881293df0b141638245042126fe0c18736930f01c4306495393de103c20a898706ce0c1c4e28987081e105418b836d12a602ec5908eea930f28e42698987138a000c23d86df0dce37fc32981990a2600040148953137e2b841c78a81155e0bc41ce8ac2930f261c2078415060e2c0a4c3c9871473113c4e24987930e0dd451c81db14c92c862098415007600f45905045873a3cea821c4551e2e3f5a51cc0d701aa28e45848aaea0832fd46428e1318f540fe277837ca07b11647a6503b8066027a81cc12b01d53b3622785131d9a3e4a81bc127031a0fd40a850358a8a0e92293c5270a36111a80bc1890136054a1c0c3f300d904be0978380805700ac80b50258b0a13fc1ea4e6388ae12d238cc585088e0c941ea458d9e4e00a406a8e62826304c42c682a085a71c6434482d289ff115c81244fb89fa13fc27d817307510e06095801a86530dfc1c08f05074e17342a681691bda111c19483d6a06705ac1eb4eb382623aca2c2c5850b12111a818c4550b2e08fc7eb475b924a07dc3ad502f9eae0bb2816c6531d6940ae0f48b1ca05307bc58e5027891a123c1e75011a0224072812c48f088d408e0ee8962a043009c35e4489881a102403a848906450c4e3008ec880d3180c764404980920c4c0344315805e0c5280fc2431d394076277840908160dda80dd00920331ab432986c2a02f01f400d50159bee4022809c40b080e0ee480490118d4a1aba807cf572011403635986909eb310342058f58a0171acc1dc50098812102c06b8378a00f07744c850059bfe3cea801c161074d400601e82ec9fff007c02e4ffd8d2a194c2894ffb8b2a11442544ff9858e151c2f044af895612ba7cec0871f393fde029846d06013ec62a683aa9e53140c109454988aa3ca2282c3ed07c220c21d6c5490bc214141d6456388b20b8a27ec4fd09f617820ffc1830be2158c16a40ff89e2036c0ff8fb106f503e607c80ff015d1c9605487249d9717dc0c38eca9feb150c2a084468dd712b437549458c0a0a044a24ec98a8a15aa18ac3151d91146628c89649fe715141d54ff185fa3df47f7c4690bc13fb6301842c8ccb11d4439466383060b4a0f3c4bb09b2198c0f342c1881a0b0425f866503cd3a6674c80be9fd712e474d4fe9897203da7eac49706553f4e20185b4965b045450a8e17163a2cb27bfc55505113aa629785b48e2f148c4b242cf8e2e271207bc5f51d520b3a078c0f7000a03c27a3cdd3061a36aa7a0c16902e2022278fc459096906ee40a81bb11251f0622a87c09cf700847bf4a4b88a2292a51dc025147507360e68e7a9e1715f47a343818a920e021a5c4bf06953a7601186549c2315447084b1d88da2c72740c52f04ad39e67a08e1685eb0bd450a4e75832e3cb428b4e7382d20f4a58fcfd50f0d13460fb896d09a121f60bf85dc8237047408d887c8be717cc58f8e729c4717cc71184d8980f1e4c1d8878a89a314bc26845dd9cea3f2a268c5c70b9e134412b83930b6113462e785c71e3e17547e984d103b2127c0f98273096e0a2c3458e810bb91a2e1018c068bbb3e643c38fd50d163fa478583e91d2e2082268c5cf0b8e3c7c2ea8fd303de122c0f985dd0b9e176c2e3835d09a2119c740852f093e173c2e385b107b209cc25b85d5051639e43c88fe3111a207c7858e9c9fd31a2c7858e97122a223a7f3c485090e338a7f2c8870576225a7f0c44f061a00f430b4e9b9cea3a6a345cfe10d153f8e15d87849ceb39d47e44e8f9d1e3e8a7f0cfe11d2e207a7f0ce971d3a22327efc1ab05153f6e7ed828a9fbb095c7edc25f04a93f6627885149faf13bc28a4fcd854e3f32785c88d103e0a9c43f46d98db23c2a7eac78f076a1e4a7e9c52512c93f4601d8fcf88a6185e011861703353e96229819a9f333e647d24fcd8236068a7d2cfa50fa53f2e2fa82d49f9317d426c4e818b9e171c7404ecb9d9638aa74bc5f31c6d38b60c385f7084a38b474b4fc79cea3a6a7cccfa502fe1dda0e4c1c91dd1047e1f0811e9cab086412a4c019e0210125f5c12b180119b622b866c926b119472a46c98bde0ec436489348cfb124c1a7832a80ff17742ed849503aa3e6403f81788b432fac19c8db8823f17ac154811f0cfa16827e2c10302a93f0e1fe85b0908b147c12a42ab85560ab442248c1814a028c460470b8056027a2b1c70b0ac525b62e785c707fa25b27e0c48b0969340e6128d030456321a375c4b3088d166e375859a9f7f0fcc2d6472b8e561cbc13d873880cb00ac03242d182fe0ac41684f5b801e3d6a7decbd9061a2f9a7ddc0f902992fee15a8bfa9d6b009c75a48ed855623b2210c3eb08413ee6101866a8e0f049438382a09f33020c7cc4c839012200c1d887f698030e1c1eb48f1980208bc64148438a02085241ac83511ba23c41558842984308b461042d18be20b427d9c0ab00a9)))) (q (q (ReplayFast.packedGroup 6 0x34e46988d2b011b0e7422f855909de023400482f10d2237fc34786dd0dbe191c250850e811f003419c833b011e0c441e1408f811e01841e1cc1507263462047cd230726305a030c8c7069a0b8c00780110daa0c02006c339001a0044030808f07860b8c68d88c71a490f0e1888d1a811f0cec19c800d00220184047837307860c1c18b8311168222fc68b43c386760ce4006801100c2023c01280ed05c6116c21c88c711a6345c63b8a03078510e60128d21145631e21e1c559066713bc2a4408f811e0b8c4f3838b1a2a231c68f408f811e0e2c41a408f86223452030c061011d0236277845f08a20e742ac837b0d4e1a9430986fb1f41018619980610716090c361808d0c92193c36e83c31cca34b21e1c45f06120f0c694408f86661144030838b001a0ce463d8c7d18f2035c277839d010e0dec6358df7090e10e422f8c80811b0ccc030838b04861b0c324864f0c961a9436e8613011a34b406b84ef011e0f0c174837a811b114422f83c3011a34a21e1c45109de12947eb433380c20e2c1c8800d1a6a34bc02d8b4f062e2b9a030c00d00220cec0308d3908b60e3417183c31a6220e4695408d8ab2209a030c50b067603b424f808b00c10036076833b093e022c006838b071a34e4030c5b51a22055409b85950ef5003603084410672003468f808d1a2a0c444648b9a811b0034694833306160b940468d2c801b0ccc006897f007a0cec6988c7d0722023c69a497f801a345c030833b067200344db8e6512fd26de21e844111a60c44171800f06020d34690400d8666018421e844106720cec006883905c6003c02d88d306020d3469183911a4d016e06b8025007a0c2c02d483981ae0094183831111a600f402dc39d00b610d441c82f091a734641c88d1c801b0ccc06b8061004a0ce427788d312fe003202dc0d7004a00f41ce837b00b61ab2006cc7918ee126c6358071001925fe21e844106220b8c63c88c9801e3882006c03d073a0034356837a86670cec030843d07860e2c1c8848306723d4c5a28b43169e2d1c06b804108a213bc5cd8b4116960e7422f833287873d4c5a44061867623240308f5307862d241c58b44878701841e1838b1a520ce468f832f069a345418588bf1a590f0e19d833900c2348c695832f071a0f0c1a684511a623464185803d18fe090c36186170ca20244415c63b01e1018646483390676035c0308d2306620cbc7a983bd068a0d345a48d191a62183e01e830b073a25fa030c0d711920ce41c8860f060e01847a98311169e2d1c5a18b4b168213bc197845f073a0d14415837a80c30e440308339136e28da030c60f060e0e440308e651a75183e1c888c905c601044db8339146e3994693860f1a3928de63c860f18ed26de06b8339007a28dc0478c79136e31f251bc03d1a4e34d44dbc331065e0e7418583bd068a25fe817837891930ce419d845b05c20b744bf801b006e23246938d3b07860cc419788c71a5e0ef41a28d1d1a6a035c184839d1f1d2326170897f003600dc16e8339067626dc46486c30c9237fc51b838b1a4634dc69889e7065e0c245244a3785ba347c696832f118e0d1468a8d2906121b824f3cd23118e3462464c8c918f526de170897f003600dc16e845b01da0ce41b9808f18f20cc419788c7077a0d144f3408f81ae009412186c314d6023c324497f85ba116c224843b004a0ce419d897f136e348468f8c791a4a28ae69384ef0ab2090c2a449b7802e034c0768331065e0ef481c8345021e0c0c4f389b71a5e34d469d8d1d0612117c1ce8f8c93cf320463e8c7718f64104184845f073a20ae41586a6936f090c36186490c9e192c35286dd0c2640fc6968d291a2a1564184845f104d25fe1c583870662348a469c24314b50f0e69383c31a71232663f83c318f1023601288bf18fa34a40468d16917f00940308c7718f600f41ce8f3b01ae20e634a805b8c7a189c077809100b520d61888d18811b144c06b803d1c321924046860c905b0d1470a406188960094289865100c218ec312809100be0024077482b8d1e0baa413cf9f0a2d1c6e116823f0486304a124c249045608f468942499886089461141a182fa024438d40f594c205940b68249136e068441380f502760e4455f48278722054207ac839105603d42e982c50b96059416482c3104e20b445f842d0b6620cc24f84b1030e17dc41a84bb1c6d22fe1c881a0907309244db823d13cd20ae0d08391049226dc07a82c502ca05b41618abf02a204ec409c82b107e0aac41c41a1849226dc07a82c5058e0b24567824113ce00a422a897f033a192432786530dba204c56485951496234c46488bf15523d4451b80d509e20a440d04813849226dc567824112fe0774409497f93ce09244db8acf0482174c2e585910b622a4c1c58aa8902709244db80f5058a05940b682c31e7e25fa124c9e7072e092472b41a1834228aa124cacf058a03d41638ef9146e089476e8393157d03d610d8813146e3d445548ed3157e298407a89b70492279c5678edda06211547bb870281eb279c4098a371ea22aa47698abf14c204ec06b821b005203d4706864f1e4d3b4e7698a60952713bc5494ed38722204c51b8f5115522b3c10d8393136e279c0148f810d792a4e22a80291e2e1452409c1fb1da63b7455f816514c22a4c515829102da26dc0a8813b1025) (q (ReplayFast.packedGroup 6 0x10541838677138917260f481de82cf103c0b3841310ed03fe1ce80fe82cf17242eb81670ad519be0118ece8bbf008c49645db93460c722e8cf9b08f915262a4816782ce0e444a945498ba227f4538823d0a9227322e8c5d113b2090c2a489a88ba308fc1208549132d104618484108b831cdc39983b10e7116b60078ef28a93059c1c9895288230e7418e8f571e650f760fb806a86eb0f7440e431f83d607e218ec39d0c710b3e0138548857f11541168fd882df11d4411416782de059c18e8337059e0afc207841506ce0c444b08974857f05bc0b3831d066e0b3c2078415057e0d9c18b896112650afe0b78167063a0cdc4e282cf057e267c010830d007a103c20a836d017601743108dff1c2a0c7c30689610cdd0afe0b78167063a0cdc4e282cf0b92103c2eb841506ea242c1c7856b06da02ec2d6841100460afc4b0839d12f91046209841113fa27942ac83bf12410dd60b78167063a0cdc1ba85ad92c2260a1bac02101da2714186803d07b2172420785d7082215ac7aa83990ab22c2472b8a430c4203546ff860d063e38520b7c16702dd0da63128e5682cf104420a85c102ce0caa18ec2cf081e105418e836682df0b3c2078415136a05ba18ec9c5059e103c20a836d06220c5c53a8949017638644f042cf881e104420a84d306ea0cac16789c509ca05bc55180cd08960da41838311062e2a5c53a8949007a2714001847b0dbe1b946ff8625208a395c3ff8a90805b00ec01e802c859f0b3c20a841106ea0cac20784e5160605ba167c4e5066a0dd41888a89062e256c56689c500060c1c26983d90bbe176c2e885c90bae0c7423782cf0b5a2bac4fc87ef0ab2008c55c8ecf071e2c24478431d938a27e40018307063a13a416e8446863b113c23d831d0dbd12be1888a7c86eb0dd42208445095d25e601e8ec28fdf103c2098411077e0e7449183e712390dd62ed85d102ce12740eb816f82de263c19b8aa282df0cec19a897882cf10f42208411082a2ad4724832d002200541718e53060e059c0b7833b12ea264c4be8451138a02344c1416f87b2263c1ba80ed0731059e1ec816702de0e5c0a78edd159a272455c898f15120e7409c87ee9dbb0f640b78167029e103c209833b12ea260c4be839d0fea0fa43f74ed187ce0aea610c0a51da10a4e149876b05521db2478c8f10486308238ac0110e293b4e58e8a149d870e7406b83b90d5e37fc3528f629d4712f410c48e387ce0f844714a0b87ce1c7a143c5130c92192c6f9861303520964143459f87d2167a36dc5c30da50a1e143847c8d030144505459d812219ca286c5e70a1a09ec2ce86810db539e66bf83351b1d1a1677882031bd61a1249dc93b0662125c2d942cf833e0b3c233422f994608bc63a40b5816a006a296c6eb039e14b422346bb823a060435d4001800200240794acf83e228ca240c3f1085a0584780447f87ce2b3a217c481085e11fa72bc02100bd11962328fee8f5b1eb43da4e378a8a029a334c16d0cd110860c08420907f060c16a44db8976136a165c2cb107d13ee20984fa8c37113c30d49bf830e26fa4f7c07d207509ae086826a8a33150428c4061862201823fcc0e113dd10862f48420827f0f9409f42d184f60b4215fc30d0ff1057615f815c85570a9415546f982423eea342c5cd04e116e60c1862d0c5e391434286f90b720b52719c5fd1d85288e343863114452c1e2978b069c631a1c1664e2182060a32707c17f1d7538160c58ede9a6f07c41b64d2b8a4615ba694cf1d0519348e0c18fea9a430f645a24d1f9b2632741168d109a3716042d84d198c121b4a264c4c903d5345e0c68e309a2b148c2e6896498f701f47574c7988c2113c23e4067805e019a63bc3eb057531ae15788de8eaf06040bf817d0ead307e27281de818304dc0604c1d8c0215aa60dc5cf0b6110762f7841c9833160c73e4c178b9a16c25fdc4bb1c05166e2cd86c68beb05fc2fa8bfa83470ad40d1420189ee080260ac36706e2301e056835697d70b9c1a544db8bea136a2cfc0910a7d15d62ba85eb0b3d19a60b785e08403036c14882010cd2393a5cdc12505392946229848514a20672564c23f047a316241fcac9107d2de61ed86448e37061405f42498e3609225a5c26703712d260c28e96968f062c16d47238aee1c8a5a2c6071c652d0e101824e968305a40b081508cb302dc32c4ae7847e31f2567c4a71c452b2615a8812907f204c41f8f42957f2afc11f8248957f2afc601822917e92afe113824119092aa62d485a50bc12a9e3d583b50f612a4e1a68fa28e470fac0c0872294d7122c24685e08d433d143504a61897a1e3252dc4bd0809292617b85511cf128de11c82311b1928ae2fc8570940710f470749e781d2385a4dbc10f0c8d25fe2a28fa691eb17542e3857091a732dc2ad8cba91932a9c6e848c78fb20ab43e148bf856e23d243bcc070f1d20e608783a8860b11a42a28304906b2fac202482785ee3a8c22346d5991e15646494279911a09e443b46798b56398a323c545075112962938ec8894315445bc41fd855a07f47028679021510e67d78f3a878b0da40fb83668787402c348408181020d44196408f878a3f52006c33b001a023c60f83931a6d023e047800d067610e41e18393061234c221cc44b183a0e441c58c2318363064184808c8787112c1cb8393071e) (ReplayFast.packedGroup 6 0x168c5e150518c161cca3ebc7cf07621f5a694c1691a5134162ea8d04910b03944424aeb95d63902561c6031585413e14682830c0641362a3856a8c7f18fc3c742758f0209d43c2456d8bb2172c2b64bcb824e2f2a31fc63f0ecd412e24a852697970fe45e5463f8efe1e0c31f87948ba3113c2e84f0f8e663c3a7a8c86d1d9621c2501c0e701ca3d4410946658f6a199443746798cf216ac5014faf8bfe3eba787c5231cc52a4678784fc8927124c54850499406398a823c1891d25018e0318c7896972d2c1414b218bae2c8228cc5191cd63eea24ac499092a2a027c0c2c70a8e1cca7b5c43b1ed513762b48f80875b13741d64fef87fe3f1253ac4b314e9223e7f7888e9d7716ec75d50418bf229d281fc6030ad540e62fc85b097870b1c5e1503389663eea817cbe5026e314a268c4d11f812a8e2568aa309a21c72806c5ed0341402e2e685c30ad53fe67ce813114653fc63c182a90f2913fe27f865906d93eee2fc8fba82df05bc4104881904222dc45782af11013fbe23a88909fd739842334159888a05627eccb0f0c693e062b387330a4d383e101829e9a5305840a646bb87be1aea2c3c1031a510236184808c8417161c1054325898e0c92355c5010d551ffe2ff87fe98ff141c7c0497f862e2712087c10f12fd119e0cf8466965b0ad4707408d889a02322fac3e50be929265248a14818300a406049078aa22cb246cc23d047e30ca107c129041d235e11f822918fd1f462f789068b4316846ea47c3954609ba3ccc7d10f861f4c3cc8b790f99232e45d88cb11b2236c5bc88d6841f083c1514249849205e2442c0e702f1082e105829e818704a40614293867235520ddc29303760ad415388849aef282461d8c9b0456343a635cd8919362da47f08d76975b2eb419c8caa841f073c10782a0917f31ac46542ab855622fa2cdc59b16d53f366f683a89f7b372c65a8da51c322e2a76ece851db92c0e04181d48b37363c64e8ecd1af1108e2f4859b08451086581840e855f0abc21047179fea1c5a2d9c5fb0b653eee7fa8df10b46103a04cc0850659025604a809900353ede297828c9f5f16042074fa78b9e16ca7d0cb6d06122d8a7cfcca903393e6e0cf81b508cf06fc2334ed394222c7478c82fc89873b4c25044c1898613027c7c12f07a13e366c38bd1066e35f240ec3db07d220727abc3e71ead3e0614c80e704313dde151812912b60a7a160c2c71bd6006c0bc80e704e109260978248815302a41604a4f84aa3a4c10c4655949e19527b7c5f11f993d8e45483e3103d3d5e1f6881e875b0eb47d88446809300bc024454d8a9a11ba729c10f1ca52bae2a68aea9ea30b140bc4f45840a03aa0d1c7670f2a1e140d1878c8ae7008c2b94b1388c22c4c0d44f439bd60a2a79fc2f900353ca64438ecb112d1786300856b0bb21782793c45b05c51786300856b062617342f04f178efe1e1477cc27b0f251dee5c78dd119723f846d4429385261dea77ac4fd0a060952779c44f0ccd3bc62a281169dd71f943e5876f03461f7276fcaa304d925d63c789750f150e8e1d1840e9dbb12742234ec390ee394e1c183a68acb17b42b249e793ce389a726c0fd003534162e68d049c130e9c2a94df19fea15aa682c49d15452a5e27e8efe8983130454b4bcd925a06ca5e5c189029d2f0e551840e969717e42eb4b2188ce06e2584c48d0b0e111a581cb210a9a111a575c2f708dd2b367de8afa95730b242328e4c9193376c4644ab5979a2f0c19a8bc895532f1c2ac8bca9547153c2a5844687ab04bc1ea4a978a4e2cba548c497081d2a261c8856e9503159c2b4840e94fb0c3c1848af694e329c453e8d970aba362253ec55b0ac2363253acff50ad929c66a48d450ab23502535c46f1c81290e2358b4a93fb067c0df850304d21ccc22349f98a4a27ae2fc85ae93cb05ac0b1815093c317342e1856c93bb05240a2817893b33f6c14649d18412006a4e6c2371e6d27266a482431849271622c8f4a841f083c22349b586ae0db24d4c25f1331268e11d8ca28197029c2b784571fe9030e06580c302f104960c48125029d267e55387b4932f073c24e49938b0a0f3a4c7cded074d260e2778f2e92fb40341db4975875e1e1a4b0c2431b19256e281821492a716141ea429b853607524a7c58102651626094801a8493021419840eb821a03aa117c249045e2fe2192c3250b1240cc1ab47f387621fca4a4c5fd07e610b2499c0af03d524b6027804b02f124860f9828a921703a42848f8a91e311346f847ff8b0616c2197c32f065a125c1e947ef82f23b8c20946818a8a15c2001c0030d01119600184648e73000c79446a180061a82399c00314d51c760018aa88dbf000c54041db8006076a1d6c003075919de00189dc8c2f000c7a244fd800613f22f0c0031fe1175e0018ff88a07000c28145b780063bd22bfc0030e391526001857e88cf000c23344af800616da20ac0031a09104e0018e0881bf000c06f440f800617820bcc00302f1059e00181431c1100b6001868106010096013802517ed000e001840f082a0c5c4e8400382ce000c209894f13d600b42a4840f082a12bc4e2836d1d3a113c269836f8c96184c7b7402d8006253c4f58549017612bc7f089c48007104c4a789eb138a15242078415000600b474e844f0c2e192c05d861306de11ea209c94f0826))) (q (ReplayFast.packedGroup 6 0xb1c1318732849309240fc44cf9876258464d4285835a24ca124c2c9095a07640ee845906da0c4466084cf0a320a14124471d87b60fa4418428588b20e4c38e8267140a0a1246fc8eb11be3fa447047778eee1dba691c1bb0e7a208440a8d231031019e02380668e5b1cb41b84ded82de0fb445b4c13a0a212d2502c19f037e16942d4871d08ce3bd42108552936b17f47208fc290d715642268f928f330c4450a43d186221e641b6412f93260f440d8812e90d33d1c5c8472d862226d2393c72d0e5e0a9c3934771858e28123b5c0131bf5047e3b8876b0eda047c3ba47a1858a08423a8c12f07ad00ae7c2802a8e9b169c60940c3858a030a3a4c02300b112862508ed28e8f051c84143b18f3e0ec43d040f981f21cea39ec73d0e8e1d443a68ea70e911c8e408887110ea1c8c435485d8b76388a3cec85d116221a4407474b8122203a26cc5ed09b10ec61d8879c8e831ed445e883311ce40343aa46bb8e921d2c3a7873d0e8215ec2f786ba9a17208c048874e98e309140984aa9884e1ccc25a41c185220702500cc711935147e259871714020a2c28f825f04aa3f7c5544ceb9d2e237246ac097119b027400d451f8b46169c28f8d1e89bb05647b584dc905f233446a82a7105d28060cf81bf0a320a32463c03d14011fc620181548e7705ac0b1814c8ddf1fc439d87d91a46202a2b2c47509ae1bbc2b248bf87fe161c0aa477387661dca14cc26104c60a64334817889bb137477f4813886a0b3a3e4cc9f0597326c2ac8ca2854b231c15282b30f910aae45f881305960aaa673cc6d19d62cd47668ce68eef1ddc1d78772949f3e0414148bf859622fc4094799816a0d5a37cc2bb0f31099637c8a4e816b02c405a424986da07e4146828b19820b2432c8fc51fba041413281ab0326092241dc2a510752b9e162820b15ce41f260dc5c718351fbe0aa8de11a16040478c81b10fdd22c6458881e903b20747b14dcf9d96239c65d88bc91631d2c4578865201a22c26c6c5c708dd305e2e28c1689570aec2554d319d1e14f22a6c2fb0a99218e25d84b910c5347e23386ea9a1f12ec07b47f58fea0ea2551c2c709662a8a67fc0891bd933060fc905506d929ae2598e410b61173e25985ce853305e414c90608b9f16c42e78a6a995712ec45d4aeb8b9e2baa48acfeb036d0a7614f829d0b86057c21648f986c223de82a81f8916f3c4445b47bd8f7a07e233dc2a511ed0ab633d82ad05660a9447c47a78b8a32aa154c7a70f6e0aa43d4467ba0b6236a15ccbe519fe32d46e789151a624084148864f0cf60ae265dc4bb0bb932c647188e8979b049c1e84a4d949a2f32655c5cd0baa108263fc1551cda2cda112c2251a3d2f360da8bcd18fe119a63ec87310e21cfc42d8b4989762d22638ccb118e232ac1008c7c982714742d18ae788ca1baa501c87310e21cfc42d859f1021235e2b38f0e844b235c66082251a7108a65018c1304522b9a609cd35044a32ea501cd8d1a1e08b464d47f58b9a17542ec84208f8f280c10a47bda0aa379c32c4249891e0d441244297993a2fe409c8baa83fb1ef43fa88070f8e07f43fe4087810e0a5c0ea44978b16383a0a4c4971c7d05160a481450d41253e0da84670b06067c0df81b503662f342338015002e253a2c2c86b10220a9c43643d78b0a0f5a477c81501221d0a099c8ef002a005c0994a2194422222111d08b0476088c609508b98860884689402d800605e401680b100353e5e2a18f96a113224c76588b29c5f38bc6ba85971ad93fde14b8ff69d1b150c74642af8e961cf43a882af0e81421e3a1873d056a1d42434c2af10d142163d887d304f62012841c0fb0286000c00d44ab918e21b20c0c18503021c9a1bac3eb06e9032e25580caa1031f2c3e983af0f9d41fe3fd88070762203239ccd03148a1ce24e8c1cd13a20a7a83ec1cd053e0824151801b02d205ac02a507b83e22c7277bcf851ded41e628e852b088d20e610c8f4f107141de40c834b101d41d61fe8ea89447288c41f46178c2e027a839cff10f09068e3b38091034541c624e809e9ecf093c7b3825684ef09dc3bf449d80fa074424e506f910e21bc13d889aa0db09d43bf506b84ae1eda654cca90331418e1c889a49fef12642c7426f9fee09ba76ec3fd0b6928de51b90629d1b17342a08edc95730be402a4a119d1a2ae4264426f9c220bf4508846904dd415626790549f2f15141814ca59ba23e5c5c74b2996520c346525055816e07aa0e9c1d320a941a616d815f1cdd419e09b80f09fe705ac0f54e4d910a0862099c13300050a5614a8132979f0e4c12b45179e9e0e62288c51708621442554c1051c991e065548bce84ef1e4c13b87809677379c59d8ff288d7385c6f383a5074e11ac59d4fb18c02175a089ca3903662c740da81131f613a5e25d8e96a0cb2d6c2c98b5e946f28dc64d8235197527264e48c86a0c7322c6a0823f1ad141864428216a0bf256c0ab80e1073141760ed8219087e3f0282dc8cf055223a22c4cfb90b120a7227fc4e51ed613fc0fc5059819e0c5c03549f99c0e077a292c525201627e2829cd3118a608ac65a4f159e2a22c2477d05306050ab647782ad1209415e6ca8d7f06722f4a82ac0af099140ce09e86289e670a444354abf895a40ca117cabf045d32066408f33196521161038844a0a739842324bc38b4e) (q (ReplayFast.packedGroup 6 0x280a06ec459021e12d424681591ed601b405781ed020a127c089811f041e0372089ca0317ae08a451c81d2821f116403680af03da0b0c082849f0bfe12b408782db02f6058407081570e821eb4089415790ee28da08fcb3717ae280a089c7b31d2e1e5a070c113023d01b6082806d021e0564057827d1ed60b6422c84b51f8202c40bb825480db01b4127825701c2041406ec459006a0372096c8b1055e22045a4879c80db02bc16d816102be05ec0ec9069096612b42ff824f04ae03840f68105093e00d41c9838f0fea306c03683d1063221dc35d881d1162107c363869902ba0d02057c1f903b2041412480af04ae04a45eb8a3706da415443b82f502ae11aa094c2570efd02be0fc8105015e0b2401a8193082602dc1b640af820a092412780e10252081c22c803503f239ac057812d1ed6182c25a81d913fa1322096c4b30dd639ac0d681d9126504a60fc86f3020a092412780e1059211641c98035071e04a47b58159096a304c0ec848d025904a601a824f01c2086c2c88c1b03b20774499846b10ee04a20c0c237046208e4621412d8432154c0e689d105f2263a094cc8b178e35a46ae80272085041608281290c1239740588459096a04b4144851902d708bc3bf412d8c120b0c72e8459096a1ccc24681d903da02c40ac8f6b04fa09542a981b512fe0c4472982df20fa4172094c285020a060404481d9045a04140c0828503f207840ec81291e2e022422c903d096a3f0414e82ab1d8a05ac09681eb05be3b9a14ecc87184a33846a4821f1a7d04a61428105030202240ec8129045b08b478f412983b204a2142c1810112095a116cde9055629c4111c7b504463c32094c159042a084c0948ec51e3d08a610a820f0425060608283930452060401a8b18830302245eb81d90f6a0a740c0422987260224082824f0452080c7b5849f08b240f41c78993037629c445c8891104622d468585f5115508a60ec810502b202247b384bd03ba1bcc1148a711a162efa114c1a3210d07ee6b78d630ab235aa0c0c2ab14e104167608181011212cc2fe81d904ae093c07081f9136a25b47e18105050a3a2a0c0c089096617f40ec81dd1e2e07e4164818117ae1bfc4da83fd02c613340f581ad20bd06062fe87b51f86160c53887810e4e0244408411f875a2bac49a8420821f047c08784ad0162116424f818103a6292450a89a90985074e43b8c7d099e2b2475c8bfc830307b4044411f8512043e0448ec10162043c04487ff04fa145c12a410f871602242ff81ed04fa0b5c4a781d905be02c412a83d9095a116424f811f021e03943fa88771162060420f87290d8e1a641a1815d81221d2c74b8820823f16944bf8ae6821f09f4161849f03b6175408f8877096e043a08fc9350749043e45885f30f2102c60448459072600d44d280b1020603ec06e818b0586306c2ff87ff14d6077414486770fdd037681e8fc107a102c604482d903b20e4c4d28459016240f47e084b501ba238431f40dd934a20c2058c08903da0b6416b81d903ba0e4c4d2838f006a0b0c24f82730b2212b460b8c1b1f5e29ac08780b1020e104c1448b19003203740508f190662067c08f815d044a03fe07f8337177105763a087ad0e3a361a08fcb19023e089411483b11906079c2f684191009047e3a087ad0e3a0ae2058c38f0726305c04482d914d6043c2d882c318363ebc25682d7134a00d413e80fd07a20cc47ea80150162021436f410f85ee0e92085c68d02150226124808903ba22fa085c3ff02a90226044845905c61a3412481d9021e180c08d8fc1096a3dac0ac8f810506003c12a810b03f23e547f98ec4823711642568716821f0a3422c824901121a340ec8fdb11f20daa07fcd0d1b0208b464b40898112116425a80ff0492043c3018a4e8233141446f410f81fe0a32085c013006a395207fc089207a09240ec81dd08b212d47b5815905be03fc0858255023209fc2a28b3b021e07e40e98838823307740ec8249011240f407f810b04aa0b7c22c8fc1023d042e16f8393071e042c2e28fcd1e820ea2085c42d0622400a07fc459011212d4246848302b2086c1838249082e076424f827301fe0a3c25e84971d8a37a471e8de5023207ec1cc811b0aaa4164301835903f228440f0815d19ce070c33086b502160eec635415da10e042e08589b102fa1db2085c51f02161f343e7815d0f71147e3df87ed02ba1fda085cfcb0bba1a0c25c86710f76042c3f3415d814a057208dc4b502b2125c1628f6b0aa62aa207fc459011212d424681591f8209240ec849f01fe095428f827f0c060d640fc82190a2e0b2400b83d907e22c8426480a10376348c39e811b02fa0244320451f81fe095416f808908b23f040ec811f9fb623aa07fc459011212d481e821b0492077424f8393071e0914813851f04b20c441ac81bb1f1a047c6888d831b2603fc6bc451f871e116404484b50726409c246824903b2127c145855520b2180c1ac81f9142206ec2cd811f8dde0fb408f4089849217f425681d903ba3f0c1fe86ff0b9a1604188835902be058c2e7853d0112147c0fc424984920dc24b0c4590d1a1fc2124c249207a0c441b6865903f123ae0fc828b040a24ca151c519042505de81e81d9091a0c44396816b02e205dc15187331e9e3822470c48d058a37a428c8f76906300d407e83d08a33) (ReplayFast.packedGroup 6 0x6863c881a10e9e208c15188b8834315942f6874510c2068440b426784ce06d201ac0350ac50a6e4968a42852b1534184830f16f5020e20c8517165501fe041818903ee026c0f78155050a2a3469481f30516095413181df00fe0a6c21384030c15074e14a887f113e219432288a8810703340e98311018a034404142959d9621e442f888916f2222a041c92104aa3f740ef826104c605e404182df0581074e10d81f704aa07bc06681df018a03440f9888505163a441308263146601fc0bc829505362c0c220843d05c6003c0e9853d0c160fdc2da41d383ee301c1b38edd07e206ec05d83d103a515366d8830b1731128658e84a0823f07dc08f854d0f6117d668282708be71dbc15a87ca8b9f173c789902e8b9f30ec5e881391b0d15de53282e28a9b061c3d444519ba211445f3453d86ca3e4228fcb3d16562e0458b821f1731145e1858ca68a1f15144b2450d83ee1f5227dc5031fee103a231c45f08c6337224ccaf1001a2d3220fc41f1e5111a62fe8e7088cb119418142fd85fa3df4234829a88a30ce46db434f905e13ec158883a8663114c2284085869e0214198866882db16ac0b6429b810619a424c829a883f107c447416f82de205a282cdc517c60cec6e344ff9f12384a1e6c0530035074e6bc8d8f03a63272160cfb305810cc61e6833089f723b4420420b9bd2082a24dc23d1e6d0f1e2e58eec8347068c24d4099878e026226ecd1513d513462b08f2a899f113c266c5610e1d12de15d88ca895f11543114413889a104a228c4af1986114466244af889e11342258cc6893720dc1f488e88907237415d88e6852b020c14a420b8416111a210cae11cde1c847b58446883f3b2c78a441996520c3c1848b26882715642874411894e224a1f9c309061e2dcc0208af687cb3e84187830b1af50f460fb90571bda22741f6881685ef26fc17b43bb915e129c45943ad87ca0fac454438387f205521a0c9bf05ee1f4a116c22d12090cae0818eae85f300641c18fcc84130f9c10442f7830a1cba05cc7a112b501de03b80b885b726c43b64171865605c2100c20119610a8e71c886684fb17146c6422d87c223fa104c3db1205080647183db11c904667ab8119104907ae1008bd0820b04143b083e10ec9068e1f383ed1065055e6c38d111b0635e46c7841119a904661f488b2821f03ec0ab410587ce0f6c3b140af815e07740ec8105058607d416c8459021e046416f838d034609f4290852f1cc63dac7a687330aa60c4417c41a3820a02bc0fa810f0722269416c81190586137428e84dd095a11641b689ad17860a2208cc2c311ad043e057810503ea116416c806d021e12b46f8410f815e04140fa806d0502116416c82d703da07740ec81591f8212d447082a3021e08bc16f84591e9a3f0424f81191e3a21cc43a885b10221cfc096c5e7034104661e88f091405043e7b584591e9a0e3c1c989a513260e4c16f84591e9a3f041e880fb14062074112410589ca04140578b0703ba04141cb8391071a398c813872902aa068a082c0af09ca0222070c577165902be07080af03ba127c08281ed03ea397403684570a5e3d347e082df072e0e44126815507a20c4407282091d8604b2082c4e501c202bc0ee806d08ae14bc0828fef07220e3425a902703461ca2082c0e100da02bc29785210775038649e80af815e115c0ec810503d6412408c84ad0b4e0b6c16181ed1cba05841cb80e105ee14743e18277021e1dfc6818877141107ae27184b109be3bfc54b84fb01ea0d8c43b4119820a02bc0ec8679209207e42d38119085a058c17b8f2303d5046608280af2092076417b8cc0820b02bc22b80cb0232181472e8e3b02c604142568ff51455041622b8104823302bc29181f9059202bc22b81d91cc605647e08f4d091a04641a0822d0d023e048368f770e721ef41558a111e3a13fa116c0af0c060fca08cc0af08ae3f040fc82c91cc612340ac8f6b03ba076424f8341075a05541f9860315860d64216906d1eee057c155822d0232350a1f9c15907770c4427f43ad872202ba1a0c397015f13942b780ae84032eec5db8be104022f7217cc171074d016e02d8d5e80bf1894004805e85ef14742d185a71a3d05b625685a914e9059e0b6816685eb3af4089402b9eb600aa15cc1f709a10abe265854c810f126c043429d8c061a02142c09b208d0976226867482cf057c0b3424980fa24ea11ac2b30a1908b622b9024845309cc464420f8226378c5eb417182d205c467f420782ee04f409d8b9c83a73f845b54101820203ec00d4177984a350c09c8bbe82bb17f47e1410f842a084c0738e6e816317f41f98d1a80db077408780b100da02bc044818b04fa09943f88158821f043c057810300d9043e12b80af80da043c0448d1900da02bc08784591f8240f405881dd0e761cb20abc19f037e12ba087c77f00da02bc0ac810f17ae2cdc7b581d91dd21164584410f80da07740aa83ff021d047e6e788bb19d6236a089c1130302047c4d18bf8823f08d41198c028227272446c8c9304822fda087c45900da077439d80af020b3d347e0872c815f01b405780b101b902be03684010efe02bc082806d04ba2f5c75e8713146e385c43b410580da03760ee87f0815f01b45a381f880db01b40ec80af03da041422c810f02b212d47e080dd01620b6447082a3045e))))) (q (q (q (ReplayFast.packedGroup 6 0x13c4ee446f9c4e27f470844259cba0dc21e3c3e71001096e1e386f8849f29b403a81bf049e296412d882885eb03347b985cb0ba607741cb85af05860b1416385d90ad6109423787710f4a0bd41548a4488df172c2ec856b058e0b0c145824e884b172c2ec839703ba15ac2e985af05920b0c0fb82c501163da43fc843f12ce382c441874f112222e41ad88c31d590fee06780ae878338bc6a48d430b26351a05bc0b703f108b6104822c84a3060c16686870c6202fc052825114160f8448b425192320f6c48d422384a2088a1dec7851c5a1e3a1d0c36f179e1dfc1c9811286df12cc25681f30b52145c6f88aa305150cfe2a2861920690a66281829885ef23d47dd428782261ed2133c9f5022508e62e685c508ce099a0e1c73f10e221cc29f885a82cf07bc057405d811606f40ef40598f4e0e92023cc6f20b22ce402381c319ed011e02c8cc9008e40a4676404782ce086c01e8023008e02ec02e86270dce33dc2278f930aaa19720b3c0bb1fc233da023ccf719c6059c607823700520164664844f0c361944325863b0c26011c59c8239050e33ea023c047005e01247128ced060e117c7b88cf2850f0e3470e8cf08473186c19f864e82cf338c0678b39047233ca02cc0cf033e02ec59c816719c60bdc67d802300760a1c328862500b10a1e22d836f1c162ed4143863707423ad473d8cf9006a303a1b7c3bd19e50a1e011845b0722382c67a8bb51d6a33e401a838d181e33c409c8ad682cf2ce4011803b017633dc0e1805d02ce18843138df30dce06a463c82591efd08e61cb8cfb0aba31bc11c836f050e1154607864f071e1b7449c8cf0877b008c1888cf7099e33b21d1c2370b190dbe19f864f050d0cfe7068021047638740788cf119d204ec1c58cf485ef338c05d82870ca21894664803b0e910a1e22a80230472066a0f1c44f050d070e1878cf282cf086c74e86510c4a008c7b28df519d904ce1a2836a80eb32140b38d3d08a60bdc32586130c9237e40e18ccb148228f419f8bbd1a7611841b78d1d00c2349c24286a90782308c01481d719be1b3c727857900ea078c26984790b8e0cd42f285370e221b5c27c822f0ccd01d61b78d1d00c2349c17b86491bf20cfc5de80cd0066075c66f8e4f051e01d40b38d3d090a0c447058e01147e0dc41b5834506a60cd41918d39077a0ffc1fe8429084e397c30b83a302650f061b78d1d00c2349c0b38d3d07260cd469c436f9a76321482c8249169d0cfe0b3800d1a79059e17b86510c56189432481c3199632144bf81d9169e337c011803b02ce02ec066805d177a0c1c03880350126308c09b8d1282cf070c665897f169e00ec642802309ca076466f81dd177a0cfc1b58035068a308c1b78d1d00c2349c4c3833702cd0dbe0e18ccb1bfe2c141858d34867f32141888d1d049234ea17bcd3b190a113c51f8513032e285c5138b3f169e086c00e8bbd18460c5c0ad8e24838734ec1b78c8520b22d3c17b81e919be07840f785130c9237e43678d27067e070c69e80af049e2f5c43741c3a0b22d3c17b81e919be078464285130c9237e40f6836f090e070c1478d13049e2f5c15480dd0b090dbe6429059169e113c17b81e919be07840f881ef03da144c04486491a7a37e424386cf038a349c00382c1067f0c340308d1c85ef0bdc5a780471e0d0bde6428d3b163a092468e42b7889e144c186836e8567113c1b78b3e8493113c0ffc30d02f700f4160416781ae34e41c58d2e82b716b4021800f02ce051c2bf411f823e0adc15a886c823f2044159881481bb10040ad849f096612b431180af013607cc06e8393072e0e3c60b8de11f8a1c5c1d4828d03de3c5c43b8a37023d037606e815b9fa6191422d8e0b062219647e98645071a0fec320839116823b5c1d485230a5e026c285840102f60c6412485e30bfe022c43b81ff05ee109436286c70d961b4435c86990c5e1a24237871b02b60cfc78b8e2a867f0cfc1e08f170d910f0647989010af60f6c1e0433f91fa0f6c19f446f8e563b2c39741ff8e6e1f4c842880503fe22921e3c3db0fe63d520bdc6451fa61964320839113ca0e345a08ed70752148c297851d078e0dd404d808b08020d5c31f872d03ea152483c846f1e2e0a340cf866920c205ec33885c10762028c05f862d0b72391439287cc8ce3359c70f8d528cd33c5c43b8d771ea1196632281d71db519163f88641872e3f4a31fc6591a6d18ce1a080be85f33aac17c8f3e863f075c18f4623921a258207dc0fb0169171e2298ca88247054c09181008a9b1b542b0855d1989145e14684dba09a0a0a14cc2990f8d12d621f843b0fc512466158c5918aa15bc79844818bae3bc2235c3c51dc20daa231c10305110fae16182c70de50f4624381c6875b3f1c26d43758b8e3e9a1b3c367103e22cc452837f07590d9e1b383eb07be229c1bf88ac86cf206c412837f06e90d0e1f8837f090210b42e68e888583008c571412d819a0dc205ec0af09ca02f41618089025a0dc20d0c463125e369a05ec0af017a13941b840bd817a04b622b8391071a14bc27289a5015e0dac25a8f4d092223e40fc846b034a196205ec1dd09ca02bc139849f011211641b881910502269408586ff07b207b4554853503421e4439480bd113a21840968816817b0a8c1a1869d0d3618cc37a80bd061e135a151c0910ecd) (q (ReplayFast.packedGroup 6 0x12a40308bdb1312262c70184b900de416457f406f807a0c2c177405f8722116c1c68bed0a0a3d4c5f380d7073a2bfc1e883db07d20de47da80ee809b01bc19c80370336030c026839317450136026839117e50136361817507162f8a021c0290d863cdc02f8650806f066c0618453006e0e441c9838b005e372406b83910936365a01bc19b01860c8401b8317071639940648ab1008500de066806f0186066c1748321006e0134361864d0dd2193c36e8453072600cc1c8848501aa16543828ffb09da13ac12186c30c9e1b7428885570ca218ec00080f1026a027c03d821f051e255c4aa8bfb0a3d087e5428a83043e33ba147c30b058103561c58d84809b399406140378642030c12180330336114c1888e0b08760e2c06a8303006e005402680511cca2ac45c389dd013e02ec2b940d583360c441c58e0b087e0c8401980c300de385c7328b87019a090c36186490ca237e431d870d01e2034c06a81351a5a027c10c807b051e393c67e43218186066c1c989c10716313c0798b170642396461f432189de193c36e8705187d0ba60cd82e907263152174c19b0722374c174838b1b810ba6061806f07ba0c8427780d7048600a43618a510c921174352860d06f600dc1cd82e91b4e0c44181419b80de0cd46e5806f066a030c19c8bed08a6066c1cb8dd902b62e4c73c8e59047e165432786dd1fae0e3c6e2419b80de0cd462d833917da066c6ec845b1e4a0e347a98307062237145c98dad01ae0e7401e8b0f0c42395a0cdc06f066a316c037833501860ce45f6846f0066114c12180cd00522b4c56a848503361944327863b0dba03c428a8511026a13b42758557013e01ec68085c7043f2fec10f44879e6e00242b9446f80de0cd42ca8d8e8187030c03783351979110e06a84f112d10e8606b82410f8a292a061c06f06722ec40618b2b13e203ce06483170085030e1c9806f17fe0ce45d88391074210fc66289f101e6329c1c58cb301ae030c750870d0c6a110c352839b1901030e1c88cc5071632cc27780d713e20084221839b1c2e0dec356863d0e1a03bc10d8135042a084c54d80c31f09110e18880330aee014402689dd063b03347ad423b936e385c10a40f387220e84079838b196503ce65b830b198a035c27780f3043627fc11d8c8f05ca015c65b8083073a0dec353868f063a12d463443a186722ec41c88e0b07160c1c1888cb71966331465380f30482327a079c0d700420e747ec80f280df01bc5ef833b1b760e4c625806f17be0cec6dd8caf07420e447328dbe838f13841b8406f80de312c657838f1b660e4c6dd83971b7e071c5c0815b81920c5c77d8f5d0206056a0e3c0231afe3a54796903080df32bc03784431b7604d4014846f1b7e116c792838d1b6e3d4c1888db31702071c6ce446f84861b0c4158650888704d41c8838b1b7e36cc6bf85950f8232ba037c06f195d071e06b83d1073a03bc1ed8fb506f101be0378b810192071638a870a80df03342218f251b7e090c2298033153a2a7c04f806f00f61b0c7328cf70c921944327864d1b66121c6fc863b0dba1ba41c581c7038a03c46dd83ed0e1212a428885790a6e17b45fd44438052114c01983070622367401e80cd146a3e147ad809f1aae01bc03d85df19ee336c2438d7f0cbe08f4692819d1f2a097c3248443043237e414781c687bb406470943a1871636ca0bac6510052090c0ba42f58b560e820adc2f502b50a6e2ec829a87a30c2c4bc41e78bfa079a1c2c0310e8d042e705810a85230d940574207831e0fc47f641e78b023efa0e0c5ed0bce243a0bec17d02fe1cba08fc11f112621d4158882482ef081c0bb8bc9026e30b2032c1851d6e18ca022cdef0e3500e61c28718805f272c01c8b1b03822e9c0f383dd01920dc41b58e0b087a2434632802f0ed601947ae8043016a01140c68c5f02f2377c19a8c4c83ff032418a41e7807215ea0e0c0391636300c4bf8c651d6a19246ff8503188e070419d8c5e838300e458d831718c6117c1ee838b18b23144184839d05d60d14067836a8073318c2a48c6305222e9c1e88c65038209cc22c83dd00723134247903d2082044c12b87b50ac2316201cc3d118ca07fc01b803d0072311c0f381d91821079e6318c030a7e144c3248df90d9e07844cc846d033e0a445d383d118ca0704139845906222b14181846f0bc6079c2c241ff98c6300c22782c08383300c619853f089e07642898c43182219240388df9038207fc62341c1963a392c0f081c100e90f466318291174e300c1e88503188d0f4622581fe8523318c2bf8c03089e0a447058307062205ec623429183ba319460185130c9237e40eb8c11090e310c29f803308760f441488fdd04aa06d453c81e115790a4621f8291096a3de403a8b9b045e3cca1e8c43f1886075c60881dd18ca00cc12b811305223de47e984a710e90a46037801907a20a3c148821700e9161662c8c6307ba30cc2b78561101115fe63183dd0afe152444c457f8afe0c44623457f98c60adc60143dd87ba2c6c2698c63180614fc15b907b188d0f7618b83dc8af70c5c58d453f981214fc2a4c30f18b114fe22785de8a07018419c8c4c89f31bfc0c88088899f00f43088f3a88f3367c5c2830d1b810aa619c8c48854b0bec81a404f854a0aa2021c0651eba010c02289dc8097067c0df8f5b0096) (ReplayFast.packedGroup 6 0xa0c8278e17078a0c0c6034485881a1024205853f0e420a1425e8169080a191c1b0891087f707dc146828b04aa098c28c85050c150abe0fb8257022615bc3328f1714ad01be00581dd01a21164346819903de07cc0ec80bb080e2c54157825700de1e3c7f68f16855f07dc24f85bf081a102c13982af06c20fec427891310fa23ea1fdc45905c6003c0fb8e5100d23dac145830114290abe139845905c6003c34681f7093e0f1415784410916301c18183fb06fe264a1fdc5bf0812101c495885910fa23fa157c45903ee127c204840b080e3c7c60d8c07163a0abc2fc90391d92160448e42af84e607dc2de840b080e0a341458845088e0abc4928909124e1f6c2b2419983ee101c22c903d00ce0b8c0088aaf01621e3a037ca2513aa25bc5238a5300e2115411f903280cf1034203836506ba1faa005c00b15d2401c0338a2f00160764574406780162ba422c807107f62a940cc895d003e019c0058ae9081a102c2038563006a0184008802f15162abc7d1803d090a122455d83cb00722b4422e806f06160f0a244d00901ae1852242c0611516019c0058ae9006a00bc0cc895d080e0e2c55d83d115a10fee033800b15d2102401a802f13f60cdc56d838b15760304537419999ca019e0058ae900ce0fec4ae406780ce0c44545406795ca27ec1838066818f1a5c24440679ffa3d62005c9fb00ce008c229899d15ca1034204840b1bfe38043528e1515160184552848506460cd40058adb06f20e2c55d406792ba033c4ae85731322009c229831715ca15e455280611516031c0338a1e818f117c206840b007e066406382f28af315cc19c89908ae7056c0178a6f0052114c2048407047a067432486510d4a1b048048abb07162b6c2cc813b07dd14fe12a825704fe14fa2b6c35d015d011e0388073008d155e0c18e9885ff000c17f422b845616322a6c7730edd1526630830f18ad10965f8830f17d103ce272836b03b223dc0fa842481ab0354079453f81aa393217bc0d505ed016606a805888cb0354232429981aa0a6227dc0d509f514de06a904a8a3f035430b438581aa0e1228ac0d50e99141606a8aa88a07035455f44ff81aa235a0a2c0d5028913f606a89dc805b035401644ed81aa4182275c0d51109125606a84948927035424944d981aa2a4225cc0d5152d12d606a8a8080070354001449b81aa1a82247c0d50e65076e06a81da88cf035433b442f81aa13f2207c0d51375037e06a80de87d70354207417981aa05e21e6cf0106fe39ca1d4cfe5113a0f9c44b4315911e221a164c18d07fe39fc76c88cd02a90b1e22b85010cda111c2d185a708cd0b0e057890c81c730fc5fc8233046231041618b0d01c62e7c75a83390c920b2461b8dff00c20b1c61a84d302663852071c0e3187a2fe41618b0d004608c46208a170c920b246ff8e0b087a0cd461b80611c7e20b461a40e397f20b0c58680230466038c2698391187600bc1878559091e3b3450b8c05186a0b240d2837100d2226a164c6510c4a2fe41618b0d00460c447ba8c3481c70b0c5868bf9072230ec017830f0ab2038c21742c785862c345fc8061056e30d2161c23118820c5c7a9845b005e0b0c61a8c3b06120b1c1c5808d18710b1e0178231188230f4162c5b50b261f92161c315046730fc05d823118822fe40678b0d1c3230d40308c37067203345cf4231987e2fe44bf8b0d03ba2e7c01381d9181a127c1188c3d066e144c32586130c9237fc2278c3700c230d470a8f93056e386425c8e871c861362118c5130ca218943248dff1bf230ec1878231186e1b3c0f08f75186a2c741c88c05005e1564031423180c20e2c61a904518710876118821d04662fd2127c7b7056a1da20dfc54d11a6322a0b9c0d50066185a0b2c1df019a07e207ac9e70799035650e81bf01aa059424d839107d603d44b389d314aa123c49f40d582ca28741648173058a172c16385d90ae20e2c1c883a901ea1f6c1fe80cf1ea61dac21f821909d612d450e82c50586094c1558113049e299c06a8a4489d70e4c0b244b582ca287425a83910ad912d60b282c902e617641c583ff07521f6c07a44a98c36193c36e82370ab6164c288416589360b242e5816501ea10b458f449b943a3cd2247c023061e018a237c2430085110e27780d705b70e7422142c98bb20c440b983ab01ea0b241618a1d1e6a21dc1b2836303f105f60be82da88873d7c79c43dd972a375c1878dcc85d30ba46208ba5027a317201dc03b088615641ee4443861e395a21bc03b061e15647ff83dd8dda23c21bdc1f70f210c861a68e3e80ff3db403f42ef8042110a174c2e9027604dc5f742e997aa04e46c842c1916e2272147c0d709fd088e6c38d8b066a35f210fc52309b9066e346825681e3117c184847c81ab156c11140c380be0cec06180d5072236b206ac0610099030e02f804d067603c406a80c300c20e4c6d640d581aa0cec02680611b5a0e2c6d040f180c236c206aca3b009a01846bd40c380c2311202fcbb1009a017c5d1839717e6030c11f8bd2818701845ed8be701860e5c5f9845307260e3c5f68be30b2613bc7eb86fb0e061a94329837b000b00140ce40c3873a0e3c5f1405f805201340308bdb08a6127c02f8bf304861b0c324864f0c9a37fc36e86e902ea2f8c1c58bed17ce164c3848511086e10d427684eb0aae))) (q (ReplayFast.packedGroup 6 0x50c0a3802c805700ac005845b1c160072015c317001600ac1c68aab0332252a015c01d00160dcc015845b072e382c4dc8f53060e03544a6402b80561a9c347801d0016116c7058f53060e010a015c40d0812102c804802b06f20ddc00480d3086a13a417986950d22187435980c1061201244e140c18016102c20383b70092268422d89c31ea6158449b89a70d56091c7c582590352266a037c4e707d5019e1a185c5018d0076005845b00de0c1c1cb801d08120e347a583910192019c4e189f3156603045344067861e0c244a1806100cd0326005845b060e0e447a5894d15822b1c19b830d152a018453d40c78b860f32037c04900160e440aa800b08b600747a9806f0622031c1c8838d019224dc4a1894b201e010a064c0c901aa29ec09ad01314ed035612081990d22405455540c9803e002c22d84090816101c4dc89ab138626f44d9824108720324348843109d2268435986bf099a0edc1f789a70aaa16441238532818f002c1c8801d00160e34063406f80160e441c6806f018f031c4de813d01c50326206840901b6183c4d58061066e26ba063c1391582404c556406f80160e4422d840d0812102c2038847109a212442582ed05f601844c94049872e002a021cf590482255a00ec00b003a0e5c4af402b89ee036c7c1401d80160e3422d897b13023d4c4989013061e262a005c049005600744c6800b008625ec1c58981130a0cd44bb806112e601bc4c54043809200ac021895f0016406c4b1404380920074015898d00160e3c4bd84ef072640744c089850d4a164c37d8413131500ae063801d001610242038043071605d409a89b915962b0419a8593152a056c4a680c9005603544f4415b80c229ec06389b90016103470a815b0d2904d6021838b02ea031c00e800b00de04d40f389bd138e26ac19a8061135d079e00581e70d6e194c00e901f03fe01844ef89f7066a27b20ffc00b03ce1adc329901f00de276a09ac00b00860e2c0ba806f0ab2031c0ff8135135507fe021838b003a01840ff8951128e0cd44ac4135803a002c2048407128629fc54380c90b260cd44ed8a73048600ac2888135055e1c020bac0c7003a002c204840715be270c5638ad50b260cd454f8061150a06644ab80c9005627cc06ac13506de1b0a021c0c7003a002c06a804315be270c55983a114d1010e063800b008626e4555901d0d5a056e329901f13d1010e063800b03ce1abc352901d008626ca06ac0c70732056c06a894a82b7002c80e86a50df6035400580c7003a256449b8a4b1281031e0ad801d001605d411880c715be27cc80e86ad0ca6396453440c782b605d4118800b09de1024205828f018e10e453d40c786e60c3c063428f803a002c0308393203a1a9c35881e7152a2b0419a8aca83cf102c20381e68463002c277801d12ae25344ac8559203a1a9437d8393145225420bac1751bfe0e3c1184241881a102c800423182b60074205894b156e2acc79d8a7700c20e4c5478335155905d60ad8649071e252c559851313c501260058049046205d41c58241051e2b04030832314fd0a3e19d804884830cec54c41e78ab20c3c1db4175846201240058175151e4074356865306762a641c989af0d86277a0bac04902ea002c030828f03ce0f1419382e10676090453f800b06462b02120c40b080e0fe41fb824085c30f14192805905c2263a0f3c06103ce0bb678285c50685079e00e81e70092103420582ed0fcd0c8e0378ad485db102c1af836105da0c8c3af84a70eb90c8e205809110ae129c42a42ed87ea063450985c308590a3e20684090816101c147891d12220d7c1b0891f0eb2129c048892301ba2142147c40d08121fa42048061051e0cec045836105da0e4c1d381690e6a345c048877485db2ab44f6901d205a1ab2147c409080e1ff2120c92910a6129c048875a84630ce4024c01d159600740058049150e2b7c037c40b080e0c240374199881a102c203830b007a0f0c1764049803a01845508199009225620ccc175003a06641878ade833301cc00e800b081a102420584070332112456f8559076e1abc3598e010dc60c8c219847c833300740cc8ab7066e0e2c56c4199803a404c34689c682eb05d400e800b06220c5c5438adf159625642ac8ecd13ed05d6183800b0816101c18883170462031c0ba8559076e1abc6ff8f59067606620bac40d08162a144ab803d05da1a443598174818f103420582410d220a3c0638a84851f102c20385591eb20edc8088a768483102c2038df70d6640741db8559156508c653d8ac7129a3d6434a86530a2627a20ccc38b14fd05d6563840b080e0ee2063c2ed007a255a037c55912fa3d62033c947066e2542021c44d13c62aac121830f0085007603380af03ba002c037840908b20b8c346838b003a031c0ba89d7132a278c120828e82eb05d41188e6514bd05d611f90210c921944352863b203a419c4d940c7a04625c44af897b02ea1af2037c1d9015e0774005819908b20b8c00e80c712d6408c4b8806f12ed031e06389ed066e277a063c00b018e002c2048407066e297435e8597027a0dbe32882af8d820fba0ccc0af08b20b8c0088aaf09ca0dc4058903c818f2a645168a6300df031c35e406780ce06640f981d903ee1164171868d01a20314007806f07160abc1b78f1f1ed605647e083fb090a) (q (ReplayFast.packedGroup 6 0xc4405781d9019e0a4428b828b0472032424b85191ec2095416f838f07aa04240dd815680b302bc067804708b23f0478f848d096a15540f783111e9a3dac0ac81d901560a4402c8a0704fe025406481090b3606ec16f907c8193026c7e24095a04e254c0958ea3071e095202cc0af019e011c22c8fc11e3e123425a855503de0c447a682731ed607642b680ab05220a0c02c825f036e0a7c04a80c90b5a08bc0d140c981363a7c10080eb01fd02562cd822505560ab474f84b680b302bc06782911ec2025416f83d5022d011e02c80af008e14bc064404780b20b7c1888273015e0a4406e81f31f3212b425981d9019e02ec2b680ab093e077460b81710e2e07bc146821b01c23ef40d08c6b027a0e3c6988046827b0a341cc89d904aa09f475f40478436076405d8245071e07ac5008337008e04f431484551b7106862d88581103901660d080af019e15b4055829106220164094417187560ca40b84129822604a202cc4b3095a0bdc06e80bb071a01620d0c0af0522037425684b3019e02ec2b680ab06220e5c1c7856f00b301646988fab10ee20747de40e1876200ac65d8c8281570e4c1c880af0522068405581f303b2127c089825701c2101425e81bb0e45038617a80ae8157068405780cf05221164188839305ea0e4416f838b080a3c7c7b58f4d0ea23acc1eb83c9106a02ac0af816900aa07cc7cc80ab02b209cc1ec849f07f614fc1418217035608bc24181c5119e236c41980e111d1071615d8cab1c4506860e281a1151107161c88291034202bc06e81f306ba07bc04d818907b20e4c142814d0226095c09387b51e2e232c53882bb20b50686057835d08b203741c98f1f03420e440f983fa8343037478f848d02b207bc46883930312026c749827307b20a4424f84b503e6068413f873b029a13b4093822f1196120c15d905b1a1e22f20d0c09b03120994141417b86f61e543b386f10f1d05de3ca84a70f2105266488c8906722ea2099c55901e101c6038905916c101c66498d69004a01c410d8d73089e0c3c74e80939e6e1944004836880e301c408987ab061e35ca038c3111ae635441248c92805f0c3c3c34025804a0e440a44025805e2e745fb807118620ce46148061184e00942698c2f20b20adc585402580e230c45fb802f173a009419c8c2900c2309c75a86491bfe30bc82c8b0b1c32385405d813280e330bc0128563002225fc585802f173a2fdc61685130c9237fc0388337185101c64bf8b0b00c23e8c4168c26804b00bc5ce817b186202bc0ec8c0b00e202ec18b8b0b004a2fdc0bb80930c5619442898c2e82f70c5c5858bf708a60c1c188817b184d00be0178c29185a077419a8c30805f30bc030807d184e00bc71a832d087a0d147a98b0b03423852017c02f1e4a0522017c061184e30bc1838317161600f401783450dc2068634a86530a262fda017c07d019a27bc09380dd058630c46158c2f185a0cbc1c6802f0ade15642c9880c829300bc615850b0226095c0a44175a08a37f407841498a1630bc2b78f3c828b07cc05741238a4214c474240e58bee17a43e8409583123b6404a812302a901b60ae806d06e10366226846e813b117c16d404f8ab200a412186c31d9e193c21a86dd01b100de05e828c800b08fc22a84ef20620efc37d87030d4a194c002837c805b0f1c0fe401d8c0200dc0fa80e509b603940fa81d709c200dc01686010aaa07dc291842f096a3c941ad836302920514139808b071a0e5c1c88317179a013c00e859a809f0a0c4f28b41013a005c02a8f8b1736013a075c1750559027604e827311aa3b8c075820d055a12ac0bac20104120f6c1f3867a828b3d6c0e28033071a0e447c781178212047c2cd410786c63c92072c0e506b615bc05385431cd213840ee81f700660e341c882dd0a4e041c838849d01fb391c19740e59e4a15ba01bc5290ade045c07e86010a5207740f8828120b209fc139821b005a14942b5900b03ae08e412a8037006641f201bcb2f0c023b240ee81f1005a15540fb84d303b63d3c00b8f8501ca0b2427e814506a20d6c1d4897510d211e465281a109de097401b411781fa14a413f811704aa402c1cc81d71dd23d3a08bc60103ee3d6c7c285291d9215ac80583990a8200cc4f783d5071103f630085291d920774140905904fe00b40fb808b0062040c12280fd1eb631ec75781170cd6147c0c9852520160d8c21483d51dd606ec1f28222820f029c0eb8e8c8203151c7cd40df8be2155a022c5ef008900b60fb81e7006200b41ad80df1eb63e141828c1d014e092c08340df83ce000e0a381430006025c080402d8c0207dc0f3802d0ad6029c12583951dee051c0a18f1b00060f141aa80df11a900b62a18175005a3d6a0f3c60103ee13841888f2503ae15bc2b5900b209a05d400b8f5b03ea079c77481db04a9079e30084da8333124c19041758b9a1514232415b94fa2f6c1858afe826b07d414140d5975a32e2069cd671ac60cec5e340c98a461972063c33706762e0a060cd611a9e2d7c1e88c3080a31de43b6827b0ed101263aa8a23117900ae3eb87d28017002c15e401d820a0944116400b8016116c024802b003a010c53d4049809200ac00e800b00a2116c7058307071a04d2028c01d00a2002a024c02b003a002c02489ab00a3116c021c3111c1500b602880170062) (ReplayFast.packedGroup 6 0x1f743e587e5026e04e40bd40f78b9a1544729898f039a086205fc19d055502f640583ad0f450176051883f0aae017433f40b981623f92057c59d1c6102262298f9e80d70d042e083b10056082c46085b9017d0106020838b16ad00de3d68000806303fc3f24013806203dc272801309f2004c27280f70bfa13fc8318fb6802703dc01b8603006202bc27284591e3e059c7e0868d05c613fc2468f810a8a003c044846505021e1c009806b01721dfa01bc0bd072200c407b89a5006d02f601880bd027a03dc1468609051213940b3826302d504f6057803481ef1394018812b06e1032616b8192815f02bc018c03101ee032410681f7078a06346038503207903260f9849f03de0b940fb80c90f2103de106845903ee0b8c007803103e60a3414582b901ee0e2c5518e171ed63d341818c1481ef08340fb81f3006209cc58f80b1083e372a018c1f3031e00c47f6828d031e00c47f6803108d2127c13981f7041a07cc0188791121a07bc1b088630162076407b828b1f8a3c7c24b81ba81ef03dc18a8d8e806307dc22c83fd0a0a07dc10685c507fa3c7c22c82e3001e07cc82c890d03de3dac1b083010722413c10d83ff07e20e4c577838b07b209cc24f82550a3204f42aa854502e21e443c3818709ae1bd437b86a30d361a2419e803106362fac451418783ce082420c833308f105c63c8885f101e218c43e415189e21aa20a5c12b0a49051e15d881e808b21c439f804510b501be1b881c700dd024e22980931f490176722805d03c9050e1da804581460112093c217021f15bc3c940fb88b208340fb80fb01ba042c81e8fc1182903ee3b38459041a1a3424f81ef03e61df43c2837b14620ad415887951d021dfa064c77d0f0a12ec7e486f50d9a1a8c0b883610f1e02c40c38e5a80db16bc03685b08163019c06e83d90162269406440b1816203263ca83e70f1d02c63ca83e10162019c07d8785021e3c743c980c90f22129c394877f030608d42dd85dc821f3c7478b80c98206032207dcd2100cd032681b878c816f062c0938e0500060542058c79500ce0f641f0878d024e405a033c76700ce0fb43ca4067816e1e3c72883d9134a0f643b383e3019203ec3c680670f161e143c3810f0f2606d41d9853b05a202c43bf410f8b02196a058c52f016103ee3c2817f0f1a019c3c387290f1602444a4815f06be3a0c3c48319014a0b9c6ee834681930f8c3c682911c6502de1f48766806322845108818805b1bcc145800080070334001802d03ea3882016c14b005a26942c3402d8006118c0a18147012e00c41b68deb01f605e2001c1470286052c04582731e360074001836d016e0e5c2e285cd0baa03742a085470536379415080fb063e07b44a2838f0192043c19f802c821f08940e140fb806203ea05bc14b1e3600741b68397165e15ac30280b7021e0c7a016c02d0401088622f846119b1085e6ed82290001083e2c58996841b07dc023419d8b160672105c41704b5082601983f283ff12041f541fd840616220f5c15b15990216249808483cf0a54434405f80be2fc20edc2a30e51073e75d8e9a838b39dc345854f0a9614b20dac7910f2611d43c341a387a22f0205cc21b01722c420d0c025047a351a0cec1cf053d063659784c70996149a0c0c4c11f6103d670880f51d5505ee2f582d30ae905c63be834b0f1105b623a80c482cf123c78f415784ae29c42b78286829b260c361414581c6340c11b822118e9036618780d880770c3c01d413d85120a2c0f980bc81a70e5c071406d85ea05b406985a50b5601b2069c5a50b5639f2000c00116b20e7c7a9400180ae00040698d66825713940234001893e015c0ee8001178d034e6b28b591916034c18882491a95034e24f839f1c1604f41c880d2800335940008b59073e359c09582e3028a00446458d5315263e8c2898d4b068a231a095c12b015d0516645839f066e358c1c9802500020e44070819b10dd04f624f8bc701a635a41c9838b027a0092000c001028a2f1c5ac8d65061a352c0308d5307220cdc6b14001828a2f1c5ac8d65061a352c0308d5300e60c1c6b4844d029a359c01a802519160cdc0708d6300020e2c06b8d5c829b35940a28bc716b20c346a580610672354a0a2c307073e382a095cd650256322a09ecd5d14763502095c0cf16b20c1c05d844f1c32386c6a590291999047e723818d206e39240a6406787e2019a07fc7fb075e201a075c54d0ef10386121818100e100fe01f830b0bb6395a064c3cf142627ba062c04d1bad02ae12b825509d6098410c40018042067432486510c1a18ec00040959b46371c1868b8880b32d2c146404780b2025449e8095028a0164057804701560a44062811f02f503160578b15072e15ba04ac14500b202bc023815901560a4424f8095209207740b380d1018a31fc5eb877e818b3c5c7cc80c5146e083c51c80e0818b1ed40d181fa812b02bc062816703ba01640678291028a011c3058f6b02b20764055809508ae398c246848f1f8a05ec0dd8497084206d42a9816905be2ae44e8409584ae040c3ca80bb1eae02545a18a39037621dc1de40958de606d46b18b5b1ade2f246b58437199d016605781f3015e011c22c81ef1e9a3c7c7b581d901560a4402c860b012a0e5c824838d162a091c813820b021206ec68882330456327204ac48f091a)))) (q (q (ReplayFast.packedGroup 6 0x1fe1cb807e8103051410e8025047a089c639407f80262f5a033c455029900f60708024806f1654044403190ba108a00ccf17006d003e2ad879280130024018856f03e609cc00c878501620aec3c740098f2600f40048031001e0c4410680190aaa376c4908059942a21da01ec00f003200f402c87990f1e02c40f986f31fc5016601e8081001100f60f9800f006215bc597900b007a09cc00c81f700b2202c4018ed10a19016600780310ade2cbc805803d04e6006425387d9100e0aec1ec8f03078e026c509838f179500f60f98058801b0ce45bf4009819e003c10683110062019c047835d001203344fc8bac8013003c01880cf06220c1c05d8009171a374c6d3803d095d0026007820d0062033c1888067011e0cc42aa81f700122dd45c8845f0ab600043c881f3019a0a3457d807f0946289c122864902a21262004c0cf001e0834188803100ce023c2aa83070176008c0428fd11fc23f3c6d58cd70012156c00081f3019a0a2c5ec825904be187c0064085801e0c4401880670aaa0214000855b049236aa047c5550176085c3bd808584361972033c00f0622083406780671ba22e3c6d48ecd1971019e00780310f26402c59781f300ce000400c81f70f2201641dd8ecb082101660a5805880cf09cc0874031801e0c4410680cf006203741c8821f1dae3bf404080668063023c2aa800f06ba07cc10681f703de02140b28e070062116c1888019019e0b7c1c8838d0a520a0c08b8f8f025e3d82047c00f06ba07cc10681f703de02140b28e07003200c4188838d0cba0a2c1238e17072221dc06681f30032033c05d8fbd1f1a042409881ba810b07bc0f9801900620e5c22d800f06220d740fb80850c160e3426c853305be0e440f7835d03ee00640f9860b09b2033c1268067010203dc77e4085801e0c441ae820d0032033c0fb85551cd20e441c6852902ca381c1e7811680cf02ec0338fbc8103006443b4031872e0e4458a400f80320f140568081002607cc04a808f1e4a159c1c8838d08b60e5c29485230ad20b8c0078011031a12d406882990062053c0928a0d179602140f78ec7050624542fa403180320f140c68569015a034414c84b50a46159c0f980cf01d605a40188115206a0a942528de7069a0f5c2c581090556363c6c38b6b193a04e466a403183e609cc00c80311ea2046482940eb83e600641e280ad01a20a64323840f010a0d5c0d28271050500c600c80eb0061023e047808103e603fc1418019078a02b44ba811501f606242db81ef120d03ee07d808f810207cc04a900b165e03fc02c801304e600640fb8f510162023c65c8dd51b9a090c1c98c5681ff020406781f70f22025407f813f0032086c2aa81f3002609cc79480b1011e0f746e88b8f197237541c984730a9205341c58dc2827f004c29240eb8032420476881f71f321ddc07583ed056a073c40140ff81a2006404a80cd010209fc805897501f61c1c07f8647071e3d3c12a40ff82d2054c1c98d2881f7020413981f30032033c04a89750a1e0ea42a2839b03ee1e44805801301fe04fc1d2838b01f504fe0b483c5069a3ac43ca84050212129c1ee40ff8a8a0e6c3238c0101f70d9c04783dc81d700640fb84a718ee200a04ac08103e6004c1398019019e025407d828d00fe0e3c1228e170fb6033400c81f703be07bc20f80ea81f7025404081f3002600640fb8f2507220e341cb8e170fb60a341238fc50b9e07bc0ef816f01d73fe4228409592420202047c791094e0eec15d8892810300640408b1f010200640f9856f07220e341cb85290a3625d40588e17047641b4683802504563232040c0cf01760004040856f01620e441cb8b8b196a372c629844f046e121a040c001016207cc0fb8791019e02ec3c38f1701d6086c5c68dcb196e0e441c98dd318aa11542434019812a00641b281f306c2033c0fb808f010200b43c880b104de03ac6e58cb707220e4c1c581e718aa39946e040eb88ea1e4a047c08f012a00641b281f306c20204379826f142a02667908792811f02640fb8791019e033400c8095011e03ac5ae847501021e4a075c30f0616030c6b8409980320002047c3650ac6003c00c818f03ee1bfc7b5853d01f50206301801902f615ba00cc18f01d63fb400c839100d100660c780eb1fda0e2c0c780eb1fda180c2aa8013019a07cc1b080cf0176081c00c80810722413c10d808f012b0d943c3408f83ce07ac04784790ef61144277813f1759023e04182cf09de0254026833906123662040c0eb0c06004c0f780cd031e0d941b082ff05fa077a00cc08f01320cb433e808102f2005400c81fe81d7004c066836506c2077c70380eb072607dc0b6878681d70d8406681f303de004c14681df1c0e061c0bf828b02e2091c2618e5106ca03ac28580cd03e6033c1c8838d02f62bb417485c3079e01340fb830f01fd061e0bf81f306ca03340fb801306c2077c7038451062a05bc728818707263e3415a82c0830f03341b083650026077c0fb8e0708a205fc0b781710722173a0bfc1f3019a3fbc146417b872239c20b8c1f3019e004c0b8416d8f2202c40b6879282e301fc146416b847e39d20b3cadd071e191a09fc44d1e5e065a09ec25f05ae0b64526413988c20c3c0f14137995a32fc19c8bae81ff1dbc3f087dd0f961f940bf80ff038217cc09f40ff9dd6) (q (ReplayFast.packedGroup 6 0x13e004872e808f090c0334045956a0cec1494029803600a45b7801309ca11640238b51164a1a3422780e302ae27341c680d716cd00a60148af5008a0cec5b540458052006c57a8b6906722d94030839107160112014cb69003600a43c9855916e20e440588b6a808b2d9c5b1808d16e100a601480e3001201140018c7b16ca004c5b78393066a2daa014c01b008a004c5b7844b164a2cfc3258613003a15540048b6901e22d8c014830700ee382c1b8803308b601a478d8f5b0aed00a600d804500262dbc2258555164a2cfc325861301e22d8c014806308fa2cc4027902b166901de00e8009060e04b41c8903f07fe3d6c7cb404f803601140098b6f089615545928b3f0c96184c0788b63003a1e443248df908c211c4598804f163a379c5b881e10a8e15a4367809c808b15bc5928045010e0c1c00e800906d60dc41aa8353053a39740d2831e808b2d442aa801b072e038c03b8029046e2dac733804516c62dbc22b8042813b06645b2407980f2077a043c3e516d101e60438ff880ef09cc1c88156808b006c071823700523e94325861308a612a45b8845b1c162da4188801b16c61584078403d8c02029c73481f10201006600c83630089006600c801d0f26027401981f7013e01e40f8804506b63d6c03b839103ea0e4c0c9849b01560a3478b877f007a06fa055cc191e1602aa022c01907fa0112024c8170f26221c7b7887a808b0064022852f179e006404e852f03ee07d400e828b01920e4c12a826102e5011600c83f703ee07d400e878703e2022c02480451df222340678742808b1ed443883b5008901260fb81f5003a1e1c0f8801907b2022c06687b501a20aec2f8804881a3236c0678752819b07dc0fa809d00320f6404580cd0e8607dc045809d0f0e00740fa801907b207c4066888d019f1e4c0a1885e819b0aec40f82bb0eae0ac416686870c8619cc0a0811d0ec10276201801981ba13941ba81f7019e0c4400e80cd013a07d47c285b30b063b5c2da85fb072e14bc77e801908ce0202067c4e51e4a16d2066c4e5020e16d205ec01d0519027600e81f5013902ee0048730816f01346b8409d89ca3aa41464073889e112c650403f80120dc201dc00906d500e60098009025603ca00fd059164a326c00f8ca1002611642728009008e006c3468e0b06e20c3c0ab839102160a5c3b7401f99364164592803f00760e4400f803b08b6382c01c403b994601cc64e85930076326c00f8399093e16d464c84ef20b22c9400d87c90826243c37d86fd0ade37fc309904511e23254633846d02ce0692039c03b19320e4c00d8ca309de326c82c8b2501c602dc06b809d192900ee01d838f01c500ee01d80ed071a02da01fc30f003500ee1c68c9519364164592838b193a0c2c00f849f058a328a00fc49f19364164592801b089600ec5d5801f01760c4464a84cd0012321c06786570cc21b9405e84d301a2033482c8b251756007c00d8c9b073a00fc0ef81f9027a31d47fc80db192e01cc267403f8036326c82c8b2518ce21ac01f80d3194503460f08a1b034e31b40f48c66819f02ec82c8311192a006c64d8b250d264114066c38b193102f600d8311192a02ec22f844b060e1b9423b8391059502ee01d803980722eaa01dc3070622325405d801b0896326c82c8b2500760e5c1c787c902ea326201dcc9d0036326c82c8b2501c6008401d8ca3071a326406b839d208a0f4434a86910c7a37dc07783df06f100ee00d8c9b0896416459280e3004213346438c9d0a1615642c9803b141e0e646338c7501d2142412f890b03ae3a8c10d83890a220e6c80286fa8177006c22f8c9b20b22c941c88ca307260e2c0718443193102de651801b1936416459280e302ae00ec5078c671c9631d201cc33b1939006e01c801b011603346a28013017500e605b80e300720e446cb40b7803603346a280131b2a0cec6c7401b819a35140048bd3019e034407180e11b2e006c01cc38b1b0a399464f401b801203346a28bd3019e03446c480e11b2e41644f780dd00c20f9401980131b2a363c2c987e505ba0e6401c8807078e0dfc00d403986b2047a00dc0d11682279403e841708360f1c83f83cb070e02dc00e801b0fb20db402a80bd035e00e2070c009019a35145e980cf01a2038c6c4905916da27bc06e80611af60e446c78b41071a0e9c6c283d1073a0f9c3fd40d1800631ea067c0cd1a8a004c0268d94819b033413980b102ae0e446c740cd84e60e5c05f40cb825600d205fca71021d02ee5e98d9506760e4c6c740ad84ce020204dc1f509c2139c04acf1720da39a42eb408f84e615840538792810b16540b5406d8bfa01b2028c09100a101fe227865480eb023c095890d0b22004c042825300fe11644e28aef1a561ed40df84ad012a000424881950c9e1b7404d855b074601d204dcdd3057e34ca04acd2b0f6a164455386ff02c2064476f87a5004a01c42ac845516ba0bbc684408f89ca004c09580951e3e0024042825306e210a421383ff1c76023a04ac0090256243400980851e3e0dc44d2825302aa023e05f8156810b04ac0428013049a137c27184b1019612e2042c0850a3a168c1c68009072211642b1837106d6004437f89ad02be058c1e98aaf0a2a0d5a042c00908b2004c81e81d91e3e0dc41b5844520c609342998ac30f7901fe03f80130101) (ReplayFast.packedGroup 6 0x13942d0856f001d008e00284e5010a0134093401d800a139482c8003003a17542e28e29003607d42b087930ade14a404a401d8006001482c84e51c52023c00dc00309ca0312004c05700810016002800906b633941af801b03ea008c00e8007069a00a471b897480531b643c98a15076a09e2011c00906b61e1a00dc00906b61e1c002800906b63394000801b01360e4c1c88256803702c41a68f48800b000c27281df0046000c5678f9d18e20e0c00d800900520d6c672834d0046000c0f5828106be09cc002402980120d7c1ad82730036008c1408f290036008c140800906be09cc1ad84e50a4a1f94014854521023b443ef4029803607c43008009098a000c272807907d5008e00484c50036180400184e503e204d403c85d6803f02a403b8dac803b000c187830b0186018200dc009069a07d41af835b05163e1c00cc1f506be09cc3c78ecb0f0900160588005013a02440a340098006381c60f4005809e0aec0314003a0b20074002801b003e00cc0fa828b03e2025c004828d0d0a3d0c46a802306b63b84001827306221e6402a80a113ca0f6400c83f903a5006600c802b011a41fc76880c68013006c002801f11aa025c011835b1dc207d4001827301161394269819f00a6012c00e828b051a27640f881b1142a0e3422d80fd179a048c2908447041e002401480e71b9500a600c809f019608b2011c0230b8607d4002801d05160a340198f270036000c12a82631dc201ba011c033000a006c00f8ee1078a02d40fa801d05163c9c001828d04aa098427e820304c61314171843f087a00641f5858f1dde1f6c05890731b0d007e0fa801d0242000c145828d040a3d141c68254803700140fa801b003a0a2a00dc31d000a07d40f8802304b2006c05e80d300f607d418e8033003207f40dd401b860e139426980290036007c2898073056e2c4c325861308f611740db831119a1008e00281f103ea034c18e80330032022c171801d08760a2c14681b704b23ee410d81bb0052006c00f8e9d016219240248df3061e06a46694005803a07d401b8033000a07c4021809701361bcc01a8023019e095a011c0330032022c793835b10ee008a021c037006600140fa81f103ae0064045806508b63c9c021835b0de6016401140658f2602fc05881bb14b603a201bc033000a13941af83631e4e382c3c3843b087a02ac71f831d0602079c00780d68047019c3c780e5014600e2002c01909ca00dc0118c911a8e3564002802500ca0e441c58d751cca3582032c4e5192206840128d471ada04ec032838d1ae23bcc6b0406589ca0192002c393071e0e5c6b68d61000a35d201bc03300321394043807d000200dc1c9838f072e0e145a283c1131e41fa01bc00100fa021c019801909ca00dc0448f27071a0d6c07e4089822601961e0906a806f01f4043839107fe0fe40898257065a0d6c4cf4023800e075c2698fe70126322469f802301b6009411e8089006e019206dcd3f09ca134c1c983970782356c11f80888127075c7f3800703ea006427284d301d6025c19a804d019a024c1c98397191a0f0401185c68127009401083910226095c0ab824f0f5100860038021191a036c04940eb80663de40fa801909ce1b4c3c287951da21e3a073cda517160adc65a40e3861e0032070cba10552315a06fc3d9008a2ad419b8d58819b0104187800081973b2c46080c78116006400e80df107a155a051c0a501461e6a054c30f06122dda030c4e5061601846d7408587223c9402f407797260c2c6e5405180a201da032c5991ab60e446aa4041a0b2001e0038b5f0256158c0ee8af3002e01945aa833700822d6a032c0cb1d020192003cb2316ba114c0668b33018e2bcc0198001010a0e5c22d8f27004a010c1c68307167e2d4c5ab82b30c92117c1ce84d51bf237fc4e782f10c720bac27a84f3000e02a450c4085810a00045ae8453093e2d84832855902d600a2042c00116ba114c1c88b610ab2021401440c796ba0cec5ad8391018d01061c88040819b075c57980c715e60e4419d8b5a818f031c19c8b54818f01845a98eb50c96184c2298b610266000202dc49f067601141cb8061071a009402d8d4c818b2df457d8339171d01d62128bdd066a2f92006c00d15fa2be419a8b00801b031c00683dc80bf013402f80c5066e36f2036c52302361372032c45909ca3d3201cc41700c900d62a880f4802f04ac00b803500e9005e06680171086004c2b78039019a004c0958b1f04ee000201cc0cd002e0854421850709ca004c0368158802f00e40738017019a139407081b903663b947b540cd8256139407180cd01da064407780eb08b23f0421589fc81df038c0668013158603bc078857d02b903c607180cd01da064427280eb0dd503be2808eff058e110437540ed81c6004c56180ed0a021bfc77f40ed806a004c089877e813302643c340cd80260332075c1ad00d103a60fd84d11bb215746e540e389ca04ac01f40e18422084c00b8fa881b708f411b8d4281af01345cb8daf061601ae0268dd08013002403540d3801240ea068c00903b501be004806e819f002419540cd801203ca064c00902f9012e004804a80cb002403240ab801211aa053c0090681027e0048104813b0024477408d80121702043c00913dd01de004872a80d300240fc406780121ca2031c0090e6d))) (q (q (ReplayFast.packedGroup 5 0xe042978017082e0c44060830707fa10047bd8ed5015a00843b483e30f5d001600d8e5d002614ac291852f07fa17f42008e0b071a3d2c216801702be3b541c080c9000a0d3c83787cb0ede02ec3ee83e3015d001600b800f000a0d34042800d019a0c3c0288074800b005c0f5800500a20cec0668d7080370ff44d28b0700273b74259812b0026066c00b401983961322001c00302ed005600187908023000c034400f800600ea005c003007d001600f8f488007003c008827309ca006c140800b06be0d8c0f8852500ce000c4308895110e227425f85eb00b9000e008801b09ca002c1b1835f20b2155410d8019000a000c26985290bc20a5404180d702b6009c409807e8017006c00a84e106b61394008852503e2003c14080a70c0209cc002801d0ad61e543c285350a82150c2f58ed105ba111c16a879f113e083c33f84bf001621fa00ec01b0a52004200ac00f0022006c82c8281003209cc4ba80b9002a0c4a00dc011001e000c27281f503e20a2c00d8607003a15442618eef03be41d427084fa803b006c00c83630131006e00c8877001e07d41458019163e000c2728a1503be154416e82df104e074417c401183ea07c40078283051a151c3008011082a41342aa9059000a000c272839715de006c18383910a4e1174058805f0ba204da00dc00f05060a34300904d20b21e1c00ac3910032001400184e501c60212008c00f05060a34300904d0a46001400184e503be12540ea8011002a0e341c8853703023e3c7304019800a1394269806b003a416400d82b700460c4400c4023800613945ec8da90672366a00cc023001e00641e2402383e207d42728003001e0014273905900360d8c369835f00d6007428986491be6008c3c980b109a60adc139802d0f0a0a340648259118a06a434386a320ee00a4122839309423692014cbb30b9e0e444ec402383ea003c011827300da42243c78ed10f09008e1b181f5000a000c2728023016200a2011c00519ca006c272806b001e000c00e835f0aaa134c1c9839101c23eb482785e10b42086c03f804708be0e2c6cf401d8006139406a400fa0b2001400184e5001e001c00e8393072200040a4802500e2036405b401d89ca000c06f80451ad9003e00e80230162003c183800500061394188802b0aaa180401e8571151208842a381f504ea19bc09b402b801e008c058836306b61e4c2af85610f1e1e24033841d014a1b143688e450d3e1a240f881f500721df43c280d10cc630841a480dd1fe206f4530402389ca0014026800300be13941c88126801f00740028023005e02c400184e5001e0e44014cdb517ca0ce46e6400f8006) (ReplayFast.packedGroup 3 0x1d9a006c01500161e3c004877d097611fc3ca400b80ce1824000877d002a1e5471c86d30ecd00260c28066800f07143c1400584e61e1477c877f000a001c0048f250251001e3c28ef9001500163c28ef90efe040c13986f3001a0044003826b000a006409485310f85001e0088103001a04ac0078269000d003e0d5826d040a23542e4400d821a044446a8d288017040c3bf40099fde002a003c24d01021dfa002c0b311aa03e2000c0130a5e148c7608f170026148c760852f051a004c002852f002e0ff420b80090002001c1cb8311071a0094060800d00b6068c5e2400d800a00040048013072e009437f815f071a)) (q (ReplayFast.packedGroup 2 0x3b4401882730022142c4f081c8800b00343c280010f1e02c415d8273000a1bcc78b8767056a0a9c0038794801b00043c7878501621c7a000c001001707b400540018f0a00043ca8067002a003429c907300221d9c36d81c8801b019c0c18795002a000c05881ce8017002c3be878f001a0054033859f01ba) (ReplayFast.packedGroup 0 0x58005001a1e14036907300021e3c00a87951d4a1d9c00480030162))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23069 : (runProg 6 (evenMask 217) (s23069,get4 s23069 0) p23069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 51] [30] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 51] [30] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h20 h76 h82 h84 h86 h88 h94 h98 h102 h104 h106 h108 h116
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u34 := (R u98 Z1712 98)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4053 u12 12) u20 20) u76 76) u84 84)
  have u81 := (R (R (R (R Z4054 u12 12) u20 20) u76 76) u84 84)
  have u33 := (R (R (R (R Z4055 u12 12) u20 20) u76 76) u84 84)
  have u97 := (R (R (R (R Z4056 u12 12) u20 20) u76 76) u84 84)
  have u38 := (R (R (R (R (R Z4928 u12 12) u20 20) u76 76) u84 84) u102 102)
  have good : Claims4 f s23069 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5050 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1260 u17 17),Z6242,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2390,(R Z7051 u82 82),Z2390,Z2390⟩,(R u127 Z3295 127)⟩,⟨⟨(R u65 Z233 65),(R (R Z5255 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1433,Z6588,Z1433,Z1433⟩,⟨(R Z2673 u20 20),(R (R Z7224 u82 82) u116 116),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3615⟩,⟨⟨(R u106 Z503 106),Z5745,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1814 u97 97),Z6729,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2947 113),(R Z7483 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3848⟩,⟨⟨(R u15 Z762 15),(R Z6083 u108 108),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u106 Z2112 106),(R Z6860 u116 116),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3153 127),(R Z7711 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R (R (R Z4924 u12 12) u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5070 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1291,Z6292,Z1291,Z1291⟩,⟨Z2477,Z7105,Z2477,Z2477⟩,Z3351⟩,⟨⟨Z300,(R (R Z5291 u20 20) u84 84),Z300,Z300⟩,⟨(R Z1496 u94 94),Z6623,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2755,(R (R Z7246 u82 82) u94 94),Z2755,Z2755⟩,Z3682⟩,⟨⟨(R u79 Z645 79),Z5855,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u38 Z1880 38),(R Z6751 u82 82),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u106 Z3001 106),(R Z7607 u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩,Z3883⟩,⟨⟨Z934,Z6119,Z934,Z934⟩,⟨Z2230,(R Z6896 u108 108),Z2230,Z2230⟩,⟨Z3201,(R Z7784 u116 116),Z3201,Z3201⟩,(R (R Z4964 u12 12) u76 76)⟩⟩,⟨⟨⟨Z113,Z5138,Z113,Z113⟩,⟨Z1307,Z6447,Z1307,Z1307⟩,⟨(R u113 Z2530 113),(R Z7126 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3455⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z5484,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6675 u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2834 127),(R Z7289 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3747⟩,⟨⟨Z695,(R Z5987 u94 94),Z695,Z695⟩,⟨(R (R u38 Z1948 38) u40 40),Z6809,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u127 Z3045 127),(R (R Z7638 u94 94) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4772 u20 20) u84 84)⟩,⟨⟨(R (R Z1044 u17 17) u22 22),(R Z6158 u116 116),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2319,Z6973,Z2319,Z2319⟩,⟨(R u63 Z3247 63),(R (R Z7834 u108 108) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R (R Z4989 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R (R Z5212 u20 20) u84 84),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1370,(R (R Z6514 u94 94) u108 108),Z1370,Z1370⟩,⟨(R u49 Z2598 49),(R Z7170 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3524⟩,⟨⟨(R u65 Z440 65),Z5565,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u106 (R u98 Z1758 98) 106),(R Z6704 u116 116),(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7423 u94 94),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3794⟩,⟨⟨(R u79 Z743 79),Z6032,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2065 104),Z6828,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z3091,Z7676,Z3091,Z3091⟩,Z4894⟩,⟨⟨Z1129,(R Z6204 u82 82),Z1129,Z1129⟩,⟨(R u38 Z2356 38),(R Z7022 u108 108),(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u127 Z3263 127),(R (R Z5018 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5054 u12 12) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1267,(R Z6252 u94 94),Z1267,Z1267⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7067,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3300 127)⟩,⟨⟨Z244,(R (R Z5260 u20 20) u84 84),Z244,Z244⟩,⟨(R (R Z1444 u76 76) u84 84),Z6596,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2719 49),(R Z7230 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3619⟩,⟨⟨(R u15 Z530 15),Z5775,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1826,Z6735,Z1826,Z1826⟩,⟨(R u113 Z2958 113),(R Z7575 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3861⟩,⟨⟨(R u79 Z786 79),(R Z6089 u116 116),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2135 u97 97),Z6872,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3164 127),(R (R (R Z7724 u94 94) u108 108) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R (R (R Z4929 u12 12) u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5102,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1295,Z6328,Z1295,Z1295⟩,⟨(R u104 Z2495 104),Z7110,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3375⟩,⟨⟨(R u15 Z320 15),(R (R Z5303 u20 20) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1504,(R Z6654 u108 108),Z1504,Z1504⟩,⟨(R Z2775 u22 22),(R Z7264 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3703⟩,⟨⟨(R u79 Z656 79),Z5859,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1917,(R (R Z6759 u82 82) u108 108),Z1917,Z1917⟩,⟨(R u106 Z3007 106),(R Z7618 u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩,(R (R (R (R Z4734 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R Z6128 u94 94),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R Z2238 u108 108),(R Z6905 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3217,(R Z7789 u108 108),Z3217,Z3217⟩,(R (R Z4968 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5151,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1324,Z6458,Z1324,Z1324⟩,⟨Z2541,(R Z7147 u108 108),Z2541,Z2541⟩,Z3488⟩,⟨⟨(R u104 Z392 104),Z5520,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6682 u108 108),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2847 127),Z7299,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3760⟩,⟨⟨Z712,Z6000,Z712,Z712⟩,⟨(R Z2001 u40 40),Z6814,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3056 127),(R Z7642 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4779 u20 20) u84 84)⟩,⟨⟨(R u86 Z1051 86),Z6164,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2331,Z6978,Z2331,Z2331⟩,⟨(R u127 Z3251 127),(R Z7841 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R (R Z5001 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5221 u20 20) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1382,(R (R Z6523 u94 94) u116 116),Z1382,Z1382⟩,⟨(R u113 Z2634 113),(R (R Z7185 u82 82) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3557⟩,⟨⟨(R u65 Z452 65),Z5583,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1785,Z6711,Z1785,Z1785⟩,⟨Z2912,(R Z7436 u94 94),Z2912,Z2912⟩,Z3813⟩,⟨⟨(R u79 Z747 79),Z6040,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z6834 u94 94) u108 108),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3110,(R Z7681 u108 108),Z3110,Z3110⟩,(R (R Z4907 u12 12) u76 76)⟩,⟨⟨(R u88 Z1156 88),(R (R Z6215 u82 82) u108 108),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u38 Z2363 38),(R Z7029 u108 108),(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u63 Z3267 63),(R (R Z5031 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5059 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1282 u81 81),Z6272,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7081,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3319⟩,⟨⟨(R u38 Z262 38),(R (R Z5266 u20 20) u84 84),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1452,Z6608,Z1452,Z1452⟩,⟨(R u113 Z2733 113),(R Z7236 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3647⟩,⟨⟨(R u79 Z555 79),Z5823,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u104 (R u98 Z1845 98) 104),Z6740,(R u104 (R u98 Z1845 98) 104),(R u104 (R u98 Z1845 98) 104)⟩,⟨(R Z2988 u42 42),(R Z7584 u94 94),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3873⟩,⟨⟨(R u79 Z794 79),Z6099,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u106 (R u98 Z2179 98) 106),(R Z6877 u108 108),(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨Z3177,(R Z7728 u94 94),Z3177,Z3177⟩,(R (R (R (R Z4934 u12 12) u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5110,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1299,Z6348,Z1299,Z1299⟩,⟨(R u49 Z2511 49),Z7116,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3397⟩,⟨⟨(R u79 Z341 79),(R (R Z5308 u20 20) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1512,(R Z6662 u116 116),Z1512,Z1512⟩,⟨(R u86 Z2794 86),(R (R Z7278 u82 82) u108 108),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3726⟩,⟨⟨(R u79 Z660 79),Z5955,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6768 u94 94),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u106 Z3011 106),(R Z7623 u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨Z963,Z6140,Z963,Z963⟩,⟨Z2248,(R (R Z6914 u82 82) u116 116),Z2248,Z2248⟩,⟨(R Z3226 u94 94),(R Z7795 u116 116),(R Z3226 u94 94),(R Z3226 u94 94)⟩,(R (R Z4975 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5178,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1337 u94 94),(R Z6476 u108 108),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u49 Z2546 49),Z7162,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3495⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z5529,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1629,(R Z6687 u108 108),Z1629,Z1629⟩,⟨Z2855,(R Z7344 u94 94),Z2855,Z2855⟩,Z3764⟩,⟨⟨(R Z720 u94 94),Z6015,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u104 Z2007 104),(R Z6818 u94 94),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3063 127),Z7659,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4783 u20 20) u84 84)⟩,⟨⟨(R u86 Z1059 86),(R Z6172 u82 82),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2343,(R (R Z6987 u94 94) u108 108),Z2343,Z2343⟩,⟨(R u127 Z3255 127),(R (R Z7846 u108 108) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R (R Z5007 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5231 u20 20) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1393,(R Z6532 u94 94),Z1393,Z1393⟩,⟨Z2653,(R (R Z7197 u82 82) u108 108),Z2653,Z2653⟩,Z3575⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z5660,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨(R Z1789 u33 33),Z6718,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2921 49),Z7462,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3829⟩,⟨⟨(R u79 Z751 79),(R Z6059 u94 94),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z6838 u94 94),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7685 u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩,(R (R Z4913 u12 12) u76 76)⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R (R Z6222 u82 82) u116 116),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 Z2375 106),(R Z7034 u116 116),(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u63 Z3271 63),(R (R Z5035 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5065 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1287 u81 81),(R Z6282 u116 116),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2466,Z7101,Z2466,Z2466⟩,Z3325⟩,⟨⟨Z284,(R (R Z5274 u20 20) u84 84),Z284,Z284⟩,⟨Z1492,Z6615,Z1492,Z1492⟩,⟨(R u113 Z2744 113),(R (R Z7242 u82 82) u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3672⟩,⟨⟨Z618,Z5831,Z618,Z618⟩,⟨Z1871,Z6746,Z1871,Z1871⟩,⟨Z2992,Z7601,Z2992,Z2992⟩,Z3879⟩,⟨⟨(R (R (R Z887 u17 17) u20 20) u22 22),Z6106,(R (R (R Z887 u17 17) u20 20) u22 22),(R (R (R Z887 u17 17) u20 20) u22 22)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6882 u116 116),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3197,Z7770,Z3197,Z3197⟩,(R (R Z4955 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5127,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1303,Z6436,Z1303,Z1303⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z7122 u94 94),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3417⟩,⟨⟨Z349,(R (R Z5312 u20 20) u84 84),Z349,Z349⟩,⟨(R Z1522 u22 22),Z6668,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u63 Z2814 63),(R (R Z7285 u82 82) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3733⟩,⟨⟨Z689,Z5960,Z689,Z689⟩,⟨(R u38 Z1934 38),Z6785,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z3023 63),Z7629,(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z6151 u108 108),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z6960 u94 94),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u63 Z3234 63),(R Z7811 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R (R Z4980 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5183,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1341,Z6490,Z1341,Z1341⟩,⟨(R u113 (R u98 Z2573 98) 113),(R Z7166 u108 108),(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,Z3506⟩,⟨⟨(R u1 Z424 1),Z5537,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u88 Z1650 88),Z6695,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7366,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3771⟩,⟨⟨(R u15 Z728 15),Z6023,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z2061 104),(R Z6824 u108 108),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3085,Z7665,Z3085,Z3085⟩,Z4889⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R (R Z6192 u82 82) u94 94),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2348,(R Z7004 u108 108),Z2348,Z2348⟩,⟨(R u127 Z3259 127),(R Z7850 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R (R Z5011 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5247 u20 20) u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1401,Z6580,Z1401,Z1401⟩,⟨(R Z2669 u20 20),(R Z7219 u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3593⟩,⟨⟨Z491,Z5704,Z491,Z491⟩,⟨Z1800,Z6723,Z1800,Z1800⟩,⟨Z2935,Z7466,Z2935,Z2935⟩,Z3837⟩,⟨⟨(R u79 Z757 79),Z6072,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z2105 u33 33) u42 42),Z6854,(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨(R u63 Z3137 63),(R Z7701 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R (R Z4919 u12 12) u76 76)⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R Z6228 u82 82),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 Z2381 106),(R (R Z7042 u82 82) u94 94),(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u127 Z3291 127),(R (R Z5045 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5051 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1262,Z6244,Z1262,Z1262⟩,⟨(R u106 Z2393 106),(R Z7052 u82 82),(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u65 Z237 65),(R (R Z5256 u20 20) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z6589 u116 116),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2700,(R Z7225 u82 82),Z2700,Z2700⟩,Z3616⟩,⟨⟨(R u106 Z504 106),Z5746,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1815 u97 97),(R Z6731 u82 82),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2953 113),(R Z7567 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3849⟩,⟨⟨(R u15 Z766 15),(R Z6084 u108 108),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u106 Z2113 106),Z6861,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3154 127),(R Z7719 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R (R (R Z4925 u12 12) u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5071 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1292,Z6302,Z1292,Z1292⟩,⟨(R Z2478 u40 40),Z7106,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3352⟩,⟨⟨(R u15 Z308 15),(R (R Z5298 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1497 u94 94),Z6624,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u38 Z2756 38),(R (R Z7247 u82 82) u94 94),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3686⟩,⟨⟨(R u79 Z646 79),Z5856,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1897 u33 33),(R Z6752 u82 82),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u106 Z3003 106),Z7608,(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3884⟩,⟨⟨Z935,Z6120,Z935,Z935⟩,⟨Z2235,(R Z6898 u116 116),Z2235,Z2235⟩,⟨Z3208,Z7785,Z3208,Z3208⟩,(R (R Z4965 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5145,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1308,Z6448,Z1308,Z1308⟩,⟨(R u113 Z2531 113),(R Z7127 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3456⟩,⟨⟨(R u88 Z382 88),Z5486,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6676 u108 108),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z2837 127),(R (R Z7290 u82 82) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3756⟩,⟨⟨Z702,Z5995,Z702,Z702⟩,⟨(R (R u38 (R Z1950 u34 34) 38) u40 40),Z6810,(R (R u38 (R Z1950 u34 34) 38) u40 40),(R (R u38 (R Z1950 u34 34) 38) u40 40)⟩,⟨(R u127 Z3049 127),(R Z7639 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4773 u20 20) u84 84)⟩,⟨⟨(R (R Z1045 u17 17) u22 22),(R Z6159 u116 116),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2326,Z6974,Z2326,Z2326⟩,⟨(R u127 Z3248 127),(R Z7835 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R (R Z4991 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5214 u20 20) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1371,(R Z6519 u94 94),Z1371,Z1371⟩,⟨(R u49 Z2610 49),(R Z7171 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3536⟩,⟨⟨(R u65 Z441 65),Z5577,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R Z6706 u116 116),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u88 Z2900 88),Z7426,(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3797⟩,⟨⟨(R u79 Z744 79),(R Z6035 u82 82),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z2073 104),(R Z6830 u94 94),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3094,(R Z7678 u108 108),Z3094,Z3094⟩,Z4897⟩,⟨⟨Z1142,(R Z6211 u82 82),Z1142,Z1142⟩,⟨(R u38 Z2357 38),(R Z7024 u116 116),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3264,(R (R Z5019 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5055 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1268,Z6260,Z1268,Z1268⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7070,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3316⟩,⟨⟨Z247,(R (R Z5263 u20 20) u84 84),Z247,Z247⟩,⟨(R (R Z1445 u76 76) u84 84),Z6599,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2727 113),(R (R Z7233 u82 82) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3620⟩,⟨⟨(R u15 Z531 15),Z5777,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1827,Z6736,Z1827,Z1827⟩,⟨Z2965,Z7577,Z2965,Z2965⟩,Z3864⟩,⟨⟨(R u79 Z787 79),(R Z6091 u116 116),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u106 (R u98 Z2167 98) 106),(R Z6874 u108 108),(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,⟨(R u127 Z3165 127),(R (R Z7725 u94 94) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R (R (R Z4931 u12 12) u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5103,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1296,(R Z6330 u108 108),Z1296,Z1296⟩,⟨(R u104 Z2500 104),(R Z7113 u108 108),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3378⟩,⟨⟨(R u79 Z331 79),(R (R Z5305 u20 20) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1506,(R Z6655 u108 108),Z1506,Z1506⟩,⟨(R u86 Z2783 86),(R (R Z7267 u82 82) u108 108),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3704⟩,⟨⟨(R u79 Z657 79),Z5863,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1918 u97 97) u102 102),(R (R Z6761 u82 82) u116 116),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u106 Z3008 106),Z7619,(R u106 Z3008 106),(R u106 Z3008 106)⟩,(R (R Z4737 u12 12) u76 76)⟩,⟨⟨Z960,Z6135,Z960,Z960⟩,⟨(R Z2240 u108 108),(R (R Z6906 u82 82) u94 94),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3220,(R Z7790 u108 108),Z3220,Z3220⟩,(R (R Z4969 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5152,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1330,Z6460,Z1330,Z1330⟩,⟨(R u49 Z2542 49),(R Z7149 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3489⟩,⟨⟨(R u88 Z393 88),Z5521,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1606,(R Z6683 u108 108),Z1606,Z1606⟩,⟨(R u127 Z2849 127),Z7331,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3761⟩,⟨⟨Z715,Z6007,Z715,Z715⟩,⟨(R Z2002 u40 40),(R Z6815 u116 116),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3057 127),(R Z7655 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4780 u20 20) u84 84)⟩,⟨⟨(R u86 Z1053 86),Z6166,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2339,(R Z6979 u116 116),Z2339,Z2339⟩,⟨(R u127 Z3252 127),(R (R Z7843 u108 108) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R (R Z5002 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5223 u20 20) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1388,(R (R Z6524 u94 94) u116 116),Z1388,Z1388⟩,⟨(R u113 Z2635 113),(R Z7189 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3559⟩,⟨⟨Z455,Z5585,Z455,Z455⟩,⟨(R Z1786 u33 33),Z6712,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u49 Z2914 49),(R (R Z7441 u94 94) u116 116),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3823⟩,⟨⟨(R u79 Z748 79),Z6043,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z6835 u94 94),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7682 u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,(R (R Z4909 u12 12) u76 76)⟩,⟨⟨Z1181,(R (R Z6216 u82 82) u108 108),Z1181,Z1181⟩,⟨Z2364,(R Z7030 u108 108),Z2364,Z2364⟩,(R u63 Z3268 63),(R (R Z5032 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5061 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1283 u81 81),(R Z6274 u108 108),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7096 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3320⟩,⟨⟨(R Z268 u22 22),(R (R Z5267 u20 20) u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1470,(R Z6610 u108 108),Z1470,Z1470⟩,⟨(R u113 Z2738 113),(R Z7237 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3649⟩,⟨⟨(R u79 Z556 79),Z5825,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u98 Z1848 98),(R Z6743 u108 108),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2989 u42 42),(R Z7587 u94 94),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3874⟩,⟨⟨(R Z810 u76 76),Z6100,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u106 (R u98 Z2180 98) 106),(R Z6878 u116 116),(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨Z3194,(R Z7729 u94 94),Z3194,Z3194⟩,(R (R (R (R Z4935 u12 12) u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z5111,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1300,Z6402,Z1300,Z1300⟩,⟨(R u49 Z2514 49),Z7117,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3399⟩,⟨⟨(R u79 Z343 79),(R (R Z5309 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1513,(R Z6663 u116 116),Z1513,Z1513⟩,⟨(R u86 Z2797 86),(R (R Z7280 u82 82) u116 116),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3729⟩,⟨⟨Z669,Z5956,Z669,Z669⟩,⟨(R Z1923 u97 97),Z6781,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z3013,(R (R Z7624 u108 108) u116 116),Z3013,Z3013⟩,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z6147,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2250,(R Z6927 u108 108),Z2250,Z2250⟩,⟨(R Z3227 u94 94),(R Z7805 u116 116),(R Z3227 u94 94),(R Z3227 u94 94)⟩,(R (R Z4976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5179,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1338 u82 82),Z6479,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u49 Z2548 49),(R Z7163 u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3496⟩,⟨⟨Z406,Z5531,Z406,Z406⟩,⟨(R Z1630 u24 24),(R Z6689 u116 116),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2859,(R (R Z7348 u94 94) u108 108),Z2859,Z2859⟩,Z3765⟩,⟨⟨(R Z721 u94 94),Z6016,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u104 Z2009 104),Z6820,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3068,(R Z7662 u108 108),Z3068,Z3068⟩,Z4815⟩,⟨⟨Z1064,(R Z6186 u82 82),Z1064,Z1064⟩,⟨Z2344,(R (R Z6989 u94 94) u116 116),Z2344,Z2344⟩,⟨(R u127 Z3256 127),(R (R Z7847 u108 108) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R (R Z5008 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5232 u20 20) u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1394,Z6571,Z1394,Z1394⟩,⟨Z2659,(R Z7215 u82 82),Z2659,Z2659⟩,Z3578⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z5661,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R Z1791 u33 33),Z6719,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u49 Z2926 49),(R Z7463 u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3830⟩,⟨⟨(R u79 Z752 79),Z6067,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2083,Z6850,Z2083,Z2083⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7686 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩,(R (R Z4915 u12 12) u76 76)⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R (R Z6223 u82 82) u116 116),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2377,(R Z7035 u116 116),Z2377,Z2377⟩,(R u63 Z3272 63),(R (R Z5042 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5067 u20 20) u84 84),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1288,Z6288,Z1288,Z1288⟩,⟨Z2467,(R Z7102 u108 108),Z2467,Z2467⟩,Z3327⟩,⟨⟨(R u86 Z287 86),(R (R Z5275 u20 20) u84 84),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1493,Z6616,Z1493,Z1493⟩,⟨(R u113 Z2745 113),(R (R (R Z7243 u82 82) u94 94) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3677⟩,⟨⟨(R u15 Z621 15),Z5834,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u38 Z1873 38),Z6747,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u106 Z2994 106),(R Z7602 u116 116),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3880⟩,⟨⟨(R (R Z888 u17 17) u20 20),Z6107,(R (R Z888 u17 17) u20 20),(R (R Z888 u17 17) u20 20)⟩,⟨Z2189,(R Z6884 u82 82),Z2189,Z2189⟩,⟨Z3198,(R Z7771 u108 108),Z3198,Z3198⟩,(R (R Z4958 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5128,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1304,Z6444,Z1304,Z1304⟩,⟨(R u113 Z2525 113),(R (R Z7123 u94 94) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3418⟩,⟨⟨Z353,Z5420,Z353,Z353⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6671,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 Z2815 63),(R (R Z7286 u82 82) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3735⟩,⟨⟨Z690,Z5966,Z690,Z690⟩,⟨(R u38 Z1944 38),(R Z6788 u108 108),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z3024 63),(R Z7631 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4750 u12 12) u76 76)⟩,⟨⟨(R Z969 u81 81),(R Z6152 u108 108),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z6966 u108 108),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨(R u63 Z3238 63),(R Z7812 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R (R Z4983 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5208 u20 20) u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1343,(R Z6500 u94 94),Z1343,Z1343⟩,⟨(R u113 (R u98 Z2575 98) 113),(R Z7167 u116 116),(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,Z3517⟩,⟨⟨(R u1 Z426 1),Z5538,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1655 u94 94),Z6699,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7374 u116 116),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3773⟩,⟨⟨(R u15 Z732 15),Z6024,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z2062 104),Z6825,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3086,Z7666,Z3086,Z3086⟩,Z4890⟩,⟨⟨(R u86 Z1112 86),(R Z6199 u82 82),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u38 Z2350 38),(R Z7006 u116 116),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3260 127),(R Z7852 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R (R Z5015 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5248 u20 20) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1407,(R Z6583 u108 108),Z1407,Z1407⟩,⟨(R Z2670 u20 20),(R Z7221 u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3602⟩,⟨⟨(R u106 Z492 106),Z5726,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1808,(R Z6726 u108 108),Z1808,Z1808⟩,⟨(R u113 Z2940 113),Z7467,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3842⟩,⟨⟨Z758,Z6079,Z758,Z758⟩,⟨(R (R Z2107 u33 33) u42 42),Z6855,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨(R u63 Z3140 63),(R (R Z7702 u94 94) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4920 u12 12) u76 76)⟩,⟨⟨Z1235,(R Z6231 u82 82),Z1235,Z1235⟩,⟨Z2384,(R Z7044 u82 82),Z2384,Z2384⟩,(R u127 Z3292 127),(R (R Z5046 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5052 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1264,Z6246,Z1264,Z1264⟩,⟨(R Z2398 u102 102),(R Z7057 u94 94),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u65 Z238 65),(R (R Z5257 u20 20) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1442 u84 84),(R Z6591 u116 116),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2706 49),(R Z7226 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3617⟩,⟨⟨(R u106 Z505 106),Z5749,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1817 u97 97),Z6732,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2955 113),(R Z7573 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3854⟩,⟨⟨(R u15 Z767 15),Z6087,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u106 Z2115 106),(R Z6869 u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3162 127),(R (R Z7720 u94 94) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R (R (R Z4926 u12 12) u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5072 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1293,Z6303,Z1293,Z1293⟩,⟨(R Z2479 u40 40),(R Z7107 u94 94),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3357⟩,⟨⟨(R u15 Z309 15),(R (R Z5299 u20 20) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1501,Z6627,Z1501,Z1501⟩,⟨(R u38 Z2761 38),(R (R Z7260 u82 82) u108 108),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3697⟩,⟨⟨(R u79 Z647 79),Z5857,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1911,(R (R Z6753 u82 82) u94 94),Z1911,Z1911⟩,⟨Z3004,(R Z7609 u116 116),Z3004,Z3004⟩,Z3886⟩,⟨⟨Z936,Z6122,Z936,Z936⟩,⟨(R Z2236 u108 108),Z6899,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3211,(R Z7787 u108 108),Z3211,Z3211⟩,(R (R Z4966 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5147,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1317,(R Z6450 u94 94),Z1317,Z1317⟩,⟨(R u113 Z2534 113),(R Z7142 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3458⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z5509,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6678 u108 108) u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2840 127),(R (R Z7291 u82 82) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3758⟩,⟨⟨Z706,Z5996,Z706,Z706⟩,⟨Z1977,Z6812,Z1977,Z1977⟩,⟨(R u127 Z3050 127),(R (R Z7640 u94 94) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4774 u20 20) u84 84)⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R Z6160 u116 116),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2329,Z6976,Z2329,Z2329⟩,⟨(R u127 Z3249 127),(R Z7837 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R (R Z4996 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5218 u20 20) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1375,(R Z6520 u94 94),Z1375,Z1375⟩,⟨(R u113 Z2632 113),Z7172,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3543⟩,⟨⟨(R u65 Z446 65),Z5580,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1765,(R Z6707 u116 116),Z1765,Z1765⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z7429 u108 108),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3799⟩,⟨⟨(R u79 Z745 79),(R Z6036 u82 82),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z2074 104),(R Z6831 u94 94),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3096,(R (R Z7679 u108 108) u116 116),Z3096,Z3096⟩,Z4900⟩,⟨⟨(R Z1153 u24 24),(R Z6212 u82 82),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2358,(R Z7027 u108 108),Z2358,Z2358⟩,(R u63 Z3265 63),(R (R Z5020 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5056 u12 12) u76 76),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1273,Z6264,Z1273,Z1273⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7071 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3317⟩,⟨⟨(R u38 Z251 38),(R (R Z5264 u20 20) u84 84),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R (R Z1446 u76 76) u84 84),Z6600,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2731 113),(R Z7234 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3642⟩,⟨⟨(R u79 Z550 79),Z5784,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1828,(R Z6737 u94 94),Z1828,Z1828⟩,⟨Z2978,(R Z7580 u94 94),Z2978,Z2978⟩,Z3866⟩,⟨⟨(R u79 Z788 79),Z6095,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u106 (R u98 Z2170 98) 106),(R (R Z6875 u108 108) u116 116),(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨(R u127 Z3166 127),(R (R Z7726 u94 94) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R (R (R Z4932 u12 12) u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5104,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1297,Z6335,Z1297,Z1297⟩,⟨(R Z2503 u108 108),Z7114,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3392⟩,⟨⟨(R u79 Z335 79),(R (R Z5306 u20 20) u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1507,Z6659,Z1507,Z1507⟩,⟨(R u86 Z2788 86),(R Z7268 u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3706⟩,⟨⟨(R u79 Z658 79),Z5864,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z6762 u82 82),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨Z3009,(R Z7620 u116 116),Z3009,Z3009⟩,(R (R Z4739 u12 12) u76 76)⟩,⟨⟨Z961,Z6136,Z961,Z961⟩,⟨Z2241,(R (R Z6912 u82 82) u108 108),Z2241,Z2241⟩,⟨Z3224,(R Z7791 u116 116),Z3224,Z3224⟩,(R (R Z4973 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5153,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1335 u82 82) u94 94),Z6470,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u49 Z2543 49),Z7151,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3491⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z5522,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1627 u24 24),(R Z6684 u108 108),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u127 Z2850 127),(R Z7338 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3762⟩,⟨⟨(R Z718 u94 94),(R Z6011 u108 108),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u104 Z2004 104),Z6816,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z3061 127),Z7656,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4781 u20 20) u84 84)⟩,⟨⟨(R u86 Z1057 86),Z6168,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2341,Z6980,Z2341,Z2341⟩,⟨(R u127 Z3253 127),(R Z7844 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R (R Z5004 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5224 u20 20) u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1390,(R Z6530 u94 94),Z1390,Z1390⟩,⟨(R u113 Z2636 113),(R (R Z7191 u82 82) u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3560⟩,⟨⟨Z459,Z5653,Z459,Z459⟩,⟨(R Z1787 u33 33),Z6713,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u49 Z2917 49),Z7453,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3826⟩,⟨⟨(R u79 Z749 79),Z6052,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z6836 u94 94) u116 116),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R Z3119 u116 116),Z7683,(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R (R Z4910 u12 12) u76 76)⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R Z6219 u82 82),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u38 Z2368 38),(R Z7031 u116 116),(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u63 Z3269 63),(R (R Z5033 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5062 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1285 u81 81),(R Z6276 u108 108),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7098,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3323⟩,⟨⟨Z275,(R (R Z5269 u20 20) u84 84),Z275,Z275⟩,⟨Z1490,(R Z6611 u108 108),Z1490,Z1490⟩,⟨(R u113 Z2739 113),(R (R Z7239 u82 82) u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3651⟩,⟨⟨(R u79 Z557 79),Z5826,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u104 Z1851 104),Z6744,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2990 u42 42),Z7599,(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3875⟩,⟨⟨(R (R (R Z885 u17 17) u20 20) u22 22),(R Z6103 u82 82),(R (R (R Z885 u17 17) u20 20) u22 22),(R (R (R Z885 u17 17) u20 20) u22 22)⟩,⟨(R u106 Z2181 106),Z6879,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3195,(R (R Z7730 u94 94) u116 116),Z3195,Z3195⟩,(R (R (R (R Z4936 u12 12) u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z5112,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1301,Z6416,Z1301,Z1301⟩,⟨(R u49 Z2515 49),(R Z7119 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3412⟩,⟨⟨(R u79 Z344 79),(R (R Z5310 u20 20) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1516,(R Z6664 u116 116),Z1516,Z1516⟩,⟨(R Z2800 u102 102),(R (R Z7283 u82 82) u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3730⟩,⟨⟨Z671,Z5957,Z671,Z671⟩,⟨(R u38 Z1932 38),(R Z6782 u94 94),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z3018,(R Z7626 u108 108),Z3018,Z3018⟩,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z6148,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2259,Z6938,Z2259,Z2259⟩,⟨(R Z3228 u94 94),(R Z7808 u108 108),(R Z3228 u94 94),(R Z3228 u94 94)⟩,(R (R Z4977 u12 12) u76 76)⟩⟩,⟨⟨⟨Z139,Z5180,Z139,Z139⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z6482 u116 116),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u49 Z2550 49),(R (R Z7164 u108 108) u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3498⟩,⟨⟨(R u1 Z414 1),Z5532,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1631 u24 24),(R Z6691 u116 116),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2870,(R Z7349 u94 94),Z2870,Z2870⟩,Z3767⟩,⟨⟨(R Z722 u94 94),(R Z6017 u116 116),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u104 Z2010 104),Z6821,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3071,Z7663,Z3071,Z3071⟩,Z4822⟩,⟨⟨(R Z1075 u81 81),(R Z6187 u82 82),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2345,(R Z6990 u94 94),Z2345,Z2345⟩,⟨(R u127 Z3257 127),(R Z7848 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R (R Z5009 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5234 u20 20) u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1395,Z6572,Z1395,Z1395⟩,⟨Z2664,(R (R Z7216 u82 82) u94 94),Z2664,Z2664⟩,Z3589⟩,⟨⟨(R Z484 u42 42),Z5662,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1796,(R Z6720 u94 94),Z1796,Z1796⟩,⟨(R u49 Z2929 49),Z7464,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3831⟩,⟨⟨(R u79 Z753 79),Z6068,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2102,(R Z6851 u108 108),Z2102,Z2102⟩,⟨(R u63 Z3127 63),Z7687,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4916 u12 12) u76 76)⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R (R Z6224 u82 82) u116 116),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2378,(R Z7040 u82 82),Z2378,Z2378⟩,(R u63 Z3273 63),(R (R Z5043 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5068 u20 20) u84 84),Z35,Z35⟩,⟨Z1289,Z6290,Z1289,Z1289⟩,⟨(R Z2475 u40 40),Z7103,(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3328⟩,⟨⟨(R u86 Z290 86),(R (R Z5276 u20 20) u84 84),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1494 u94 94),(R Z6617 u116 116),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2750,(R (R Z7244 u82 82) u94 94),Z2750,Z2750⟩,Z3679⟩,⟨⟨(R u15 Z622 15),Z5853,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u38 Z1874 38),(R Z6748 u82 82),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u106 Z2997 106),Z7604,(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3881⟩,⟨⟨(R (R Z889 u17 17) u22 22),Z6108,(R (R Z889 u17 17) u22 22),(R (R Z889 u17 17) u22 22)⟩,⟨Z2191,Z6889,Z2191,Z2191⟩,⟨Z3199,(R Z7773 u116 116),Z3199,Z3199⟩,(R (R Z4960 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5135,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1305,Z6445,Z1305,Z1305⟩,⟨(R u113 Z2526 113),(R Z7124 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3420⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z5427,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6672,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 Z2824 63),(R (R Z7287 u82 82) u116 116),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3739⟩,⟨⟨Z691,Z5968,Z691,Z691⟩,⟨(R (R u38 (R Z1945 u34 34) 38) u40 40),(R Z6790 u116 116),(R (R u38 (R Z1945 u34 34) 38) u40 40),(R (R u38 (R Z1945 u34 34) 38) u40 40)⟩,⟨(R u63 Z3035 63),Z7632,(R u63 Z3035 63),(R u63 Z3035 63)⟩,(R (R Z4751 u20 20) u84 84)⟩,⟨⟨Z1023,Z6155,Z1023,Z1023⟩,⟨Z2295,Z6970,Z2295,Z2295⟩,⟨(R u63 Z3242 63),(R Z7815 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩,(R (R Z4987 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5210 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1364,(R Z6503 u94 94),Z1364,Z1364⟩,⟨Z2594,Z7168,Z2594,Z2594⟩,Z3521⟩,⟨⟨(R u65 Z434 65),Z5539,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u106 (R u98 Z1752 98) 106),Z6700,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7389 u108 108) u116 116),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3774⟩,⟨⟨(R u15 Z741 15),Z6027,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z2063 104),(R Z6826 u116 116),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z3087,(R Z7673 u108 108),Z3087,Z3087⟩,Z4891⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R Z6200 u82 82),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2351,(R Z7011 u108 108),Z2351,Z2351⟩,(R u127 Z3261 127),(R (R Z5016 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5253 u20 20) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1421,(R Z6584 u108 108),Z1421,Z1421⟩,⟨(R Z2671 u20 20),(R (R Z7222 u82 82) u108 108),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3613⟩,⟨⟨(R u106 Z495 106),Z5738,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1812 u97 97),Z6727,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2943 113),(R Z7476 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3843⟩,⟨⟨(R u15 Z760 15),Z6080,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z2108 u33 33) u42 42),(R Z6858 u108 108),(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨(R u127 Z3151 127),(R (R Z7707 u94 94) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R (R (R Z4922 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨Z1236,(R Z6232 u82 82),Z1236,Z1236⟩,⟨(R u106 Z2386 106),(R (R Z7048 u82 82) u108 108),(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R u127 Z3293 127),(R (R Z5047 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5053 u12 12) u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1265,Z6248,Z1265,Z1265⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7063 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u65 Z239 65),(R (R Z5258 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1443 u76 76),Z6595,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u49 Z2707 49),(R (R Z7227 u82 82) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3618⟩,⟨⟨(R Z506 u76 76),Z5752,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1818,Z6733,Z1818,Z1818⟩,⟨(R u113 Z2956 113),Z7574,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3860⟩,⟨⟨(R u15 Z768 15),Z6088,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u106 Z2116 106),(R Z6871 u116 116),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3163 127),(R (R Z7723 u94 94) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R (R (R Z4927 u12 12) u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5088,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1294,Z6316,Z1294,Z1294⟩,⟨(R u104 Z2494 104),Z7109,(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3359⟩,⟨⟨(R u15 Z317 15),(R (R Z5302 u20 20) u84 84),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1503,Z6628,Z1503,Z1503⟩,⟨(R u38 Z2767 38),(R (R Z7262 u82 82) u116 116),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3699⟩,⟨⟨(R u79 Z648 79),Z5858,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1912,(R Z6755 u82 82),Z1912,Z1912⟩,⟨(R u106 Z3005 106),Z7611,(R u106 Z3005 106),(R u106 Z3005 106)⟩,(R (R Z4733 u12 12) u76 76)⟩,⟨⟨(R (R Z940 u17 17) u20 20),Z6123,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R Z2237 u108 108),Z6900,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3214,(R (R Z7788 u108 108) u116 116),Z3214,Z3214⟩,(R (R Z4967 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5149,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1318,(R Z6451 u94 94),Z1318,Z1318⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z7144,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3465⟩,⟨⟨(R u88 Z391 88),Z5510,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6679 u108 108) u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2846 127),(R Z7292 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3759⟩,⟨⟨Z708,Z5999,Z708,Z708⟩,⟨(R Z1999 u40 40),(R Z6813 u108 108),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z3051 127),(R Z7641 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4776 u20 20) u84 84)⟩,⟨⟨(R (R Z1048 u17 17) u22 22),Z6163,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2330,(R Z6977 u108 108),Z2330,Z2330⟩,⟨(R u127 Z3250 127),(R Z7840 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R (R Z4998 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5220 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1376,(R (R Z6522 u94 94) u116 116),Z1376,Z1376⟩,⟨(R u113 Z2633 113),(R (R Z7177 u82 82) u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3553⟩,⟨⟨(R u65 Z449 65),Z5581,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1770,(R Z6708 u116 116),Z1770,Z1770⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7435 u94 94),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3800⟩,⟨⟨(R u79 Z746 79),Z6038,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z6833 u94 94),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨Z3101,(R Z7680 u108 108),Z3101,Z3101⟩,(R (R (R (R Z4904 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R Z1154 u24 24),(R (R Z6214 u82 82) u108 108),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u38 Z2362 38),(R (R Z7028 u108 108) u116 116),(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u63 Z3266 63),(R (R Z5030 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5058 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1280,Z6270,Z1280,Z1280⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7074,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3318⟩,⟨⟨(R u38 Z256 38),(R (R Z5265 u20 20) u84 84),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1447,Z6607,Z1447,Z1447⟩,⟨(R u113 Z2732 113),(R (R Z7235 u82 82) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3644⟩,⟨⟨(R u79 Z551 79),Z5788,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1838,Z6739,Z1838,Z1838⟩,⟨(R Z2986 u42 42),(R (R Z7583 u94 94) u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3868⟩,⟨⟨(R u79 Z793 79),Z6096,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u106 (R u98 Z2171 98) 106),(R Z6876 u108 108),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z3175,(R (R Z7727 u94 94) u116 116),Z3175,Z3175⟩,(R (R (R (R Z4933 u12 12) u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5105,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1298,Z6347,Z1298,Z1298⟩,⟨(R u49 Z2509 49),(R Z7115 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3395⟩,⟨⟨(R u79 Z340 79),(R (R Z5307 u20 20) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1510,Z6660,Z1510,Z1510⟩,⟨(R u86 Z2792 86),(R (R Z7269 u82 82) u116 116),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3725⟩,⟨⟨(R u79 Z659 79),Z5871,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z6763 u82 82),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u106 Z3010 106),Z7622,(R u106 Z3010 106),(R u106 Z3010 106)⟩,(R (R Z4740 u12 12) u76 76)⟩,⟨⟨Z962,Z6139,Z962,Z962⟩,⟨Z2247,(R Z6913 u82 82),Z2247,Z2247⟩,⟨(R Z3225 u94 94),(R Z7794 u116 116),(R Z3225 u94 94),(R Z3225 u94 94)⟩,(R (R Z4974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5166,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z6474 u108 108),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u49 Z2545 49),(R Z7160 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3493⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z5528,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1628 u24 24),(R Z6686 u108 108),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u127 Z2852 127),Z7339,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3763⟩,⟨⟨Z719,(R Z6012 u108 108),Z719,Z719⟩,⟨(R u104 Z2006 104),Z6817,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z3062 127),Z7658,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4782 u20 20) u84 84)⟩,⟨⟨(R u86 Z1058 86),(R Z6170 u82 82),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2342,Z6981,Z2342,Z2342⟩,⟨(R u127 Z3254 127),(R Z7845 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R (R Z5006 u12 12) u76 76)⟩⟩,⟨⟨⟨Z194,(R (R Z5225 u20 20) u84 84),Z194,Z194⟩,⟨Z1392,(R Z6531 u94 94),Z1392,Z1392⟩,⟨(R Z2645 u116 116),(R Z7194 u82 82),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3561⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z5659,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R Z1788 u33 33),(R Z6714 u82 82),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u49 Z2920 49),(R Z7458 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3828⟩,⟨⟨(R u79 Z750 79),Z6055,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2081 104),(R Z6837 u94 94),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R (R Z3121 u108 108) u116 116),Z7684,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩,(R (R Z4911 u12 12) u76 76)⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R Z6220 u82 82),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2371 u42 42),Z7032,(R Z2371 u42 42),(R Z2371 u42 42)⟩,(R u63 Z3270 63),(R (R Z5034 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5063 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1286 u81 81),Z6280,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2454,Z7099,Z2454,Z2454⟩,Z3324⟩,⟨⟨(R u86 Z281 86),(R (R Z5273 u20 20) u84 84),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1491,(R Z6612 u108 108),Z1491,Z1491⟩,⟨(R u113 Z2743 113),(R (R Z7240 u82 82) u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3661⟩,⟨⟨(R Z562 u76 76),Z5828,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u104 (R u98 Z1857 98) 104),(R Z6745 u116 116),(R u104 (R u98 Z1857 98) 104),(R u104 (R u98 Z1857 98) 104)⟩,⟨(R Z2991 u42 42),(R Z7600 u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3878⟩,⟨⟨(R (R (R Z886 u17 17) u20 20) u22 22),(R Z6104 u82 82),(R (R (R Z886 u17 17) u20 20) u22 22),(R (R (R Z886 u17 17) u20 20) u22 22)⟩,⟨(R u106 (R u98 Z2182 98) 106),(R Z6881 u116 116),(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨Z3196,(R (R Z7731 u94 94) u116 116),Z3196,Z3196⟩,(R (R Z4952 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,Z5114,Z88,Z88⟩,⟨Z1302,(R Z6430 u108 108),Z1302,Z1302⟩,⟨(R u49 Z2518 49),(R Z7120 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3413⟩,⟨⟨(R u79 Z346 79),(R (R Z5311 u20 20) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1519,Z6667,Z1519,Z1519⟩,⟨Z2806,(R (R (R Z7284 u82 82) u108 108) u116 116),Z2806,Z2806⟩,Z3732⟩,⟨⟨Z688,Z5959,Z688,Z688⟩,⟨(R u38 Z1933 38),Z6784,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z3019 63),(R Z7627 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R (R Z4747 u12 12) u76 76)⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z6150 u108 108),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R Z2263 u42 42),(R Z6941 u108 108),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R Z3229 u94 94),(R (R Z7809 u108 108) u116 116),(R Z3229 u94 94),(R Z3229 u94 94)⟩,(R (R Z4978 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,Z5182,Z141,Z141⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z6483 u116 116),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u113 Z2572 113),(R Z7165 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3505⟩,⟨⟨(R u1 Z415 1),Z5534,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u88 Z1649 88),(R Z6692 u116 116),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7365 u108 108),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3769⟩,⟨⟨(R Z723 u94 94),(R Z6019 u116 116),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z2029,Z6823,Z2029,Z2029⟩,⟨Z3083,(R Z7664 u116 116),Z3083,Z3083⟩,Z4855⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R (R Z6191 u82 82) u94 94),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2347,(R Z6991 u94 94),Z2347,Z2347⟩,⟨(R u127 Z3258 127),(R Z7849 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R (R Z5010 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5243 u20 20) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1398,Z6579,Z1398,Z1398⟩,⟨Z2668,(R Z7218 u82 82),Z2668,Z2668⟩,Z3591⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z5701,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1799,Z6722,Z1799,Z1799⟩,⟨(R u49 Z2932 49),(R Z7465 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3832⟩,⟨⟨(R u79 Z754 79),Z6071,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z2104 u33 33) u42 42),Z6852,(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨(R u63 Z3128 63),(R (R Z7700 u94 94) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4917 u12 12) u76 76)⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R Z6227 u82 82),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u106 Z2380 106),(R Z7041 u82 82),(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u63 Z3274 63),(R (R Z5044 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5069 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1290,Z6291,Z1290,Z1290⟩,⟨(R Z2476 u40 40),(R Z7104 u116 116),(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3345⟩,⟨⟨(R Z295 u102 102),(R (R Z5288 u20 20) u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1495 u94 94),(R Z6619 u116 116),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2753,(R (R (R Z7245 u82 82) u94 94) u116 116),Z2753,Z2753⟩,Z3680⟩,⟨⟨(R u15 Z634 15),Z5854,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u38 Z1875 38),(R Z6749 u82 82),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2998,Z7606,Z2998,Z2998⟩,Z3882⟩,⟨⟨Z917,Z6112,Z917,Z917⟩,⟨Z2229,(R Z6890 u94 94),Z2229,Z2229⟩,⟨Z3200,(R Z7782 u108 108),Z3200,Z3200⟩,(R (R Z4962 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5137,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1306,Z6446,Z1306,Z1306⟩,⟨(R u113 Z2527 113),(R (R Z7125 u94 94) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3452⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z5430,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6674 u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z2826 63),(R Z7288 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3746⟩,⟨⟨Z694,Z5982,Z694,Z694⟩,⟨(R (R u38 (R Z1946 u34 34) 38) u40 40),Z6791,(R (R u38 (R Z1946 u34 34) 38) u40 40),(R (R u38 (R Z1946 u34 34) 38) u40 40)⟩,⟨(R u63 Z3037 63),(R Z7635 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4770 u20 20) u84 84)⟩,⟨⟨Z1037,Z6156,Z1037,Z1037⟩,⟨Z2300,(R Z6971 u94 94),Z2300,Z2300⟩,⟨(R u63 Z3244 63),(R Z7816 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩,(R (R Z4988 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z5211 u20 20) u84 84),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1369,(R Z6511 u94 94),Z1369,Z1369⟩,⟨(R u49 Z2597 49),Z7169,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3522⟩,⟨⟨(R u65 Z437 65),Z5541,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u106 (R u98 Z1753 98) 106),(R Z6703 u116 116),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R u88 Z2889 88),Z7422,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3793⟩,⟨⟨(R u79 Z742 79),Z6031,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z2064 104),Z6827,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3089,Z7674,Z3089,Z3089⟩,Z4893⟩,⟨⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z6203 u82 82),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2352,(R Z7013 u116 116),Z2352,Z2352⟩,(R u127 Z3262 127),(R (R Z5017 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5254 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1424,Z6587,Z1424,Z1424⟩,⟨(R Z2672 u20 20),(R Z7223 u82 82),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3614⟩,⟨⟨Z502,Z5743,Z502,Z502⟩,⟨(R Z1813 u97 97),(R Z6728 u116 116),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2946 113),(R Z7479 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3847⟩,⟨⟨(R u15 Z761 15),(R Z6082 u108 108),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u106 Z2110 106),Z6859,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3152 127),(R (R Z7709 u94 94) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R (R (R Z4923 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R Z1259 u17 17),Z6236,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u106 Z2387 106),(R (R Z7050 u82 82) u116 116),(R u106 Z2387 106),(R u106 Z2387 106)⟩,(R u127 Z3294 127),(R (R Z5049 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23069 ok23069)
